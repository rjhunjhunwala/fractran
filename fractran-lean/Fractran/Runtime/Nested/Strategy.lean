import Fractran.Runtime.Nested.Kernel
import Std.Data.HashMap

/-!
# Finding loops, and loops of loops

The trace of the program is kept as a string of symbols: fractions, and runs
of families. When its end is some string twice over, that string is a loop
body: learn its family, replace the copies by one symbol, carry on. The result
may complete an outer loop's body, and so on up.

None of this is trusted, and nothing is proven about it: a bad idea here can
cost time, but `Fractran.Nested.Kernel` proves no strategy can make the
interpreter wrong.
-/

namespace Fractran.Nested

/-- Two runs of a family are the same symbol when one rule describes both. -/
inductive Sym
  | frac (i : Nat)
  | loop (f : Nat) (c : Count)
  deriving BEq, Hashable, Inhabited

/-- `link` is how far back the same symbol last occurred, or 0. `key` is what
    the trace had just done before this, coarsely. -/
structure Entry (R : Nat) where
  sym : Nat
  before : State R
  key : Nat
  link : Nat

/-- What is known about a string of symbols as a loop body. -/
structure Body where
  fams : List Nat := []
  fails : Nat := 0

inductive Mode (R : Nat)
  | running
  /-- The trace has been rewritten to end in a whole loop. -/
  | folded
  /-- Waiting for a body of this period to be learned from the first copy (or
      the second, if the first was a run-in); other periods to try after. -/
  | learning (p : Nat) (second : Bool) (hopeless : Bool) (rest : List Nat)
  /-- Waiting for straight-line code to be learned. -/
  | compiling (key : Nat) (code : List Nat) (after : Nat)

structure Memory (R : Nat) where
  mode : Mode R := .running
  hist : List (Entry R) := []
  len : Nat := 0
  pos : Nat := 0
  base : Nat := 0                                 -- positions up to here are forgotten
  key : Nat
  prev : State R                                  -- the state before the last action
  symIds : Std.HashMap Sym Nat := {}
  syms : Array Sym := #[]
  lastAt : Array Nat := #[]                       -- symbol ↦ 1 + last position, or 0
  bodies : Std.HashMap (List Nat) Body := {}
  blocks : Std.HashMap (List Nat) (List Nat) := {}
  loopAt : Array (Nat × Nat) := #[]               -- family ↦ 1 + last position, gap before
  follows : Array (List Nat) := #[]               -- key ↦ loops that have come next
  runsInto : Array (List Nat) := #[]              -- key ↦ straight-line code that has
  keyAfter : Array Nat := #[]                     -- family ↦ key once it has run

def window : Nat := 128

def setAt {α : Type} (d : α) (a : Array α) (i : Nat) (v : α) : Array α :=
  if i < a.size then a.setIfInBounds i v
  else (a ++ Array.replicate (i - a.size) d).push v

def fracKey (i : Nat) : Nat := 2 * i
def loopKey (f : Nat) : Nat := 2 * f + 1

variable {R : Nat}

instance : Nonempty (Action R) := ⟨.advance []⟩

namespace Memory

def expect (t : Array (List Nat)) (key f : Nat) : Array (List Nat) :=
  let old := t.getD key []
  match old with
  | g :: _ => if g == f then t else setAt [] t key ((f :: old.erase f).take 4)
  | [] => setAt [] t key [f]

/-- Append a symbol run from `x`. -/
def push (m : Memory R) (x : State R) (before after : Nat) (s : Sym) : Memory R :=
  let (id, m) := match m.symIds[s]? with
    | some id => (id, m)
    | none =>
      let id := m.syms.size
      (id, { m with symIds := m.symIds.insert s id, syms := m.syms.push s, lastAt := m.lastAt.push 0 })
  let l := m.lastAt.getD id 0
  let d := if l ≤ m.base then 0 else m.pos + 1 - l
  { m with
    lastAt := m.lastAt.setIfInBounds id (m.pos + 1)
    hist := ⟨id, x, before, d⟩ :: m.hist
    len := m.len + 1
    pos := m.pos + 1
    key := after }

/-- Take back the newest `n` symbols. -/
def pop (m : Memory R) : Nat → Memory R
  | 0 => m
  | n + 1 => match m.hist with
    | [] => m
    | e :: es =>
      let was := if e.link = 0 then 0 else m.pos - e.link
      pop { m with
        hist := es
        len := m.len - 1
        pos := m.pos - 1
        lastAt := m.lastAt.setIfInBounds e.sym was } n

def forget (m : Memory R) : Memory R :=
  { m with
    hist := []
    len := 0
    base := m.pos }

end Memory

def sameSyms : Nat → List (Entry R) → List (Entry R) → Bool
  | 0, _, _ => true
  | n + 1, a :: as, b :: bs => a.sym == b.sym && sameSyms n as bs
  | _, _, _ => false

/-- Periods `p` such that the last `p` symbols equal the `p` before them. Only
    distances to earlier copies of the newest symbol can be periods. -/
def repeats (hist : List (Entry R)) (most : Nat) : Nat → Nat → List (Entry R) → List Nat
  | 0, _, _ => []
  | fuel + 1, p, rest => match rest with
    | [] => []
    | e :: _ =>
      let p' := p + e.link
      if e.link = 0 || p' > most then [] else
      let rest' := rest.drop e.link
      if sameSyms p' hist rest' then p' :: repeats hist most fuel p' rest'
      else repeats hist most fuel p' rest'

def countOf (fam : Family R) (x : State R) (k guard : Nat) : Count :=
  match fam.ges[guard]? with
  | some [a, c] => match c.constant? with
    | some c => if c < 0 && !fam.once then .counted guard ((a.eval x / (a.den : Int)) % (-c)).toNat else .exactly k
    | none => .exactly k
  | _ => .exactly k

/-- The symbol trace `es` (oldest first) as code for the kernel, with choices
    made by looking at the states it was run from. `drift` is roughly where
    each register is heading. -/
def piecesOf (P : Prog R) (fams : Array (Family R)) (syms : Array Sym) (drift : Nat → Int)
    (es : List (Entry R)) : List (Piece R) :=
  let least (l : List (Nat × Int × Nat)) : Nat :=
    match l with
    | [] => R
    | a :: l => (l.foldl (fun b c => if c.1 < b.1 || (c.1 == b.1 && c.2.1 < b.2.1) then c else b) a).2.2
  es.map fun e =>
    let x := e.before
    match syms.getD e.sym default with
    | .frac i =>
      -- prefer evidence the loop will not erode
      let wits := (P.fracs.take i).map fun f => least <| f.needs.filterMap fun ((r, d) : Fin R × Nat) =>
        if x[r] < d then some (if drift r > 0 then 1 else 0, (x[r] : Int) - d, r.val) else none
      let wat := match P.watch with
        | none => 0
        | some w => least <| (List.finRange R).filterMap fun (r : Fin R) =>
          if r.val != w && x[r] > 0 then
            some (if drift r < 0 then 2 else if drift r > 0 then 1 else 0, (x[r] : Int), r.val) else none
      .frac i wits wat
    | .loop f c =>
      let extra := match c, fams[f]? with
        | .exactly k, some fam =>
          match fam.ges[(fam.limit x).guard]? with
          | some g => [(Poly.con (-1)).sub (newtonPoly (.con k) g)]
          | none => []
        | _, _ => []
      .loop f c extra x

def driftOf (x y : State R) : Nat → Int := fun r => (rd y r : Int) - rd x r

/-- How many iterations from `x`, if more than one. -/
def usable (fams : Array (Family R)) (x : State R) (f : Nat) : Option (Nat × Nat × Nat) :=
  match fams[f]? with
  | none => none
  | some fam =>
    let l := fam.limit x
    match l.count with
    | some k => if k ≥ 2 then some (f, k, l.guard) else none
    | none => if fam.endless x then some (f, 2, noGuard) else none

section
variable (P : Prog R) (fams : Array (Family R)) (x : State R)

def advance (m : Memory R) : Memory R × Action R :=
  let cands := m.follows.getD m.key [] ++ m.runsInto.getD m.key []
  ({ m with mode := .running, prev := x }, .advance cands)

/-- Replace `copies` copies of a body by a run of its family. -/
def collapse (m : Memory R) (p copies : Nat) (u : Nat × Nat × Nat) : Memory R × Nat :=
  let (f, k, g) := u
  match m.hist[copies * p - 1]?, fams[f]? with
  | some oldest, some fam =>
    let c := countOf fam oldest.before k g
    let m := m.pop (copies * p)
    let m := m.push oldest.before oldest.key (loopKey f) (.loop f c)
    ({ m with follows := Memory.expect m.follows oldest.key f, keyAfter := setAt 0 m.keyAfter f (loopKey f) },
      k - copies)
  | _, _ => (m, 0)

def bodyOf (m : Memory R) (p : Nat) : List Nat := (m.hist.take p).reverse.map (·.sym)

/-- Learn the period-`p` body from its first or second copy. -/
def learnBody (m : Memory R) (p : Nat) (second hopeless : Bool) (rest : List Nat) :
    Memory R × Action R :=
  let older := m.hist.drop p
  let x0 := ((older[p - 1]?).map (·.before)).getD x
  let x1 := ((m.hist[p - 1]?).map (·.before)).getD x
  let es := if second then m.hist.take p else older.take p
  ({ m with mode := .learning p second hopeless rest },
    .learn (piecesOf P fams m.syms (driftOf x0 x1) es.reverse) (if second then x1 else x0) false)

/-- Loops whose count keeps changing hide the repetition around them: the
    bodies of the enclosing loop all differ. Still, if the code between two
    runs of such a loop was the same twice, compile it to a single symbol. -/
def superblock (m : Memory R) : Memory R × Option (Action R) :=
  match m.hist with
  | [] => (m, none)
  | e :: rest => match m.syms.getD e.sym default with
    | .loop f (.exactly _) =>
      if ((fams[f]?).map (·.once)).getD true then (m, none) else
      let (p, gap) := m.loopAt.getD f (0, 0)
      let d := if p ≤ m.base then 0 else m.pos - p
      let m := { m with loopAt := setAt (0, 0) m.loopAt f (m.pos, d) }
      if d = gap && e.link != d && d ≥ 3 && d ≤ window && m.len ≥ 2 * d
          && sameSyms (d - 1) rest (rest.drop d) then
        let seg := (rest.take (d - 1)).reverse
        match seg, seg.getLast? with
        | first :: _, some last =>
          let code := seg.map (·.sym)
          let known := m.blocks.getD code []
          let holds := fun g => match fams[g]? with
            | some fam => (fam.limit first.before).count != some 0
            | none => false
          match known.find? holds with
          | some g => ({ m with runsInto := Memory.expect m.runsInto first.key g }, none)
          | none =>
            if known.length ≥ 16 then (m, none) else
            -- so that whatever used to follow this code still gets predicted
            let after := match m.syms.getD last.sym default with
              | .frac i => fracKey i
              | .loop g _ => m.keyAfter.getD g 0
            ({ m with mode := .compiling first.key code after },
              some (.learn (piecesOf P fams m.syms (fun _ => 0) seg) first.before true))
        | _, _ => (m, none)
      else (m, none)
    | _ => (m, none)

/-- Fails this often: give up on the body. -/
def hopelessly : Nat := 1000

mutual
/-- The newest symbol may have completed a second copy of a loop body. -/
partial def foldTrace (m : Memory R) : Memory R × Action R :=
  let m := if m.len > 4 * window
    then { m with hist := m.hist.take (2 * window), len := 2 * window } else m
  match superblock P fams m with
  | (m, some a) => (m, a)
  | (m, none) => foldBodies m

partial def foldBodies (m : Memory R) : Memory R × Action R :=
  attempt m (repeats m.hist (min window (m.len / 2)) window 0 m.hist)

partial def attempt (m : Memory R) : List Nat → Memory R × Action R
  | [] => advance x m
  | p :: ps =>
    let code := bodyOf m p
    let b := m.bodies.getD code {}
    let x0 := ((m.hist[2 * p - 1]?).map (·.before)).getD x
    let x1 := ((m.hist[p - 1]?).map (·.before)).getD x
    match b.fams.findSome? fun f => ((usable fams x0 f).map (2, ·)).or ((usable fams x1 f).map (1, ·)) with
    | some (copies, u) => fold m p copies u
    | none =>
      -- a power of a map with no polynomial orbit has none either, short of
      -- it permuting something, and swaps are the case that comes up
      let doomed := (List.range (p / 3)).any fun q =>
        p % (q + 1) == 0 && ((m.bodies.getD (code.take (q + 1)) {}).fails ≥ hopelessly)
      if b.fails ≥ 4 || b.fams.length ≥ 16 || doomed then attempt m ps
      else learnBody P fams x m p false true ps

partial def fold (m : Memory R) (p copies : Nat) (u : Nat × Nat × Nat) : Memory R × Action R :=
  let (m, more) := collapse fams m p copies u
  if more > 0 then ({ m with mode := .folded, prev := x }, .leap u.1 more) else foldTrace m
end

/-- React to what the last action did. -/
def next (m : Memory R) (o : Outcome) : Memory R × Action R :=
  match m.mode, o with
  | .running, .stepped i =>
    -- nothing can be a loop with a watched state in it
    let m := if P.watched m.prev then m.forget else m
    foldTrace P fams x (m.push m.prev m.key (fracKey i) (.frac i))
  | .running, .ran f k g =>
    match fams[f]? with
    | none => advance x m
    | some fam =>
      foldTrace P fams x (m.push m.prev m.key (m.keyAfter.getD f 0) (.loop f (countOf fam m.prev k g)))
  | .folded, _ => foldTrace P fams x { m with mode := .running }
  | .learning p second hopeless rest, o =>
    let code := bodyOf m p
    let b := m.bodies.getD code {}
    let m := { m with mode := .running }
    let retry (hopeless : Bool) : Memory R × Action R :=
      if second then
        let b := { b with fails := if hopeless then hopelessly else b.fails + 1 }
        attempt P fams x { m with bodies := m.bodies.insert code b } rest
      else learnBody P fams x m p true hopeless rest
    match o with
    | .learned f =>
      let copies := if second then 1 else 2
      let start := ((m.hist[copies * p - 1]?).map (·.before)).getD x
      match usable fams start f with
      | some u =>
        let b := { b with fams := f :: b.fams }
        fold P fams x { m with bodies := m.bodies.insert code b } p copies u
      | none => retry false
    | .failed forGood => retry (hopeless && forGood)
    | _ => retry false
  | .compiling key code after, .learned f =>
    foldBodies P fams x { m with
      mode := .running
      keyAfter := setAt 0 m.keyAfter f after
      blocks := m.blocks.insert code (f :: m.blocks.getD code [])
      runsInto := Memory.expect m.runsInto key f }
  | .compiling _ _ _, _ => foldBodies P fams x { m with mode := .running }
  | _, _ => advance x { m with mode := .running }

end

def loopFinder (P : Prog R) (x : State R) : Strategy R (Memory R) where
  init := { key := fracKey P.fracs.length, prev := x }
  next m fams x o := next P fams x m o

end Fractran.Nested
