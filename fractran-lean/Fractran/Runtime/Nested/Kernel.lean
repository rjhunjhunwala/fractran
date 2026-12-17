import Fractran.Runtime.Nested.Poly

/-!
# The trusted operations of the nested-loop interpreter (runtime)

Everything the interpreter knows about a program is a `Rule` (a stretch of
execution as a polynomial map with guards) or a `Family` (what running a rule
`k` times does). They are only ever made by the functions here, each of which
is proven to keep them true in `Fractran.Nested.Kernel`. Deciding *which* to
make is the strategy's business and needs no proof.
-/

namespace Fractran.Nested

/-! ## Programs -/

structure Frac (R : Nat) where
  num : State R
  den : State R
  needs : List (Fin R × Nat)  -- the nonzero part of `den`
  hneeds : ∀ i : Fin R, 0 < den[i] → (i, den[i]) ∈ needs
  hden : ∀ q ∈ needs, q.2 = den[q.1]

def Frac.ofVec {R : Nat} (num den : State R) : Frac R where
  num := num
  den := den
  needs := (List.finRange R).filterMap fun i => if 0 < den[i] then some (i, den[i]) else none
  hneeds i h := by simp only [List.mem_filterMap]; exact ⟨i, List.mem_finRange i, if_pos h⟩
  hden q h := by
    simp only [List.mem_filterMap] at h
    obtain ⟨i, -, h⟩ := h
    split at h
    · cases h; rfl
    · cases h

variable {R : Nat}

def applies (x : State R) : List (Fin R × Nat) → Bool
  | [] => true
  | (i, e) :: r => e ≤ x[i] && applies x r

def Frac.apply (f : Frac R) (x : State R) : State R :=
  .ofFn fun i => x[i] - f.den[i] + f.num[i]

def stepGo (x : State R) : List (Frac R) → Nat → Option (Nat × State R)
  | [], _ => none
  | f :: fs, i => if applies x f.needs then some (i, f.apply x) else stepGo x fs (i + 1)

/-- A program, and the register to watch: rules never skip over a state in
    which every other register is zero. -/
structure Prog (R : Nat) where
  fracs : List (Frac R)
  watch : Option Nat

def Prog.step (P : Prog R) (x : State R) : Option (Nat × State R) := stepGo x P.fracs 0

def Prog.watched (P : Prog R) (x : State R) : Bool :=
  match P.watch with
  | none => false
  | some w => (List.finRange R).all fun i => i.val == w || x[i] == 0

/-! ## Rules -/

structure Rule (R : Nat) where
  ges : List Poly             -- each `≥ 0`
  dvds : List (Poly × Nat)    -- each an integer multiple of the number
  map : Vector (Option Poly) R
  steps : Poly

def Rule.sub (r : Rule R) : Poly.Subst := fun i => if h : i < R then r.map[i] else none

/-- Nonconstant part, constant part. -/
def splitConst : Terms → Terms × Int
  | ([], c) :: t => (t, c)
  | t => (t, 0)

/-- Scale an inequality to coprime integers. -/
def normGe (p : Poly) : Poly :=
  match p.terms with
  | [] => .con 0
  | (_, c) :: ts =>
    let g := gcdT c.natAbs ts
    if g = 0 then p else ⟨1, p.terms.map fun t => (t.1, t.2 / (g : Int)), Nat.one_pos⟩

def insGe (g : Poly) : List Poly → List Poly
  | [] => [g]
  | h :: t =>
    let a := splitConst g.terms
    let b := splitConst h.terms
    if g.den = h.den ∧ a.1 = b.1 then (if a.2 ≤ b.2 then g :: t else h :: t) else h :: insGe g t

def coefsNonneg (p : Poly) : Bool := p.terms.all fun t => 0 ≤ t.2

def addGe (p : Poly) (gs : List Poly) : List Poly :=
  if coefsNonneg p then gs else insGe (normGe p) gs

/-- Reduce a congruence to coprime coefficients below the modulus. -/
def normDvd (p : Poly) (m : Nat) : Poly × Nat :=
  let M := m * p.den
  let ts := (p.terms.map fun t => (t.1, t.2 % (M : Int))).filter fun t => t.2 != 0
  let g := gcdT M ts
  (⟨1, ts.map fun t => (t.1, t.2 / (g : Int)), Nat.one_pos⟩, M / g)

def addDvd (p : Poly) (m : Nat) (gs : List (Poly × Nat)) : List (Poly × Nat) :=
  let q := normDvd p m
  if q.1.isZero || gs.contains q then gs else q :: gs

/-- Is `g ≥ 0` a nonnegative combination of `hs` plus nonnegative terms? -/
def follows : List (Nat × Poly) → Poly → Bool
  | [], g => coefsNonneg g
  | (k, h) :: hs, g => follows hs (g.sub (h.scale k))

def upper (gs : List Poly) (r : Nat) : Option (Poly × Int) := gs.findSome? fun h =>
  match h.terms with
  | [([], c), ([s], -1)] => if s = r then some (h, c) else none
  | [([s], -1)] => if s = r then some (h, 0) else none
  | _ => none

def lower (gs : List Poly) (r : Nat) : Option (Poly × Int) := gs.findSome? fun h =>
  match h.terms with
  | [([], c), ([s], 1)] => if s = r then some (h, -c) else none
  | _ => none

/-- Guess the combination showing `g` follows from single-register bounds. -/
def certificate (gs : List Poly) (g : Poly) : List (Nat × Poly) :=
  g.terms.filterMap fun t =>
    match t.1 with
    | [r] => if t.2 < 0 then (upper gs r).map fun h => (t.2.natAbs, h.1)
             else (lower gs r).map fun h => (t.2.natAbs, h.1)
    | _ => none

def implied (gs : List Poly) (g : Poly) : Bool :=
  let c := certificate gs g
  c.all (fun q => gs.contains q.2) && follows c g

def pruneGes : List Poly → List Poly → List Poly
  | [], kept => kept
  | g :: rest, kept =>
    if g.terms.length ≥ 2 && g.degree ≤ 1 && (kept ++ rest).length > 0 && implied (kept ++ rest) g
    then pruneGes rest kept else pruneGes rest (g :: kept)

def Rule.prune (r : Rule R) : Rule R := { r with ges := pruneGes r.ges [] }

def addGes (ps : List Poly) (gs : List Poly) : List Poly := ps.foldr addGe gs
def addDvds (ps : List (Poly × Nat)) (gs : List (Poly × Nat)) : List (Poly × Nat) :=
  ps.foldr (fun q => addDvd q.1 q.2) gs

/-- Restrict a rule to states where register `r` equals `h`, and use that. -/
def Rule.assume (q : Rule R) (r : Nat) (h : Poly) : Rule R :=
  let s : Poly.Subst := fun i => if i = r then some h else none
  { ges := addGe ((Poly.var r).sub h) (addGe (h.sub (.var r)) (addGes (q.ges.map (Poly.subst s)) []))
    dvds := addDvds (q.dvds.map fun d => (d.1.subst s, d.2)) []
    map := q.map.map (Option.map (Poly.subst s))
    steps := q.steps.subst s }

/-- The registers the guards pin to a constant. -/
def Rule.fixed (q : Rule R) : List (Nat × Int) :=
  (List.range R).filterMap fun r =>
    match upper q.ges r with
    | some (_, hi) =>
      let lo := match lower q.ges r with | some (_, lo) => lo | none => 0
      if lo = hi then some (r, hi) else none
    | none => none

def Rule.tidy (q : Rule R) : Rule R :=
  (q.fixed.foldl (fun q' f => q'.assume f.1 (.con f.2)) q).prune

def Rule.id : Rule R := ⟨[], [], .replicate R none, .con 0⟩

/-- Run `a`, then `b`. -/
def Rule.comp (a b : Rule R) : Rule R :=
  { ges := addGes (b.ges.map (Poly.subst a.sub)) a.ges
    dvds := addDvds (b.dvds.map fun d => (d.1.subst a.sub, d.2)) a.dvds
    map := .ofFn fun i => match b.map[i] with
      | none => a.map[i]
      | some p =>
        let p := p.subst a.sub
        if p == .var i then none else some p
    steps := a.steps.add (b.steps.subst a.sub) }

/-- Reasons for every fraction before the one that fires not to apply: for
    each, a register that holds too little. -/
def inhibited : List (Frac R) → List Nat → Option (List Poly)
  | [], _ => some []
  | _ :: _, [] => none
  | f :: fs, r :: rs =>
    if 0 < rd f.den r then
      (inhibited fs rs).map (((Poly.con (rd f.den r - 1 : Nat)).sub (.var r)) :: ·)
    else none

def unwatched (P : Prog R) (r : Nat) : Option (List Poly) :=
  match P.watch with
  | none => some []
  | some w => if r ≠ w ∧ r < R then some [(Poly.var r).sub (.con 1)] else none

/-- Firing fraction `i`. -/
def fracRule (P : Prog R) (i : Nat) (wits : List Nat) (wat : Nat) : Option (Rule R) :=
  match P.fracs[i]? with
  | none => none
  | some f =>
    match inhibited (P.fracs.take i) wits, unwatched P wat with
    | some a, some b => some {
        ges := addGes (a ++ b ++ f.needs.map fun q => (Poly.var q.1).sub (.con q.2)) []
        dvds := []
        map := .ofFn fun i =>
          if f.num[i] = f.den[i] then none
          else some ((Poly.var i).add (.con ((f.num[i] : Int) - (f.den[i] : Int))))
        steps := .con 1 }
    | _, _ => none

/-! ## Families -/

structure Family (R : Nat) where
  pins : List (Nat × Poly)         -- register = polynomial, true before every iteration
  ges : List (List Poly)           -- guards at iteration `j`, in Newton form
  dvds : List (List Poly × Nat)
  orbit : Vector (Option (List Poly)) R
  steps : List Poly
  once : Bool                      -- only good for a single iteration

def maxDegree : Nat := 4
def maxTerms : Nat := 400

/-- The Newton form of `p` under iteration of `s`, if it is finite. -/
def differences (s : Poly.Subst) : Nat → Poly → Option (List Poly)
  | 0, p => if p.isZero then some [] else none
  | n + 1, p =>
    if p.isZero then some []
    else if p.size > maxTerms || p.degree > maxDegree then none
    else
      let q := (p.subst s).sub p
      if q.multipleOf p then none  -- geometric
      else (differences s n q).map (p :: ·)

def diffs (s : Poly.Subst) (p : Poly) : Option (List Poly) := differences s (maxDegree + 1) p

def allSome {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => match f a with
    | none => none
    | some b => (allSome f as).map (b :: ·)

def pinOk (q : Rule R) (p : Nat × Poly) : Bool :=
  ((p.2.subst q.sub).sub ((q.sub p.1).getD (.var p.1))).isZero

def pinSub (pins : List (Nat × Poly)) : Poly.Subst := fun i =>
  (pins.find? fun p => p.1 == i).map Prod.snd

/-- Newton form along the orbit, for states where the pins hold. -/
def along (q : Rule R) (pins : List (Nat × Poly)) (p : Poly) : Option (List Poly) :=
  diffs q.sub (p.subst (pinSub pins))

def Rule.family (q : Rule R) (pins : List (Nat × Poly)) : Option (Family R) :=
  if pins.all (pinOk q) &&
      (List.finRange R).all (fun i => q.map[i].isNone || (along q pins (.var i)).isSome) then
    match allSome (along q pins) q.ges, allSome (fun d => (along q pins d.1).map (·, d.2)) q.dvds,
        along q pins q.steps with
    | some ges, some dvds, some steps => some {
        pins := pins
        ges := ges.filter (!·.isEmpty)
        dvds := dvds
        orbit := .ofFn fun i => if q.map[i].isNone then none else along q pins (.var i)
        steps := steps
        once := false }
    | _, _, _ => none
  else none

/-- A rule to be applied as is. -/
def Rule.straight (q : Rule R) : Family R :=
  { pins := []
    ges := q.ges.map ([·])
    dvds := q.dvds.map fun d => ([d.1], d.2)
    orbit := q.map.map (Option.map ([·]))
    steps := [q.steps]
    once := true }

/-! ### How far a family can run -/

/-- The first `j < fuel` from `j` on where the value goes negative. -/
def scan (x : State R) (ps : List Poly) : Nat → Nat → Nat
  | 0, j => j
  | fuel + 1, j => if (newtonGo x j ps 0 1 0 1).1 < 0 then j else scan x ps fuel (j + 1)

/-- A number of iterations for which the guard surely holds; `none` is forever. -/
def geLimit (x : State R) : List Poly → Option Nat
  | [] => none
  | [p] => if p.eval x < 0 then some 0 else none
  | [p, q] =>
    let a := p.eval x * q.den
    if a < 0 then some 0 else
    let b := q.eval x * p.den
    if 0 ≤ b then none else some ((a / (-b)).toNat + 1)
  | ps => if ps.all fun p => 0 ≤ p.eval x then none else some (scan x ps 64 0)

def dvdLimit (x : State R) (m : Nat) : List Poly → Nat → Option Nat
  | [], _ => none
  | p :: ps, i => if p.eval x % ((m * p.den : Nat) : Int) = 0 then dvdLimit x m ps (i + 1) else some i

/-- Iterations allowed, and the index of the inequality that limits them
    (or `noGuard`). -/
structure Limit where
  count : Option Nat
  guard : Nat

def Limit.allows (l : Limit) (k : Nat) : Bool :=
  match l.count with
  | none => true
  | some m => k ≤ m

def noGuard : Nat := 1000000

def Limit.meet (l : Limit) (c : Option Nat) (i : Nat) : Limit :=
  match c, l.count with
  | none, _ => l
  | some k, none => ⟨some k, i⟩
  | some k, some m => if k < m then ⟨some k, i⟩ else l

def gesLimit (x : State R) : List (List Poly) → Nat → Limit → Limit
  | [], _, l => l
  | g :: gs, i, l =>
    match geLimit x g with
    | some 0 => ⟨some 0, i⟩
    | c => gesLimit x gs (i + 1) (l.meet c i)

def dvdsLimit (x : State R) : List (List Poly × Nat) → Limit → Limit
  | [], l => l
  | d :: ds, l => dvdsLimit x ds (l.meet (dvdLimit x d.2 d.1 0) noGuard)

def Family.limit (f : Family R) (x : State R) : Limit :=
  if f.pins.all fun p => ((rd x p.1 * p.2.den : Nat) : Int) == p.2.eval x then
    let l := gesLimit x f.ges 0 ⟨if f.once then some 1 else none, noGuard⟩
    if l.count = some 0 then l else dvdsLimit x f.dvds l
  else ⟨some 0, noGuard⟩

def Family.stepsFor (f : Family R) (x : State R) (k : Nat) : Nat :=
  newtonNat x (.con 0 :: f.steps) k

def Family.after (f : Family R) (x : State R) (k : Nat) : State R :=
  .ofFn fun i => match f.orbit[i] with
    | none => x[i]
    | some ps => newtonNat x ps k

/-- Nothing ever stops this family from here, and it does take steps. -/
def Family.endless (f : Family R) (x : State R) : Bool :=
  (f.limit x).count.isNone &&
  match f.steps with
  | [] => false
  | p :: ps => (p.den : Int) ≤ p.eval x && ps.all fun q => 0 ≤ q.eval x

/-! ### One rule for many runs -/

/-- How the number of iterations is described. -/
inductive Count
  | exactly (k : Nat)
  | counted (guard residue : Nat)  -- as many as a linear guard allows
  deriving BEq, Hashable, Repr

def countPoly (f : Family R) : Count → Option (Poly × List Poly × List (Poly × Nat))
  | .exactly k => if f.once && k != 1 then none else some (.con k, [], [])
  | .counted i r =>
    if f.once then none else
    match f.ges[i]? with
    | some [a, c] => match c.constant? with
      | some c =>
        let m := (-c).toNat
        if r < m then
          let d := a.sub (.con r)
          some ((d.divSucc (m - 1)).add (.con 1), [a], [(d, m)])
        else none
      | none => none
    | _ => none

/-- Conditions under which a guard holds for all of `k` iterations, choosing
    ones that are true at `x`. -/
def throughout (x : State R) (k : Poly) : List Poly → Option (List Poly)
  | [] => some []
  | [p] => some [p]
  | p :: ps =>
    if ps.all fun q => 0 ≤ q.eval x then some (p :: ps)
    else match ps with
      | [q] => some [p, p.add (q.mul (k.sub (.con 1)))]
      | _ => none

def Family.rule (f : Family R) (c : Count) (extra : List Poly) (x : State R) : Option (Rule R) :=
  match countPoly f c with
  | none => none
  | some (k, g, d) =>
    match allSome (throughout x k) f.ges with
    | none => none
    | some gs =>
      let pins := f.pins.flatMap fun p => [(Poly.var p.1).sub p.2, p.2.sub (.var p.1)]
      let reached : List Poly → List Poly := match c with
        | .exactly n => List.take n
        | _ => fun l => l
      some {
        ges := addGes (g ++ extra ++ pins ++ gs.flatten) []
        dvds := addDvds (d ++ f.dvds.flatMap fun d => (reached d.1).map (·, d.2)) []
        map := f.orbit.map (Option.map (newtonPoly k))
        steps := newtonPoly k (.con 0 :: f.steps) }

/-! ## Building families from a trace -/

inductive Piece (R : Nat)
  | frac (i : Nat) (wits : List Nat) (wat : Nat)
  | loop (f : Nat) (c : Count) (extra : List Poly) (x : State R)

def Piece.rule (P : Prog R) (fams : Array (Family R)) : Piece R → Option (Rule R)
  | .frac i wits wat => fracRule P i wits wat
  | .loop f c extra x => match fams[f]? with
    | none => none
    | some fam => fam.rule c extra x

def composeGo (P : Prog R) (fams : Array (Family R)) (r : Rule R) : List (Piece R) → Option (Rule R)
  | [] => some r
  | p :: ps => match p.rule P fams with
    | none => none
    | some q => composeGo P fams (r.comp q) ps

/-- Scratch registers get overwritten by each iteration: `x_r' = p(x)` with no
    `x_r` in `p`. Then `x_r = p(previous x)` is an invariant from the second
    iteration on, and the Newton series of `p` at `-1` states it in terms of
    the current `x`. Finds one such register. -/
def findPin (x : State R) (q : Rule R) (pins : List (Nat × Poly)) : Option (Nat × Poly) :=
  (List.finRange R).findSome? fun i =>
    match q.map[i] with
    | none => none
    | some p =>
      if pins.any (·.1 == i.val) || p.mentions i || (diffs q.sub (.var i)).isSome then none else
      match diffs q.sub p with
      | none => none
      | some ds =>
        let h := newtonPoly (.con (-1)) ds
        if h.mentions i || pins.any (fun p => h.mentions p.1) ||
            h.eval x != ((x[i] * h.den : Nat) : Int) then none
        else some (i, h)

def settle (x : State R) : Nat → Rule R → List (Nat × Poly) → Rule R × List (Nat × Poly)
  | 0, q, pins => (q, pins)
  | n + 1, q, pins => match findPin x q pins with
    | none => (q, pins)
    | some (r, h) =>
      let s : Poly.Subst := fun i => if i = r then some h else none
      settle x n (q.assume r h) ((r, h) :: pins.map fun p => (p.1, p.2.subst s))

inductive Built (R : Nat)
  | family (f : Family R)
  | noRule
  | noOrbit

/-- `x` is a state the code is about to run from. -/
def build (P : Prog R) (fams : Array (Family R)) (code : List (Piece R)) (x : State R)
    (once : Bool) : Built R :=
  match composeGo P fams .id code with
  | none => .noRule
  | some q =>
    let q := q.tidy
    if once then .family q.straight else
    let (q, pins) := settle x R q []
    match q.prune.family pins with
    | none => .noOrbit
    | some f => .family { f with ges := f.ges.mergeSort fun a b => a.length ≤ b.length }

/-! ## The machine -/

inductive Action (R : Nat)
  /-- Run whichever of these families gets furthest; failing that, one step. -/
  | advance (cands : List Nat)
  /-- Run one family as far as it goes, less some iterations already done. -/
  | leap (f : Nat) (k : Nat)
  | learn (code : List (Piece R)) (x : State R) (once : Bool)

inductive Outcome
  | start
  | stepped (frac : Nat)
  | ran (f k guard : Nat)
  | learned (f : Nat)
  | failed (forGood : Bool)

inductive Status
  | running
  | halted
  | looping
  deriving BEq, Repr

structure Machine (R : Nat) where
  fams : Array (Family R)
  x : State R
  steps : Nat
  /-- Watched states passed through, latest first, with their times. -/
  seen : List (Nat × State R)
  last : Outcome
  status : Status

/-- The best of some families: index, iterations, limiting guard, steps. -/
def pick (fams : Array (Family R)) (x : State R) :
    List Nat → Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) ⊕ Nat
  | [], best => .inl best
  | f :: fs, best =>
    match fams[f]? with
    | none => pick fams x fs best
    | some fam =>
      let l := fam.limit x
      match l.count with
      | none => if fam.endless x then .inr f else pick fams x fs best
      | some 0 => pick fams x fs best
      | some (k + 1) =>
        let n := fam.stepsFor x (k + 1)
        match best with
        | some (_, _, _, m) =>
          if n ≤ m then pick fams x fs best else pick fams x fs (some (f, k + 1, l.guard, n))
        | none => pick fams x fs (some (f, k + 1, l.guard, n))

def Machine.plain (P : Prog R) (m : Machine R) : Machine R :=
  match P.step m.x with
  | none => { m with status := .halted }
  | some (i, y) =>
    { m with
      x := y
      steps := m.steps + 1
      seen := if P.watched m.x then (m.steps, m.x) :: m.seen else m.seen
      last := .stepped i }

/-- Run `k` iterations if the family allows that many. -/
def Machine.leap (m : Machine R) (f k g : Nat) : Machine R :=
  match m.fams[f]? with
  | none => { m with last := .failed false }
  | some fam =>
    if (fam.limit m.x).allows k && 0 < k && (!fam.once || k == 1) then
      { m with
        x := fam.after m.x k
        steps := m.steps + fam.stepsFor m.x k
        last := .ran f k g }
    else { m with last := .failed false }

def Machine.act (P : Prog R) (m : Machine R) : Action R → Machine R
  | .advance cands => match pick m.fams m.x cands none with
    | .inr _ => { m with status := .looping }
    | .inl none => m.plain P
    | .inl (some (f, k, g, _)) => m.leap f k g
  | .leap f k => m.leap f k noGuard
  | .learn code x once => match build P m.fams code x once with
    | .family fam => { m with fams := m.fams.push fam, last := .learned m.fams.size }
    | .noRule => { m with last := .failed false }
    | .noOrbit => { m with last := .failed true }

/-- What to do next, given the known families, the state and what just
    happened. The correctness theorems hold for every strategy. -/
structure Strategy (R : Nat) (S : Type) where
  init : S
  next : S → Array (Family R) → State R → Outcome → S × Action R

/-- Run until `stop` says so, for at most `fuel` actions. -/
@[specialize] def runFor {S : Type} (P : Prog R) (σ : Strategy R S) (stop : Machine R → Bool) :
    Nat → S → Machine R → Machine R
  | 0, _, m => m
  | fuel + 1, s, m =>
    if m.status != .running || stop m then m else
    let (s, a) := σ.next s m.fams m.x m.last
    runFor P σ stop fuel s (m.act P a)

def Machine.start (x : State R) : Machine R := ⟨#[], x, 0, [], .start, .running⟩

end Fractran.Nested
