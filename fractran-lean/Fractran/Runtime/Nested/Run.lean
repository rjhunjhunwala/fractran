import Fractran.Runtime.Nested.Strategy
import Fractran.Runtime.Register

/-!
# The nested-loop interpreter on ordinary FRACTRAN programs (runtime)

Translates a register program to dense registers, runs the machine with the
`loopFinder` strategy, and translates back.
-/

namespace Fractran.Nested

/-- Has every register the program or the start state mentions. -/
def allRegs (prog : List (RegMap × RegMap)) (m : RegMap) : RegMap :=
  prog.foldr (fun f acc => f.1 * (f.2 * acc)) m

def toVec (ks : List Nat) (m : RegMap) : State ks.length := .ofFn fun i => m.getD ks[i] 0

def ofVec (ks : List Nat) (x : State ks.length) : RegMap :=
  (List.finRange ks.length).foldl (fun m i => if x[i] = 0 then m else m.insert ks[i] x[i]) ∅

/-- `watch` is a prime: states that are powers of it are never skipped over. -/
def compile (ks : List Nat) (prog : List (RegMap × RegMap)) (watch : Option Nat) : Prog ks.length where
  fracs := prog.map fun f => Frac.ofVec (toVec ks f.1) (toVec ks f.2)
  watch := watch.map (ks.idxOf ·)

/-- One plain step at a time. -/
def topUp {R : Nat} (P : Prog R) : Nat → Machine R → Machine R
  | 0, m => m
  | n + 1, m => if m.status == .halted then m else topUp P n (m.plain P)

structure Result where
  steps : Nat
  state : RegMap
  /-- The powers of the watched prime passed through: when, and the exponent's state. -/
  seen : List (Nat × RegMap)
  status : Status

/-- Run until `steps` steps have been simulated or `count` watched states
    passed, the program halts, or it is found to loop forever. -/
def run (prog : List (RegMap × RegMap)) (m : RegMap) (watch : Option Nat)
    (steps count : Option Nat) (fuel : Nat) : Result :=
  let ks := (allRegs prog m).keys
  let P := compile ks prog watch
  let σ := loopFinder P (toVec ks m)
  let stop := fun m : Machine ks.length =>
    (match steps with | some s => s ≤ m.steps | none => false) ||
    (match count with | some c => P.watched m.x && c ≤ m.seen.length | none => false)
  let r := runFor P σ stop fuel σ.init (.start (toVec ks m))
  ⟨r.steps, ofVec ks r.x, r.seen.reverse.map fun q => (q.1, ofVec ks q.2), r.status⟩

end Fractran.Nested
