import Fractran.Runtime.Nested.Run
import Fractran.Runtime.Parse

/-!
# `fractran-nested`: the interpreter that folds loops of loops

```sh
fractran-nested <program-file> <initial-state> [watch count]
```

Same inputs as `fractran`. Runs until the program halts or provably never
will. With `watch` (a prime) and `count`, prints the first `count` states that
are powers of that prime, and stops.

Everything printed is covered by `Fractran.Nested.run_spec`.
-/

open Fractran.Nested

def showState (m : RegMap) : String :=
  if m.isEmpty then "1" else
  " * ".intercalate (m.toList.map fun (p, e) => if e == 1 then s!"{p}" else s!"{p}^{e}")

def go (progPath state : String) (watch count : Option Nat) : IO UInt32 := do
  let prog ← IO.ofExcept (Fractran.Parse.parseProgram (← IO.FS.readFile progPath))
  let init ← IO.ofExcept (Fractran.Parse.parseInput state)
  let t0 ← IO.monoMsNow
  let r := run prog init watch none count (10 ^ 15)
  for (t, m) in r.seen do
    IO.println s!"{t}\t{showState m}"
  let status := match r.status with
    | .running => "stopped"
    | .halted => "halted"
    | .looping => "loops forever"
  IO.println s!"{status} after {r.steps} steps at {showState r.state}"
  let t1 ← IO.monoMsNow
  IO.eprintln s!"{t1 - t0} ms"
  return 0

def main : List String → IO UInt32
  | [p, s] => go p s none none
  | [p, s, w, c] => match w.toNat?, c.toNat? with
    | some w, some c => go p s (some w) (some c)
    | _, _ => do IO.eprintln "watch and count are numbers"; return 1
  | _ => do IO.eprintln "usage: fractran-nested <program-file> <initial-state> [watch count]"; return 1
