/-!
# Polynomials over registers (runtime)

Multivariate polynomials with rational coefficients, kept as integer
coefficients over one positive denominator. Proofs: `Fractran.Nested.Poly`.
-/

namespace Fractran.Nested

/-- A machine state: the contents of `R` registers. -/
abbrev State (R : Nat) := Vector Nat R

@[inline] def rd {R : Nat} (x : State R) (i : Nat) : Nat := if h : i < R then x[i] else 0

/-- Sorted registers with multiplicity; `[]` is the constant monomial. -/
abbrev Mono := List Nat

def Mono.mul : Mono → Mono → Mono
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => if x ≤ y then x :: Mono.mul a (y :: b) else y :: Mono.mul (x :: a) b

def lexLt : Mono → Mono → Bool
  | [], _ => false
  | _ :: _, [] => false
  | x :: a, y :: b => x < y || (x == y && lexLt a b)

/-- Graded order, so multiplying by a monomial keeps term lists sorted. -/
def Mono.lt (a b : Mono) : Bool :=
  a.length < b.length || (a.length == b.length && lexLt a b)

abbrev Terms := List (Mono × Int)

def addT : Terms → Terms → Terms
  | [], b => b
  | a, [] => a
  | (m, c) :: a, (n, d) :: b =>
    if m = n then if c + d = 0 then addT a b else (m, c + d) :: addT a b
    else if m.lt n then (m, c) :: addT a ((n, d) :: b)
    else (n, d) :: addT ((m, c) :: a) b
termination_by a b => a.length + b.length

def scaleT (k : Int) (a : Terms) : Terms :=
  if k = 0 then [] else a.map fun t => (t.1, k * t.2)

def mulT : Terms → Terms → Terms
  | [], _ => []
  | (m, c) :: a, b => addT (b.map fun t => (m.mul t.1, c * t.2)) (mulT a b)

def gcdT (g : Nat) : Terms → Nat
  | [] => g
  | (_, c) :: a => if g = 1 then 1 else gcdT (Nat.gcd g c.natAbs) a

structure Poly where
  den : Nat
  terms : Terms
  pos : 0 < den

instance : BEq Poly := ⟨fun p q => p.den == q.den && p.terms == q.terms⟩

namespace Poly

/-- Lowest terms. -/
def norm (d : Nat) (ts : Terms) (h : 0 < d) : Poly :=
  if d = 1 then ⟨d, ts, h⟩ else
  let g := gcdT d ts
  if hg : 0 < d / g then ⟨d / g, ts.map fun t => (t.1, t.2 / (g : Int)), hg⟩ else ⟨d, ts, h⟩

def con (c : Int) : Poly := ⟨1, if c = 0 then [] else [([], c)], Nat.one_pos⟩
def var (i : Nat) : Poly := ⟨1, [([i], 1)], Nat.one_pos⟩
instance : Inhabited Poly := ⟨con 0⟩

def add (p q : Poly) : Poly :=
  if p.den = q.den then norm p.den (addT p.terms q.terms) p.pos
  else norm (p.den * q.den) (addT (scaleT q.den p.terms) (scaleT p.den q.terms))
    (Nat.mul_pos p.pos q.pos)

def scale (k : Int) (p : Poly) : Poly := norm p.den (scaleT k p.terms) p.pos
def sub (p q : Poly) : Poly := add p (scale (-1) q)
def mul (p q : Poly) : Poly :=
  norm (p.den * q.den) (mulT p.terms q.terms) (Nat.mul_pos p.pos q.pos)
/-- Divide by `k + 1`. -/
def divSucc (p : Poly) (k : Nat) : Poly :=
  norm (p.den * (k + 1)) p.terms (Nat.mul_pos p.pos k.succ_pos)

def isZero (p : Poly) : Bool := p.terms.isEmpty
def size (p : Poly) : Nat := p.terms.length
def degree (p : Poly) : Nat := p.terms.foldl (fun a t => max a t.1.length) 0
def mentions (p : Poly) (i : Nat) : Bool := p.terms.any fun t => t.1.contains i

def constant? (p : Poly) : Option Int :=
  match p.terms with
  | [] => some 0
  | [([], c)] => if p.den = 1 then some c else none
  | _ => none

/-- Is `p = c * q` for some number `c`? -/
def multipleOf (p q : Poly) : Bool :=
  match p.terms, q.terms with
  | (_, a) :: _, (_, b) :: _ =>
    p.terms.map (fun t => (t.1, t.2 * b)) == q.terms.map (fun t => (t.1, t.2 * a))
  | _, _ => false

/-- A simultaneous substitution; `none` leaves the register alone. -/
abbrev Subst := Nat → Option Poly

def substMono (s : Subst) : Mono → Poly
  | [] => con 1
  | r :: m => mul ((s r).getD (var r)) (substMono s m)

def substT (s : Subst) : Terms → Poly
  | [] => con 0
  | (m, c) :: a => add (scale c (substMono s m)) (substT s a)

def subst (s : Subst) (p : Poly) : Poly :=
  if p.terms.all fun t => t.1.all fun r => (s r).isNone then p
  else divSucc (substT s p.terms) (p.den - 1)

variable {R : Nat}

def evalMono (x : State R) : Mono → Int → Int
  | [], a => a
  | r :: m, a => evalMono x m (a * (rd x r : Int))

def evalTerms (x : State R) : Terms → Int → Int
  | [], a => a
  | (m, c) :: ts, a => evalTerms x ts (a + evalMono x m c)

/-- The value is `eval x p / p.den`. -/
@[inline] def eval (x : State R) (p : Poly) : Int := evalTerms x p.terms 0

end Poly

/-! ## Newton form: `[p₀, p₁, …]` stands for `∑ pᵢ * C(j, i)` -/

/-- `∑ C(k, i+·) * pᵢ(x)` as numerator and denominator, given `b = C(k, i)`. -/
def newtonGo {R : Nat} (x : State R) (k : Nat) : List Poly → Nat → Nat → Int → Nat → Int × Nat
  | [], _, _, n, d => (n, d)
  | p :: ps, i, b, n, d =>
    let v := (b : Int) * p.eval x
    let (n', d') := if p.den = d then (n + v, d) else (n * p.den + v * d, d * p.den)
    newtonGo x k ps (i + 1) (if ps.isEmpty then 0 else b * (k - i) / (i + 1)) n' d'

def newtonNat {R : Nat} (x : State R) (ps : List Poly) (k : Nat) : Nat :=
  match ps with
  | [p] => (p.eval x / (p.den : Int)).toNat
  | ps =>
    let r := newtonGo x k ps 0 1 0 1
    (r.1 / (r.2 : Int)).toNat

/-- `C(k, i)` for polynomial `k`. -/
def choosePoly (k : Poly) : Nat → Poly
  | 0 => .con 1
  | i + 1 => ((choosePoly k i).mul (k.sub (.con i))).divSucc i

def newtonPolyGo (k : Poly) : List Poly → Nat → Poly
  | [], _ => .con 0
  | p :: ps, i => (p.mul (choosePoly k i)).add (newtonPolyGo k ps (i + 1))

def newtonPoly (k : Poly) (ps : List Poly) : Poly := newtonPolyGo k ps 0

end Fractran.Nested
