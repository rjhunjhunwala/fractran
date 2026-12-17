import Fractran.Runtime.Nested.Poly
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Polynomial arithmetic is correct

`Poly.val v p` is the value of `p` when register `i` holds `v i`. Every
operation of the runtime is shown to do to values what its name says.
-/

namespace Fractran.Nested

abbrev Env := ℕ → ℚ

def Mono.val (v : Env) (m : Mono) : ℚ := (m.map v).prod
def valT (v : Env) (ts : Terms) : ℚ := (ts.map fun t => (t.2 : ℚ) * Mono.val v t.1).sum

@[simp] lemma valT_nil (v : Env) : valT v [] = 0 := rfl
@[simp] lemma valT_cons (v : Env) (t) (ts : Terms) :
    valT v (t :: ts) = t.2 * Mono.val v t.1 + valT v ts := by simp [valT]
@[simp] lemma Mono.val_nil (v : Env) : Mono.val v [] = 1 := rfl
@[simp] lemma Mono.val_cons (v : Env) (r) (m : Mono) :
    Mono.val v (r :: m) = v r * Mono.val v m := by simp [Mono.val]

lemma Mono.val_mul (v : Env) (a b : Mono) : (a.mul b).val v = a.val v * b.val v := by
  fun_induction Mono.mul a b with
  | case1 b => simp
  | case2 a => simp
  | case3 x a y b h ih => simp only [Mono.val_cons, ih]; ring
  | case4 x a y b h ih => simp only [Mono.val_cons, ih]; ring

lemma valT_addT (v : Env) (a b : Terms) : valT v (addT a b) = valT v a + valT v b := by
  fun_induction addT a b with
  | case1 b => simp
  | case2 a => simp
  | case3 c a n d b h ih =>
    have : (c : ℚ) + d = 0 := by exact_mod_cast h
    simp only [valT_cons, ih]; linear_combination (-(Mono.val v n)) * this
  | case4 c a n d b h ih => simp only [valT_cons, ih]; push_cast; ring
  | case5 m c a n d b h h' ih => simp only [valT_cons, ih]; ring
  | case6 m c a n d b h h' ih => simp only [valT_cons, ih]; ring

lemma valT_map_mul (v : Env) (k : ℚ) (f : Int → Int) (ts : Terms)
    (h : ∀ t ∈ ts, (t.2 : ℚ) = k * f t.2) :
    valT v ts = k * valT v (ts.map fun t => (t.1, f t.2)) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, valT_cons, h t (by simp), ih fun t ht => h t (by simp [ht])]; ring

lemma valT_scaleT (v : Env) (k : Int) (a : Terms) : valT v (scaleT k a) = k * valT v a := by
  unfold scaleT
  split
  · simp_all
  · induction a with
    | nil => simp
    | cons t a ih => simp only [List.map_cons, valT_cons, ih]; push_cast; ring

lemma valT_mulMono (v : Env) (m : Mono) (c : Int) (b : Terms) :
    valT v (b.map fun t => (m.mul t.1, c * t.2)) = c * m.val v * valT v b := by
  induction b with
  | nil => simp
  | cons s b ih => simp only [List.map_cons, valT_cons, ih, Mono.val_mul]; push_cast; ring

lemma valT_mulT (v : Env) (a b : Terms) : valT v (mulT a b) = valT v a * valT v b := by
  induction a with
  | nil => simp [mulT]
  | cons t a ih =>
    obtain ⟨m, c⟩ := t
    simp only [mulT, valT_addT, valT_mulMono, ih, valT_cons]; ring

lemma gcdT_dvd (g : ℕ) (ts : Terms) :
    gcdT g ts ∣ g ∧ ∀ t ∈ ts, (gcdT g ts : ℤ) ∣ t.2 := by
  induction ts generalizing g with
  | nil => simp [gcdT]
  | cons t ts ih =>
    obtain ⟨m, c⟩ := t
    unfold gcdT
    split
    · simp
    · obtain ⟨h1, h2⟩ := ih (Nat.gcd g c.natAbs)
      refine ⟨h1.trans (Nat.gcd_dvd_left _ _), ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Int.natCast_dvd.mpr (h1.trans (Nat.gcd_dvd_right _ _))
      · exact h2 t ht

/-- Dividing out a common factor. -/
lemma valT_div (v : Env) (g : ℕ) (ts : Terms) (h : ∀ t ∈ ts, (g : ℤ) ∣ t.2) :
    valT v ts = g * valT v (ts.map fun t => (t.1, t.2 / (g : ℤ))) :=
  valT_map_mul v g (· / (g : ℤ)) ts fun t ht => by
    exact_mod_cast (Int.mul_ediv_cancel' (h t ht)).symm

namespace Poly

def val (v : Env) (p : Poly) : ℚ := valT v p.terms / p.den

lemma den_ne (p : Poly) : (p.den : ℚ) ≠ 0 := by exact_mod_cast p.pos.ne'

lemma val_norm (v : Env) (d ts h) : val v (norm d ts h) = valT v ts / d := by
  unfold norm
  split
  · rfl
  · dsimp only
    split
    · rename_i hg
      obtain ⟨h1, h2⟩ := gcdT_dvd d ts
      have hg0 : (gcdT d ts : ℚ) ≠ 0 := by
        have : gcdT d ts ≠ 0 := fun h0 => by simp [h0] at hg
        exact_mod_cast this
      have hd : (d : ℚ) = gcdT d ts * ((d / gcdT d ts : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' h1).symm
      simp only [val]
      rw [valT_div v _ ts h2, hd, mul_div_mul_left _ _ hg0]
    · rfl

@[simp] lemma val_con (v : Env) (c : Int) : val v (con c) = c := by
  unfold con val; split <;> simp_all
@[simp] lemma val_var (v : Env) (i) : val v (var i) = v i := by simp [var, val]
@[simp] lemma val_add (v : Env) (p q) : val v (add p q) = val v p + val v q := by
  have hp := p.den_ne; have hq := q.den_ne
  unfold add; split
  · rename_i h
    rw [val_norm, valT_addT, val, val, ← h]; ring
  · rw [val_norm, valT_addT, valT_scaleT, valT_scaleT, val, val]; push_cast; field_simp
@[simp] lemma val_scale (v : Env) (k : Int) (p) : val v (scale k p) = k * val v p := by
  rw [scale, val_norm, valT_scaleT, val]; ring
@[simp] lemma val_sub (v : Env) (p q) : val v (sub p q) = val v p - val v q := by
  simp [sub]; ring
@[simp] lemma val_mul (v : Env) (p q) : val v (mul p q) = val v p * val v q := by
  rw [mul, val_norm, valT_mulT, val, val]; push_cast
  rw [div_mul_div_comm]
@[simp] lemma val_divSucc (v : Env) (p k) : val v (divSucc p k) = val v p / (k + 1) := by
  rw [divSucc, val_norm, val]; push_cast; rw [div_div]

lemma val_of_isZero (v : Env) {p : Poly} (h : p.isZero = true) : val v p = 0 := by
  have : p.terms = [] := List.isEmpty_iff.mp h
  simp [val, this]

lemma eq_of_beq {p q : Poly} (h : (p == q) = true) : p.den = q.den ∧ p.terms = q.terms := by
  have : (p.den == q.den && p.terms == q.terms) = true := h
  simpa using this

lemma val_of_beq (v : Env) {p q : Poly} (h : (p == q) = true) : val v p = val v q := by
  obtain ⟨h1, h2⟩ := eq_of_beq h
  rw [val, val, h1, h2]

/-- What an environment looks like through a substitution. -/
def thru (s : Subst) (v : Env) : Env := fun i => val v ((s i).getD (var i))

lemma val_substMono (s : Subst) (v : Env) (m : Mono) :
    val v (substMono s m) = m.val (thru s v) := by
  induction m with
  | nil => simp [substMono]
  | cons r m ih => simp [substMono, ih, thru]

lemma val_substT (s : Subst) (v : Env) (ts : Terms) :
    val v (substT s ts) = valT (thru s v) ts := by
  induction ts with
  | nil => simp [substT]
  | cons t ts ih => obtain ⟨m, c⟩ := t; simp [substT, ih, val_substMono]

lemma val_subst (s : Subst) (v : Env) (p : Poly) : val v (subst s p) = val (thru s v) p := by
  unfold subst
  split
  · rename_i h
    simp only [List.all_eq_true, Option.isNone_iff_eq_none] at h
    have hm : ∀ t ∈ p.terms, Mono.val v t.1 = Mono.val (thru s v) t.1 := fun t ht => by
      unfold Mono.val; congr 1
      exact List.map_congr_left fun r hr => by simp [thru, h t ht r hr]
    simp only [val]; congr 1
    unfold valT; congr 1
    exact List.map_congr_left fun t ht => by rw [hm t ht]
  · rw [val_divSucc, val_substT, val]
    congr 1
    have := p.pos
    have h : ((p.den - 1 : ℕ) : ℚ) + 1 = ((p.den - 1 + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [h, Nat.sub_add_cancel this]

end Poly

/-! ## Evaluation -/

variable {R : ℕ}

/-- A state as an environment. -/
def env (x : State R) : Env := fun i => (rd x i : ℚ)

lemma env_nonneg (x : State R) (i) : 0 ≤ env x i := Nat.cast_nonneg _

lemma Mono.val_nonneg (x : State R) (m : Mono) : 0 ≤ m.val (env x) := by
  induction m with
  | nil => simp
  | cons r m ih => simpa using mul_nonneg (env_nonneg x r) ih

lemma Mono.val_int (x : State R) (m : Mono) : ∃ z : ℤ, m.val (env x) = z := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons r m ih => obtain ⟨z, hz⟩ := ih; exact ⟨rd x r * z, by simp [hz, env]⟩

lemma evalMono_eq (x : State R) (m a) : (Poly.evalMono x m a : ℚ) = a * Mono.val (env x) m := by
  induction m generalizing a with
  | nil => simp [Poly.evalMono]
  | cons r m ih => simp only [Poly.evalMono, ih, Mono.val_cons, env]; push_cast; ring

lemma evalTerms_eq (x : State R) (ts a) : (Poly.evalTerms x ts a : ℚ) = a + valT (env x) ts := by
  induction ts generalizing a with
  | nil => simp [Poly.evalTerms]
  | cons t ts ih =>
    obtain ⟨m, c⟩ := t
    simp only [Poly.evalTerms, ih, valT_cons]; push_cast; rw [evalMono_eq]; ring

lemma eval_eq (x : State R) (p : Poly) : (p.eval x : ℚ) = p.den * p.val (env x) := by
  have := p.den_ne
  rw [Poly.eval, evalTerms_eq, Poly.val]; push_cast; field_simp; ring

lemma val_nonneg_iff (x : State R) (p : Poly) : 0 ≤ p.val (env x) ↔ 0 ≤ p.eval x := by
  have h : (0 : ℚ) < p.den := by exact_mod_cast p.pos
  rw [← mul_nonneg_iff_of_pos_left h, ← eval_eq]; exact Int.cast_nonneg_iff

/-! ## Newton form -/

/-- `∑ C(k, s + i) * csᵢ` -/
def newt : List ℚ → ℕ → ℕ → ℚ
  | [], _, _ => 0
  | c :: cs, s, k => (k.choose s : ℚ) * c + newt cs (s + 1) k

lemma newt_pascal (cs : List ℚ) (s k) :
    newt cs (s + 1) (k + 1) = newt cs (s + 1) k + newt cs s k := by
  induction cs generalizing s with
  | nil => simp [newt]
  | cons c cs ih => simp only [newt, ih, Nat.choose_succ_succ]; push_cast; ring

/-- One more iteration adds the series of differences. -/
lemma newt_succ (c : ℚ) (cs : List ℚ) (k) :
    newt (c :: cs) 0 (k + 1) = newt (c :: cs) 0 k + newt cs 0 k := by
  simp only [newt, newt_pascal]; simp; ring

lemma newt_zero_succ (cs : List ℚ) (s) : newt cs (s + 1) 0 = 0 := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [newt, ih]

lemma newt_zero (c : ℚ) (cs) : newt (c :: cs) 0 0 = c := by simp [newt, newt_zero_succ]

lemma newt_nonneg (cs : List ℚ) (h : ∀ c ∈ cs, 0 ≤ c) (s k) : 0 ≤ newt cs s k := by
  induction cs generalizing s with
  | nil => simp [newt]
  | cons c cs ih =>
    have := h c (by simp)
    have := ih (fun c hc => h c (by simp [hc])) (s + 1)
    simp only [newt]; positivity

lemma newt_two (a b : ℚ) (k) : newt [a, b] 0 k = a + k * b := by simp [newt]

abbrev vals (x : State R) (ps : List Poly) : List ℚ := ps.map (Poly.val (env x))

lemma choose_next (k i) : k.choose i * (k - i) / (i + 1) = k.choose (i + 1) := by
  rw [← Nat.choose_succ_right_eq]; exact Nat.mul_div_cancel _ (Nat.succ_pos i)

lemma newtonGo_eq (x : State R) (k) (ps : List Poly) (i b : ℕ) (n : ℤ) (d : ℕ) (hd : 0 < d)
    (hb : ps ≠ [] → b = k.choose i) :
    0 < (newtonGo x k ps i b n d).2 ∧
    ((newtonGo x k ps i b n d).1 : ℚ) / (newtonGo x k ps i b n d).2 =
      n / d + newt (vals x ps) i k := by
  induction ps generalizing i b n d with
  | nil => simp [newtonGo, newt, hd]
  | cons p ps ih =>
    have hp := p.den_ne
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hb := hb (by simp)
    have next : ps ≠ [] → (if ps.isEmpty then 0 else b * (k - i) / (i + 1)) = k.choose (i + 1) := by
      intro h; rw [if_neg (by simpa using h), hb, choose_next]
    unfold newtonGo
    generalize (if ps.isEmpty then 0 else b * (k - i) / (i + 1)) = nb at next ⊢
    dsimp only
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih (i + 1) _ (n + (b : ℤ) * p.eval x) d hd next
      refine ⟨h1, ?_⟩
      rw [h2]; push_cast; rw [eval_eq, h, hb]
      simp only [vals, List.map_cons, newt]; field_simp; ring
    · obtain ⟨h1, h2⟩ := ih (i + 1) _ (n * p.den + (b : ℤ) * p.eval x * d) (d * p.den)
        (Nat.mul_pos hd p.pos) next
      refine ⟨h1, ?_⟩
      rw [h2]; push_cast; rw [eval_eq, hb]
      simp only [vals, List.map_cons, newt]; field_simp; ring

/-- The runtime value is right whenever the true value is a natural number. -/
lemma newtonNat_eq (x : State R) (ps k) (y : ℕ) (h : (y : ℚ) = newt (vals x ps) 0 k) :
    newtonNat x ps k = y := by
  have key : ∀ (n : ℤ) (d : ℕ), 0 < d → (n : ℚ) / d = y → (n / (d : ℤ)).toNat = y := by
    intro n d hd h
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have : n = y * d := by rw [div_eq_iff hd'] at h; exact_mod_cast h
    rw [this, Int.mul_ediv_cancel _ (by exact_mod_cast hd.ne')]; simp
  unfold newtonNat
  split
  · rename_i p
    apply key _ _ p.pos
    have hp := p.den_ne
    rw [eval_eq, h]; simp [newt]; field_simp
  · obtain ⟨h1, h2⟩ := newtonGo_eq x k ps 0 1 0 1 one_pos (by simp)
    exact key _ _ h1 (by rw [h2, h]; simp)

lemma val_choosePoly (v : Env) (K : Poly) (k : ℕ) (h : K.val v = k) (i) :
    (choosePoly K i).val v = k.choose i := by
  induction i with
  | zero => simp [choosePoly]
  | succ i ih =>
    simp only [choosePoly, Poly.val_divSucc, Poly.val_mul, ih, Poly.val_sub, h, Poly.val_con]
    have hi : (i : ℚ) + 1 ≠ 0 := by positivity
    rw [div_eq_iff hi]
    have := Nat.choose_succ_right_eq k i
    rcases le_or_gt i k with hk | hk
    · have : (k.choose (i+1) : ℚ) * (i + 1) = k.choose i * ((k - i : ℕ) : ℚ) := by exact_mod_cast this
      rw [this, Nat.cast_sub hk]; push_cast; ring
    · simp [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (hk.trans (Nat.lt_succ_self i))]

lemma val_newtonPolyGo (v : Env) (K : Poly) (k : ℕ) (h : K.val v = k) (ps i) :
    (newtonPolyGo K ps i).val v = newt (ps.map (Poly.val v)) i k := by
  induction ps generalizing i with
  | nil => simp [newtonPolyGo, newt]
  | cons p ps ih => simp [newtonPolyGo, newt, ih, val_choosePoly v K k h]; ring

lemma val_newtonPoly (x : State R) (K : Poly) (k : ℕ) (h : K.val (env x) = k) (ps) :
    (newtonPoly K ps).val (env x) = newt (vals x ps) 0 k := val_newtonPolyGo _ K k h ps 0

end Fractran.Nested
