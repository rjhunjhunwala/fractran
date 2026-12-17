import Fractran.Runtime.Nested.Kernel
import Fractran.Nested.Poly

/-!
# The kernel only makes true statements

`Rule.Sound` and `Family.Sound` say what a rule or family claims about the
program. Every function of the kernel that makes one is shown to preserve this,
whatever arguments the strategy gives it.
-/

namespace Fractran.Nested

variable {R : ℕ}

/-! ## Execution -/

/-- `n` steps lead from `x` to `y`, leaving no watched state on the way. -/
def Run (P : Prog R) : State R → ℕ → State R → Prop
  | x, 0, y => x = y
  | x, n + 1, y => P.watched x = false ∧ ∃ i z, P.step x = some (i, z) ∧ Run P z n y

lemma Run.trans {P : Prog R} {x y z : State R} {m n : ℕ} (h : Run P x m y) (h' : Run P y n z) :
    Run P x (m + n) z := by
  induction m generalizing x with
  | zero => cases h; simpa using h'
  | succ m ih =>
    obtain ⟨hw, i, u, hs, hu⟩ := h
    rw [show m + 1 + n = (m + n) + 1 by omega]
    exact ⟨hw, i, u, hs, ih hu⟩

lemma env_lt (x : State R) (i : Fin R) : env x i = (x[i] : ℚ) := by
  simp [env, rd, i.isLt]

lemma env_ge (x : State R) {i : ℕ} (h : ¬ i < R) : env x i = 0 := by simp [env, rd, h]

/-! ## What rules claim -/

def GesHold (x : State R) (gs : List Poly) : Prop := ∀ g ∈ gs, 0 ≤ g.val (env x)
/-- `p` is an integer multiple of `m`. -/
def Divides (v : ℚ) (m : ℕ) : Prop := ∃ z : ℤ, v = m * z
def DvdsHold (x : State R) (ds : List (Poly × ℕ)) : Prop := ∀ d ∈ ds, Divides (d.1.val (env x)) d.2

/-- `y` is where the map takes `x`. -/
def Maps (s : Poly.Subst) (x y : State R) : Prop := env y = Poly.thru s (env x)

def Rule.Sound (P : Prog R) (q : Rule R) : Prop :=
  ∀ x, GesHold x q.ges → DvdsHold x q.dvds →
    ∃ y n, Run P x n y ∧ (n : ℚ) = q.steps.val (env x) ∧ Maps q.sub x y

lemma maps_iff (q : Rule R) (x y : State R) :
    Maps q.sub x y ↔ ∀ i : Fin R, (y[i] : ℚ) = match q.map[i] with
      | none => (x[i] : ℚ)
      | some p => p.val (env x) := by
  constructor
  · intro h i
    have := congrFun h i
    rw [env_lt] at this
    rw [this]
    simp only [Poly.thru, Rule.sub, i.isLt, dif_pos]
    cases h' : q.map[i] with
    | none => simp_all [env_lt]
    | some p => simp_all
  · intro h
    funext i
    by_cases hi : i < R
    · have := h ⟨i, hi⟩
      rw [← env_lt] at this
      simp only at this
      rw [this]
      simp only [Poly.thru, Rule.sub, hi, dif_pos]
      cases h' : q.map[(⟨i, hi⟩ : Fin R)] with
      | none => simp_all [env, rd]
      | some p => simp_all
    · rw [env_ge _ hi]; simp [Poly.thru, Rule.sub, hi, env_ge]

/-! ## Simplifying guards -/

lemma coefsNonneg_val {x : State R} {p : Poly} (h : coefsNonneg p = true) : 0 ≤ p.val (env x) := by
  have h : ∀ t ∈ p.terms, 0 ≤ t.2 := by simpa [coefsNonneg] using h
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  unfold valT
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (by exact_mod_cast h t ht) (Mono.val_nonneg x _)

lemma splitConst_val (v : Env) (ts : Terms) :
    valT v ts = valT v (splitConst ts).1 + (splitConst ts).2 := by
  unfold splitConst; split <;> simp [add_comm]

lemma normGe_val {x : State R} {p : Poly} (h : 0 ≤ (normGe p).val (env x)) : 0 ≤ p.val (env x) := by
  unfold normGe at h
  split at h
  · rename_i h'; simp [Poly.val, h']
  · rename_i m c ts h'
    dsimp only at h
    split at h
    · exact h
    · obtain ⟨h1, h2⟩ := gcdT_dvd c.natAbs ts
      have hv := valT_div (env x) (gcdT c.natAbs ts) p.terms (by
        rw [h']; intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Int.natCast_dvd.mpr h1
        · exact h2 t ht)
      simp only [Poly.val, Nat.cast_one, div_one] at h
      rw [Poly.val, hv]
      positivity

lemma insGe_holds {x : State R} {g : Poly} {gs : List Poly} (h : GesHold x (insGe g gs)) :
    0 ≤ g.val (env x) ∧ GesHold x gs := by
  induction gs with
  | nil => exact ⟨h g (by simp [insGe]), by simp [GesHold]⟩
  | cons k t ih =>
    unfold insGe at h
    dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨hd, hb⟩ := hs
      have hpos : (0 : ℚ) < k.den := by exact_mod_cast k.pos
      have cmp : ∀ {a b : ℤ}, a ≤ b → ∀ r : ℚ, (r + a) / k.den ≤ (r + b) / k.den := fun {a b} hab r => by
        have : (a : ℚ) ≤ b := by exact_mod_cast hab
        gcongr
      have eg : g.val (env x) = (valT (env x) (splitConst k.terms).1 + (splitConst g.terms).2) / k.den := by
        rw [Poly.val, splitConst_val, hb, hd]
      have ek : k.val (env x) = (valT (env x) (splitConst k.terms).1 + (splitConst k.terms).2) / k.den := by
        rw [Poly.val, splitConst_val]
      split at h
      · rename_i hc
        have hg := h g (by simp)
        refine ⟨hg, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [ek]; rw [eg] at hg; exact hg.trans (cmp hc _)
        · exact h q (by simp [hq])
      · rename_i hc
        refine ⟨?_, h⟩
        have hk := h k (by simp)
        rw [eg]; rw [ek] at hk; exact hk.trans (cmp (le_of_not_ge hc) _)
    · obtain ⟨h1, h2⟩ := ih fun q hq => h q (by simp [hq])
      refine ⟨h1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h q (by simp)
      · exact h2 q hq

lemma addGe_holds {x : State R} {p : Poly} {gs : List Poly} (h : GesHold x (addGe p gs)) :
    0 ≤ p.val (env x) ∧ GesHold x gs := by
  unfold addGe at h
  split at h
  · rename_i hc; exact ⟨coefsNonneg_val hc, h⟩
  · obtain ⟨h1, h2⟩ := insGe_holds h; exact ⟨normGe_val h1, h2⟩

lemma addGes_holds {x : State R} {ps gs : List Poly} (h : GesHold x (addGes ps gs)) :
    GesHold x ps ∧ GesHold x gs := by
  induction ps with
  | nil => exact ⟨by simp [GesHold], h⟩
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := addGe_holds (show GesHold x (addGe p (addGes ps gs)) from h)
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exacts [h1, h3 q hq], h4⟩

lemma valT_emod (x : State R) (M : ℕ) (ts : Terms) :
    ∃ z : ℤ, valT (env x) ts =
      valT (env x) ((ts.map fun t => (t.1, t.2 % (M : ℤ))).filter fun t => t.2 != 0) + M * z := by
  induction ts with
  | nil => exact ⟨0, by simp⟩
  | cons t ts ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := Mono.val_int x t.1
    refine ⟨z + t.2 / M * w, ?_⟩
    have e : (t.2 : ℚ) = (t.2 % (M : ℤ) : ℤ) + M * (t.2 / (M : ℤ) : ℤ) := by
      exact_mod_cast (Int.emod_add_mul_ediv t.2 M).symm
    simp only [List.map_cons, List.filter_cons, valT_cons, hz]
    split
    · simp only [valT_cons, hw]; rw [e]; push_cast
      have : (((t.2 % (M:ℤ) : ℤ) : ℚ) + M * (t.2 / (M:ℤ) : ℤ)) = t.2 := e.symm
      ring_nf
    · rename_i h0
      have h0 : (t.2 % (M : ℤ)) = 0 := by simpa using h0
      rw [h0] at e; rw [e, hw]; push_cast; ring

lemma normDvd_holds {x : State R} {p : Poly} {m : ℕ}
    (h : Divides ((normDvd p m).1.val (env x)) (normDvd p m).2) : Divides (p.val (env x)) m := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := valT_emod x (m * p.den) p.terms
  unfold normDvd at hz
  dsimp only at hz
  set ts := (p.terms.map fun t => (t.1, t.2 % ((m * p.den : ℕ) : ℤ))).filter fun t => t.2 != 0
  obtain ⟨h1, h2⟩ := gcdT_dvd (m * p.den) ts
  have hv := valT_div (env x) _ ts h2
  simp only [Poly.val, Nat.cast_one, div_one] at hz
  rw [hz] at hv
  have hM : ((m * p.den : ℕ) : ℚ) = gcdT (m * p.den) ts * ((m * p.den / gcdT (m * p.den) ts : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' h1).symm
  refine ⟨z + w, ?_⟩
  have hd := p.den_ne
  rw [Poly.val, hw, hv, ← mul_assoc, ← hM]
  push_cast; field_simp

lemma addDvd_holds {x : State R} {p : Poly} {m : ℕ} {ds : List (Poly × ℕ)}
    (h : DvdsHold x (addDvd p m ds)) : Divides (p.val (env x)) m ∧ DvdsHold x ds := by
  unfold addDvd at h
  dsimp only at h
  split at h
  · rename_i hc
    refine ⟨normDvd_holds ?_, h⟩
    rcases Bool.or_eq_true _ _ |>.mp hc with hz | hm
    · exact ⟨0, by simp [Poly.val_of_isZero _ hz]⟩
    · rw [List.contains_eq_any_beq] at hm
      obtain ⟨d, hd, he⟩ := List.any_eq_true.mp hm
      have he : (normDvd p m).1 == d.1 ∧ (normDvd p m).2 = d.2 := by
        have : ((normDvd p m).1 == d.1 && (normDvd p m).2 == d.2) = true := he
        simpa using this
      rw [Poly.val_of_beq _ he.1, he.2]; exact h d hd
  · exact ⟨normDvd_holds (h _ (by simp)), fun d hd => h d (by simp [hd])⟩

lemma addDvds_holds {x : State R} {ps ds : List (Poly × ℕ)} (h : DvdsHold x (addDvds ps ds)) :
    DvdsHold x ps ∧ DvdsHold x ds := by
  induction ps with
  | nil => exact ⟨by simp [DvdsHold], h⟩
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := addDvd_holds (show DvdsHold x (addDvd p.1 p.2 (addDvds ps ds)) from h)
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exacts [h1, h3 q hq], h4⟩

lemma follows_holds {x : State R} {hs : List (ℕ × Poly)} {g : Poly} (h : follows hs g = true)
    (hh : ∀ q ∈ hs, 0 ≤ q.2.val (env x)) : 0 ≤ g.val (env x) := by
  induction hs generalizing g with
  | nil => exact coefsNonneg_val h
  | cons q hs ih =>
    have h1 := ih h fun q hq => hh q (by simp [hq])
    have h2 := hh q (by simp)
    rw [Poly.val_sub, Poly.val_scale] at h1
    have : 0 ≤ ((q.1 : ℤ) : ℚ) * q.2.val (env x) := mul_nonneg (by positivity) h2
    linarith

lemma implied_holds {x : State R} {gs : List Poly} {g : Poly} (h : implied gs g = true)
    (hh : GesHold x gs) : 0 ≤ g.val (env x) := by
  unfold implied at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine follows_holds h.2 fun q hq => ?_
  have hc := h.1 q hq
  rw [List.contains_eq_any_beq] at hc
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hc
  rw [Poly.val_of_beq _ he]; exact hh p hp

lemma pruneGes_holds {x : State R} {gs kept : List Poly} (h : GesHold x (pruneGes gs kept)) :
    GesHold x gs ∧ GesHold x kept := by
  induction gs generalizing kept with
  | nil => exact ⟨by simp [GesHold], h⟩
  | cons g gs ih =>
    unfold pruneGes at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨fun q hq => ?_, h2⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [Bool.and_eq_true] at hc
        exact implied_holds hc.2 fun p hp => by
          rcases List.mem_append.mp hp with hp | hp; exacts [h2 p hp, h1 p hp]
      · exact h1 q hq
    · obtain ⟨h1, h2⟩ := ih h
      refine ⟨fun q hq => ?_, fun q hq => h2 q (by simp [hq])⟩
      rcases List.mem_cons.mp hq with rfl | hq
      exacts [h2 q (by simp), h1 q hq]

/-! ## Rules stay sound -/

variable {P : Prog R}

lemma Rule.Sound.prune {q : Rule R} (h : q.Sound P) : q.prune.Sound P := fun x hg hd =>
  h x (pruneGes_holds (kept := []) hg).1 hd

/-- Where register `r` holds `h`, substituting it changes nothing. -/
lemma thru_assume {x : State R} {r : ℕ} {h : Poly} (e : env x r = h.val (env x)) :
    Poly.thru (fun i => if i = r then some h else none) (env x) = env x := by
  funext i
  by_cases hi : i = r
  · subst hi; simp [Poly.thru, e]
  · simp [Poly.thru, hi]

lemma Rule.Sound.assume {q : Rule R} (hq : q.Sound P) (r : ℕ) (h : Poly) : (q.assume r h).Sound P := by
  intro x hg hd
  obtain ⟨h1, hg⟩ := addGe_holds hg
  obtain ⟨h2, hg⟩ := addGe_holds hg
  obtain ⟨hg, -⟩ := addGes_holds hg
  obtain ⟨hd, -⟩ := addDvds_holds hd
  simp only [Poly.val_sub, Poly.val_var] at h1 h2
  have e := thru_assume (show env x r = h.val (env x) by linarith)
  obtain ⟨y, n, hr, hn, hm⟩ := hq x
    (fun g hg' => by have := hg _ (List.mem_map_of_mem hg'); rwa [Poly.val_subst, e] at this)
    (fun d hd' => by have := hd _ (List.mem_map_of_mem hd'); rwa [Poly.val_subst, e] at this)
  refine ⟨y, n, hr, ?_, ?_⟩
  · rw [hn]; show _ = Poly.val _ (Poly.subst _ _); rw [Poly.val_subst, e]
  · rw [maps_iff] at hm ⊢
    intro i
    rw [hm i]
    change _ = match (q.map.map (Option.map (Poly.subst _)))[i] with | none => _ | some p => _
    simp only [Fin.getElem_fin, Vector.getElem_map]
    cases q.map[(i : ℕ)] with
    | none => rfl
    | some p => simp only [Option.map_some]; rw [Poly.val_subst, e]

lemma Rule.Sound.tidy {q : Rule R} (h : q.Sound P) : q.tidy.Sound P := by
  unfold Rule.tidy
  apply Rule.Sound.prune
  generalize q.fixed = l
  induction l generalizing q with
  | nil => exact h
  | cons f l ih => exact ih (h.assume _ _)

lemma Rule.Sound.id : (Rule.id : Rule R).Sound P := fun x _ _ =>
  ⟨x, 0, rfl, by simp [Rule.id], (maps_iff _ _ _).mpr fun i => by simp [Rule.id]⟩

lemma Rule.Sound.comp {a b : Rule R} (ha : a.Sound P) (hb : b.Sound P) : (a.comp b).Sound P := by
  intro x hg hd
  obtain ⟨hgb, hga⟩ := addGes_holds hg
  obtain ⟨hdb, hda⟩ := addDvds_holds hd
  obtain ⟨y, n, hr, hn, hm⟩ := ha x hga hda
  have hm' : Poly.thru a.sub (env x) = env y := hm.symm
  obtain ⟨z, k, hr', hn', hz⟩ := hb y
    (fun g hg' => by have := hgb _ (List.mem_map_of_mem hg'); rwa [Poly.val_subst, hm'] at this)
    (fun d hd' => by have := hdb _ (List.mem_map_of_mem hd'); rwa [Poly.val_subst, hm'] at this)
  refine ⟨z, n + k, hr.trans hr', ?_, ?_⟩
  · change _ = Poly.val _ (Poly.add _ (Poly.subst _ _))
    rw [Poly.val_add, Poly.val_subst, hm', ← hn, ← hn']; push_cast; rfl
  · rw [maps_iff] at hm hz ⊢
    intro i
    rw [hz i]
    simp only [Rule.comp, Fin.getElem_fin, Vector.getElem_ofFn]
    have hi := hm i
    simp only [Fin.getElem_fin] at hi ⊢
    cases hb : b.map[(i : ℕ)] with
    | none => simpa using hi
    | some p =>
      dsimp only
      have : p.val (env y) = (p.subst a.sub).val (env x) := by rw [Poly.val_subst, hm']
      rw [this]
      split
      · rename_i heq
        split at heq
        · rename_i hv
          rw [Poly.val_of_beq _ hv, Poly.val_var, env_lt]; simp
        · cases heq
      · rename_i heq
        split at heq
        · cases heq
        · cases heq; rfl

/-! ### One fraction -/

lemma applies_iff (x : State R) (l : List (Fin R × ℕ)) :
    applies x l = true ↔ ∀ q ∈ l, q.2 ≤ x[q.1] := by
  induction l with
  | nil => simp [applies]
  | cons q l ih => obtain ⟨i, e⟩ := q; simp [applies, ih]

lemma Frac.applies_iff (f : Frac R) (x : State R) :
    applies x f.needs = true ↔ ∀ i : Fin R, f.den[i] ≤ x[i] := by
  rw [Nested.applies_iff]
  constructor
  · intro h i
    rcases Nat.eq_zero_or_pos f.den[i] with h0 | h0
    · simp [h0]
    · exact h _ (f.hneeds i h0)
  · intro h q hq; rw [f.hden q hq]; exact h q.1

lemma stepGo_at {x : State R} {fs : List (Frac R)} {i : ℕ} {f : Frac R} (k : ℕ)
    (hf : fs[i]? = some f) (hn : ∀ g ∈ fs.take i, applies x g.needs = false)
    (ha : applies x f.needs = true) : stepGo x fs k = some (k + i, f.apply x) := by
  induction fs generalizing i k with
  | nil => simp at hf
  | cons g fs ih =>
    cases i with
    | zero => simp at hf; subst hf; simp [stepGo, ha]
    | succ i =>
      have hg := hn g (by simp)
      simp only [stepGo, hg]
      rw [if_neg (by simp), ih (k + 1) (by simpa using hf) fun g hg => hn g (by simp [hg])]
      congr 2; omega

lemma inhibited_spec {x : State R} {fs : List (Frac R)} {ws : List ℕ} {gs : List Poly}
    (h : inhibited fs ws = some gs) (hg : GesHold x gs) : ∀ f ∈ fs, applies x f.needs = false := by
  induction fs generalizing ws gs with
  | nil => simp
  | cons f fs ih =>
    cases ws with
    | nil => simp [inhibited] at h
    | cons r ws =>
      unfold inhibited at h
      split at h
      · rename_i hr
        obtain ⟨gs', h', rfl⟩ := Option.map_eq_some_iff.mp h
        intro g hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · have := hg _ (List.mem_cons_self ..)
          simp only [Poly.val_sub, Poly.val_con, Poly.val_var, env] at this
          have hlt : rd x r ≤ rd g.den r - 1 := by
            have : (rd x r : ℚ) ≤ ((rd g.den r - 1 : ℕ) : ℤ) := by linarith
            exact_mod_cast this
          have hR : r < R := by by_contra hR; simp [rd, hR] at hr
          rw [← Bool.not_eq_true, Frac.applies_iff]
          intro hall
          have := hall ⟨r, hR⟩
          simp only [rd, hR, dif_pos] at hlt hr
          simp only [Fin.getElem_fin] at this
          omega
        · exact ih h' (fun q hq => hg q (by simp [hq])) g hg'
      · cases h

lemma unwatched_spec {x : State R} {w : ℕ} {gs : List Poly} (h : unwatched P w = some gs)
    (hg : GesHold x gs) : P.watched x = false := by
  unfold unwatched at h
  unfold Prog.watched
  cases hw : P.watch with
  | none => rfl
  | some v =>
    rw [hw] at h
    dsimp only at h ⊢
    split at h
    · rename_i hr
      cases h
      have := hg _ (List.mem_cons_self ..)
      simp only [Poly.val_sub, Poly.val_con, Poly.val_var, env, rd, hr.2, dif_pos] at this
      have h1 : 1 ≤ x[w] := by
        have : (1 : ℚ) ≤ x[w] := by push_cast at this; linarith
        exact_mod_cast this
      rw [← Bool.not_eq_true, List.all_eq_true]
      intro hall
      have := hall ⟨w, hr.2⟩ (List.mem_finRange _)
      simp only [Fin.getElem_fin, Bool.or_eq_true, beq_iff_eq] at this
      rcases this with h' | h'
      · exact hr.1 h'
      · omega
    · cases h

lemma fracRule_sound {i : ℕ} {ws : List ℕ} {w : ℕ} {q : Rule R} (h : fracRule P i ws w = some q) :
    q.Sound P := by
  unfold fracRule at h
  split at h
  · cases h
  rename_i f hf
  split at h
  · rename_i a b ha hb
    cases h
    intro x hg _
    obtain ⟨hg, -⟩ := addGes_holds hg
    have hneeds : applies x f.needs = true := by
      rw [Nested.applies_iff]
      intro q hq
      have := hg ((Poly.var q.1).sub (.con q.2)) (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
      simp only [Poly.val_sub, Poly.val_con, Poly.val_var, env_lt] at this
      have : (q.2 : ℚ) ≤ x[q.1] := by push_cast at this; linarith
      exact_mod_cast this
    have hstep : P.step x = some (i, f.apply x) := by
      have := stepGo_at 0 hf (inhibited_spec ha fun g hg' => hg g (by simp [hg'])) hneeds
      simpa [Prog.step] using this
    refine ⟨f.apply x, 1, ⟨unwatched_spec hb fun g hg' => hg g (by simp [hg']), i, _, hstep, rfl⟩,
      by simp, (maps_iff _ _ _).mpr fun j => ?_⟩
    have hle := (f.applies_iff x).mp hneeds j
    simp only [Frac.apply, Fin.getElem_fin, Vector.getElem_ofFn] at hle ⊢
    split
    · rename_i heq
      split at heq
      · rename_i hnd; rw [hnd]; congr 1; omega
      · cases heq
    · rename_i heq
      split at heq
      · cases heq
      · cases heq
        simp only [Poly.val_add, Poly.val_var, Poly.val_con, env_lt, Fin.getElem_fin]
        push_cast [Nat.cast_sub hle]; ring
  · cases h

end Fractran.Nested
