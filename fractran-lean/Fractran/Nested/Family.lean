import Fractran.Nested.Kernel

/-!
# Iterating a rule

The key fact is `Rule.Sound.family`: if the differences of every quantity
eventually vanish as polynomials, then the Newton series gives its value after
any number of iterations, so long as the guards hold before each of them.
-/

namespace Fractran.Nested

variable {R : ℕ} {P : Prog R}

def PinsHold (x : State R) (pins : List (ℕ × Poly)) : Prop :=
  ∀ p ∈ pins, env x p.1 = p.2.val (env x)

/-- The guards hold before iteration `j`. -/
def GuardsAt (f : Family R) (x : State R) (j : ℕ) : Prop :=
  (∀ g ∈ f.ges, 0 ≤ newt (vals x g) 0 j) ∧ ∀ d ∈ f.dvds, Divides (newt (vals x d.1) 0 j) d.2

def Family.Sound (P : Prog R) (f : Family R) : Prop :=
  ∀ x k, PinsHold x f.pins → (f.once = true → k = 1) → (∀ j < k, GuardsAt f x j) →
    ∃ y n, Run P x n y ∧ (n : ℚ) = newt (0 :: vals x f.steps) 0 k ∧
      ∀ i : Fin R, (y[i] : ℚ) = match f.orbit[i] with
        | none => (x[i] : ℚ)
        | some ps => newt (vals x ps) 0 k

/-! ## The iteration theorem -/

/-- After `j` iterations from `x` to `y`, Newton forms give values at `y`. -/
def Tracks (s : Poly.Subst) (x y : State R) (j : ℕ) : Prop :=
  ∀ n p L, differences s n p = some L → p.val (env y) = newt (vals x L) 0 j

lemma differences_cases {s : Poly.Subst} {n p L} (h : differences s n p = some L) :
    (p.isZero = true ∧ L = []) ∨
    ∃ m L', n = m + 1 ∧ L = p :: L' ∧ differences s m ((p.subst s).sub p) = some L' := by
  cases n with
  | zero =>
    unfold differences at h
    split at h
    · cases h; exact .inl ⟨by assumption, rfl⟩
    · cases h
  | succ n =>
    unfold differences at h
    split at h
    · cases h; exact .inl ⟨by assumption, rfl⟩
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · obtain ⟨L', h', rfl⟩ := Option.map_eq_some_iff.mp h
          exact .inr ⟨n, L', rfl, rfl, h'⟩

lemma Tracks.zero (s : Poly.Subst) (x : State R) : Tracks s x x 0 := by
  intro n p L h
  rcases differences_cases h with ⟨hz, rfl⟩ | ⟨m, L', -, rfl, -⟩
  · simp [newt, Poly.val_of_isZero _ hz]
  · rw [vals, List.map_cons, newt_zero]

lemma Tracks.succ {s : Poly.Subst} {x y z : State R} {j} (h : Tracks s x y j) (hm : Maps s y z) :
    Tracks s x z (j + 1) := by
  intro n p L hd
  have hd0 := hd
  rcases differences_cases hd with ⟨hz, rfl⟩ | ⟨m, L', rfl, rfl, hd'⟩
  · simp [newt, Poly.val_of_isZero _ hz]
  · have h1 := h _ _ _ hd0
    have h2 := h _ _ _ hd'
    rw [vals, List.map_cons, newt_succ]
    rw [vals, List.map_cons] at h1
    rw [← h1, ← h2, Poly.val_sub, Poly.val_subst, ← hm]; ring

lemma thru_pinSub {x : State R} {pins} (h : PinsHold x pins) :
    Poly.thru (pinSub pins) (env x) = env x := by
  funext i
  unfold Poly.thru pinSub
  cases hf : pins.find? fun p => p.1 == i with
  | none => simp
  | some p =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : p.1 = i := by simpa using List.find?_some hf
    simp [← h p h1, h2]

lemma Tracks.along {q : Rule R} {pins} {x y : State R} {j} (h : Tracks q.sub x y j)
    (hp : PinsHold y pins) {p L} (hL : along q pins p = some L) :
    p.val (env y) = newt (vals x L) 0 j := by
  rw [← h _ _ _ hL, Poly.val_subst, thru_pinSub hp]

lemma allSome_mem {α β : Type} {f : α → Option β} {l : List α} {r : List β}
    (h : allSome f l = some r) : ∀ a ∈ l, ∃ b ∈ r, f a = some b := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    unfold allSome at h
    split at h
    · cases h
    · rename_i b hb
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨b, by simp, hb⟩
      · obtain ⟨d, hd, e⟩ := ih hr' c hc
        exact ⟨d, by simp [hd], e⟩

lemma pinOk_step {q : Rule R} {p : ℕ × Poly} (h : pinOk q p = true) {y z : State R}
    (hm : Maps q.sub y z) : env z p.1 = p.2.val (env z) := by
  have := Poly.val_of_isZero (env y) h
  rw [Poly.val_sub, Poly.val_subst, ← hm] at this
  have e : env z p.1 = Poly.val (env y) ((q.sub p.1).getD (.var p.1)) := congrFun hm p.1
  rw [e]; linarith

theorem Rule.Sound.family {q : Rule R} (hq : q.Sound P) {pins f} (h : q.family pins = some f) :
    f.Sound P := by
  unfold Rule.family at h
  split at h
  swap
  · cases h
  rename_i hc
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hpins, horb⟩ := hc
  split at h
  swap
  · cases h
  rename_i ges dvds steps hges hdvds hsteps
  cases h
  intro x k hp _ hg
  have main : ∀ j ≤ k, ∃ y n, Run P x n y ∧ (n : ℚ) = newt (0 :: vals x steps) 0 j ∧
      PinsHold y pins ∧ Tracks q.sub x y j ∧ ∀ i : Fin R, q.map[i] = none → y[i] = x[i] := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, 0, rfl, by simp [newt_zero], hp, Tracks.zero _ _, fun _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨y, n, hr, hn, hpy, ht, hu⟩ := ih (by omega)
      obtain ⟨g1, g2⟩ := hg j (by omega)
      obtain ⟨z, m, hr', hm, hz⟩ := hq y
        (fun g hg' => by
          obtain ⟨L, hL, e⟩ := allSome_mem hges g hg'
          rw [ht.along hpy e]
          by_cases hLe : L = []
          · subst hLe; simp [newt]
          · exact g1 L (List.mem_filter.mpr ⟨hL, by simpa using hLe⟩))
        (fun d hd' => by
          obtain ⟨b, hb, e⟩ := allSome_mem hdvds d hd'
          obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp e
          rw [ht.along hpy hL]
          exact g2 _ hb)
      refine ⟨z, n + m, hr.trans hr', ?_, fun p hp' => pinOk_step (hpins p hp') hz, ht.succ hz, ?_⟩
      · rw [newt_succ, ← hn, Nat.cast_add, hm, ht.along hpy hsteps]
      · intro i hi
        have := (maps_iff q y z).mp hz i
        rw [hi] at this
        dsimp only at this
        have : z[i] = y[i] := by exact_mod_cast this
        rw [this, hu i hi]
  obtain ⟨y, n, hr, hn, hpy, ht, hu⟩ := main k le_rfl
  refine ⟨y, n, hr, hn, fun i => ?_⟩
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  cases hm : q.map[(i : ℕ)] with
  | none => simpa using hu i (by simpa using hm)
  | some p =>
    have := (horb i (List.mem_finRange i)).resolve_left (by simp [hm])
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp this
    have e := ht.along hpy hL
    rw [Poly.val_var, env_lt] at e
    simpa [hL] using e

theorem Rule.Sound.straight {q : Rule R} (hq : q.Sound P) : q.straight.Sound P := by
  intro x k _ hk hg
  obtain rfl := hk rfl
  obtain ⟨g1, g2⟩ := hg 0 one_pos
  obtain ⟨y, n, hr, hn, hm⟩ := hq x
    (fun g hg' => by
      have := g1 [g] (List.mem_map_of_mem hg')
      simpa [newt] using this)
    (fun d hd' => by
      have := g2 ([d.1], d.2) (List.mem_map_of_mem hd')
      simpa [newt] using this)
  refine ⟨y, n, hr, by simp [Rule.straight, newt, hn], fun i => ?_⟩
  rw [(maps_iff q x y).mp hm i]
  simp only [Rule.straight, Fin.getElem_fin, Vector.getElem_map]
  cases q.map[(i : ℕ)] <;> simp [newt]

/-! ## How far a family can run -/

/-- `k` is within a limit. -/
def Under (c : Option ℕ) (k : ℕ) : Prop := ∀ m, c = some m → k ≤ m

lemma newt_eq_zero (cs : List ℚ) {s k} (h : k < s) : newt cs s k = 0 := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [newt, Nat.choose_eq_zero_of_lt h, ih (h.trans (Nat.lt_succ_self s))]

lemma scan_spec (x : State R) (ps fuel j0) :
    ∀ j, j0 ≤ j → j < scan x ps fuel j0 → 0 ≤ newt (vals x ps) 0 j := by
  induction fuel generalizing j0 with
  | zero => intro j h1 h2; simp [scan] at h2; omega
  | succ fuel ih =>
    intro j h1 h2
    unfold scan at h2
    split at h2
    · omega
    · rename_i hneg
      rcases h1.eq_or_lt with rfl | h1
      · obtain ⟨hd, he⟩ := newtonGo_eq x j0 ps 0 1 0 1 one_pos (by simp)
        have : newt (vals x ps) 0 j0 =
            ((newtonGo x j0 ps 0 1 0 1).1 : ℚ) / (newtonGo x j0 ps 0 1 0 1).2 := by rw [he]; simp
        rw [this]
        exact div_nonneg (by exact_mod_cast not_lt.mp hneg) (Nat.cast_nonneg _)
      · exact ih (j0 + 1) j h1 h2

lemma geLimit_spec {x : State R} {g k} (h : Under (geLimit x g) k) :
    ∀ j < k, 0 ≤ newt (vals x g) 0 j := by
  intro j hj
  unfold geLimit at h
  split at h
  · simp [newt]
  · rename_i p
    split at h
    · have := h 0 rfl; omega
    · rename_i hn
      simpa [newt] using (val_nonneg_iff x p).mpr (not_lt.mp hn)
  · rename_i p q
    dsimp only at h
    have hp : (0 : ℚ) < p.den := by exact_mod_cast p.pos
    have hq : (0 : ℚ) < q.den := by exact_mod_cast q.pos
    have key : 0 ≤ p.eval x * q.den + j * (q.eval x * p.den) → 0 ≤ newt (vals x [p, q]) 0 j := by
      intro h0
      have h0 : (0 : ℚ) ≤ p.eval x * q.den + j * (q.eval x * p.den) := by exact_mod_cast h0
      rw [eval_eq, eval_eq] at h0
      have : newt (vals x [p, q]) 0 j = p.val (env x) + j * q.val (env x) := newt_two _ _ _
      rw [this]
      have : (0 : ℚ) ≤ (p.den * q.den) * (p.val (env x) + j * q.val (env x)) := by linarith
      exact nonneg_of_mul_nonneg_right this (by positivity)
    apply key
    split at h
    · have := h 0 rfl; omega
    · rename_i ha
      split at h
      · rename_i hb
        have := mul_nonneg (Int.natCast_nonneg j) hb
        omega
      · rename_i hb
        have hk := h _ rfl
        set a := p.eval x * (q.den : ℤ)
        set b := q.eval x * (p.den : ℤ)
        have hb' : 0 < -b := by omega
        have h1 : (j : ℤ) ≤ a / (-b) := by
          have : 0 ≤ a / (-b) := Int.ediv_nonneg (by omega) (by omega)
          omega
        have := (Int.le_ediv_iff_mul_le hb').mp h1
        linarith
  · split at h
    · rename_i ha
      simp only [List.all_eq_true, decide_eq_true_eq] at ha
      apply newt_nonneg
      intro c hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact (val_nonneg_iff x p).mpr (ha p hp)
    · exact scan_spec x _ _ 0 j (Nat.zero_le _) (lt_of_lt_of_le hj (h _ rfl))

lemma Divides.add {a b : ℚ} {m} (ha : Divides a m) (hb : Divides b m) : Divides (a + b) m := by
  obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z + w, by push_cast; ring⟩
lemma Divides.nat_mul {a : ℚ} {m} (n : ℕ) (ha : Divides a m) : Divides (n * a) m := by
  obtain ⟨z, rfl⟩ := ha; exact ⟨n * z, by push_cast; ring⟩
lemma Divides.zero (m) : Divides 0 m := ⟨0, by simp⟩

lemma dvdLimit_spec {x : State R} {m ps i k} (h : Under (dvdLimit x m ps i) k) :
    ∀ j < k, Divides (newt (vals x ps) i j) m := by
  intro j hj
  induction ps generalizing i with
  | nil => exact Divides.zero m
  | cons p ps ih =>
    unfold dvdLimit at h
    split at h
    · rename_i h0
      simp only [vals, List.map_cons, newt]
      refine Divides.add (Divides.nat_mul _ ?_) (ih h)
      obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero h0
      refine ⟨z, ?_⟩
      have hz : (p.eval x : ℚ) = (m * p.den) * z := by rw [hz]; push_cast; ring
      rw [eval_eq] at hz
      have := p.den_ne
      apply mul_left_cancel₀ this; rw [hz]; ring
    · rw [newt_eq_zero _ (lt_of_lt_of_le hj (h _ rfl))]; exact Divides.zero m

lemma meet_spec {l : Limit} {c i k} (h : Under (l.meet c i).count k) :
    Under l.count k ∧ Under c k := by
  cases c with
  | none => exact ⟨by simpa [Limit.meet] using h, fun m hm => by cases hm⟩
  | some a =>
    cases hl : l.count with
    | none =>
      simp only [Limit.meet, hl] at h
      exact ⟨fun m hm => (by cases hm), h⟩
    | some b =>
      simp only [Limit.meet, hl] at h
      split at h
      · have := h a rfl
        exact ⟨fun m hm => by cases hm; omega, h⟩
      · have := h b hl
        exact ⟨fun m hm => by cases hm; omega, fun m hm => by cases hm; omega⟩

lemma gesLimit_spec {x : State R} {gs i l k} (h : Under (gesLimit x gs i l).count k) :
    Under l.count k ∧ ∀ g ∈ gs, ∀ j < k, 0 ≤ newt (vals x g) 0 j := by
  induction gs generalizing i l with
  | nil => exact ⟨h, by simp⟩
  | cons g gs ih =>
    unfold gesLimit at h
    split at h
    · have h0 : k = 0 := Nat.le_zero.mp (h 0 rfl)
      subst h0; exact ⟨fun _ _ => Nat.zero_le _, by simp⟩
    · obtain ⟨h1, h2⟩ := ih h
      obtain ⟨h3, h4⟩ := meet_spec h1
      refine ⟨h3, fun g' hg' => ?_⟩
      rcases List.mem_cons.mp hg' with rfl | hg'
      exacts [geLimit_spec h4, h2 g' hg']

lemma dvdsLimit_spec {x : State R} {ds l k} (h : Under (dvdsLimit x ds l).count k) :
    Under l.count k ∧ ∀ d ∈ ds, ∀ j < k, Divides (newt (vals x d.1) 0 j) d.2 := by
  induction ds generalizing l with
  | nil => exact ⟨h, by simp⟩
  | cons d ds ih =>
    obtain ⟨h1, h2⟩ := ih h
    obtain ⟨h3, h4⟩ := meet_spec h1
    refine ⟨h3, fun d' hd' => ?_⟩
    rcases List.mem_cons.mp hd' with rfl | hd'
    exacts [dvdLimit_spec h4, h2 d' hd']

lemma Family.limit_spec {f : Family R} {x : State R} {k} (hk : 0 < k)
    (h : Under (f.limit x).count k) :
    PinsHold x f.pins ∧ (f.once = true → k ≤ 1) ∧ ∀ j < k, GuardsAt f x j := by
  unfold Family.limit at h
  split at h
  swap
  · have := h 0 rfl; omega
  rename_i hp
  generalize hl : (⟨if f.once then some 1 else none, noGuard⟩ : Limit) = l0 at h
  dsimp only at h
  split at h
  · rename_i h0; have := h 0 h0; omega
  · obtain ⟨h1, h2⟩ := dvdsLimit_spec h
    obtain ⟨h3, h4⟩ := gesLimit_spec h1
    refine ⟨fun p hp' => ?_, fun ho => h3 1 (by simp [← hl, ho]),
      fun j hj => ⟨fun g hg => h4 g hg j hj, fun d hd => h2 d hd j hj⟩⟩
    have := List.all_eq_true.mp hp p hp'
    have : ((rd x p.1 * p.2.den : ℕ) : ℤ) = p.2.eval x := by simpa using this
    have : ((rd x p.1 * p.2.den : ℕ) : ℚ) = p.2.den * p.2.val (env x) := by
      rw [← eval_eq, ← this]; simp
    have hd := p.2.den_ne
    apply mul_left_cancel₀ hd
    rw [← this]; push_cast; rw [env]; ring

/-! ## One rule for many runs -/

lemma throughout_spec {hint y : State R} {K : Poly} {k : ℕ} (hK : K.val (env y) = k) {ps gs}
    (h : throughout hint K ps = some gs) (hg : GesHold y gs) :
    ∀ j < k, 0 ≤ newt (vals y ps) 0 j := by
  intro j hj
  unfold throughout at h
  split at h
  · simp [newt]
  · rename_i p; cases h; simpa [newt] using hg p (by simp)
  · rename_i p ps _
    split at h
    · cases h
      apply newt_nonneg
      intro c hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      exact hg q hq
    · split at h
      · rename_i q _ _
        cases h
        have h1 := hg p (by simp)
        have h2 := hg (p.add (q.mul (K.sub (.con 1)))) (by simp)
        simp only [Poly.val_add, Poly.val_mul, Poly.val_sub, hK, Poly.val_con] at h2
        have : newt (vals y [p, q]) 0 j = p.val (env y) + j * q.val (env y) := newt_two _ _ _
        rw [this]
        have hj' : (j : ℚ) ≤ k - 1 := by
          have : (j : ℚ) + 1 ≤ k := by exact_mod_cast hj
          linarith
        have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
        push_cast at h2
        rcases le_total 0 (q.val (env y)) with hq | hq
        · positivity
        · nlinarith
      · cases h

lemma countPoly_spec {f : Family R} {c K g d} {y : State R} (h : countPoly f c = some (K, g, d))
    (hg : GesHold y g) (hd : DvdsHold y d) :
    ∃ k : ℕ, K.val (env y) = k ∧ (f.once = true → k = 1) ∧ ∀ n, c = .exactly n → k = n := by
  unfold countPoly at h
  split at h
  · rename_i k
    split at h
    · cases h
    · rename_i ho
      cases h
      refine ⟨k, by simp, fun h1 => ?_, fun n hn => by cases hn; rfl⟩
      simpa [h1] using ho
  · rename_i i r
    split at h
    · cases h
    · rename_i ho
      split at h
      · rename_i a b _
        split at h
        · rename_i c _
          dsimp only at h
          split at h
          · rename_i hr
            cases h
            obtain ⟨z, hz⟩ := hd _ (List.mem_singleton_self _)
            have ha := hg a (by simp)
            simp only [Poly.val_sub, Poly.val_con] at hz
            set m := (-c).toNat
            have hm : (0 : ℚ) < m := by exact_mod_cast (Nat.zero_le r).trans_lt hr
            have hr' : ((r : ℤ) : ℚ) < m := by exact_mod_cast hr
            have hz0 : (-1 : ℚ) < z := by
              by_contra hn
              have := mul_le_mul_of_nonneg_left (not_lt.mp hn) hm.le
              linarith
            have hz0 : 0 ≤ z := by
              have : (-1 : ℤ) < z := by exact_mod_cast hz0
              omega
            refine ⟨z.toNat + 1, ?_, fun h1 => absurd h1 ho, fun n hn => by cases hn⟩
            have e : (((m - 1 : ℕ) : ℚ) + 1) = m := by
              have : 0 < m := (Nat.zero_le r).trans_lt hr
              rw [Nat.cast_sub this]; push_cast; ring
            simp only [Poly.val_add, Poly.val_divSucc, Poly.val_sub, Poly.val_con, hz, e]
            rw [mul_div_cancel_left₀ _ hm.ne']
            have : ((z.toNat : ℤ) : ℚ) = z := by rw [Int.toNat_of_nonneg hz0]
            push_cast at this ⊢; rw [this]
          · cases h
        · cases h
      · cases h

lemma divides_newt {x : State R} {m : ℕ} (ps : List Poly) (s t j : ℕ)
    (h : ∀ p ∈ ps.take t, Divides (p.val (env x)) m) (hj : j < s + t) :
    Divides (newt (vals x ps) s j) m := by
  induction ps generalizing s t with
  | nil => exact Divides.zero m
  | cons p ps ih =>
    cases t with
    | zero => rw [newt_eq_zero _ (by omega)]; exact Divides.zero m
    | succ t =>
      simp only [vals, List.map_cons, newt]
      exact Divides.add (Divides.nat_mul _ (h p (by simp)))
        (ih (s + 1) t (fun q hq => h q (by simp [hq])) (by omega))

theorem Family.Sound.rule {f : Family R} (hf : f.Sound P) {c extra hint q}
    (h : f.rule c extra hint = some q) : q.Sound P := by
  unfold Family.rule at h
  split at h
  · cases h
  rename_i K g d hc
  split at h
  · cases h
  rename_i gs hgs
  cases h
  intro x hg hd
  obtain ⟨hg, -⟩ := addGes_holds hg
  obtain ⟨hd, -⟩ := addDvds_holds hd
  obtain ⟨k, hK, ho, hn⟩ := countPoly_spec hc (fun p hp => hg p (by simp [hp]))
    (fun p hp => hd p (by simp [hp]))
  obtain ⟨y, n, hr, hs, hm⟩ := hf x k
    (fun p hp => by
      have h1 := hg ((Poly.var p.1).sub p.2) (by
        simp only [List.mem_append, List.mem_flatMap]
        exact .inl (.inr ⟨p, hp, by simp⟩))
      have h2 := hg (p.2.sub (.var p.1)) (by
        simp only [List.mem_append, List.mem_flatMap]
        exact .inl (.inr ⟨p, hp, by simp⟩))
      simp only [Poly.val_sub, Poly.val_var] at h1 h2
      linarith)
    ho
    (fun j hj => ⟨fun l hl => by
        obtain ⟨b, hb, e⟩ := allSome_mem hgs l hl
        exact throughout_spec hK e
          (fun p hp => hg p (List.mem_append_right _ (List.mem_flatten.mpr ⟨b, hb, hp⟩))) j hj,
      fun e he => by
        cases c with
        | exactly m =>
          obtain rfl := hn m rfl
          refine divides_newt e.1 0 k j (fun p hp => ?_) (by omega)
          exact hd (p, e.2) (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨p, hp, rfl⟩⟩))
        | counted a b =>
          refine divides_newt e.1 0 (j + 1) j (fun p hp => ?_) (by omega)
          exact hd (p, e.2) (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨p, List.mem_of_mem_take hp, rfl⟩⟩))⟩)
  refine ⟨y, n, hr, ?_, (maps_iff _ _ _).mpr fun i => ?_⟩
  · rw [hs, val_newtonPoly x K k hK]; simp
  · rw [hm i]
    simp only [Fin.getElem_fin, Vector.getElem_map]
    cases f.orbit[(i : ℕ)] with
    | none => rfl
    | some ps => simp only [Option.map_some]; rw [val_newtonPoly x K k hK]

/-! ## Building from a trace -/

def FamsSound (P : Prog R) (fams : Array (Family R)) : Prop :=
  ∀ (i : ℕ) (f : Family R), fams[i]? = some f → f.Sound P

lemma composeGo_sound {fams : Array (Family R)} (hf : FamsSound P fams) {ps : List (Piece R)}
    {r q : Rule R} (hr : r.Sound P) (h : composeGo P fams r ps = some q) : q.Sound P := by
  induction ps generalizing r with
  | nil => cases h; exact hr
  | cons p ps ih =>
    unfold composeGo at h
    split at h
    · cases h
    · rename_i s hs
      refine ih (hr.comp ?_) h
      unfold Piece.rule at hs
      split at hs
      · exact fracRule_sound hs
      · split at hs
        · cases hs
        · rename_i fam hfam; exact (hf _ fam hfam).rule hs

lemma settle_sound {x : State R} {n} {q : Rule R} {pins} (h : q.Sound P) :
    (settle x n q pins).1.Sound P := by
  induction n generalizing q pins with
  | zero => exact h
  | succ n ih =>
    unfold settle
    split
    · exact h
    · exact ih (h.assume _ _)

theorem build_sound {fams : Array (Family R)} (hf : FamsSound P fams) {code x once f}
    (h : build P fams code x once = .family f) : f.Sound P := by
  unfold build at h
  split at h
  · cases h
  rename_i q hq
  have hs := (composeGo_sound hf Rule.Sound.id hq).tidy
  dsimp only at h
  split at h
  · cases h; exact hs.straight
  · split at h
    · cases h
    · rename_i g hg
      cases h
      have := (settle_sound hs).prune.family hg
      intro y k hp ho hgs
      exact this y k hp ho fun j hj =>
        ⟨fun l hl => (hgs j hj).1 l (List.mem_mergeSort.mpr hl), (hgs j hj).2⟩

end Fractran.Nested
