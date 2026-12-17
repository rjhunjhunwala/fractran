import Fractran.Nested.Family
import Fractran.Runtime.Nested.Run

/-!
# The machine is right under every strategy

`Trace` is the plain, one step at a time semantics, along with the list of
watched states passed. `runFor_inv` says whatever the machine reports is a
`Trace`, for an arbitrary `Strategy`.
-/

namespace Fractran.Nested

variable {R : ℕ}

/-- After exactly `n` steps from `x₀` the state is `x`, and `L` lists the
    watched states before it with their times, latest first. -/
inductive Trace (P : Prog R) (x₀ : State R) : ℕ → State R → List (ℕ × State R) → Prop
  | start : Trace P x₀ 0 x₀ []
  | step {n x L i y} : Trace P x₀ n x L → P.step x = some (i, y) →
      Trace P x₀ (n + 1) y (if P.watched x then (n, x) :: L else L)

variable {P : Prog R}

lemma Trace.run {x₀ x y : State R} {n k L} (h : Trace P x₀ n x L) (hr : Run P x k y) :
    Trace P x₀ (n + k) y L := by
  induction k generalizing n x with
  | zero => cases hr; exact h
  | succ k ih =>
    obtain ⟨hw, i, z, hs, hz⟩ := hr
    have := ih (by simpa [hw] using h.step hs) hz
    rwa [show n + (k + 1) = n + 1 + k by omega]

structure Inv (P : Prog R) (x₀ : State R) (m : Machine R) : Prop where
  fams : FamsSound P m.fams
  trace : Trace P x₀ m.steps m.x m.seen
  halted : m.status = .halted → P.step m.x = none
  looping : m.status = .looping → ∀ k, ∃ n y L, k ≤ n ∧ Trace P x₀ n y L

/-- A family run no further than its limit does what it says, and the runtime
    computes the result exactly. -/
lemma Family.Sound.leap {f : Family R} (hf : f.Sound P) {x : State R} {k} (h0 : 0 < k)
    (hk : Under (f.limit x).count k) (ho : f.once = true → k = 1) :
    Run P x (f.stepsFor x k) (f.after x k) := by
  obtain ⟨hp, -, hg⟩ := Family.limit_spec h0 hk
  obtain ⟨y, n, hr, hn, hy⟩ := hf x k hp ho hg
  have e1 : f.stepsFor x k = n := newtonNat_eq x _ k n (by rw [hn]; simp)
  have e2 : f.after x k = y := by
    ext i hi
    have := hy ⟨i, hi⟩
    simp only [Fin.getElem_fin] at this
    simp only [Family.after, Vector.getElem_ofFn, Fin.getElem_fin]
    split
    · rename_i h; rw [h] at this; dsimp only at this; exact_mod_cast this.symm
    · rename_i ps h; rw [h] at this; dsimp only at this; exact newtonNat_eq x ps k _ this
  rw [e1, e2]; exact hr

lemma newt_ge (c : ℚ) (cs : List ℚ) (hc : 1 ≤ c) (h : ∀ d ∈ cs, 0 ≤ d) (k : ℕ) :
    (k : ℚ) ≤ newt (0 :: c :: cs) 0 k := by
  have h1 := newt_nonneg cs h 2 k
  simp only [newt, Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right]
  have : (k : ℚ) * 1 ≤ k * c := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k)
  push_cast; linarith

lemma Family.Sound.endless {f : Family R} (hf : f.Sound P) {x : State R}
    (h : f.endless x = true) (k : ℕ) : ∃ n y, k ≤ n ∧ Run P x n y := by
  unfold Family.endless at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hn, hs⟩ := h
  have under : ∀ j, Under (f.limit x).count j := fun j m hm => by rw [hn] at hm; cases hm
  have ho : f.once = false := by
    cases ho : f.once with
    | false => rfl
    | true => have := (Family.limit_spec (by omega) (under 2)).2.1 ho; omega
  obtain ⟨hp, -, hg⟩ := Family.limit_spec (Nat.succ_pos k) (under (k + 1))
  obtain ⟨y, n, hr, hsteps, -⟩ := hf x (k + 1) hp (by simp [ho]) hg
  refine ⟨n, y, ?_, hr⟩
  split at hs
  · cases hs
  · rename_i p ps hps
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    have h1 : 1 ≤ p.val (env x) := by
      have hd : (0 : ℚ) < p.den := by exact_mod_cast p.pos
      have : (p.den : ℚ) ≤ p.eval x := by exact_mod_cast hs.1
      rw [eval_eq] at this
      exact le_of_mul_le_mul_left (by linarith) hd
    have h2 := newt_ge (p.val (env x)) (vals x ps) h1 (fun d hd => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
      exact (val_nonneg_iff x q).mpr (hs.2 q hq)) (k + 1)
    rw [hps, vals, List.map_cons, ← vals] at hsteps
    rw [← hsteps] at h2
    have : k + 1 ≤ n := by exact_mod_cast h2
    omega

lemma pick_endless {fams : Array (Family R)} {x : State R} {cs best f}
    (h : pick fams x cs best = .inr f) : ∃ fam, fams[f]? = some fam ∧ fam.endless x = true := by
  induction cs generalizing best with
  | nil => cases h
  | cons c cs ih =>
    unfold pick at h
    split at h
    · exact ih h
    · rename_i fam hf
      dsimp only at h
      split at h
      · split at h
        · rename_i he; cases h; exact ⟨fam, hf, he⟩
        · exact ih h
      · exact ih h
      · split at h
        · split at h <;> exact ih h
        · exact ih h

variable {x₀ : State R} {m : Machine R}

lemma Inv.start (x : State R) : Inv P x (.start x) where
  fams i f h := by simp [Machine.start] at h
  trace := .start
  halted h := by cases h
  looping h := by cases h

lemma Inv.plain (h : Inv P x₀ m) (hs : m.status ≠ .halted) : Inv P x₀ (m.plain P) := by
  unfold Machine.plain
  split
  · rename_i hn; exact ⟨h.fams, h.trace, fun _ => hn, fun hl => by cases hl⟩
  · rename_i i y hy
    exact ⟨h.fams, h.trace.step hy, fun hh => absurd hh hs, h.looping⟩

lemma Inv.leap (h : Inv P x₀ m) (hs : m.status = .running) (f k g : ℕ) :
    Inv P x₀ (m.leap f k g) := by
  have same : ∀ o, Inv P x₀ { m with last := o } := fun o => ⟨h.fams, h.trace, h.halted, h.looping⟩
  unfold Machine.leap
  split
  · exact same _
  · rename_i fam hfam
    split
    · rename_i ok
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at ok
      obtain ⟨⟨hk, h0⟩, ho⟩ := ok
      refine ⟨h.fams, h.trace.run ((h.fams f fam hfam).leap h0 ?_ ?_),
        fun hh => ?_, fun hh => ?_⟩
      · intro l hl; simpa [Limit.allows, hl] using hk
      · intro h1; simpa [h1] using ho
      · rw [hs] at hh; cases hh
      · rw [hs] at hh; cases hh
    · exact same _

theorem Inv.act (h : Inv P x₀ m) (hs : m.status = .running) (a : Action R) :
    Inv P x₀ (m.act P a) := by
  unfold Machine.act
  split
  · split
    · rename_i f hp
      obtain ⟨fam, hf, he⟩ := pick_endless hp
      refine ⟨h.fams, h.trace, fun hh => (by cases hh), fun _ k => ?_⟩
      obtain ⟨n, y, hn, hr⟩ := (h.fams _ _ hf).endless he k
      exact ⟨_, y, _, by omega, h.trace.run hr⟩
    · exact h.plain (by rw [hs]; simp)
    · exact h.leap hs _ _ _
  · exact h.leap hs _ _ _
  · rename_i code x once
    split
    · rename_i fam hb
      refine ⟨fun i f hi => ?_, h.trace, h.halted, h.looping⟩
      rw [Array.getElem?_push] at hi
      split at hi
      · cases hi; exact build_sound h.fams hb
      · exact h.fams i f hi
    · exact ⟨h.fams, h.trace, h.halted, h.looping⟩
    · exact ⟨h.fams, h.trace, h.halted, h.looping⟩

/-- No strategy, however silly, can make the machine say anything untrue. -/
theorem runFor_inv {S : Type} (σ : Strategy R S) (stop) (fuel) (s : S) (h : Inv P x₀ m) :
    Inv P x₀ (runFor P σ stop fuel s m) := by
  induction fuel generalizing s m with
  | zero => exact h
  | succ fuel ih =>
    unfold runFor
    split
    · exact h
    · rename_i hc
      refine ih _ (h.act ?_ _)
      cases hm : m.status with
      | running => rfl
      | halted => simp [hm] at hc; exact absurd hc.1 (by decide)
      | looping => simp [hm] at hc; exact absurd hc.1 (by decide)

lemma topUp_inv (n) (h : Inv P x₀ m) : Inv P x₀ (topUp P n m) := by
  induction n generalizing m with
  | zero => exact h
  | succ n ih =>
    unfold topUp
    split
    · exact h
    · rename_i hc
      exact ih (h.plain fun hh => hc (by rw [hh]; rfl))

/-! ## What a trace says -/

/-- The state after `n` plain steps, if the program gets that far. -/
def iter (P : Prog R) (x₀ : State R) : ℕ → Option (State R)
  | 0 => some x₀
  | n + 1 => (iter P x₀ n).bind fun x => (P.step x).map Prod.snd

/-- The watched states among the first `n`, in order. -/
def watchedUpTo (P : Prog R) (x₀ : State R) (n : ℕ) : List (ℕ × State R) :=
  (List.range n).filterMap fun j =>
    (iter P x₀ j).bind fun x => if P.watched x then some (j, x) else none

theorem Trace.spec {n x L} (h : Trace P x₀ n x L) :
    iter P x₀ n = some x ∧ L.reverse = watchedUpTo P x₀ n := by
  induction h with
  | start => exact ⟨rfl, rfl⟩
  | step _ hs ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp [iter, h1, hs], ?_⟩
    unfold watchedUpTo at h2 ⊢
    rw [List.range_succ, List.filterMap_append, ← h2]
    split <;> rename_i hw <;> simp [h1, hw]

end Fractran.Nested
