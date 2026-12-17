import Fractran.Nested.Machine
import Fractran.Register

/-!
# The nested-loop interpreter is correct

* `nestedRun_correct`: it satisfies `Correct`, the specification shared by all
  the interpreters here.
* `run_spec`: what `run` reports (state, step count, every power of the
  watched prime and when it appeared, halting, looping forever) is exactly what
  plain register execution does.
-/

namespace Fractran.Nested

/-- `ks` covers every register `m` uses. -/
def Covers (ks : List ℕ) (m : RegMap) : Prop := ∀ p, p ∉ ks → m.getD p 0 = 0

lemma applicable_iff (den m : RegMap) :
    RegMap.applicable den m = true ↔ ∀ p, den.getD p 0 ≤ m.getD p 0 := by
  rw [RegMap.applicable_eq_toList_all, List.all_eq_true]
  constructor
  · intro h p
    by_cases hp : p ∈ den
    · simpa using h _ (RegMap.mem_toList_of_mem den hp)
    · rw [Std.TreeMap.getD_eq_fallback hp]; exact Nat.zero_le _
  · rintro h ⟨p, e⟩ hq
    simpa [RegMap.getD_of_mem_toList den hq] using h p

lemma applyFrac_getD (num den m : RegMap) (p : ℕ) :
    (RegMap.applyFrac num den m).getD p 0 = m.getD p 0 - den.getD p 0 + num.getD p 0 := by
  rw [RegMap.applyFrac, RegMap.mul_getD, RegMap.div_getD]

lemma applies_toVec {ks : List ℕ} {num den m : RegMap} (hd : Covers ks den) :
    applies (toVec ks m) (Frac.ofVec (toVec ks num) (toVec ks den)).needs =
      RegMap.applicable den m := by
  rw [Bool.eq_iff_iff, Frac.applies_iff, applicable_iff]
  constructor
  · intro h p
    by_cases hp : p ∈ ks
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simpa [Frac.ofVec, toVec] using h ⟨i, hi⟩
    · rw [hd p hp]; exact Nat.zero_le _
  · intro h i
    simpa [Frac.ofVec, toVec] using h ks[i]

lemma apply_toVec (ks : List ℕ) (num den m : RegMap) :
    (Frac.ofVec (toVec ks num) (toVec ks den)).apply (toVec ks m) =
      toVec ks (RegMap.applyFrac num den m) := by
  ext i hi
  simp [Frac.apply, Frac.ofVec, toVec, applyFrac_getD]

/-- One step of the dense program is one step of the register program. -/
lemma step_toVec {ks : List ℕ} {prog : List (RegMap × RegMap)} {w}
    (hp : ∀ f ∈ prog, Covers ks f.1 ∧ Covers ks f.2) (m : RegMap) :
    ((compile ks prog w).step (toVec ks m)).map Prod.snd = (regStep prog m).map (toVec ks) := by
  unfold Prog.step compile regStep
  generalize (0 : ℕ) = i
  induction prog generalizing i with
  | nil => rfl
  | cons f prog ih =>
    obtain ⟨num, den⟩ := f
    simp only [List.map_cons, stepGo, List.findSome?_cons,
      applies_toVec (m := m) (num := num) (hp _ (List.mem_cons_self ..)).2]
    cases RegMap.applicable den m with
    | true => simp [apply_toVec]
    | false => simpa using ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)) (i + 1)

lemma regStep_covers {ks : List ℕ} {prog : List (RegMap × RegMap)} {m m' : RegMap}
    (hp : ∀ f ∈ prog, Covers ks f.1 ∧ Covers ks f.2) (hm : Covers ks m)
    (h : regStep prog m = some m') : Covers ks m' := by
  obtain ⟨⟨num, den⟩, hf, he⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at he
  split at he
  · cases he
    intro p hp'
    rw [applyFrac_getD, hm p hp', (hp _ hf).1 p hp']; simp
  · cases he

lemma iter_toVec {ks : List ℕ} {prog : List (RegMap × RegMap)} {w} {m : RegMap}
    (hp : ∀ f ∈ prog, Covers ks f.1 ∧ Covers ks f.2) (hm : Covers ks m) (n : ℕ) :
    iter (compile ks prog w) (toVec ks m) n = (regRun prog m n).map (toVec ks) ∧
      ∀ m', regRun prog m n = some m' → Covers ks m' := by
  induction n with
  | zero => exact ⟨rfl, fun m' h => by cases h; exact hm⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [iter, h1, regRun]
    cases hr : regRun prog m n with
    | none => simp
    | some m' =>
      refine ⟨by simpa using step_toVec hp m', fun m'' h => ?_⟩
      exact regStep_covers hp (h2 m' hr) (by simpa using h)

lemma covers_allRegs (prog : List (RegMap × RegMap)) (m : RegMap) :
    (∀ f ∈ prog, Covers (allRegs prog m).keys f.1 ∧ Covers (allRegs prog m).keys f.2) ∧
      Covers (allRegs prog m).keys m := by
  have key : ∀ p, p ∉ (allRegs prog m).keys →
      (∀ f ∈ prog, f.1.getD p 0 = 0 ∧ f.2.getD p 0 = 0) ∧ m.getD p 0 = 0 := by
    intro p hp
    have h0 : (allRegs prog m).getD p 0 = 0 :=
      Std.TreeMap.getD_eq_fallback fun h => hp (Std.TreeMap.mem_keys.mpr h)
    clear hp
    induction prog with
    | nil => exact ⟨by simp, h0⟩
    | cons f prog ih =>
      have h0 : (f.1 * (f.2 * allRegs prog m)).getD p 0 = 0 := h0
      rw [RegMap.mul_getD, RegMap.mul_getD] at h0
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨fun g hg => ?_, h2⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · omega
      · exact h1 g hg
  exact ⟨fun f hf => ⟨fun p hp => ((key p hp).1 f hf).1, fun p hp => ((key p hp).1 f hf).2⟩,
    fun p hp => (key p hp).2⟩

/-- Translating there and back changes nothing. -/
lemma ofVec_toVec {ks : List ℕ} {m : RegMap} (hm : Covers ks m) (p : ℕ) :
    (ofVec ks (toVec ks m)).getD p 0 = m.getD p 0 := by
  have key : ∀ (l : List (Fin ks.length)) (acc : RegMap),
      (∀ q, acc.getD q 0 = m.getD q 0 ∨ acc.getD q 0 = 0) →
      (acc.getD p 0 = m.getD p 0 ∨ ∃ i ∈ l, ks[i] = p) →
      (l.foldl (fun (a : RegMap) i =>
        if (toVec ks m)[i] = 0 then a else a.insert ks[i] (toVec ks m)[i]) acc).getD p 0 =
        m.getD p 0 := by
    intro l
    induction l with
    | nil => intro acc _ h; simpa using h
    | cons i l ih =>
      intro acc hacc h
      have hv : (toVec ks m)[i] = m.getD ks[i] 0 := by simp [toVec]
      simp only [List.foldl_cons]
      split
      · rename_i h0
        apply ih _ hacc
        rcases h with h | ⟨j, hj, hp⟩
        · exact .inl h
        · rcases List.mem_cons.mp hj with rfl | hj
          · left; rw [hv, hp] at h0
            rcases hacc p with h | h
            · exact h
            · rw [h, h0]
          · exact .inr ⟨j, hj, hp⟩
      · have get : ∀ q, (acc.insert ks[i] (toVec ks m)[i]).getD q 0 =
            if ks[i] = q then m.getD q 0 else acc.getD q 0 := by
          intro q
          rw [Std.TreeMap.getD_insert]
          by_cases hq : ks[i] = q
          · rw [if_pos hq, if_pos (by simpa using hq), hv, hq]
          · rw [if_neg hq, if_neg (by simpa using hq)]
        apply ih
        · intro q; rw [get]; split
          · exact .inl rfl
          · exact hacc q
        · rw [get]
          by_cases hq : ks[i] = p
          · left; rw [if_pos hq]
          · rw [if_neg hq]
            rcases h with h | ⟨j, hj, hp⟩
            · exact .inl h
            · rcases List.mem_cons.mp hj with rfl | hj
              · exact absurd hp hq
              · exact .inr ⟨j, hj, hp⟩
  apply key (List.finRange ks.length) ∅ (fun q => .inr (by simp))
  by_cases hp : p ∈ ks
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact .inr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
  · exact .inl (by simp [hm p hp])

/-! ## The specification -/

/-- `m` is a power of `w` (no other prime has an exponent). -/
def PowerOf (w : ℕ) (m : RegMap) : Prop := ∀ p, p ≠ w → m.getD p 0 = 0

lemma watched_toVec {ks : List ℕ} (hn : ks.Nodup) {prog} {w : ℕ} {m : RegMap} (hm : Covers ks m) :
    (compile ks prog (some w)).watched (toVec ks m) = true ↔ PowerOf w m := by
  simp only [Prog.watched, compile, Option.map_some, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h p hp
    by_cases hk : p ∈ ks
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      rcases h ⟨i, hi⟩ with h | h
      · exact absurd (by subst h; simp) hp
      · simpa [toVec] using h
    · exact hm p hk
  · intro h i
    by_cases hi : ks[i] = w
    · left; rw [← hi]; exact (hn.idxOf_getElem i i.isLt).symm
    · right; simpa [toVec] using h _ hi

/-- Same contents. -/
def Same (a b : RegMap) : Prop := ∀ p, a.getD p 0 = b.getD p 0

lemma Same.unfmap {a b : RegMap} (h : Same a b) : a.unfmap = b.unfmap := by
  rw [RegMap.unfmap_eq_toFinsupp_prod, RegMap.unfmap_eq_toFinsupp_prod]
  congr 1; ext p; simpa using h p

theorem run_spec (prog : List (RegMap × RegMap)) (m : RegMap) (w steps count fuel) :
    let r := run prog m w steps count fuel
    -- the state and the step count are right
    (∃ m', regRun prog m r.steps = some m' ∧ Same r.state m' ∧
      (r.status = .halted → regStep prog m' = none)) ∧
    -- "looping" means it never halts
    (r.status = .looping → ∀ k, regRun prog m k ≠ none) ∧
    -- powers of the watched prime: all of them, at the right times
    (∀ v, w = some v →
      (r.seen.map Prod.fst).Pairwise (· < ·) ∧
      (∀ t s, (t, s) ∈ r.seen → ∃ m', regRun prog m t = some m' ∧ PowerOf v m' ∧ Same s m') ∧
      ∀ t < r.steps, ∀ m', regRun prog m t = some m' → PowerOf v m' →
        t ∈ r.seen.map Prod.fst) := by
  intro r
  obtain ⟨hp, hm⟩ := covers_allRegs prog m
  set ks := (allRegs prog m).keys with hks
  have hn : ks.Nodup := Std.TreeMap.nodup_keys
  let P := compile ks prog w
  let σ := loopFinder P (toVec ks m)
  let stop := fun m : Machine ks.length =>
    (match steps with | some s => decide (s ≤ m.steps) | none => false) ||
    (match count with | some c => P.watched m.x && decide (c ≤ m.seen.length) | none => false)
  let M := runFor P σ stop fuel σ.init (.start (toVec ks m))
  have inv : Inv P (toVec ks m) M := runFor_inv σ stop fuel σ.init (Inv.start _)
  have hr : r = ⟨M.steps, ofVec ks M.x, M.seen.reverse.map fun q => (q.1, ofVec ks q.2), M.status⟩ := rfl
  have it := iter_toVec (w := w) hp hm
  obtain ⟨t1, t2⟩ := inv.trace.spec
  refine ⟨?_, ?_, ?_⟩
  · rw [(it _).1] at t1
    obtain ⟨m', h1, h2⟩ := Option.map_eq_some_iff.mp t1
    refine ⟨m', h1, ?_, fun hh => ?_⟩
    · rw [hr]; change Same (ofVec ks M.x) m'
      rw [← h2]; exact ofVec_toVec ((it _).2 m' h1)
    · have := inv.halted hh
      have e := step_toVec (w := w) hp m'
      rw [h2, this] at e
      simpa using e.symm
  · intro hl k hk
    obtain ⟨n, y, L, hn', ht⟩ := inv.looping hl k
    have h1 := ht.spec.1
    rw [(it n).1] at h1
    obtain ⟨m', h1, -⟩ := Option.map_eq_some_iff.mp h1
    have : ∀ j, regRun prog m (k + j) = none := by
      intro j; induction j with
      | zero => exact hk
      | succ j ih => rw [← Nat.add_assoc, regRun, ih]; rfl
    have := this (n - k)
    rw [show k + (n - k) = n by omega, h1] at this
    cases this
  · rintro v rfl
    have hs : r.seen = (watchedUpTo P (toVec ks m) M.steps).map fun q => (q.1, ofVec ks q.2) := by
      rw [← t2, hr]
    have mem : ∀ t x, (t, x) ∈ watchedUpTo P (toVec ks m) M.steps ↔
        t < M.steps ∧ iter P (toVec ks m) t = some x ∧ P.watched x = true := by
      intro t x
      simp only [watchedUpTo, List.mem_filterMap, List.mem_range, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨j, hj, y, hy, h⟩
        split at h
        · cases h; exact ⟨hj, hy, by assumption⟩
        · cases h
      · rintro ⟨h1, h2, h3⟩; exact ⟨t, h1, x, h2, if_pos h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hs, List.map_map]
      have : ∀ n, ((watchedUpTo P (toVec ks m) n).map Prod.fst).Pairwise (· < ·) := by
        intro n
        have sub : ((watchedUpTo P (toVec ks m) n).map Prod.fst).Sublist (List.range n) := by
          unfold watchedUpTo
          induction List.range n with
          | nil => simp
          | cons a l ih =>
            rw [List.filterMap_cons]
            split
            · exact ih.cons a
            · rename_i b hb
              obtain ⟨x, hx, hb⟩ := Option.bind_eq_some_iff.mp hb
              split at hb
              · cases hb; exact ih.cons_cons a
              · cases hb
        exact List.Pairwise.sublist sub List.pairwise_lt_range
      exact this _
    · intro t s hts
      rw [hs] at hts
      obtain ⟨⟨t', x⟩, hx, e⟩ := List.mem_map.mp hts
      cases e
      obtain ⟨-, h2, h3⟩ := (mem _ _).mp hx
      rw [(it _).1] at h2
      obtain ⟨m', h4, rfl⟩ := Option.map_eq_some_iff.mp h2
      have hc := (it _).2 m' h4
      exact ⟨m', h4, (watched_toVec hn hc).mp h3, ofVec_toVec hc⟩
    · intro t ht m' h1 h2
      have hc := (it _).2 m' h1
      rw [hs, List.map_map]
      refine List.mem_map.mpr ⟨(t, toVec ks m'), (mem _ _).mpr ⟨ht, ?_, (watched_toVec hn hc).mpr h2⟩, rfl⟩
      rw [(it _).1, h1]; rfl

/-! ## The shared interface -/

/-- `Nat`-level wrapper conforming to `Correct`. -/
def nestedRunNat (prog : FractranProg) (n k : ℕ) : Option ℕ × ℕ :=
  let m := RegMap.facmap n
  let ks := (allRegs prog.toRegProg m).keys
  let P := compile ks prog.toRegProg none
  let σ := loopFinder P (toVec ks m)
  let r := runFor P σ (fun m => decide (k ≤ m.steps)) k σ.init (.start (toVec ks m))
  let r := topUp P (k - r.steps) r
  (if r.status == .halted then none else some (ofVec ks r.x).unfmap, r.steps)

lemma eq_halted {s : Status} (h : (s == .halted) = true) : s = .halted := by
  cases s with
  | halted => rfl
  | running => exact absurd h (by decide)
  | looping => exact absurd h (by decide)

lemma plain_steps {R : ℕ} {P : Prog R} (m : Machine R) :
    (m.plain P).status = .halted ∨ (m.plain P).steps = m.steps + 1 := by
  unfold Machine.plain; split
  · exact .inl rfl
  · exact .inr rfl

lemma topUp_steps {R : ℕ} {P : Prog R} (n) (m : Machine R) :
    (topUp P n m).status = .halted ∨ m.steps + n ≤ (topUp P n m).steps := by
  induction n generalizing m with
  | zero => exact .inr le_rfl
  | succ n ih =>
    unfold topUp
    split
    · rename_i h; exact .inl (eq_halted h)
    · rcases plain_steps (P := P) m with h | h
      · left
        cases n with
        | zero => exact h
        | succ n => unfold topUp; rw [h]; exact h
      · rcases ih (m.plain P) with h' | h'
        · exact .inl h'
        · right; omega

theorem nestedRun_correct : Correct nestedRunNat := by
  intro prog n k hw hn
  obtain ⟨hp, hm⟩ := covers_allRegs prog.toRegProg (RegMap.facmap n)
  unfold nestedRunNat
  dsimp only
  set ks := (allRegs prog.toRegProg (RegMap.facmap n)).keys
  set P := compile ks prog.toRegProg none
  set σ := loopFinder P (toVec ks (RegMap.facmap n))
  set M := runFor P σ (fun m => decide (k ≤ m.steps)) k σ.init (.start (toVec ks (RegMap.facmap n)))
  have inv := topUp_inv (k - M.steps) (runFor_inv σ (fun m => decide (k ≤ m.steps)) k σ.init
    (Inv.start (P := P) (toVec ks (RegMap.facmap n))))
  have hsteps := topUp_steps (P := P) (k - M.steps) M
  change Inv P _ (topUp P (k - M.steps) M) at inv
  set T := topUp P (k - M.steps) M
  have it := iter_toVec (w := none) hp hm T.steps
  have t1 := inv.trace.spec.1
  rw [it.1] at t1
  obtain ⟨m', h1, h2⟩ := Option.map_eq_some_iff.mp t1
  have hrun : naiveRun prog n T.steps = some m'.unfmap := by rw [regRun_eq prog n _ hn hw, h1]; rfl
  have hval : (ofVec ks T.x).unfmap = m'.unfmap := by
    rw [← h2]; exact Same.unfmap (ofVec_toVec (it.2 m' h1))
  by_cases hh : T.status = .halted
  · have hb : (T.status == .halted) = true := by rw [hh]; rfl
    simp only [hb, if_true]
    refine ⟨m'.unfmap, hrun, ?_⟩
    have e := step_toVec (w := none) hp m'
    have hst : P.step (toVec ks m') = none := by rw [h2]; exact inv.halted hh
    have hst' : regStep prog.toRegProg m' = none := by
      change (P.step (toVec ks m')).map Prod.snd = _ at e
      rw [hst] at e; simpa using e.symm
    rw [← regStep_correct prog m' (regRun_wf prog _ (RegMap.facmap_wf n) hw _ m' h1) hw, hst']; rfl
  · have hb : (T.status == .halted) = false :=
      Bool.eq_false_iff.mpr fun h => hh (eq_halted h)
    simp only [hb]
    refine ⟨?_, by rw [hrun, ← hval]⟩
    have := hsteps.resolve_left hh
    omega

end Fractran.Nested
