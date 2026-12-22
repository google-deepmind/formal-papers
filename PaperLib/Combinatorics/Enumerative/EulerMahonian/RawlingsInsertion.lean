module

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.ActiveInsertion

/-!
# Rawlings's Insertion Bijection on Permutations

This module constructs Rawlings's canonical insertion bijection
`Equiv.Perm.rawlingsInsert n r : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1))`
realizing the step-update law for `(rDescentCount r, rMajorIndex r)` by delegating the underlying
maximum-value insertion mechanics to `Equiv.Perm.insertMaxPerm` and
`Equiv.Perm.IsActiveInsertPos` from `ActiveInsertion` under standard Lean axioms:

1. **Rawlings special values (`Equiv.Perm.rawlingsSpecialVals`)**:
   For `π : Perm (Fin n)` and `r : ℕ`, `rawlingsSpecialVals π r : Finset (Fin n)` collects all
   letters `π i` sitting either immediately after an $r$-descent (`0 < i` and
   `π i + r ≤ π (i - 1)`) or in the large-letter tail (`n + 1 < π i + 1 + r`). Its cardinality
   equals `π.rDescentCount r + min n (r - 1)` unconditionally, and on `Fin (m + 1)` the active
   insertion slots `π.IsActiveInsertPos r` are precisely `Fin.last (m + 1)` together with the
   positions `j.castSucc` whose letters `π j` lie in `rawlingsSpecialVals π r`.
2. **Rawlings slot labeling permutation (`Equiv.Perm.rawlingsLabel`)**:
   A computable permutation `rawlingsLabel π r : Perm (Fin (n + 1))` sending `Fin.last n ↦ 0`,
   the special slots right-to-left to `{1, ..., |S_r(π)|}`, and the non-special slots
   left-to-right to `{|S_r(π)| + 1, ..., n}`, with an explicit `Fin.foldl`-based computable
   inverse.
3. **Rawlings insertion bijection (`Equiv.Perm.rawlingsInsert`)**:
   Defined by `(π, c) ↦ insertMaxPerm ((rawlingsLabel π r).symm c) π` with a computable
   extraction inverse, satisfying `(rawlingsInsert n r (π, c)).rDescentCount r =
   if c.val ≤ π.rDescentCount r + (r - 1) then π.rDescentCount r else π.rDescentCount r + 1`
   (for `1 ≤ r`) and `(rawlingsInsert n r (π, c)).rMajorIndex r = π.rMajorIndex r + c.val`
   for all `n, r : ℕ`.

## Main declarations

* `Equiv.Perm.rawlingsSpecialVals`, `Equiv.Perm.rawlingsSpecialVals_def`,
  `Equiv.Perm.apply_mem_rawlingsSpecialVals_iff`, `Equiv.Perm.mem_rawlingsSpecialVals_iff`,
  `Equiv.Perm.not_lt_of_rDescent_left`, `Equiv.Perm.pred_mem_rDescentSet_iff`,
  `Equiv.Perm.rawlingsSpecialVals_fin_zero`, `Equiv.Perm.rawlingsSpecialVals_eq_univ_of_le`,
  `Equiv.Perm.card_rawlingsSpecialVals_eq_add_min`, `Equiv.Perm.card_rawlingsSpecialVals_le`,
  `Equiv.Perm.card_rawlingsSpecialVals_eq`, `Equiv.Perm.le_of_apply_notMem_rawlingsSpecialVals`,
  `Equiv.Perm.rawlingsSpecialVals_zero_eq_one`,
  `Equiv.Perm.isActiveInsertPos_iff_mem_rawlingsSpecialVals`: Rawlings special values, cardinality
  identity, bounds, and equivalence with `IsActiveInsertPos`.
* `Equiv.Perm.rawlingsLabel`, `Equiv.Perm.rawlingsLabel_apply_last`,
  `Equiv.Perm.rawlingsLabel_apply_castSucc_mem`, `Equiv.Perm.rawlingsLabel_apply_castSucc_notMem`,
  `Equiv.Perm.rawlingsLabel_symm_zero`, `Equiv.Perm.rawlingsLabel_symm_eq_last_iff`,
  `Equiv.Perm.rawlingsLabel_fin_zero`, `Equiv.Perm.rawlingsLabel_val_le_iff`,
  `Equiv.Perm.rawlingsLabel_symm_threshold_iff`: Rawlings slot labeling permutation and threshold
  characterizations.
* `Equiv.Perm.rawlingsInsert`, `Equiv.Perm.rawlingsInsert_eq_insertMaxPerm`,
  `Equiv.Perm.rawlingsInsert_apply_symm_label`,
  `Equiv.Perm.rawlingsInsert_apply_succAbove_symm_label`,
  `Equiv.Perm.rawlingsInsert_zero_apply_last`, `Equiv.Perm.rawlingsInsert_zero_apply_castSucc`,
  `Equiv.Perm.rawlingsInsert_symm_snd`, `Equiv.Perm.rDescentCount_rawlingsInsert`,
  `Equiv.Perm.rMajorIndex_rawlingsInsert`: Rawlings insertion bijection, evaluation API, and exact
  step laws for `(rDescentCount, rMajorIndex)`.
* `Equiv.Perm.rawlingsInsert_witness_fin3`, `Equiv.Perm.rawlingsInsert_witness_fin4`: concrete
  computational witnesses on `Fin 3` and `Fin 4`.

## References

* Kaimei Huang, Sherry H. F. Yan, *Further results on $r$-Euler-Mahonian statistics*,
  arXiv:2501.12083 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

/-! ### Rawlings special values and active insertion slots -/

section SpecialVals

/-- The finset of Rawlings $r$-special values of `π : Perm (Fin n)`: all letters `π i` sitting
either immediately after an $r$-descent (`0 < i` and `π i + r ≤ π (i - 1)`) or in the large-letter
tail `n + 1 < π i + 1 + r`. -/
def rawlingsSpecialVals {n : ℕ} (π : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦
    (∃ hi : 0 < (i : ℕ), (π i : ℕ) + r ≤ (π ⟨(i : ℕ) - 1, by omega⟩ : ℕ)) ∨
      n + 1 < (π i : ℕ) + 1 + r).image π

/-- Definitional expansion of `rawlingsSpecialVals`. -/
lemma rawlingsSpecialVals_def {n : ℕ} (π : Perm (Fin n)) (r : ℕ) :
    rawlingsSpecialVals π r =
      (Finset.univ.filter fun i : Fin n ↦
        (∃ hi : 0 < (i : ℕ), (π i : ℕ) + r ≤ (π ⟨(i : ℕ) - 1, by omega⟩ : ℕ)) ∨
          n + 1 < (π i : ℕ) + 1 + r).image π := by
  rfl

/-- Characterization of when the letter `π i` belongs to `rawlingsSpecialVals π r`. -/
@[simp, grind =]
theorem apply_mem_rawlingsSpecialVals_iff {n : ℕ} (π : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    π i ∈ rawlingsSpecialVals π r ↔
      (∃ hi : 0 < (i : ℕ), (π i : ℕ) + r ≤ (π ⟨(i : ℕ) - 1, by omega⟩ : ℕ)) ∨
        n + 1 < (π i : ℕ) + 1 + r := by
  rw [rawlingsSpecialVals_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, hji⟩
    have heq : j = i := π.injective hji
    subst heq
    exact (Finset.mem_filter.mp hj).2
  · intro h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, rfl⟩

/-- Membership characterization of `rawlingsSpecialVals π r` for an arbitrary value
`x : Fin n`. -/
theorem mem_rawlingsSpecialVals_iff {n : ℕ} (π : Perm (Fin n)) (r : ℕ) (x : Fin n) :
    x ∈ rawlingsSpecialVals π r ↔
      (∃ hi : 0 < (π.symm x : ℕ),
        (x : ℕ) + r ≤ (π ⟨(π.symm x : ℕ) - 1, by omega⟩ : ℕ)) ∨
        n + 1 < (x : ℕ) + 1 + r := by
  simpa using apply_mem_rawlingsSpecialVals_iff π r (π.symm x)

/-- An $r$-descent immediately to the left of `i` rules out the large-letter condition
`n + 1 < (π i : ℕ) + 1 + r`. -/
theorem not_lt_of_rDescent_left {n r : ℕ} (π : Perm (Fin n)) {i : Fin n} (hi : 0 < (i : ℕ))
    (hdes : (π i : ℕ) + r ≤ (π ⟨(i : ℕ) - 1, by omega⟩ : ℕ)) :
    ¬ n + 1 < (π i : ℕ) + 1 + r := by
  have hlt : (π ⟨(i : ℕ) - 1, by omega⟩ : ℕ) < n := (π ⟨(i : ℕ) - 1, by omega⟩).isLt
  omega

/-- For `0 < (i : ℕ)`, position `i - 1` belongs to `π.rDescentSet r` iff
`(π i : ℕ) + r ≤ (π ⟨(i : ℕ) - 1, _⟩ : ℕ)`. -/
theorem pred_mem_rDescentSet_iff {n r : ℕ} (π : Perm (Fin n)) {i : Fin n} (hi : 0 < (i : ℕ)) :
    (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ∈ π.rDescentSet r ↔
      (π i : ℕ) + r ≤ (π ⟨(i : ℕ) - 1, by omega⟩ : ℕ) := by
  rw [mem_rDescentSet_iff, isRDescentAt_iff]
  constructor
  · rintro ⟨hlt, hle⟩
    have hidx : (⟨((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) + 1, hlt⟩ : Fin n) = i :=
      Fin.ext (by simp; omega)
    rwa [hidx] at hle
  · intro hle
    refine ⟨by simp; omega, ?_⟩
    have hidx : (⟨((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) + 1, by simp; omega⟩ : Fin n) = i :=
      Fin.ext (by simp; omega)
    rwa [hidx]

/-- On `Fin 0`, `rawlingsSpecialVals π r` is empty. -/
@[simp, grind =]
theorem rawlingsSpecialVals_fin_zero (π : Perm (Fin 0)) (r : ℕ) :
    rawlingsSpecialVals π r = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- Whenever `n < r`, every letter of `Fin n` is Rawlings $r$-special. -/
theorem rawlingsSpecialVals_eq_univ_of_le {n r : ℕ} (π : Perm (Fin n)) (hr : n < r) :
    rawlingsSpecialVals π r = Finset.univ := by
  ext x
  simp only [mem_rawlingsSpecialVals_iff, Finset.mem_univ, iff_true]
  exact Or.inr (by omega)

/-- Unconditional cardinality identity for `rawlingsSpecialVals π r`:
`(rawlingsSpecialVals π r).card = π.rDescentCount r + min n (r - 1)`. -/
theorem card_rawlingsSpecialVals_eq_add_min {n r : ℕ} (π : Perm (Fin n)) :
    (rawlingsSpecialVals π r).card = π.rDescentCount r + min n (r - 1) := by
  let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    ∃ hi : 0 < (i : ℕ), (π i : ℕ) + r ≤ (π ⟨(i : ℕ) - 1, by omega⟩ : ℕ)
  let R : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n + 1 < (π i : ℕ) + 1 + r
  have hcard_img : (rawlingsSpecialVals π r).card = (L ∪ R).card := by
    rw [rawlingsSpecialVals_def, Finset.card_image_of_injective _ π.injective]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, L, R]
  have hdisj : _root_.Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    rw [Finset.mem_filter] at hiL hiR
    obtain ⟨hi, hdes⟩ := hiL.2
    exact not_lt_of_rDescent_left π hi hdes hiR.2
  have hL : L.card = π.rDescentCount r := by
    rw [rDescentCount_def]
    refine Finset.card_bij
      (fun i hi ↦ ⟨(i : ℕ) - 1, by have h := (Finset.mem_filter.mp hi).2.1; omega⟩)
      ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi0, hdes⟩ := (Finset.mem_filter.mp hi).2
      exact (pred_mem_rDescentSet_iff π hi0).mpr hdes
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : 0 < (i₁ : ℕ) := (Finset.mem_filter.mp hi₁).2.1
      have h2 : 0 < (i₂ : ℕ) := (Finset.mem_filter.mp hi₂).2.1
      have hv := congrArg Fin.val heq
      exact Fin.ext (by simp at hv; omega)
    · intro j hj
      rw [mem_rDescentSet_iff, isRDescentAt_iff] at hj
      obtain ⟨hlt, hle⟩ := hj
      let i : Fin n := ⟨(j : ℕ) + 1, hlt⟩
      have hi0 : 0 < (i : ℕ) := Nat.succ_pos _
      have hi_pred : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) = j := Fin.ext (by simp [i])
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0, ?_⟩, hi_pred⟩
      simpa only [hi_pred] using hle
  have hR : R.card = min n (r - 1) := by
    have hR' : R.card = (Finset.univ.filter fun x : Fin n ↦ n + 1 < (x : ℕ) + 1 + r).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact Equiv.sum_comp π (fun x : Fin n ↦ if n + 1 < (x : ℕ) + 1 + r then 1 else 0)
    rw [hR']
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hempty : (Finset.univ.filter fun x : Fin n ↦ n + 1 < (x : ℕ) + 1 + 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _
        have hx := x.isLt
        omega
      rw [hempty, Finset.card_empty, Nat.zero_sub, Nat.min_zero]
    · rcases le_or_gt r n with hrn | hnr
      · have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun x ↦ (x : ℕ) < n + 1 - r)
        have hlt : (Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < n + 1 - r).card =
            n + 1 - r := by
          rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
        have hge :
            (Finset.univ.filter fun x : Fin n ↦ ¬ (x : ℕ) < n + 1 - r) =
              Finset.univ.filter fun x : Fin n ↦ n + 1 < (x : ℕ) + 1 + r := by
          refine Finset.filter_congr fun x _ ↦ ?_
          omega
        rw [hge, hlt, Finset.card_univ, Fintype.card_fin] at hcomp
        have hmin : min n (r - 1) = r - 1 := Nat.min_eq_right (by omega)
        omega
      · have huniv : (Finset.univ.filter fun x : Fin n ↦ n + 1 < (x : ℕ) + 1 + r) =
            Finset.univ := by
          rw [Finset.filter_eq_self]
          intro x _
          omega
        rw [huniv, Finset.card_univ, Fintype.card_fin, Nat.min_eq_left (by omega)]
  rw [hcard_img, Finset.card_union_of_disjoint hdisj, hL, hR]

/-- Unconditional upper bound `(rawlingsSpecialVals π r).card ≤ π.rDescentCount r + (r - 1)`. -/
theorem card_rawlingsSpecialVals_le {n r : ℕ} (π : Perm (Fin n)) :
    (rawlingsSpecialVals π r).card ≤ π.rDescentCount r + (r - 1) := by
  rw [card_rawlingsSpecialVals_eq_add_min]
  exact Nat.add_le_add_left (Nat.min_le_right n (r - 1)) _

/-- Exact cardinality of `rawlingsSpecialVals π r` whenever `r ≤ n + 1`. -/
theorem card_rawlingsSpecialVals_eq {n r : ℕ} (π : Perm (Fin n)) (hr : r ≤ n + 1) :
    (rawlingsSpecialVals π r).card = π.rDescentCount r + (r - 1) := by
  rw [card_rawlingsSpecialVals_eq_add_min, Nat.min_eq_right (by omega)]

/-- Every non-special letter `π i ∉ rawlingsSpecialVals π r` satisfies `(π i : ℕ) + r ≤ n`. -/
theorem le_of_apply_notMem_rawlingsSpecialVals {n r : ℕ} (π : Perm (Fin n)) {i : Fin n}
    (hi : π i ∉ rawlingsSpecialVals π r) : (π i : ℕ) + r ≤ n := by
  rw [apply_mem_rawlingsSpecialVals_iff, not_or] at hi
  omega

/-- At `r = 0` and `r = 1`, `rawlingsSpecialVals` coincide identically. -/
theorem rawlingsSpecialVals_zero_eq_one {n : ℕ} (π : Perm (Fin n)) :
    rawlingsSpecialVals π 0 = rawlingsSpecialVals π 1 := by
  ext x
  simp only [mem_rawlingsSpecialVals_iff, add_zero]
  constructor
  · rintro (⟨hi, hle⟩ | hlt)
    · have hne : x ≠ π ⟨(π.symm x : ℕ) - 1, by omega⟩ := by
        intro heq
        have hidx : π.symm x = ⟨(π.symm x : ℕ) - 1, by omega⟩ := by
          apply π.injective
          simpa using heq
        have hval := congrArg Fin.val hidx
        simp at hval
        omega
      refine Or.inl ⟨hi, ?_⟩
      have hlt' : (x : ℕ) < (π ⟨(π.symm x : ℕ) - 1, by omega⟩ : ℕ) :=
        lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
      omega
    · have hx := x.isLt
      omega
  · rintro (⟨hi, hle⟩ | hlt)
    · exact Or.inl ⟨hi, by omega⟩
    · have hx := x.isLt
      omega

/-- Equivalence between `ActiveInsertion.IsActiveInsertPos` on `Fin (m + 1)` and membership of
the slot's letter in `rawlingsSpecialVals`. -/
theorem isActiveInsertPos_iff_mem_rawlingsSpecialVals {m : ℕ} (π : Perm (Fin (m + 1))) (r : ℕ)
    (p : Fin (m + 2)) :
    π.IsActiveInsertPos r p ↔
      p = Fin.last (m + 1) ∨
        ∃ j : Fin (m + 1), p = j.castSucc ∧ π j ∈ rawlingsSpecialVals π r := by
  refine Fin.lastCases ?_ (fun q ↦ ?_) p
  · simp [isActiveInsertPos_last]
  · simp only [Fin.castSucc_ne_last, Fin.castSucc_inj, false_or]
    have hex : (∃ j : Fin (m + 1), q = j ∧ π j ∈ rawlingsSpecialVals π r) ↔
        π q ∈ rawlingsSpecialVals π r :=
      ⟨fun ⟨j, hj, hmem⟩ ↦ hj ▸ hmem, fun hmem ↦ ⟨q, rfl, hmem⟩⟩
    rw [hex, apply_mem_rawlingsSpecialVals_iff]
    refine Fin.cases ?_ (fun k ↦ ?_) q
    · rw [Fin.castSucc_zero, isActiveInsertPos_zero_iff]
      simp only [Fin.val_zero, lt_self_iff_false, IsEmpty.exists_iff, false_or]
      omega
    · rw [isActiveInsertPos_succ_castSucc_iff]
      have hk0 : 0 < (k.succ : ℕ) := Nat.succ_pos _
      have hpred : (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = k.castSucc :=
        Fin.ext (by simp)
      simp only [hk0, exists_true_left]
      rw [hpred]
      omega

end SpecialVals

/-! ### Rawlings slot labeling permutation -/

section RawlingsLabel

private lemma card_filter_apply_mem_rawlingsSpecialVals {n : ℕ} (π : Perm (Fin n)) (r : ℕ) :
    (Finset.univ.filter fun k : Fin n ↦ π k ∈ rawlingsSpecialVals π r).card =
      (rawlingsSpecialVals π r).card := by
  rw [← Finset.card_image_of_injective _ π.injective]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ hk,
    fun hx ↦ ⟨π.symm x, (π.apply_symm_apply x).symm ▸ hx, π.apply_symm_apply x⟩⟩

private def rawlingsLabelFun {n : ℕ} (π : Perm (Fin n)) (r : ℕ) :
    Fin (n + 1) → Fin (n + 1) :=
  Fin.lastCases 0 fun j ↦
    if hj : π j ∈ rawlingsSpecialVals π r then
      ⟨1 + (Finset.univ.filter fun k : Fin n ↦ j < k ∧ π k ∈ rawlingsSpecialVals π r).card,
        by
          have hsub :
              (Finset.univ.filter fun k : Fin n ↦ j < k ∧ π k ∈ rawlingsSpecialVals π r) ⊆
                Finset.univ.erase j := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_erase.mpr ⟨hk.1.ne', Finset.mem_univ k⟩
          have hle :=
            (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (Finset.mem_univ j))
          rw [Finset.card_univ, Fintype.card_fin] at hle
          have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
          omega⟩
    else
      ⟨(rawlingsSpecialVals π r).card + 1 +
          (Finset.univ.filter fun k : Fin n ↦ k < j ∧ π k ∉ rawlingsSpecialVals π r).card,
        by
          have hsub :
              (Finset.univ.filter fun k : Fin n ↦ k < j ∧ π k ∉ rawlingsSpecialVals π r) ⊂
                Finset.univ.filter fun k : Fin n ↦ π k ∉ rawlingsSpecialVals π r :=
            Finset.ssubset_iff_of_subset
              (fun k hk ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.2⟩)
              |>.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, by simp⟩
          have hlt := Finset.card_lt_card hsub
          have hsum := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (fun k ↦ π k ∈ rawlingsSpecialVals π r)
          rw [card_filter_apply_mem_rawlingsSpecialVals, Finset.card_univ,
            Fintype.card_fin] at hsum
          have hle : (rawlingsSpecialVals π r).card ≤ n :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          omega⟩

private lemma card_filter_lt_special_le {n : ℕ} (π : Perm (Fin n)) (r : ℕ) {j : Fin n}
    (hj : π j ∈ rawlingsSpecialVals π r) :
    1 + (Finset.univ.filter fun k : Fin n ↦ j < k ∧ π k ∈ rawlingsSpecialVals π r).card ≤
      (rawlingsSpecialVals π r).card := by
  have hsub :
      (Finset.univ.filter fun k : Fin n ↦ j < k ∧ π k ∈ rawlingsSpecialVals π r) ⊂
        Finset.univ.filter fun k : Fin n ↦ π k ∈ rawlingsSpecialVals π r :=
    Finset.ssubset_iff_of_subset
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.2⟩)
      |>.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, by simp⟩
  have hlt := Finset.card_lt_card hsub
  rw [card_filter_apply_mem_rawlingsSpecialVals] at hlt
  omega

private lemma rawlingsLabelFun_injective {n : ℕ} (π : Perm (Fin n)) (r : ℕ) :
    Function.Injective (rawlingsLabelFun π r) := by
  have hcast_ne_zero (j : Fin n) : rawlingsLabelFun π r j.castSucc ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [rawlingsLabelFun, Fin.lastCases_castSucc, Fin.val_zero] at hv
    split_ifs at hv <;> simp at hv
  have hspec_lt (j₁ j₂ : Fin n) (h₁ : π j₁ ∈ rawlingsSpecialVals π r)
      (h₂ : π j₂ ∈ rawlingsSpecialVals π r) (hlt : j₁ < j₂) :
      rawlingsLabelFun π r j₂.castSucc < rawlingsLabelFun π r j₁.castSucc := by
    have hsub :
        (Finset.univ.filter fun k : Fin n ↦ j₂ < k ∧ π k ∈ rawlingsSpecialVals π r) ⊂
          Finset.univ.filter fun k : Fin n ↦ j₁ < k ∧ π k ∈ rawlingsSpecialVals π r := by
      refine Finset.ssubset_iff_of_subset (fun k hk ↦ ?_) |>.mpr
        ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hlt, h₂⟩, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hlt.trans hk.1, hk.2⟩
    have hc := Finset.card_lt_card hsub
    rw [Fin.lt_def]
    simp only [rawlingsLabelFun, Fin.lastCases_castSucc, h₁, ↓reduceDIte, h₂]
    omega
  have hnonspec_lt (j₁ j₂ : Fin n) (h₁ : π j₁ ∉ rawlingsSpecialVals π r)
      (h₂ : π j₂ ∉ rawlingsSpecialVals π r) (hlt : j₁ < j₂) :
      rawlingsLabelFun π r j₁.castSucc < rawlingsLabelFun π r j₂.castSucc := by
    have hsub :
        (Finset.univ.filter fun k : Fin n ↦ k < j₁ ∧ π k ∉ rawlingsSpecialVals π r) ⊂
          Finset.univ.filter fun k : Fin n ↦ k < j₂ ∧ π k ∉ rawlingsSpecialVals π r := by
      refine Finset.ssubset_iff_of_subset (fun k hk ↦ ?_) |>.mpr
        ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hlt, h₁⟩, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hk.1.trans hlt, hk.2⟩
    have hc := Finset.card_lt_card hsub
    rw [Fin.lt_def]
    simp only [rawlingsLabelFun, Fin.lastCases_castSucc, h₁, ↓reduceDIte, h₂]
    omega
  intro p₁ p₂ heq
  refine Fin.lastCases (fun h1 ↦ ?_) (fun j₁ h1 ↦ ?_) p₁ heq
  · refine Fin.lastCases (fun _ ↦ rfl) (fun j₂ h2 ↦ ?_) p₂ h1
    simp only [rawlingsLabelFun, Fin.lastCases_last] at h2
    exact absurd h2.symm (hcast_ne_zero j₂)
  · refine Fin.lastCases (fun h2 ↦ ?_) (fun j₂ h2 ↦ ?_) p₂ h1
    · simp only [rawlingsLabelFun, Fin.lastCases_last] at h2
      exact absurd h2 (hcast_ne_zero j₁)
    · congr 1
      by_cases h₁ : π j₁ ∈ rawlingsSpecialVals π r <;>
        by_cases h₂ : π j₂ ∈ rawlingsSpecialVals π r
      · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact absurd h2 (hspec_lt j₁ j₂ h₁ h₂ hlt).ne'
        · rfl
        · exact absurd h2 (hspec_lt j₂ j₁ h₂ h₁ hgt).ne
      · have hle := card_filter_lt_special_le π r h₁
        have hv := congrArg Fin.val h2
        simp only [rawlingsLabelFun, Fin.lastCases_castSucc, h₁, ↓reduceDIte, h₂] at hv
        omega
      · have hle := card_filter_lt_special_le π r h₂
        have hv := congrArg Fin.val h2
        simp only [rawlingsLabelFun, Fin.lastCases_castSucc, h₁, ↓reduceDIte, h₂] at hv
        omega
      · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact absurd h2 (hnonspec_lt j₁ j₂ h₁ h₂ hlt).ne
        · rfl
        · exact absurd h2 (hnonspec_lt j₂ j₁ h₂ h₁ hgt).ne'

private def rawlingsLabelInvFun {n : ℕ} (π : Perm (Fin n)) (r : ℕ)
    (c : Fin (n + 1)) : Fin (n + 1) :=
  Fin.foldl (n + 1) (fun acc i ↦ if rawlingsLabelFun π r i = c then i else acc) 0

private lemma foldl_find_prefix {k : ℕ} (f : Fin k → Fin k) (c p init : Fin k)
    (hp : f p = c) (huniq : ∀ i : Fin k, f i = c → i = p) :
    ∀ (m : ℕ) (hm : m ≤ k),
      Fin.foldl m (fun acc (i : Fin m) ↦
        if f (Fin.castLE hm i) = c then Fin.castLE hm i else acc) init =
        if (p : ℕ) < m then p else init := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp [Fin.foldl_zero]
  | succ m ih =>
    intro hm
    rw [Fin.foldl_succ_last]
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hprev := ih hm'
    have hcast :
        Fin.foldl m (fun acc (x : Fin m) ↦
          if f (Fin.castLE hm x.castSucc) = c then Fin.castLE hm x.castSucc else acc) init =
          Fin.foldl m (fun acc (i : Fin m) ↦
            if f (Fin.castLE hm' i) = c then Fin.castLE hm' i else acc) init := rfl
    rw [hcast, hprev]
    by_cases hpm : (p : ℕ) = m
    · have hEq : Fin.castLE hm (Fin.last m) = p := Fin.ext hpm.symm
      simp only [hEq, hp, ↓reduceIte, hpm, Nat.lt_succ_self]
    · have hne : Fin.castLE hm (Fin.last m) ≠ p := fun heq ↦
        hpm (congrArg Fin.val heq).symm
      have hfne : f (Fin.castLE hm (Fin.last m)) ≠ c := fun hc ↦ hne (huniq _ hc)
      have hlt_iff : (p : ℕ) < m ↔ (p : ℕ) < m + 1 := by omega
      simp only [hfne, ↓reduceIte, hlt_iff]

private lemma foldl_find_eq {k : ℕ} (f : Fin k → Fin k) (hinj : Function.Injective f)
    (c p init : Fin k) (hp : f p = c) :
    Fin.foldl k (fun acc i ↦ if f i = c then i else acc) init = p := by
  have h := foldl_find_prefix f c p init hp (fun i hi ↦ hinj (hi.trans hp.symm)) k le_rfl
  simpa [p.isLt] using h

/-- Rawlings's slot labeling permutation `rawlingsLabel π r : Perm (Fin (n + 1))`: sends
`Fin.last n ↦ 0`, special slots `j.castSucc` (`π j ∈ rawlingsSpecialVals π r`) right-to-left
onto `{1, ..., |S_r(π)|}`, and non-special slots left-to-right onto
`{|S_r(π)| + 1, ..., n}`. -/
def rawlingsLabel {n : ℕ} (π : Perm (Fin n)) (r : ℕ) : Perm (Fin (n + 1)) where
  toFun := rawlingsLabelFun π r
  invFun := rawlingsLabelInvFun π r
  left_inv p := by
    exact foldl_find_eq (rawlingsLabelFun π r) (rawlingsLabelFun_injective π r)
      (rawlingsLabelFun π r p) p 0 rfl
  right_inv c := by
    have hsurj : Function.Surjective (rawlingsLabelFun π r) :=
      (Finite.injective_iff_bijective.mp (rawlingsLabelFun_injective π r)).2
    obtain ⟨p, hp⟩ := hsurj c
    rw [rawlingsLabelInvFun, foldl_find_eq (rawlingsLabelFun π r)
      (rawlingsLabelFun_injective π r) c p 0 hp, hp]

/-- Evaluating `rawlingsLabel π r` at the final slot `Fin.last n` gives `0`. -/
@[simp, grind =]
theorem rawlingsLabel_apply_last {n : ℕ} (π : Perm (Fin n)) (r : ℕ) :
    rawlingsLabel π r (Fin.last n) = 0 := by
  change rawlingsLabelFun π r (Fin.last n) = 0
  simp only [rawlingsLabelFun, Fin.lastCases_last]

/-- Evaluating `rawlingsLabel π r` at a special slot `j.castSucc` counts `1` plus the number of
special slots strictly to the right of `j`. -/
theorem rawlingsLabel_apply_castSucc_mem {n : ℕ} (π : Perm (Fin n)) (r : ℕ) {j : Fin n}
    (hj : π j ∈ rawlingsSpecialVals π r) :
    (rawlingsLabel π r j.castSucc : ℕ) =
      1 + (Finset.univ.filter fun k : Fin n ↦ j < k ∧ π k ∈ rawlingsSpecialVals π r).card := by
  change (rawlingsLabelFun π r j.castSucc : ℕ) = _
  simp only [rawlingsLabelFun, Fin.lastCases_castSucc, hj, ↓reduceDIte]

/-- Evaluating `rawlingsLabel π r` at a non-special slot `j.castSucc` gives
`(rawlingsSpecialVals π r).card + 1` plus the number of non-special slots strictly to the left
of `j`. -/
theorem rawlingsLabel_apply_castSucc_notMem {n : ℕ} (π : Perm (Fin n)) (r : ℕ) {j : Fin n}
    (hj : π j ∉ rawlingsSpecialVals π r) :
    (rawlingsLabel π r j.castSucc : ℕ) =
      (rawlingsSpecialVals π r).card + 1 +
        (Finset.univ.filter fun k : Fin n ↦ k < j ∧ π k ∉ rawlingsSpecialVals π r).card := by
  change (rawlingsLabelFun π r j.castSucc : ℕ) = _
  simp only [rawlingsLabelFun, Fin.lastCases_castSucc, hj, ↓reduceDIte]

/-- The inverse of `rawlingsLabel π r` sends `0` to `Fin.last n`. -/
@[simp, grind =]
theorem rawlingsLabel_symm_zero {n : ℕ} (π : Perm (Fin n)) (r : ℕ) :
    (rawlingsLabel π r).symm 0 = Fin.last n :=
  (rawlingsLabel π r).injective (by simp)

/-- The inverse of `rawlingsLabel π r` sends `c` to `Fin.last n` iff `c = 0`. -/
@[simp, grind =]
theorem rawlingsLabel_symm_eq_last_iff {n : ℕ} (π : Perm (Fin n)) (r : ℕ) (c : Fin (n + 1)) :
    (rawlingsLabel π r).symm c = Fin.last n ↔ c = 0 :=
  (rawlingsLabel π r).symm_apply_eq.trans (by simp)

/-- On `Fin 0`, `rawlingsLabel π r` is the identity permutation on `Fin 1`. -/
@[simp, grind =]
theorem rawlingsLabel_fin_zero (π : Perm (Fin 0)) (r : ℕ) :
    rawlingsLabel π r = 1 :=
  Equiv.ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- A slot `p : Fin (n + 1)` receives label `≤ (rawlingsSpecialVals π r).card` iff `p` is either
`Fin.last n` or a special slot `j.castSucc`. -/
theorem rawlingsLabel_val_le_iff {n r : ℕ} (π : Perm (Fin n)) (p : Fin (n + 1)) :
    (rawlingsLabel π r p : ℕ) ≤ (rawlingsSpecialVals π r).card ↔
      p = Fin.last n ∨ ∃ j : Fin n, p = j.castSucc ∧ π j ∈ rawlingsSpecialVals π r := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) p
  · simp
  · simp only [Fin.castSucc_ne_last, Fin.castSucc_inj, false_or]
    have hex : (∃ j' : Fin n, j = j' ∧ π j' ∈ rawlingsSpecialVals π r) ↔
        π j ∈ rawlingsSpecialVals π r :=
      ⟨fun ⟨j', hj', hmem⟩ ↦ hj' ▸ hmem, fun hmem ↦ ⟨j, rfl, hmem⟩⟩
    rw [hex]
    by_cases hj : π j ∈ rawlingsSpecialVals π r
    · rw [rawlingsLabel_apply_castSucc_mem π r hj]
      exact ⟨fun _ ↦ hj, fun _ ↦ card_filter_lt_special_le π r hj⟩
    · rw [rawlingsLabel_apply_castSucc_notMem π r hj]
      exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hj⟩

/-- Threshold characterization for `(rawlingsLabel π r).symm c`: `c.val ≤ π.rDescentCount r +
(r - 1)` iff `(rawlingsLabel π r).symm c` is either `Fin.last n` or a special slot. -/
theorem rawlingsLabel_symm_threshold_iff {n r : ℕ} (π : Perm (Fin n)) (c : Fin (n + 1)) :
    (c : ℕ) ≤ π.rDescentCount r + (r - 1) ↔
      (rawlingsLabel π r).symm c = Fin.last n ∨
        ∃ j : Fin n, (rawlingsLabel π r).symm c = j.castSucc ∧ π j ∈ rawlingsSpecialVals π r := by
  rw [← rawlingsLabel_val_le_iff π ((rawlingsLabel π r).symm c),
    (rawlingsLabel π r).apply_symm_apply c]
  rcases le_or_gt r (n + 1) with hr | hr
  · rw [card_rawlingsSpecialVals_eq π hr]
  · have hc_le : (c : ℕ) ≤ n := Nat.lt_succ_iff.mp c.isLt
    have hcard : (rawlingsSpecialVals π r).card = n := by
      rw [rawlingsSpecialVals_eq_univ_of_le π (by omega), Finset.card_univ, Fintype.card_fin]
    have hc1 : (c : ℕ) ≤ π.rDescentCount r + (r - 1) := by omega
    have hc2 : (c : ℕ) ≤ (rawlingsSpecialVals π r).card := by omega
    simp [hc1, hc2]

end RawlingsLabel

/-! ### Rawlings insertion bijection and step laws -/

section RawlingsInsert

private def extPerm {n : ℕ} (τ : Perm (Fin (n + 1))) : Perm (Fin n) :=
  let p := τ.symm (Fin.last n)
  { toFun := fun j ↦
      ⟨(τ (p.succAbove j) : ℕ), Fin.val_lt_last fun h ↦
        Fin.succAbove_ne p j (τ.injective (h.trans (τ.apply_symm_apply (Fin.last n)).symm))⟩
    invFun := fun k ↦
      let i := τ.symm k.castSucc
      have hi : i ≠ p := fun h ↦
        (Fin.castSucc_ne_last k) (by simpa [i, p] using congrArg τ h)
      if h : i < p then ⟨i.val, lt_of_lt_of_le h (Fin.le_last p)⟩
      else ⟨i.val - 1, by
        have hlt : p < i := lt_of_le_of_ne (not_lt.mp h) hi.symm
        have hi_le : i.val ≤ n := Fin.is_le i
        omega⟩
    left_inv := fun j ↦ by
      have hk :
          (⟨(τ (p.succAbove j) : ℕ), Fin.val_lt_last fun h ↦
              Fin.succAbove_ne p j
                (τ.injective (h.trans (τ.apply_symm_apply (Fin.last n)).symm))⟩ :
            Fin n).castSucc = τ (p.succAbove j) :=
        Fin.ext rfl
      dsimp only
      simp only [hk, Equiv.symm_apply_apply]
      apply Fin.ext
      split_ifs with hlt
      · have hjlt : j.castSucc < p := by
          by_contra hge
          rw [Fin.succAbove_of_le_castSucc p j (not_lt.mp hge)] at hlt
          exact (not_lt.mpr (not_lt.mp hge)) (lt_trans Fin.castSucc_lt_succ hlt)
        have hsa : p.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt p j hjlt
        change (p.succAbove j : ℕ) = (j : ℕ)
        rw [hsa, Fin.val_castSucc]
      · have hjge : p ≤ j.castSucc := by
          by_contra hlt'
          rw [Fin.succAbove_of_castSucc_lt p j (not_le.mp hlt')] at hlt
          exact hlt (not_le.mp hlt')
        have hsa : p.succAbove j = j.succ := Fin.succAbove_of_le_castSucc p j hjge
        change (p.succAbove j : ℕ) - 1 = (j : ℕ)
        rw [hsa, Fin.val_succ, Nat.add_sub_cancel]
    right_inv := fun k ↦ by
      dsimp only
      set i := τ.symm k.castSucc
      have hi : i ≠ p := fun h ↦
        (Fin.castSucc_ne_last k) (by simpa [i, p] using congrArg τ h)
      apply Fin.ext
      dsimp only
      split_ifs with hlt
      · have hcast : (⟨i.val, lt_of_lt_of_le hlt (Fin.le_last p)⟩ : Fin n).castSucc = i :=
          Fin.ext rfl
        have hsa : p.succAbove ⟨i.val, lt_of_lt_of_le hlt (Fin.le_last p)⟩ = i := by
          rw [Fin.succAbove_of_castSucc_lt p _ (by simpa [hcast] using hlt), hcast]
        rw [hsa]
        simp [i]
      · have hpi : p < i := lt_of_le_of_ne (not_lt.mp hlt) hi.symm
        have hpi_val : p.val < i.val := Fin.lt_def.mp hpi
        have hi_le : i.val ≤ n := Fin.is_le i
        have hp_le : p ≤ (⟨i.val - 1, by omega⟩ : Fin n).castSucc := by
          rw [Fin.le_def, Fin.val_castSucc]
          dsimp only
          omega
        have hsa : p.succAbove ⟨i.val - 1, by omega⟩ = i := by
          rw [Fin.succAbove_of_le_castSucc p _ hp_le]
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        rw [hsa]
        simp [i] }

private lemma extPerm_apply_castSucc {n : ℕ} (τ : Perm (Fin (n + 1))) (j : Fin n) :
    (extPerm τ j).castSucc = τ ((τ.symm (Fin.last n)).succAbove j) :=
  Fin.ext rfl

private lemma extPerm_insertMaxPerm {n : ℕ} (p : Fin (n + 1)) (π : Perm (Fin n)) :
    extPerm (insertMaxPerm p π) = π := by
  ext j
  simp only [extPerm, Equiv.coe_fn_mk, insertMaxPerm_symm_last,
    insertMaxPerm_apply_succAbove, Fin.val_castSucc]

private lemma insertMaxPerm_extPerm {n : ℕ} (τ : Perm (Fin (n + 1))) :
    insertMaxPerm (τ.symm (Fin.last n)) (extPerm τ) = τ := by
  ext q
  refine Fin.succAboveCases (τ.symm (Fin.last n)) ?_ (fun j ↦ ?_) q
  · simp
  · rw [insertMaxPerm_apply_succAbove, extPerm_apply_castSucc]

/-- Rawlings's canonical insertion bijection
`Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1))`: inserts `Fin.last n` into `π` at slot
`(rawlingsLabel π r).symm c`, with computable extraction inverse. -/
def rawlingsInsert (n r : ℕ) : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)) where
  toFun x := insertMaxPerm ((rawlingsLabel x.1 r).symm x.2) x.1
  invFun τ := (extPerm τ, rawlingsLabel (extPerm τ) r (τ.symm (Fin.last n)))
  left_inv x := by
    rcases x with ⟨π, c⟩
    dsimp only
    rw [extPerm_insertMaxPerm, insertMaxPerm_symm_last, Equiv.apply_symm_apply]
  right_inv τ := by
    dsimp only
    rw [Equiv.symm_apply_apply, insertMaxPerm_extPerm]

/-- Definitional expansion of `rawlingsInsert n r (π, c)` in terms of `insertMaxPerm` and
`rawlingsLabel`. -/
theorem rawlingsInsert_eq_insertMaxPerm {n r : ℕ} (π : Perm (Fin n)) (c : Fin (n + 1)) :
    rawlingsInsert n r (π, c) = insertMaxPerm ((rawlingsLabel π r).symm c) π := by
  rfl

/-- Evaluating `rawlingsInsert n r (π, c)` at the insertion slot `(rawlingsLabel π r).symm c`
yields `Fin.last n`. -/
@[simp, grind =]
theorem rawlingsInsert_apply_symm_label {n r : ℕ} (π : Perm (Fin n)) (c : Fin (n + 1)) :
    rawlingsInsert n r (π, c) ((rawlingsLabel π r).symm c) = Fin.last n := by
  rw [rawlingsInsert_eq_insertMaxPerm, insertMaxPerm_apply_self]

/-- Evaluating `rawlingsInsert n r (π, c)` away from `(rawlingsLabel π r).symm c` yields
`(π j).castSucc`. -/
@[simp, grind =]
theorem rawlingsInsert_apply_succAbove_symm_label {n r : ℕ} (π : Perm (Fin n))
    (c : Fin (n + 1)) (j : Fin n) :
    rawlingsInsert n r (π, c) (((rawlingsLabel π r).symm c).succAbove j) = (π j).castSucc := by
  rw [rawlingsInsert_eq_insertMaxPerm, insertMaxPerm_apply_succAbove]

/-- Evaluating `rawlingsInsert n r (π, 0)` at `Fin.last n` yields `Fin.last n`. -/
@[simp, grind =]
theorem rawlingsInsert_zero_apply_last {n r : ℕ} (π : Perm (Fin n)) :
    rawlingsInsert n r (π, 0) (Fin.last n) = Fin.last n := by
  rw [rawlingsInsert_eq_insertMaxPerm, rawlingsLabel_symm_zero, insertMaxPerm_apply_self]

/-- Evaluating `rawlingsInsert n r (π, 0)` at `j.castSucc` yields `(π j).castSucc`. -/
@[simp, grind =]
theorem rawlingsInsert_zero_apply_castSucc {n r : ℕ} (π : Perm (Fin n)) (j : Fin n) :
    rawlingsInsert n r (π, 0) j.castSucc = (π j).castSucc := by
  rw [rawlingsInsert_eq_insertMaxPerm, rawlingsLabel_symm_zero, insertMaxPerm_last_apply_castSucc]

/-- The second coordinate of `(rawlingsInsert n r).symm τ` is `rawlingsLabel π' r (τ.symm
(Fin.last n))` where `π' = ((rawlingsInsert n r).symm τ).1`. -/
theorem rawlingsInsert_symm_snd {n r : ℕ} (τ : Perm (Fin (n + 1))) :
    ((rawlingsInsert n r).symm τ).2 =
      rawlingsLabel ((rawlingsInsert n r).symm τ).1 r (τ.symm (Fin.last n)) := by
  rfl

/-- Exact step update for `rDescentCount r` under `rawlingsInsert` for `1 ≤ r`. -/
theorem rDescentCount_rawlingsInsert {n r : ℕ} (hr : 1 ≤ r) (π : Perm (Fin n))
    (c : Fin (n + 1)) :
    (rawlingsInsert n r (π, c)).rDescentCount r =
      if c.val ≤ π.rDescentCount r + (r - 1) then π.rDescentCount r
      else π.rDescentCount r + 1 := by
  rw [rawlingsInsert_eq_insertMaxPerm]
  rcases n with _ | m
  · have hc0 : c = 0 := Subsingleton.elim (α := Fin 1) c 0
    subst hc0
    simp [rDescentCount_eq_zero_of_le _ hr]
  · by_cases hc : c.val ≤ π.rDescentCount r + (r - 1)
    · have hp : π.IsActiveInsertPos r ((rawlingsLabel π r).symm c) :=
        (isActiveInsertPos_iff_mem_rawlingsSpecialVals π r _).mpr
          ((rawlingsLabel_symm_threshold_iff π c).mp hc)
      simp only [hc, ↓reduceIte]
      exact rDescentCount_insertMaxPerm_of_isActiveInsertPos π hp
    · have hp : ¬ π.IsActiveInsertPos r ((rawlingsLabel π r).symm c) := by
        rw [isActiveInsertPos_iff_mem_rawlingsSpecialVals, ← rawlingsLabel_symm_threshold_iff]
        exact hc
      simp only [hc, ↓reduceIte]
      exact rDescentCount_insertMaxPerm_of_not_isActiveInsertPos π hp

private lemma rawlingsLabel_zero_eq_one {n : ℕ} (π : Perm (Fin n)) :
    rawlingsLabel π 0 = rawlingsLabel π 1 := by
  ext p
  refine Fin.lastCases ?_ (fun j ↦ ?_) p
  · simp
  · by_cases hj : π j ∈ rawlingsSpecialVals π 0
    · have hj1 : π j ∈ rawlingsSpecialVals π 1 := by
        rwa [← rawlingsSpecialVals_zero_eq_one]
      rw [rawlingsLabel_apply_castSucc_mem π 0 hj, rawlingsLabel_apply_castSucc_mem π 1 hj1,
        rawlingsSpecialVals_zero_eq_one]
    · have hj1 : π j ∉ rawlingsSpecialVals π 1 := by
        rwa [← rawlingsSpecialVals_zero_eq_one]
      rw [rawlingsLabel_apply_castSucc_notMem π 0 hj, rawlingsLabel_apply_castSucc_notMem π 1 hj1,
        rawlingsSpecialVals_zero_eq_one]

private lemma rMajorIndex_zero_eq_one {n : ℕ} (σ : Perm (Fin n)) :
    σ.rMajorIndex 0 = σ.rMajorIndex 1 := by
  rw [rMajorIndex_def, rMajorIndex_def]
  have hdes : σ.rDescentSet 0 = σ.rDescentSet 1 := by
    ext i
    simp only [mem_rDescentSet_iff, isRDescentAt_iff, add_zero]
    constructor
    · rintro ⟨hi, hle⟩
      refine ⟨hi, ?_⟩
      have hne : σ ⟨(i : ℕ) + 1, hi⟩ ≠ σ i := by
        intro h
        have hval := congrArg Fin.val (σ.injective h)
        simp at hval
      have hlt : (σ ⟨(i : ℕ) + 1, hi⟩ : ℕ) < (σ i : ℕ) :=
        lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
      omega
    · rintro ⟨hi, hle⟩
      exact ⟨hi, by omega⟩
  have hinv0 : σ.rInversions 0 = ∅ := by
    ext ⟨i, j⟩
    simp only [mem_rInversions_iff, Fin.lt_def, add_zero, Finset.notMem_empty, iff_false, not_and]
    intro _ hji hlt
    omega
  rw [hdes, hinv0, rInversions_one, Finset.card_empty]

private lemma card_gt_isActiveInsertPos_eq_rawlingsLabel {m r : ℕ} (π : Perm (Fin (m + 1)))
    {p : Fin (m + 2)} (hp : π.IsActiveInsertPos r p) :
    (Finset.univ.filter fun q : Fin (m + 2) ↦ p < q ∧ π.IsActiveInsertPos r q).card =
      (rawlingsLabel π r p : ℕ) := by
  refine Fin.lastCases (fun _ ↦ ?_) (fun j hj ↦ ?_) p hp
  · have hempty : (Finset.univ.filter fun q : Fin (m + 2) ↦
        Fin.last (m + 1) < q ∧ π.IsActiveInsertPos r q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q _ hq
      exact (Fin.le_last q).not_gt hq.1
    rw [hempty, Finset.card_empty, rawlingsLabel_apply_last, Fin.val_zero]
  · have hj_mem : π j ∈ rawlingsSpecialVals π r := by
      rw [isActiveInsertPos_iff_mem_rawlingsSpecialVals] at hj
      simp only [Fin.castSucc_ne_last, Fin.castSucc_inj, false_or] at hj
      obtain ⟨j', hj', hmem⟩ := hj
      exact hj' ▸ hmem
    rw [rawlingsLabel_apply_castSucc_mem π r hj_mem]
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    have hlast : (if j.castSucc < Fin.last (m + 1) ∧ π.IsActiveInsertPos r (Fin.last (m + 1))
        then 1 else 0) = 1 := by
      simp [isActiveInsertPos_last, Fin.castSucc_lt_last]
    rw [hlast, add_comm]
    congr 1
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : (j.castSucc < k.castSucc ∧ π.IsActiveInsertPos r k.castSucc) ↔
        (j < k ∧ π k ∈ rawlingsSpecialVals π r) := by
      rw [isActiveInsertPos_iff_mem_rawlingsSpecialVals]
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, Fin.castSucc_inj, false_or]
      exact ⟨fun ⟨hjk, k', hk', hmem⟩ ↦ ⟨hjk, hk' ▸ hmem⟩,
        fun ⟨hjk, hmem⟩ ↦ ⟨hjk, k, rfl, hmem⟩⟩
    simp only [hiff]

private lemma card_lt_not_isActiveInsertPos_eq {m r : ℕ} (π : Perm (Fin (m + 1)))
    {j : Fin (m + 1)} :
    (Finset.univ.filter fun q : Fin (m + 2) ↦
        q < j.castSucc ∧ ¬ π.IsActiveInsertPos r q).card =
      (Finset.univ.filter fun k : Fin (m + 1) ↦ k < j ∧ π k ∉ rawlingsSpecialVals π r).card := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
  have hlast : (if Fin.last (m + 1) < j.castSucc ∧ ¬ π.IsActiveInsertPos r (Fin.last (m + 1))
      then 1 else 0) = 0 := by
    simp [isActiveInsertPos_last]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff : (k.castSucc < j.castSucc ∧ ¬ π.IsActiveInsertPos r k.castSucc) ↔
      (k < j ∧ π k ∉ rawlingsSpecialVals π r) := by
    rw [isActiveInsertPos_iff_mem_rawlingsSpecialVals]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, Fin.castSucc_inj, false_or]
    exact ⟨fun ⟨hkj, hnot⟩ ↦ ⟨hkj, fun hmem ↦ hnot ⟨k, rfl, hmem⟩⟩,
      fun ⟨hkj, hnot⟩ ↦ ⟨hkj, fun ⟨k', hk', hmem⟩ ↦ hnot (hk' ▸ hmem)⟩⟩
  simp only [hiff]

private lemma rMajorIndex_rawlingsInsert_of_pos {n r : ℕ} (hr : 1 ≤ r) (π : Perm (Fin n))
    (c : Fin (n + 1)) :
    (rawlingsInsert n r (π, c)).rMajorIndex r = π.rMajorIndex r + c.val := by
  rw [rawlingsInsert_eq_insertMaxPerm]
  rcases n with _ | m
  · have hc0 : c = 0 := Subsingleton.elim (α := Fin 1) c 0
    subst hc0
    have hσ : ∀ σ : Perm (Fin 1), σ = 1 := fun σ ↦ Subsingleton.elim (α := Perm (Fin 1)) σ 1
    simp [hσ]
  · rcases le_or_gt r (m + 1) with hrn | hnr
    · let p := (rawlingsLabel π r).symm c
      have hcp : (c : ℕ) = (rawlingsLabel π r p : ℕ) := by
        simp [p]
      by_cases hp : π.IsActiveInsertPos r p
      · rw [rMajorIndex_insertMaxPerm_of_isActiveInsertPos π hr hrn hp,
          card_gt_isActiveInsertPos_eq_rawlingsLabel π hp, ← hcp]
      · have hnot : p ≠ Fin.last (m + 1) := fun h ↦ hp (h ▸ isActiveInsertPos_last π r)
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hnot
        have hj_not : π j ∉ rawlingsSpecialVals π r := by
          intro hmem
          apply hp
          rw [isActiveInsertPos_iff_mem_rawlingsSpecialVals]
          exact Or.inr ⟨j, hj.symm, hmem⟩
        have hc_eq : (c : ℕ) = (rawlingsLabel π r j.castSucc : ℕ) := by
          rw [hj, hcp]
        have hr1 : π.rDescentCount r + r = (π.rDescentCount r + (r - 1)) + 1 := by omega
        rw [rMajorIndex_insertMaxPerm_of_not_isActiveInsertPos π hr hrn hp, ← hj,
          card_lt_not_isActiveInsertPos_eq, hr1,
          ← card_rawlingsSpecialVals_eq π (Nat.le_succ_of_le hrn), add_assoc,
          ← rawlingsLabel_apply_castSucc_notMem π r hj_not, ← hc_eq]
    · have huniv : rawlingsSpecialVals π r = Finset.univ :=
        rawlingsSpecialVals_eq_univ_of_le π hnr
      have hval (p : Fin (m + 2)) : (rawlingsLabel π r p : ℕ) = m + 1 - p.val := by
        refine Fin.lastCases ?_ (fun j ↦ ?_) p
        · simp
        · have hj : π j ∈ rawlingsSpecialVals π r := huniv ▸ Finset.mem_univ _
          rw [rawlingsLabel_apply_castSucc_mem π r hj]
          have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦
              j < k ∧ π k ∈ rawlingsSpecialVals π r) =
                Finset.univ.filter fun k : Fin (m + 1) ↦ j < k := by
            refine Finset.filter_congr fun k _ ↦ ?_
            simp [huniv]
          rw [hfilt]
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (m + 1)))) (fun k ↦ (k : ℕ) < j.val + 1)
          have hlt : (Finset.univ.filter fun k : Fin (m + 1) ↦ (k : ℕ) < j.val + 1).card =
              j.val + 1 := by
            rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.succ_le_of_lt j.isLt)]
          have hge : (Finset.univ.filter fun k : Fin (m + 1) ↦ ¬ (k : ℕ) < j.val + 1) =
              Finset.univ.filter fun k : Fin (m + 1) ↦ j < k := by
            refine Finset.filter_congr fun k _ ↦ ?_
            rw [not_lt, Nat.succ_le_iff, Fin.lt_def]
          rw [hge, hlt, Finset.card_univ, Fintype.card_fin] at hadd
          rw [Fin.val_castSucc]
          omega
      have hc_eq : m + 1 - ((rawlingsLabel π r).symm c).val = (c : ℕ) := by
        simpa using (hval ((rawlingsLabel π r).symm c)).symm
      rw [rMajorIndex_eq_card_inversionsSet_of_le _ hnr,
        rMajorIndex_eq_card_inversionsSet_of_le _ (Nat.le_of_lt hnr),
        card_inversionsSet_insertMaxPerm, hc_eq]

/-- Exact step update for `rMajorIndex r` under `rawlingsInsert`: for all `n, r : ℕ`,
`(rawlingsInsert n r (π, c)).rMajorIndex r = π.rMajorIndex r + c.val`. -/
theorem rMajorIndex_rawlingsInsert {n r : ℕ} (π : Perm (Fin n)) (c : Fin (n + 1)) :
    (rawlingsInsert n r (π, c)).rMajorIndex r = π.rMajorIndex r + c.val := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [rMajorIndex_zero_eq_one, rMajorIndex_zero_eq_one,
      rawlingsInsert_eq_insertMaxPerm, rawlingsLabel_zero_eq_one,
      ← rawlingsInsert_eq_insertMaxPerm]
    exact rMajorIndex_rawlingsInsert_of_pos le_rfl π c
  · exact rMajorIndex_rawlingsInsert_of_pos hr π c

end RawlingsInsert

/-! ### Non-vacuity and concrete computational witnesses -/

section Witnesses

/-- Concrete computational witnesses on `Fin 3` at `r = 2` checking `rawlingsSpecialVals`,
`rawlingsLabel`, `rawlingsInsert`, `rawlingsInsert.symm`, `rDescentCount`, and `rMajorIndex`. -/
theorem rawlingsInsert_witness_fin3 :
    let π : Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
    rawlingsSpecialVals π 2 = {0, 2} ∧
      rawlingsLabel π 2 0 = 2 ∧
      rawlingsLabel π 2 1 = 1 ∧
      rawlingsLabel π 2 2 = 3 ∧
      rawlingsLabel π 2 3 = 0 ∧
      rawlingsInsert 3 2 (π, 1) = insertMaxPerm 1 π ∧
      rawlingsInsert 3 2 (π, 3) = insertMaxPerm 2 π ∧
      (rawlingsInsert 3 2).symm (rawlingsInsert 3 2 (π, 1)) = (π, 1) ∧
      (rawlingsInsert 3 2 (π, 1)).rDescentCount 2 = π.rDescentCount 2 ∧
      (rawlingsInsert 3 2 (π, 1)).rMajorIndex 2 = π.rMajorIndex 2 + 1 ∧
      (rawlingsInsert 3 2 (π, 3)).rDescentCount 2 = π.rDescentCount 2 + 1 ∧
      (rawlingsInsert 3 2 (π, 3)).rMajorIndex 2 = π.rMajorIndex 2 + 3 := by
  dsimp only
  simp only [rMajorIndex_def, rInversions_eq_filter]
  decide

/-- Concrete computational witnesses on `Fin 4` at `r = 2` checking `rawlingsSpecialVals`,
`rawlingsLabel`, `rawlingsInsert`, `rawlingsInsert.symm`, `rDescentCount`, and `rMajorIndex`. -/
theorem rawlingsInsert_witness_fin4 :
    let τ : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    rawlingsSpecialVals τ 2 = {0, 3} ∧
      rawlingsLabel τ 2 0 = 3 ∧
      rawlingsLabel τ 2 1 = 2 ∧
      rawlingsLabel τ 2 2 = 1 ∧
      rawlingsLabel τ 2 3 = 4 ∧
      rawlingsLabel τ 2 4 = 0 ∧
      rawlingsInsert 4 2 (τ, 2) = insertMaxPerm 1 τ ∧
      rawlingsInsert 4 2 (τ, 4) = insertMaxPerm 3 τ ∧
      (rawlingsInsert 4 2).symm (rawlingsInsert 4 2 (τ, 2)) = (τ, 2) ∧
      (rawlingsInsert 4 2).symm (rawlingsInsert 4 2 (τ, 4)) = (τ, 4) ∧
      (rawlingsInsert 4 2 (τ, 2)).rDescentCount 2 = τ.rDescentCount 2 ∧
      (rawlingsInsert 4 2 (τ, 2)).rMajorIndex 2 = τ.rMajorIndex 2 + 2 ∧
      (rawlingsInsert 4 2 (τ, 4)).rDescentCount 2 = τ.rDescentCount 2 + 1 ∧
      (rawlingsInsert 4 2 (τ, 4)).rMajorIndex 2 = τ.rMajorIndex 2 + 4 := by
  dsimp only
  simp only [rMajorIndex_def, rInversions_eq_filter]
  decide

end Witnesses

end Equiv.Perm
