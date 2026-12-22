module

public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix

import PaperLib.LinearAlgebra.QuadraticForm.IntercalateCosetDecomposition
import PaperLib.LinearAlgebra.QuadraticForm.DyadicSigningObstruction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Yiu's `[10, 10, 16]_ℤ` Intercalate Matrix Uniqueness Theorem

P. Y. H. Yiu (1987) proved that `10 *ℤ 10 = 16` and classified all consistently signed `10 × 10`
intercalate matrices with at most `16` colors: up to row permutation, column permutation, and
injective color relabeling, every such matrix is isotopic to `Matrix.yiuIntercalateMatrix`. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.nonSignableTenMatrix`: a `10 × 10` intercalate matrix with `16` colors that
  admits no consistent signing, demonstrating sharpness of `Matrix.IsConsistentlySigned`.
* `PaperLib.Matrix.twentyFiveColorTenMatrix`, `PaperLib.Matrix.twentyFiveColorTenSign`: a
  consistently signed `10 × 10` intercalate matrix with `25` colors, demonstrating sharpness of
  `colorCount ≤ 16`.

## Main results

* `PaperLib.Matrix.yiu_intercalate_ten_sixteen_unique`: Yiu's 1987 uniqueness theorem for
  consistently signed `10 × 10` intercalate matrices with `colorCount ≤ 16`.
* `PaperLib.Matrix.colorCount_eq_sixteen_of_isConsistentlySigned`: any consistently signed `10 × 10`
  intercalate matrix with `colorCount ≤ 16` has `colorCount = 16`.
* `PaperLib.Matrix.not_exists_isConsistentlySigned_ten_lt_sixteen`: every consistently signed
  `10 × 10` intercalate matrix has `16 ≤ colorCount`.
* `PaperLib.Matrix.yiuIntercalateMatrix_self_unique`,
  `PaperLib.Matrix.quaternion_intercalate_four_four_unique`: base-case uniqueness theorems
  (`10 × 10` self-isotopy and `4 × 4` with `≤ 4` colors).
* `PaperLib.Matrix.not_isConsistentlySigned_nonSignableTenMatrix`,
  `PaperLib.Matrix.not_isotopic_nonSignableTenMatrix`: sharpness of consistent signability.
* `PaperLib.Matrix.isConsistentlySigned_twentyFiveColorTenMatrix`,
  `PaperLib.Matrix.not_isotopic_twentyFiveColorTenMatrix`: sharpness of the `16`-color bound.

## References

* P. Y. H. Yiu, *Sums of squares formulae with integer coefficients*, Can. Math. Bull. **30**
  (1987), 318–324. doi:10.4153/cmb-1987-045-6
* D. B. Shapiro, *Compositions of Quadratic Forms*, de Gruyter Expositions in Mathematics **33**,
  Walter de Gruyter, 2000. doi:10.1515/9783110824834
* Jun Zhu, *On a Conjecture of D. B. Shapiro*, arXiv:2606.10391 (2026) (source licensed under
  CC0 1.0).
-/

public section

open Matrix

namespace PaperLib.Matrix

/-! ### Yiu's `[10, 10, 16]_ℤ` uniqueness theorem and corollaries -/

section Uniqueness

/-- **Yiu's `[10, 10, 16]_ℤ` Uniqueness Theorem** (P. Y. H. Yiu, *Sums of squares formulae with
integer coefficients*, Can. Math. Bull. **30** (1987), 318–324): every consistently signed
`10 × 10` intercalate matrix with at most `16` colors is isotopic to
`Matrix.yiuIntercalateMatrix` via row and column permutations and an injective color map. -/
theorem yiu_intercalate_ten_sixteen_unique {γ : Type*} [DecidableEq γ]
    (M : Matrix (Fin 10) (Fin 10) γ) (ε : Fin 10 → Fin 10 → ℤ)
    (hI : M.IsIntercalate) (hε : M.IsConsistentlySigned ε) (hc : M.colorCount ≤ 16) :
    ∃ (p q : Equiv.Perm (Fin 10)) (π : Fin 16 → γ),
      Function.Injective π ∧ ∀ i j, M i j = π (yiuIntercalateMatrix (p i) (q j)) := by
  obtain ⟨u, v, π₀, hu, hv, hπ₀, hM⟩ := exists_dyadicIntercalateMatrix_ten_sixteen M hI hc
  have hε_dyad : (dyadicIntercalateMatrix (n := 4) u v).IsConsistentlySigned ε :=
    ⟨hε.1, fun _ _ _ _ hi hj h ↦
      hε.rect_neg_one hi hj ((hM _ _).trans (congrArg π₀ h) |>.trans (hM _ _).symm)⟩
  obtain ⟨p, q, σ, hdyad⟩ :=
    dyadicIntercalateMatrix_ten_sixteen_unique_of_isConsistentlySigned hu hv hε_dyad
  exact ⟨p, q, π₀ ∘ σ, hπ₀.comp σ.injective,
    fun i j ↦ (hM i j).trans (congrArg π₀ (hdyad i j))⟩

/-- Every consistently signed `10 × 10` intercalate matrix with `colorCount ≤ 16` uses all `16`
colors. -/
theorem colorCount_eq_sixteen_of_isConsistentlySigned {γ : Type*} [DecidableEq γ]
    {M : Matrix (Fin 10) (Fin 10) γ} {ε : Fin 10 → Fin 10 → ℤ}
    (hI : M.IsIntercalate) (hε : M.IsConsistentlySigned ε) (hc : M.colorCount ≤ 16) :
    M.colorCount = 16 := by
  obtain ⟨p, q, π, hπ, hM⟩ := yiu_intercalate_ten_sixteen_unique M ε hI hε hc
  have hM_eq : M = (yiuIntercalateMatrix.submatrix p q).map π := by
    ext i j
    exact hM i j
  have hsub :
      yiuIntercalateMatrix = (yiuIntercalateMatrix.submatrix p q).submatrix p.symm q.symm := by
    ext i j
    simp
  have hle1 :
      yiuIntercalateMatrix.colorCount ≤ (yiuIntercalateMatrix.submatrix p q).colorCount := by
    conv_lhs => rw [hsub]
    exact colorCount_submatrix_le _ _ _
  have hle2 : (yiuIntercalateMatrix.submatrix p q).colorCount ≤ yiuIntercalateMatrix.colorCount :=
    colorCount_submatrix_le _ _ _
  have hyiu : yiuIntercalateMatrix.colorCount = 16 := colorCount_yiuIntercalateMatrix
  rw [hM_eq, colorCount_map_of_injective _ hπ]
  omega

/-- Every consistently signed `10 × 10` intercalate matrix has at least `16` colors
(`10 *ℤ 10 ≥ 16`). -/
theorem not_exists_isConsistentlySigned_ten_lt_sixteen {γ : Type*} [DecidableEq γ]
    {M : Matrix (Fin 10) (Fin 10) γ} {ε : Fin 10 → Fin 10 → ℤ}
    (hI : M.IsIntercalate) (hε : M.IsConsistentlySigned ε) :
    16 ≤ M.colorCount := by
  by_contra hlt
  have hc : M.colorCount ≤ 16 := by omega
  have heq := colorCount_eq_sixteen_of_isConsistentlySigned hI hε hc
  omega

end Uniqueness

/-! ### Base cases under standard Lean axioms -/

section BaseCases

/-- Tautological base case: `Matrix.yiuIntercalateMatrix` satisfies the conclusion of
`yiu_intercalate_ten_sixteen_unique` via identity permutations and the identity color map. -/
theorem yiuIntercalateMatrix_self_unique :
    ∃ (p q : Equiv.Perm (Fin 10)) (π : Fin 16 → Fin 16),
      Function.Injective π ∧
        ∀ i j, yiuIntercalateMatrix i j = π (yiuIntercalateMatrix (p i) (q j)) :=
  ⟨Equiv.refl _, Equiv.refl _, id, Function.injective_id, fun _ _ ↦ rfl⟩

/-- `4 × 4` base case under standard Lean axioms: every `4 × 4` intercalate matrix with at most `4`
colors is isotopic to `Matrix.quaternionIntercalateMatrix` (even without assuming a consistent
signing, because the Klein four-group is the unique intercalate `4 × 4` Latin square). -/
theorem quaternion_intercalate_four_four_unique {γ : Type*} [DecidableEq γ]
    (M : Matrix (Fin 4) (Fin 4) γ) (hI : M.IsIntercalate) (hc : M.colorCount ≤ 4) :
    ∃ (p q : Equiv.Perm (Fin 4)) (π : Fin 4 → γ),
      Function.Injective π ∧ ∀ i j, M i j = π (quaternionIntercalateMatrix (p i) (q j)) := by
  let π : Fin 4 → γ := M 0
  have hπ : Function.Injective π := hI.inj_row 0
  have himg_row0 : Finset.univ.image (M 0) =
      Finset.univ.image (fun ij : Fin 4 × Fin 4 ↦ M ij.1 ij.2) := by
    refine Finset.eq_of_subset_of_card_le (fun c hc' ↦ ?_) ?_
    · rcases Finset.mem_image.mp hc' with ⟨j, _, rfl⟩
      exact Finset.mem_image.mpr ⟨(0, j), Finset.mem_univ _, rfl⟩
    · rw [Finset.card_image_of_injective _ hπ, Finset.card_univ, Fintype.card_fin]
      exact hc
  have hmem_row0 : ∀ i j, ∃ k : Fin 4, M i j = π k := by
    intro i j
    have hm : M i j ∈ Finset.univ.image (M 0) := by
      rw [himg_row0]
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
    exact ⟨k, hk.symm⟩
  let N : Matrix (Fin 4) (Fin 4) (Fin 4) := Matrix.of fun i j ↦ (hmem_row0 i j).choose
  have hN_eq : ∀ i j, π (N i j) = M i j := fun i j ↦ ((hmem_row0 i j).choose_spec).symm
  have hNI : N.IsIntercalate := by
    rw [← isIntercalate_map_iff hπ]
    have hmap : N.map π = M := by ext i j; exact hN_eq i j
    rwa [hmap]
  have hN_row0 : ∀ j, N 0 j = j := fun j ↦ hπ ((hN_eq 0 j).trans rfl)
  let p : Fin 4 → Fin 4 := fun i ↦ N i 0
  have hp_inj : Function.Injective p := hNI.inj_col 0
  let pPerm : Equiv.Perm (Fin 4) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj)
  have hp_zero : pPerm 0 = 0 := hN_row0 0
  let A : Matrix (Fin 4) (Fin 4) (Fin 4) := N.submatrix pPerm.symm id
  have hAI : A.IsIntercalate := hNI.submatrix pPerm.symm.injective Function.injective_id
  have hA_row0 : ∀ j, A 0 j = j := by
    intro j
    have hp0 : pPerm.symm 0 = 0 := pPerm.injective (by simp [hp_zero])
    change N (pPerm.symm 0) j = j
    rw [hp0, hN_row0]
  have hA_col0 : ∀ i, A i 0 = i := by
    intro i
    change pPerm (pPerm.symm i) = i
    exact pPerm.apply_symm_apply i
  have hA_diag : ∀ i, A i i = 0 := by
    intro i
    have h1 : A i 0 = A 0 i := by rw [hA_col0, hA_row0]
    have h2 := hAI.intercalate h1
    rwa [hA_row0 0] at h2
  have h00 : A 0 0 = 0 := hA_row0 0
  have h01 : A 0 1 = 1 := hA_row0 1
  have h02 : A 0 2 = 2 := hA_row0 2
  have h03 : A 0 3 = 3 := hA_row0 3
  have h10 : A 1 0 = 1 := hA_col0 1
  have h20 : A 2 0 = 2 := hA_col0 2
  have h30 : A 3 0 = 3 := hA_col0 3
  have h11 : A 1 1 = 0 := hA_diag 1
  have h22 : A 2 2 = 0 := hA_diag 2
  have h33 : A 3 3 = 0 := hA_diag 3
  have only4 : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x ≠ 2 → x = 3 := by decide
  have only4_2 : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x ≠ 3 → x = 2 := by decide
  have only4_1 : ∀ x : Fin 4, x ≠ 0 → x ≠ 2 → x ≠ 3 → x = 1 := by decide
  have h12 : A 1 2 = 3 := only4 (A 1 2)
    (fun h ↦ absurd (hAI.inj_row 1 (h.trans h11.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_row 1 (h.trans h10.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_col 2 (h.trans h02.symm)) (by decide))
  have h13 : A 1 3 = 2 := only4_2 (A 1 3)
    (fun h ↦ absurd (hAI.inj_row 1 (h.trans h11.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_row 1 (h.trans h10.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_row 1 (h.trans h12.symm)) (by decide))
  have h21 : A 2 1 = 3 := only4 (A 2 1)
    (fun h ↦ absurd (hAI.inj_row 2 (h.trans h22.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_col 1 (h.trans h01.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_row 2 (h.trans h20.symm)) (by decide))
  have h23 : A 2 3 = 1 := only4_1 (A 2 3)
    (fun h ↦ absurd (hAI.inj_row 2 (h.trans h22.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_row 2 (h.trans h20.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_row 2 (h.trans h21.symm)) (by decide))
  have h31 : A 3 1 = 2 := only4_2 (A 3 1)
    (fun h ↦ absurd (hAI.inj_row 3 (h.trans h33.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_col 1 (h.trans h01.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_row 3 (h.trans h30.symm)) (by decide))
  have h32 : A 3 2 = 1 := only4_1 (A 3 2)
    (fun h ↦ absurd (hAI.inj_row 3 (h.trans h33.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_row 3 (h.trans h31.symm)) (by decide))
    (fun h ↦ absurd (hAI.inj_row 3 (h.trans h30.symm)) (by decide))
  have hA_eq : ∀ i j, A i j = quaternionIntercalateMatrix i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact h00 | exact h01 | exact h02 | exact h03
      | exact h10 | exact h11 | exact h12 | exact h13
      | exact h20 | exact h21 | exact h22 | exact h23
      | exact h30 | exact h31 | exact h32 | exact h33
  refine ⟨pPerm, Equiv.refl _, π, hπ, fun i j ↦ ?_⟩
  rw [← hN_eq i j]
  congr 1
  have hAi := hA_eq (pPerm i) j
  simpa [A] using hAi

end BaseCases

/-! ### Sharpness counterexamples under standard Lean axioms -/

section Sharpness

private lemma xor_inj_left' {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h' := congrArg (a ^^^ ·) h
  simpa [← Nat.xor_assoc] using h'

private lemma xor_inj_right' {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h' := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc] using h'

private lemma xor_intercalate_swap {a b a' b' : ℕ} (h : a ^^^ b = a' ^^^ b') :
    a ^^^ b' = a' ^^^ b := by
  calc
    a ^^^ b' = (a ^^^ b) ^^^ (b ^^^ b') := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc b, Nat.xor_self, Nat.zero_xor]
    _ = (a' ^^^ b') ^^^ (b ^^^ b') := by rw [h]
    _ = a' ^^^ b := by
      rw [Nat.xor_comm b b', Nat.xor_assoc, ← Nat.xor_assoc b', Nat.xor_self, Nat.zero_xor]

/-- A `10 × 10` intercalate matrix with `16` colors indexed by `{0,1,2,3,4,5,6,8,9,10}²` under
bitwise XOR on `Fin 16`, demonstrating sharpness of `Matrix.IsConsistentlySigned` in
`PaperLib.Matrix.yiu_intercalate_ten_sixteen_unique`. -/
@[expose] def nonSignableTenMatrix : Matrix (Fin 10) (Fin 10) (Fin 16) :=
  let u : Fin 10 → Fin 16 := fun i ↦ if i.val < 7 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  of fun i j ↦ ⟨(u i).val ^^^ (u j).val, Nat.xor_lt_two_pow (n := 4) (u i).isLt (u j).isLt⟩

/-- Entry value of `PaperLib.Matrix.nonSignableTenMatrix`. -/
theorem nonSignableTenMatrix_val (i j : Fin 10) :
    (nonSignableTenMatrix i j).val =
      (if i.val < 7 then i.val else i.val + 1) ^^^
      (if j.val < 7 then j.val else j.val + 1) := by
  dsimp [nonSignableTenMatrix]
  split_ifs <;> rfl

/-- `PaperLib.Matrix.nonSignableTenMatrix` is an intercalate matrix. -/
theorem isIntercalate_nonSignableTenMatrix : nonSignableTenMatrix.IsIntercalate := by
  have hu_inj : ∀ i₁ i₂ : Fin 10,
      (if i₁.val < 7 then i₁.val else i₁.val + 1) =
        (if i₂.val < 7 then i₂.val else i₂.val + 1) → i₁ = i₂ := by
    intro i₁ i₂ h
    ext
    split_ifs at h <;> omega
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun i j i' j' h ↦ ?_⟩
  · have hv := congrArg Fin.val h
    rw [nonSignableTenMatrix_val, nonSignableTenMatrix_val] at hv
    exact hu_inj j₁ j₂ (xor_inj_left' hv)
  · have hv := congrArg Fin.val h
    rw [nonSignableTenMatrix_val, nonSignableTenMatrix_val] at hv
    exact hu_inj i₁ i₂ (xor_inj_right' hv)
  · have hv := congrArg Fin.val h
    rw [nonSignableTenMatrix_val, nonSignableTenMatrix_val] at hv
    refine Fin.ext ?_
    rw [nonSignableTenMatrix_val, nonSignableTenMatrix_val]
    exact xor_intercalate_swap hv

private theorem nonSignableTenMatrix_surj (k : Fin 16) :
    ∃ p : Fin 10 × Fin 10, nonSignableTenMatrix p.1 p.2 = k := by
  fin_cases k
  · exact ⟨(0, 0), by decide⟩
  · exact ⟨(0, 1), by decide⟩
  · exact ⟨(0, 2), by decide⟩
  · exact ⟨(0, 3), by decide⟩
  · exact ⟨(0, 4), by decide⟩
  · exact ⟨(0, 5), by decide⟩
  · exact ⟨(0, 6), by decide⟩
  · exact ⟨(1, 6), by decide⟩
  · exact ⟨(0, 7), by decide⟩
  · exact ⟨(0, 8), by decide⟩
  · exact ⟨(0, 9), by decide⟩
  · exact ⟨(1, 9), by decide⟩
  · exact ⟨(4, 7), by decide⟩
  · exact ⟨(4, 8), by decide⟩
  · exact ⟨(4, 9), by decide⟩
  · exact ⟨(6, 8), by decide⟩

/-- `PaperLib.Matrix.nonSignableTenMatrix` uses exactly `16` colors. -/
theorem colorCount_nonSignableTenMatrix : nonSignableTenMatrix.colorCount = 16 := by
  rw [colorCount_def]
  have himg : Finset.univ.image (fun p : Fin 10 × Fin 10 ↦ nonSignableTenMatrix p.1 p.2) =
      Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun k ↦ ?_
    obtain ⟨p, hp⟩ := nonSignableTenMatrix_surj k
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
  rw [himg, Finset.card_univ, Fintype.card_fin]

/-- Sharpness 1a: `PaperLib.Matrix.nonSignableTenMatrix` admits **no** consistent signing (proved
via a 15-rectangle parity cycle whose product of entries is `+1` in every `±1` table, whereas
consistent signing forces `(-1)^15 = -1`). -/
theorem not_isConsistentlySigned_nonSignableTenMatrix (ε : Fin 10 → Fin 10 → ℤ) :
    ¬ nonSignableTenMatrix.IsConsistentlySigned ε := by
  intro hε
  have sq1 : ∀ i j, ε i j ^ 2 = 1 := fun i j ↦ by
    rcases hε.pm_one i j with h | h <;> rw [h] <;> rfl
  have rect (i i' j j' : Fin 10) (h1 : i ≠ i') (h2 : j ≠ j')
      (h3 : nonSignableTenMatrix i j = nonSignableTenMatrix i' j') :
      ε i j * ε i j' * ε i' j * ε i' j' = -1 :=
    hε.rect_neg_one h1 h2 h3
  have r1 := rect 0 1 2 3 (by decide) (by decide) (by decide)
  have r2 := rect 0 2 1 3 (by decide) (by decide) (by decide)
  have r3 := rect 0 4 0 4 (by decide) (by decide) (by decide)
  have r4 := rect 0 5 1 4 (by decide) (by decide) (by decide)
  have r5 := rect 0 7 0 7 (by decide) (by decide) (by decide)
  have r6 := rect 0 9 2 7 (by decide) (by decide) (by decide)
  have r7 := rect 1 2 0 3 (by decide) (by decide) (by decide)
  have r8 := rect 1 7 0 8 (by decide) (by decide) (by decide)
  have r9 := rect 1 9 2 8 (by decide) (by decide) (by decide)
  have r10 := rect 2 4 0 6 (by decide) (by decide) (by decide)
  have r11 := rect 2 5 1 6 (by decide) (by decide) (by decide)
  have r12 := rect 4 7 4 7 (by decide) (by decide) (by decide)
  have r13 := rect 4 9 6 7 (by decide) (by decide) (by decide)
  have r14 := rect 5 7 4 8 (by decide) (by decide) (by decide)
  have r15 := rect 5 9 6 8 (by decide) (by decide) (by decide)
  let P : ℤ :=
    (ε 0 2 * ε 0 3 * ε 1 2 * ε 1 3) *
    (ε 0 1 * ε 0 3 * ε 2 1 * ε 2 3) *
    (ε 0 0 * ε 0 4 * ε 4 0 * ε 4 4) *
    (ε 0 1 * ε 0 4 * ε 5 1 * ε 5 4) *
    (ε 0 0 * ε 0 7 * ε 7 0 * ε 7 7) *
    (ε 0 2 * ε 0 7 * ε 9 2 * ε 9 7) *
    (ε 1 0 * ε 1 3 * ε 2 0 * ε 2 3) *
    (ε 1 0 * ε 1 8 * ε 7 0 * ε 7 8) *
    (ε 1 2 * ε 1 8 * ε 9 2 * ε 9 8) *
    (ε 2 0 * ε 2 6 * ε 4 0 * ε 4 6) *
    (ε 2 1 * ε 2 6 * ε 5 1 * ε 5 6) *
    (ε 4 4 * ε 4 7 * ε 7 4 * ε 7 7) *
    (ε 4 6 * ε 4 7 * ε 9 6 * ε 9 7) *
    (ε 5 4 * ε 5 8 * ε 7 4 * ε 7 8) *
    (ε 5 6 * ε 5 8 * ε 9 6 * ε 9 8)
  have hP_neg : P = -1 := by
    dsimp [P]
    rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
    norm_num
  have hP_pos : P = 1 := by
    have hsq : P =
        (ε 0 0 ^ 2) * (ε 0 1 ^ 2) * (ε 0 2 ^ 2) * (ε 0 3 ^ 2) * (ε 0 4 ^ 2) * (ε 0 7 ^ 2) *
        (ε 1 0 ^ 2) * (ε 1 2 ^ 2) * (ε 1 3 ^ 2) * (ε 1 8 ^ 2) *
        (ε 2 0 ^ 2) * (ε 2 1 ^ 2) * (ε 2 3 ^ 2) * (ε 2 6 ^ 2) *
        (ε 4 0 ^ 2) * (ε 4 4 ^ 2) * (ε 4 6 ^ 2) * (ε 4 7 ^ 2) *
        (ε 5 1 ^ 2) * (ε 5 4 ^ 2) * (ε 5 6 ^ 2) * (ε 5 8 ^ 2) *
        (ε 7 0 ^ 2) * (ε 7 4 ^ 2) * (ε 7 7 ^ 2) * (ε 7 8 ^ 2) *
        (ε 9 2 ^ 2) * (ε 9 6 ^ 2) * (ε 9 7 ^ 2) * (ε 9 8 ^ 2) := by
      dsimp [P]; ring
    rw [hsq]
    simp only [sq1, one_mul]
  omega

/-- Sharpness 1b: without `Matrix.IsConsistentlySigned`, `PaperLib.Matrix.nonSignableTenMatrix` is
a `10 × 10` intercalate matrix with `16` colors that is **not** isotopic to
`Matrix.yiuIntercalateMatrix`. -/
theorem not_isotopic_nonSignableTenMatrix :
    ¬ ∃ (p q : Equiv.Perm (Fin 10)) (π : Fin 16 → Fin 16),
      Function.Injective π ∧
        ∀ i j, nonSignableTenMatrix i j = π (yiuIntercalateMatrix (p i) (q j)) := by
  rintro ⟨p, q, π, hπ, hM⟩
  have hε_yiu := isConsistentlySigned_yiuIntercalateMatrix.submatrix p.injective q.injective
  have hε_map := hε_yiu.map hπ
  have heq : (yiuIntercalateMatrix.submatrix p q).map π = nonSignableTenMatrix :=
    ext fun i j ↦ (hM i j).symm
  rw [heq] at hε_map
  exact not_isConsistentlySigned_nonSignableTenMatrix _ hε_map

/-- A `10 × 10` intercalate matrix indexed by `{0,1,2,3,4,5,6,7,8,16}²` under bitwise XOR,
using `25` colors and admitting a consistent signing, demonstrating sharpness of
`colorCount ≤ 16` in `PaperLib.Matrix.yiu_intercalate_ten_sixteen_unique`. -/
@[expose] def twentyFiveColorTenMatrix : Matrix (Fin 10) (Fin 10) ℕ :=
  of fun i j ↦
    (if i.val < 9 then i.val else 16) ^^^ (if j.val < 9 then j.val else 16)

/-- Explicit consistent signing of `PaperLib.Matrix.twentyFiveColorTenMatrix` (extending the
upper-left `9 × 9` signing of `Matrix.yiuIntercalateSign` by `-1` at `(9, 0)` and `+1` on the
remaining entries of row `9` and column `9`). -/
@[expose] def twentyFiveColorTenSign (i j : Fin 10) : ℤ :=
  if i.val < 9 ∧ j.val < 9 then yiuIntercalateSign i j
  else if i.val = 9 ∧ j.val = 0 then -1
  else 1

/-- Entry formula for `PaperLib.Matrix.twentyFiveColorTenMatrix`. -/
theorem twentyFiveColorTenMatrix_apply (i j : Fin 10) :
    twentyFiveColorTenMatrix i j =
      ((if i.val < 9 then i.val else 16) ^^^ (if j.val < 9 then j.val else 16)) := rfl

/-- Entry formula for `PaperLib.Matrix.twentyFiveColorTenSign`. -/
theorem twentyFiveColorTenSign_apply (i j : Fin 10) :
    twentyFiveColorTenSign i j =
      if i.val < 9 ∧ j.val < 9 then yiuIntercalateSign i j
      else if i.val = 9 ∧ j.val = 0 then -1
      else 1 := rfl

/-- `PaperLib.Matrix.twentyFiveColorTenMatrix` is an intercalate matrix. -/
theorem isIntercalate_twentyFiveColorTenMatrix : twentyFiveColorTenMatrix.IsIntercalate := by
  have hv_inj : ∀ i₁ i₂ : Fin 10,
      (if i₁.val < 9 then i₁.val else 16) = (if i₂.val < 9 then i₂.val else 16) → i₁ = i₂ := by
    intro i₁ i₂ h
    ext
    split_ifs at h <;> omega
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun i j i' j' h ↦ ?_⟩
  · exact hv_inj j₁ j₂ (xor_inj_left' h)
  · exact hv_inj i₁ i₂ (xor_inj_right' h)
  · exact xor_intercalate_swap h

private def twentyFiveSignRectCheck : Bool :=
  (List.finRange 10).all fun i ↦
    (List.finRange 10).all fun i' ↦
      i.val ≥ i'.val ||
      ((List.finRange 10).all fun j ↦
        (List.finRange 10).all fun j' ↦
          j.val ≥ j'.val ||
          ((twentyFiveColorTenMatrix i j != twentyFiveColorTenMatrix i' j' ||
              twentyFiveColorTenSign i j * twentyFiveColorTenSign i j' *
                twentyFiveColorTenSign i' j * twentyFiveColorTenSign i' j' == -1) &&
           (twentyFiveColorTenMatrix i j' != twentyFiveColorTenMatrix i' j ||
              twentyFiveColorTenSign i j * twentyFiveColorTenSign i j' *
                twentyFiveColorTenSign i' j * twentyFiveColorTenSign i' j' == -1)))

private theorem twentyFiveSignRectCheck_true : twentyFiveSignRectCheck = true := by decide

private def twentyFiveSignPmCheck : Bool :=
  (List.finRange 10).all fun i ↦ (List.finRange 10).all fun j ↦
    twentyFiveColorTenSign i j == 1 || twentyFiveColorTenSign i j == -1

private theorem twentyFiveSignPmCheck_true : twentyFiveSignPmCheck = true := by decide

/-- `PaperLib.Matrix.twentyFiveColorTenSign` is a consistent signing of
`PaperLib.Matrix.twentyFiveColorTenMatrix`. -/
theorem isConsistentlySigned_twentyFiveColorTenMatrix :
    twentyFiveColorTenMatrix.IsConsistentlySigned twentyFiveColorTenSign := by
  have hpm := twentyFiveSignPmCheck_true
  simp only [twentyFiveSignPmCheck, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    beq_iff_eq, forall_true_left] at hpm
  have hr := twentyFiveSignRectCheck_true
  simp only [twentyFiveSignRectCheck, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq, forall_true_left] at hr
  refine ⟨hpm, fun i j i' j' hii' hjj' heq ↦ ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii') with hi1 | hi2 <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj') with hj1 | hj2
  · have hc := ((hr i i').resolve_left (not_le_of_gt hi1) j j').resolve_left (not_le_of_gt hj1)
    exact hc.1.resolve_left (not_not.mpr heq)
  · have hc := ((hr i i').resolve_left (not_le_of_gt hi1) j' j).resolve_left (not_le_of_gt hj2)
    have hp := hc.2.resolve_left (not_not.mpr heq)
    rw [← hp]; ring
  · have hc := ((hr i' i).resolve_left (not_le_of_gt hi2) j j').resolve_left (not_le_of_gt hj1)
    have hp := hc.2.resolve_left (not_not.mpr heq.symm)
    rw [← hp]; ring
  · have hc := ((hr i' i).resolve_left (not_le_of_gt hi2) j' j).resolve_left (not_le_of_gt hj2)
    have hp := hc.1.resolve_left (not_not.mpr heq.symm)
    rw [← hp]; ring

private def twentyFiveCoversCheck : Bool :=
  (List.finRange 25).all fun c ↦
    (List.finRange 10).any fun i ↦
      (List.finRange 10).any fun j ↦
        twentyFiveColorTenMatrix i j == c.val

private theorem twentyFiveCoversCheck_true : twentyFiveCoversCheck = true := by decide

private lemma mem_twentyFiveColors_iff (c : ℕ) :
    c ∈ Finset.univ.image (fun p : Fin 10 × Fin 10 ↦ twentyFiveColorTenMatrix p.1 p.2) ↔
      c ∈ Finset.Iic 24 := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rcases Finset.mem_image.mp hc with ⟨⟨i, j⟩, _, rfl⟩
    rw [Finset.mem_Iic]
    fin_cases i <;> fin_cases j <;> decide
  · rw [Finset.mem_Iic] at hc
    have hcov := twentyFiveCoversCheck_true
    simp only [twentyFiveCoversCheck, List.all_eq_true, List.any_eq_true, List.mem_finRange,
      beq_iff_eq, true_and, forall_true_left] at hcov
    obtain ⟨i, j, hij⟩ := hcov ⟨c, Nat.lt_succ_of_le hc⟩
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hij⟩

/-- `PaperLib.Matrix.twentyFiveColorTenMatrix` uses `25` colors (`0..24`). -/
theorem colorCount_twentyFiveColorTenMatrix : twentyFiveColorTenMatrix.colorCount = 25 := by
  rw [colorCount_def]
  have himg : Finset.univ.image (fun p : Fin 10 × Fin 10 ↦ twentyFiveColorTenMatrix p.1 p.2) =
      Finset.Iic 24 := Finset.ext mem_twentyFiveColors_iff
  rw [himg, Nat.card_Iic]

/-- Sharpness 2: without `colorCount ≤ 16`, `PaperLib.Matrix.twentyFiveColorTenMatrix` is a
consistently signed `10 × 10` intercalate matrix that is **not** isotopic to
`Matrix.yiuIntercalateMatrix`. -/
theorem not_isotopic_twentyFiveColorTenMatrix :
    ¬ ∃ (p q : Equiv.Perm (Fin 10)) (π : Fin 16 → ℕ),
      Function.Injective π ∧
        ∀ i j, twentyFiveColorTenMatrix i j = π (yiuIntercalateMatrix (p i) (q j)) := by
  rintro ⟨p, q, π, hπ, hM⟩
  have hM_eq : twentyFiveColorTenMatrix = (yiuIntercalateMatrix.submatrix p q).map π :=
    ext hM
  have hle : twentyFiveColorTenMatrix.colorCount ≤ yiuIntercalateMatrix.colorCount := by
    rw [hM_eq, colorCount_map_of_injective _ hπ]
    exact colorCount_submatrix_le _ _ _
  rw [colorCount_twentyFiveColorTenMatrix, colorCount_yiuIntercalateMatrix] at hle
  omega

end Sharpness

end PaperLib.Matrix

end
