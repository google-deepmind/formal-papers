/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Row-Stochastic Conditioning, Varah Operator Bounds, and Linear-System Perturbation Stability

This module develops quantitative $\ell_\infty$ operator-norm bounds for diagonally dominant and
row-stochastic matrices together with linear-system perturbation stability under
`Matrix.Norms.Operator`:

1. **Row-stochastic $\ell_\infty$ operator norm and Varah's operator-norm inverse bound**:
   every row-stochastic matrix $S \in \mathrm{rowStochastic}(\mathbb{R}, n)$ has `‖S‖ ≤ 1`, and
   `‖S‖ = 1` when `[Nonempty n]` (`Matrix.linfty_opNorm_eq_one_of_mem_rowStochastic`). Over any
   `[NormedField K]`, any matrix $A$ whose row diagonal-dominance margins are uniformly bounded
   below by $\delta > 0$ satisfies `‖A⁻¹‖ ≤ δ⁻¹`
   (`Matrix.linfty_opNorm_inv_le_of_pos_le_rowDomMargin`).
2. **Sharp conditioning of diagonally dominant row-stochastic matrices**: for
   $S \in \mathrm{rowStochastic}(\mathbb{R}, n)$ with dominance factor $0 \le \varepsilon < 1$
   satisfying `S.offDiagRowSum i ≤ ε * S i i` for all $i$, we establish the exact equivalence
   `S.offDiagRowSum i ≤ ε * S i i ↔ 1 ≤ (1 + ε) * S i i`, the diagonal bound
   `(1 + ε)⁻¹ ≤ S i i`, the Varah margin lower bound `(1 - ε) / (1 + ε) ≤ S.rowDomMargin i`,
   and the sharp inverse-norm and condition-number bounds
   `‖S⁻¹‖ ≤ (1 + ε) / (1 - ε)` and `S.linftyCondNumber ≤ (1 + ε) / (1 - ε)`.
3. **Perturbed linear-system stability**: deterministic and Neumann-series error bounds for solving
   `A *ᵥ x = b` versus `Ahat *ᵥ xhat = bhat`, including the half-budget bound
   `‖A⁻¹‖ * ‖Ahat - A‖ ≤ 1 / 2` yielding the factor `2 * A.linftyCondNumber`, and the
   diagonally dominant row-stochastic specialization
   `‖xhat - x‖ ≤ 2 * ((1 + ε) / (1 - ε)) * (‖Shat - S‖ + ‖qhat - q‖ / ‖q‖)`.
4. **Sharpness witnesses on `Fin 2`**: attainment of `S.linftyCondNumber = (1 + ε) / (1 - ε)`
   and breakdown of both unguarded `κ_∞(S)` and factor-`2` bounds outside the half-budget regime.

## Main declarations

- `Matrix.linfty_opNorm_le_one_of_mem_rowStochastic`,
  `Matrix.linfty_opNorm_eq_one_of_mem_rowStochastic`,
  `Matrix.linfty_opNorm_inv_le_of_pos_le_rowDomMargin`,
  `Matrix.linftyCondNumber_le_of_pos_le_rowDomMargin`.
- `Matrix.diag_add_offDiagRowSum_eq_one_of_mem_rowStochastic`,
  `Matrix.rowDomMargin_eq_two_mul_diag_sub_one_of_mem_rowStochastic`,
  `Matrix.rowStochastic_offDiagRowSum_le_mul_diag_iff`,
  `Matrix.inv_one_add_le_diag_of_mem_rowStochastic`,
  `Matrix.div_le_rowDomMargin_of_mem_rowStochastic`,
  `Matrix.isUnit_of_rowStochastic_diagDom`,
  `Matrix.linfty_opNorm_inv_le_of_rowStochastic_diagDom`,
  `Matrix.linftyCondNumber_le_of_rowStochastic_diagDom`,
  `Matrix.exists_dominanceFactor_lt_one_of_mem_rowStochastic`.
- `Matrix.norm_sub_le_of_perturbed_mulVec`,
  `Matrix.norm_sub_le_rel_of_perturbed_mulVec`,
  `Matrix.isUnit_and_norm_sub_le_of_perturbed_mulVec`,
  `Matrix.isUnit_and_norm_sub_le_rel_of_perturbed_mulVec`,
  `Matrix.isUnit_and_norm_sub_le_half_budget`,
  `Matrix.isUnit_and_norm_sub_le_rel_half_budget`,
  `Matrix.isUnit_and_norm_sub_le_rowStochastic_diagDom`,
  `Matrix.isUnit_and_norm_sub_le_rel_rowStochastic_diagDom`.
- `Matrix.rowStochasticCondWitnessFinTwo`,
  `Matrix.rowStochastic_cond_sharpness_witness_fin_two`,
  `Matrix.perturbed_mulVec_budget_witness_fin_two`.

## References

* Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon, *Fine-Grained Uncertainty Quantification via
  Collisions*, arXiv:2411.12127 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix.Norms.Operator

/-! ### Row-stochastic `ℓ_∞` operator norm and Varah's inverse operator bound -/

section RowStochasticNormAndVarah

/-- Every row-stochastic real matrix `S ∈ rowStochastic ℝ n` satisfies `‖S‖ ≤ 1` in
`Matrix.Norms.Operator`. -/
theorem linfty_opNorm_le_one_of_mem_rowStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S ∈ rowStochastic ℝ n) : ‖S‖ ≤ 1 := by
  rw [linfty_opNorm_def]
  exact_mod_cast (Finset.sup_le fun i _ ↦ by
    change ∑ j : n, ‖S i j‖₊ ≤ (1 : NNReal)
    apply NNReal.coe_le_coe.mp
    push_cast
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_rowStochastic hS)]
    exact (sum_row_of_mem_rowStochastic hS i).le)

/-- Every nonempty row-stochastic real matrix `S ∈ rowStochastic ℝ n` has `‖S‖ = 1` in
`Matrix.Norms.Operator`. -/
theorem linfty_opNorm_eq_one_of_mem_rowStochastic {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {S : Matrix n n ℝ} (hS : S ∈ rowStochastic ℝ n) : ‖S‖ = 1 := by
  refine le_antisymm (linfty_opNorm_le_one_of_mem_rowStochastic hS) ?_
  obtain ⟨i₀⟩ := ‹Nonempty n›
  rw [linfty_opNorm_def]
  have hi₀ : (1 : ℝ) ≤ ((∑ j : n, ‖S i₀ j‖₊ : NNReal) : ℝ) := by
    push_cast
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_rowStochastic hS)]
    exact (sum_row_of_mem_rowStochastic hS i₀).ge
  exact hi₀.trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i : n ↦ ∑ j : n, ‖S i j‖₊) (Finset.mem_univ i₀)))

/-- **Varah's `ℓ_∞` inverse operator-norm bound**: over any `[NormedField K]`, if `0 < δ` and
`δ ≤ A.rowDomMargin i` for every `i`, then `‖A⁻¹‖ ≤ δ⁻¹` in `Matrix.Norms.Operator`. -/
theorem linfty_opNorm_inv_le_of_pos_le_rowDomMargin {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, δ ≤ A.rowDomMargin i) : ‖A⁻¹‖ ≤ δ⁻¹ := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · rw [linfty_opNorm_def]
    simp [hδ.le]
  · let r : n → ℝ := fun i ↦ ∑ j : n, ‖A⁻¹ i j‖
    obtain ⟨i₀, -, hi₀_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
    have hr_le : ∀ k : n, r k ≤ r i₀ := fun k ↦
      hi₀_sup ▸ Finset.le_sup' r (Finset.mem_univ k)
    have hr_nonneg : 0 ≤ r i₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hnorm_eq : ‖A⁻¹‖ = r i₀ := by
      rw [linfty_opNorm_def]
      refine le_antisymm ?_ ?_
      · rw [← Real.coe_toNNReal (r i₀) hr_nonneg, NNReal.coe_le_coe]
        refine Finset.sup_le fun i _ ↦ ?_
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr_nonneg]
        push_cast
        exact hr_le i
      · exact (NNReal.coe_le_coe.mpr (Finset.le_sup
          (f := fun i : n ↦ ∑ j : n, ‖A⁻¹ i j‖₊) (Finset.mem_univ i₀))).trans_eq' (by
          simp [r])
    have hmul : A * A⁻¹ = 1 :=
      mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp (isUnit_of_pos_le_rowDomMargin hδ hA))
    have hrow_j : ∀ j : n, ‖A i₀ i₀‖ * ‖A⁻¹ i₀ j‖ ≤
        ‖(1 : Matrix n n K) i₀ j‖ + ∑ k ∈ Finset.univ.erase i₀, ‖A i₀ k‖ * ‖A⁻¹ k j‖ := by
      intro j
      have hij : ∑ k : n, A i₀ k * A⁻¹ k j = (1 : Matrix n n K) i₀ j := by
        rw [← Matrix.mul_apply, hmul]
      have hsplit : A i₀ i₀ * A⁻¹ i₀ j =
          (1 : Matrix n n K) i₀ j - ∑ k ∈ Finset.univ.erase i₀, A i₀ k * A⁻¹ k j := by
        apply eq_sub_of_add_eq
        rwa [← Finset.add_sum_erase Finset.univ (fun k ↦ A i₀ k * A⁻¹ k j) (Finset.mem_univ i₀)]
          at hij
      calc
        ‖A i₀ i₀‖ * ‖A⁻¹ i₀ j‖ =
            ‖(1 : Matrix n n K) i₀ j - ∑ k ∈ Finset.univ.erase i₀, A i₀ k * A⁻¹ k j‖ := by
          rw [← norm_mul, hsplit]
        _ ≤ ‖(1 : Matrix n n K) i₀ j‖ + ‖∑ k ∈ Finset.univ.erase i₀, A i₀ k * A⁻¹ k j‖ :=
          norm_sub_le _ _
        _ ≤ ‖(1 : Matrix n n K) i₀ j‖ + ∑ k ∈ Finset.univ.erase i₀, ‖A i₀ k * A⁻¹ k j‖ :=
          add_le_add le_rfl (norm_sum_le _ _)
        _ = ‖(1 : Matrix n n K) i₀ j‖ + ∑ k ∈ Finset.univ.erase i₀, ‖A i₀ k‖ * ‖A⁻¹ k j‖ := by
          simp_rw [norm_mul]
    have hone_sum : (∑ j : n, ‖(1 : Matrix n n K) i₀ j‖) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hij
        simp [Matrix.one_apply_ne hij.symm]
      · intro hi₀_not
        exact False.elim (hi₀_not (Finset.mem_univ i₀))
    have hsum : ‖A i₀ i₀‖ * r i₀ ≤ 1 + A.offDiagRowSum i₀ * r i₀ := by
      calc
        ‖A i₀ i₀‖ * r i₀ = ∑ j : n, ‖A i₀ i₀‖ * ‖A⁻¹ i₀ j‖ := by
          rw [Finset.mul_sum]
        _ ≤ ∑ j : n, (‖(1 : Matrix n n K) i₀ j‖ +
            ∑ k ∈ Finset.univ.erase i₀, ‖A i₀ k‖ * ‖A⁻¹ k j‖) :=
          Finset.sum_le_sum fun j _ ↦ hrow_j j
        _ = (∑ j : n, ‖(1 : Matrix n n K) i₀ j‖) +
            ∑ j : n, ∑ k ∈ Finset.univ.erase i₀, ‖A i₀ k‖ * ‖A⁻¹ k j‖ :=
          Finset.sum_add_distrib
        _ = 1 + ∑ k ∈ Finset.univ.erase i₀, ‖A i₀ k‖ * r k := by
          rw [hone_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]
        _ ≤ 1 + ∑ k ∈ Finset.univ.erase i₀, ‖A i₀ k‖ * r i₀ := by
          gcongr with k
          exact hr_le k
        _ = 1 + A.offDiagRowSum i₀ * r i₀ := by
          rw [offDiagRowSum_def, Finset.sum_mul]
    have hmargin : δ * r i₀ ≤ A.rowDomMargin i₀ * r i₀ :=
      mul_le_mul_of_nonneg_right (hA i₀) hr_nonneg
    have hle1 : δ * r i₀ ≤ 1 := by
      rw [rowDomMargin_def, sub_mul] at hmargin
      linarith
    rw [hnorm_eq, inv_eq_one_div, le_div_iff₀' hδ]
    exact hle1

/-- **Varah's `ℓ_∞` condition-number bound**: over any `[NormedField K]`, if `0 < δ` and
`δ ≤ A.rowDomMargin i` for every `i`, then `A.linftyCondNumber ≤ ‖A‖ * δ⁻¹`. -/
theorem linftyCondNumber_le_of_pos_le_rowDomMargin {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, δ ≤ A.rowDomMargin i) : A.linftyCondNumber ≤ ‖A‖ * δ⁻¹ := by
  rw [linftyCondNumber_def]
  exact mul_le_mul_of_nonneg_left (linfty_opNorm_inv_le_of_pos_le_rowDomMargin hδ hA)
    (norm_nonneg A)

end RowStochasticNormAndVarah

/-! ### Sharp conditioning of diagonally dominant row-stochastic matrices -/

section RowStochasticDiagDom

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- In a row-stochastic real matrix `S`, `S i i + S.offDiagRowSum i = 1` for every row `i`. -/
theorem diag_add_offDiagRowSum_eq_one_of_mem_rowStochastic {S : Matrix n n ℝ}
    (hS : S ∈ rowStochastic ℝ n) (i : n) : S i i + S.offDiagRowSum i = 1 := by
  rw [offDiagRowSum_def]
  have hnorm : ∑ j ∈ Finset.univ.erase i, ‖S i j‖ = ∑ j ∈ Finset.univ.erase i, S i j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_rowStochastic hS)]
  rw [hnorm, Finset.add_sum_erase Finset.univ (fun j ↦ S i j) (Finset.mem_univ i)]
  exact sum_row_of_mem_rowStochastic hS i

/-- In a row-stochastic real matrix `S`, the row dominance margin equals `2 * S i i - 1`. -/
theorem rowDomMargin_eq_two_mul_diag_sub_one_of_mem_rowStochastic {S : Matrix n n ℝ}
    (hS : S ∈ rowStochastic ℝ n) (i : n) : S.rowDomMargin i = 2 * S i i - 1 := by
  rw [rowDomMargin_def, Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_rowStochastic hS)]
  linarith [diag_add_offDiagRowSum_eq_one_of_mem_rowStochastic hS i]

/-- For a row-stochastic real matrix `S` and scalar `ε : ℝ`,
`S.offDiagRowSum i ≤ ε * S i i ↔ 1 ≤ (1 + ε) * S i i`. -/
theorem rowStochastic_offDiagRowSum_le_mul_diag_iff {S : Matrix n n ℝ}
    (hS : S ∈ rowStochastic ℝ n) (ε : ℝ) (i : n) :
    S.offDiagRowSum i ≤ ε * S i i ↔ 1 ≤ (1 + ε) * S i i := by
  have hsum := diag_add_offDiagRowSum_eq_one_of_mem_rowStochastic hS i
  constructor <;> intro h <;> linarith

/-- If `S ∈ rowStochastic ℝ n` satisfies `S.offDiagRowSum i ≤ ε * S i i`, then `0 < 1 + ε` and
`(1 + ε)⁻¹ ≤ S i i`. -/
theorem inv_one_add_le_diag_of_mem_rowStochastic {S : Matrix n n ℝ}
    (hS : S ∈ rowStochastic ℝ n) {ε : ℝ} {i : n} (hdom : S.offDiagRowSum i ≤ ε * S i i) :
    (1 + ε)⁻¹ ≤ S i i := by
  have h1 : 1 ≤ (1 + ε) * S i i := (rowStochastic_offDiagRowSum_le_mul_diag_iff hS ε i).mp hdom
  have hSii_nn : 0 ≤ S i i := nonneg_of_mem_rowStochastic hS
  have hpos_prod : 0 < (1 + ε) * S i i := zero_lt_one.trans_le h1
  have hSii_pos : 0 < S i i := lt_of_le_of_ne hSii_nn fun h0 ↦ by
    rw [← h0, mul_zero] at hpos_prod
    exact lt_irrefl 0 hpos_prod
  have h1ε_pos : 0 < 1 + ε := pos_of_mul_pos_left hpos_prod hSii_nn
  exact (inv_le_iff_one_le_mul₀ h1ε_pos).mpr (by linarith)

/-- If `S ∈ rowStochastic ℝ n`, `ε < 1`, and `S.offDiagRowSum i ≤ ε * S i i`, then
`(1 - ε) / (1 + ε) ≤ S.rowDomMargin i`. -/
theorem div_le_rowDomMargin_of_mem_rowStochastic {S : Matrix n n ℝ}
    (hS : S ∈ rowStochastic ℝ n) {ε : ℝ} {i : n} (hε : ε < 1)
    (hdom : S.offDiagRowSum i ≤ ε * S i i) : (1 - ε) / (1 + ε) ≤ S.rowDomMargin i := by
  have hdiag : (1 + ε)⁻¹ ≤ S i i := inv_one_add_le_diag_of_mem_rowStochastic hS hdom
  have hmargin : (1 - ε) * S i i ≤ S.rowDomMargin i := by
    rw [rowDomMargin_def, Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_rowStochastic hS)]
    linarith
  calc
    (1 - ε) / (1 + ε) = (1 - ε) * (1 + ε)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (1 - ε) * S i i := mul_le_mul_of_nonneg_left hdiag (sub_pos.mpr hε).le
    _ ≤ S.rowDomMargin i := hmargin

/-- A row-stochastic real matrix `S` satisfying `S.offDiagRowSum i ≤ ε * S i i` for all `i` with
`ε < 1` is a unit in `Matrix n n ℝ`. -/
theorem isUnit_of_rowStochastic_diagDom {S : Matrix n n ℝ} (hS : S ∈ rowStochastic ℝ n)
    {ε : ℝ} (hε : ε < 1) (hdom : ∀ i, S.offDiagRowSum i ≤ ε * S i i) : IsUnit S := by
  have hstrict : S.IsStrictlyRowDiagDominant := fun i ↦ by
    have hdiag : 0 < S i i := by
      have h1 : 1 ≤ (1 + ε) * S i i :=
        (rowStochastic_offDiagRowSum_le_mul_diag_iff hS ε i).mp (hdom i)
      have hSii_nn : 0 ≤ S i i := nonneg_of_mem_rowStochastic hS
      exact lt_of_le_of_ne hSii_nn fun h0 ↦ by
        rw [← h0, mul_zero] at h1
        linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hdiag.le]
    exact (hdom i).trans_lt (mul_lt_of_lt_one_left hdiag hε)
  exact hstrict.isUnit

/-- **Sharp inverse `ℓ_∞` norm bound for diagonally dominant row-stochastic matrices**: if
`S ∈ rowStochastic ℝ n`, `0 ≤ ε`, `ε < 1`, and `S.offDiagRowSum i ≤ ε * S i i` for every `i`, then
`‖S⁻¹‖ ≤ (1 + ε) / (1 - ε)`. -/
theorem linfty_opNorm_inv_le_of_rowStochastic_diagDom {S : Matrix n n ℝ}
    (hS : S ∈ rowStochastic ℝ n) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hdom : ∀ i, S.offDiagRowSum i ≤ ε * S i i) : ‖S⁻¹‖ ≤ (1 + ε) / (1 - ε) := by
  have hδ : 0 < (1 - ε) / (1 + ε) := div_pos (sub_pos.mpr hε₁) (by linarith)
  have hmargin : ∀ i, (1 - ε) / (1 + ε) ≤ S.rowDomMargin i :=
    fun i ↦ div_le_rowDomMargin_of_mem_rowStochastic hS hε₁ (hdom i)
  calc
    ‖S⁻¹‖ ≤ ((1 - ε) / (1 + ε))⁻¹ :=
      linfty_opNorm_inv_le_of_pos_le_rowDomMargin hδ hmargin
    _ = (1 + ε) / (1 - ε) := by rw [inv_div]

/-- **Sharp `ℓ_∞` condition-number bound for diagonally dominant row-stochastic matrices**: if
`S ∈ rowStochastic ℝ n`, `0 ≤ ε`, `ε < 1`, and `S.offDiagRowSum i ≤ ε * S i i` for every `i`, then
`S.linftyCondNumber ≤ (1 + ε) / (1 - ε)`. -/
theorem linftyCondNumber_le_of_rowStochastic_diagDom {S : Matrix n n ℝ}
    (hS : S ∈ rowStochastic ℝ n) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hdom : ∀ i, S.offDiagRowSum i ≤ ε * S i i) : S.linftyCondNumber ≤ (1 + ε) / (1 - ε) := by
  rw [linftyCondNumber_def]
  calc
    ‖S‖ * ‖S⁻¹‖ ≤ 1 * ((1 + ε) / (1 - ε)) :=
      mul_le_mul (linfty_opNorm_le_one_of_mem_rowStochastic hS)
        (linfty_opNorm_inv_le_of_rowStochastic_diagDom hS hε₀ hε₁ hdom)
        (norm_nonneg _) zero_le_one
    _ = (1 + ε) / (1 - ε) := one_mul _

/-- Every nonempty strictly row diagonally dominant row-stochastic matrix `S` admits a dominance
factor `ε ∈ [0, 1)` such that `S.offDiagRowSum i ≤ ε * S i i` for every `i`. -/
theorem exists_dominanceFactor_lt_one_of_mem_rowStochastic [Nonempty n] {S : Matrix n n ℝ}
    (hS : S ∈ rowStochastic ℝ n) (hstrict : S.IsStrictlyRowDiagDominant) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ ∀ i, S.offDiagRowSum i ≤ ε * S i i := by
  let r : n → ℝ := fun i ↦ S.offDiagRowSum i / S i i
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
  have hdiag_pos : ∀ i, 0 < S i i := fun i ↦ by
    have hpos := hstrict.norm_diag_pos i
    rwa [Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_rowStochastic hS)] at hpos
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ div_nonneg (S.offDiagRowSum_nonneg i) (hdiag_pos i).le
  have hr_lt_one : ∀ i, r i < 1 := fun i ↦ by
    refine (div_lt_one (hdiag_pos i)).mpr ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_rowStochastic hS)] using hstrict i
  refine ⟨r i₀, hr_nonneg i₀, hr_lt_one i₀, fun i ↦ ?_⟩
  have hle : r i ≤ r i₀ := hi₀ ▸ Finset.le_sup' r (Finset.mem_univ i)
  exact (div_le_iff₀ (hdiag_pos i)).mp hle

end RowStochasticDiagDom

/-! ### Linear-system perturbation error bounds -/

section LinearSystemPerturb

section NormedField

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- **Perturbed linear-system `ℓ_∞` error bound (a posteriori form)**: if `IsUnit Ahat`,
`A *ᵥ x = b`, and `Ahat *ᵥ xhat = bhat`, then
`‖xhat - x‖ ≤ ‖Ahat⁻¹‖ * (‖bhat - b‖ + ‖Ahat - A‖ * ‖x‖)`. -/
theorem norm_sub_le_of_perturbed_mulVec {A Ahat : Matrix n n K} {x xhat b bhat : n → K}
    (hAhat : IsUnit Ahat) (hx : A *ᵥ x = b) (hxhat : Ahat *ᵥ xhat = bhat) :
    ‖xhat - x‖ ≤ ‖Ahat⁻¹‖ * (‖bhat - b‖ + ‖Ahat - A‖ * ‖x‖) := by
  have hdiff : Ahat *ᵥ (xhat - x) = (bhat - b) - (Ahat - A) *ᵥ x := by
    rw [mulVec_sub, sub_mulVec, hxhat, hx]
    abel
  have hsol : xhat - x = Ahat⁻¹ *ᵥ ((bhat - b) - (Ahat - A) *ᵥ x) := by
    rw [← hdiff, mulVec_mulVec, nonsing_inv_mul Ahat (Ahat.isUnit_iff_isUnit_det.mp hAhat),
      one_mulVec]
  calc
    ‖xhat - x‖ = ‖Ahat⁻¹ *ᵥ ((bhat - b) - (Ahat - A) *ᵥ x)‖ := congrArg norm hsol
    _ ≤ ‖Ahat⁻¹‖ * ‖(bhat - b) - (Ahat - A) *ᵥ x‖ := linfty_opNorm_mulVec _ _
    _ ≤ ‖Ahat⁻¹‖ * (‖bhat - b‖ + ‖(Ahat - A) *ᵥ x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖Ahat⁻¹‖ * (‖bhat - b‖ + ‖Ahat - A‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (linfty_opNorm_mulVec _ _)) (norm_nonneg _)

/-- **Perturbed linear-system `ℓ_∞` error bound (relative RHS form)**: if `IsUnit Ahat`,
`A *ᵥ x = b`, `Ahat *ᵥ xhat = bhat`, and `b ≠ 0`, then
`‖xhat - x‖ ≤ ‖Ahat⁻¹‖ * ‖A‖ * (‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖`. -/
theorem norm_sub_le_rel_of_perturbed_mulVec {A Ahat : Matrix n n K} {x xhat b bhat : n → K}
    (hAhat : IsUnit Ahat) (hx : A *ᵥ x = b) (hxhat : Ahat *ᵥ xhat = bhat) (hb : b ≠ 0) :
    ‖xhat - x‖ ≤ ‖Ahat⁻¹‖ * ‖A‖ * (‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖ := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hb_le : ‖b‖ ≤ ‖A‖ * ‖x‖ := by
    rw [← hx]
    exact linfty_opNorm_mulVec A x
  have hA_pos : 0 < ‖A‖ := by
    by_contra! hA0
    have hA_eq : ‖A‖ = 0 := le_antisymm hA0 (norm_nonneg A)
    rw [hA_eq, zero_mul] at hb_le
    exact hb_pos.not_ge hb_le
  have hrel_rhs : ‖bhat - b‖ ≤ ‖A‖ * (‖bhat - b‖ / ‖b‖) * ‖x‖ := by
    have h1 : 1 ≤ ‖A‖ * ‖x‖ / ‖b‖ := (one_le_div hb_pos).mpr hb_le
    calc
      ‖bhat - b‖ = 1 * ‖bhat - b‖ := (one_mul _).symm
      _ ≤ (‖A‖ * ‖x‖ / ‖b‖) * ‖bhat - b‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖A‖ * (‖bhat - b‖ / ‖b‖) * ‖x‖ := by ring
  have hrel_A : ‖Ahat - A‖ * ‖x‖ = ‖A‖ * (‖Ahat - A‖ / ‖A‖) * ‖x‖ := by
    field_simp [hA_pos.ne']
  calc
    ‖xhat - x‖ ≤ ‖Ahat⁻¹‖ * (‖bhat - b‖ + ‖Ahat - A‖ * ‖x‖) :=
      norm_sub_le_of_perturbed_mulVec hAhat hx hxhat
    _ ≤ ‖Ahat⁻¹‖ * (‖A‖ * (‖bhat - b‖ / ‖b‖) * ‖x‖ + ‖A‖ * (‖Ahat - A‖ / ‖A‖) * ‖x‖) := by
      rw [← hrel_A]
      gcongr
    _ = ‖Ahat⁻¹‖ * ‖A‖ * (‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖ := by ring

end NormedField

section CompleteNormedField

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K] [CompleteSpace K]

/-- **Neumann-series linear-system perturbation stability**: over a complete normed field, if
`IsUnit A` and `‖A⁻¹‖ * ‖Ahat - A‖ < 1`, then `IsUnit Ahat`,
`‖Ahat⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖Ahat - A‖)`, and whenever `A *ᵥ x = b` and `Ahat *ᵥ xhat = bhat`,
`‖xhat - x‖ ≤ (‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖Ahat - A‖)) * (‖bhat - b‖ + ‖Ahat - A‖ * ‖x‖)`. -/
theorem isUnit_and_norm_sub_le_of_perturbed_mulVec {A Ahat : Matrix n n K}
    {x xhat b bhat : n → K} (hA : IsUnit A) (hbudget : ‖A⁻¹‖ * ‖Ahat - A‖ < 1)
    (hx : A *ᵥ x = b) (hxhat : Ahat *ᵥ xhat = bhat) :
    IsUnit Ahat ∧ ‖Ahat⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖Ahat - A‖) ∧
      ‖xhat - x‖ ≤ (‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖Ahat - A‖)) * (‖bhat - b‖ + ‖Ahat - A‖ * ‖x‖) := by
  have hsum : A + (Ahat - A) = Ahat := by abel
  obtain ⟨hAhat, hinv⟩ := isUnit_add_and_linfty_opNorm_inv_le (E := Ahat - A) hA hbudget
  rw [hsum] at hAhat hinv
  refine ⟨hAhat, hinv, ?_⟩
  exact (norm_sub_le_of_perturbed_mulVec hAhat hx hxhat).trans
    (mul_le_mul_of_nonneg_right hinv (add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

/-- **Neumann-series relative linear-system perturbation stability**: over a complete normed field,
if `IsUnit A`, `‖A⁻¹‖ * ‖Ahat - A‖ < 1`, `A *ᵥ x = b`, `Ahat *ᵥ xhat = bhat`, and `b ≠ 0`, then
`IsUnit Ahat` and
`‖xhat - x‖ ≤ (A.linftyCondNumber / (1 - ‖A⁻¹‖ * ‖Ahat - A‖)) *`
`(‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖`. -/
theorem isUnit_and_norm_sub_le_rel_of_perturbed_mulVec {A Ahat : Matrix n n K}
    {x xhat b bhat : n → K} (hA : IsUnit A) (hbudget : ‖A⁻¹‖ * ‖Ahat - A‖ < 1)
    (hx : A *ᵥ x = b) (hxhat : Ahat *ᵥ xhat = bhat) (hb : b ≠ 0) :
    IsUnit Ahat ∧ ‖xhat - x‖ ≤
      (A.linftyCondNumber / (1 - ‖A⁻¹‖ * ‖Ahat - A‖)) *
        (‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖ := by
  have hsum : A + (Ahat - A) = Ahat := by abel
  obtain ⟨hAhat, hinv⟩ := isUnit_add_and_linfty_opNorm_inv_le (E := Ahat - A) hA hbudget
  rw [hsum] at hAhat hinv
  refine ⟨hAhat, ?_⟩
  have hrel := norm_sub_le_rel_of_perturbed_mulVec hAhat hx hxhat hb
  have hcond : ‖Ahat⁻¹‖ * ‖A‖ ≤ A.linftyCondNumber / (1 - ‖A⁻¹‖ * ‖Ahat - A‖) := by
    rw [linftyCondNumber_def, mul_comm ‖A‖ ‖A⁻¹‖, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg A)
  have hfac_nn : 0 ≤ (‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖ :=
    mul_nonneg (add_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (div_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  calc
    ‖xhat - x‖ ≤ (‖Ahat⁻¹‖ * ‖A‖) * ((‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖) := by
      simpa [mul_assoc] using hrel
    _ ≤ (A.linftyCondNumber / (1 - ‖A⁻¹‖ * ‖Ahat - A‖)) *
        ((‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖) :=
      mul_le_mul_of_nonneg_right hcond hfac_nn
    _ = (A.linftyCondNumber / (1 - ‖A⁻¹‖ * ‖Ahat - A‖)) *
        (‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖ := by ring

/-- **Half-budget linear-system perturbation stability**: if `IsUnit A` and
`‖A⁻¹‖ * ‖Ahat - A‖ ≤ 1 / 2`, then `IsUnit Ahat`, `‖Ahat⁻¹‖ ≤ 2 * ‖A⁻¹‖`, and
`‖xhat - x‖ ≤ 2 * ‖A⁻¹‖ * (‖bhat - b‖ + ‖Ahat - A‖ * ‖x‖)`. -/
theorem isUnit_and_norm_sub_le_half_budget {A Ahat : Matrix n n K} {x xhat b bhat : n → K}
    (hA : IsUnit A) (hbudget : ‖A⁻¹‖ * ‖Ahat - A‖ ≤ 1 / 2) (hx : A *ᵥ x = b)
    (hxhat : Ahat *ᵥ xhat = bhat) :
    IsUnit Ahat ∧ ‖Ahat⁻¹‖ ≤ 2 * ‖A⁻¹‖ ∧
      ‖xhat - x‖ ≤ 2 * ‖A⁻¹‖ * (‖bhat - b‖ + ‖Ahat - A‖ * ‖x‖) := by
  have hlt : ‖A⁻¹‖ * ‖Ahat - A‖ < 1 := hbudget.trans_lt (by norm_num)
  obtain ⟨hAhat, hinv, hnorm⟩ := isUnit_and_norm_sub_le_of_perturbed_mulVec hA hlt hx hxhat
  have hden : (1 : ℝ) / 2 ≤ 1 - ‖A⁻¹‖ * ‖Ahat - A‖ := by linarith
  have hdiv : ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖Ahat - A‖) ≤ 2 * ‖A⁻¹‖ := by
    calc
      ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖Ahat - A‖) ≤ ‖A⁻¹‖ / (1 / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
      _ = 2 * ‖A⁻¹‖ := by ring
  refine ⟨hAhat, hinv.trans hdiv, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hdiv
    (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- **Half-budget relative linear-system perturbation stability**: if `IsUnit A`,
`‖A⁻¹‖ * ‖Ahat - A‖ ≤ 1 / 2`, `A *ᵥ x = b`, `Ahat *ᵥ xhat = bhat`, and `b ≠ 0`, then
`IsUnit Ahat` and
`‖xhat - x‖ ≤ 2 * A.linftyCondNumber * (‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖`. -/
theorem isUnit_and_norm_sub_le_rel_half_budget {A Ahat : Matrix n n K} {x xhat b bhat : n → K}
    (hA : IsUnit A) (hbudget : ‖A⁻¹‖ * ‖Ahat - A‖ ≤ 1 / 2) (hx : A *ᵥ x = b)
    (hxhat : Ahat *ᵥ xhat = bhat) (hb : b ≠ 0) :
    IsUnit Ahat ∧ ‖xhat - x‖ ≤
      2 * A.linftyCondNumber * (‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖) * ‖x‖ := by
  have hlt : ‖A⁻¹‖ * ‖Ahat - A‖ < 1 := hbudget.trans_lt (by norm_num)
  obtain ⟨hAhat, hnorm⟩ := isUnit_and_norm_sub_le_rel_of_perturbed_mulVec hA hlt hx hxhat hb
  have hden : (1 : ℝ) / 2 ≤ 1 - ‖A⁻¹‖ * ‖Ahat - A‖ := by linarith
  have hdiv : A.linftyCondNumber / (1 - ‖A⁻¹‖ * ‖Ahat - A‖) ≤ 2 * A.linftyCondNumber := by
    calc
      A.linftyCondNumber / (1 - ‖A⁻¹‖ * ‖Ahat - A‖) ≤ A.linftyCondNumber / (1 / 2) :=
        div_le_div_of_nonneg_left A.linftyCondNumber_nonneg (by norm_num) hden
      _ = 2 * A.linftyCondNumber := by ring
  refine ⟨hAhat, hnorm.trans ?_⟩
  have hfac_nn : 0 ≤ ‖Ahat - A‖ / ‖A‖ + ‖bhat - b‖ / ‖b‖ :=
    add_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (div_nonneg (norm_nonneg _) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdiv hfac_nn) (norm_nonneg x)

end CompleteNormedField

section RowStochasticPerturb

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Diagonally dominant row-stochastic linear-system perturbation bound (general form)**: if
`S ∈ rowStochastic ℝ n`, `0 ≤ ε < 1`, `S.offDiagRowSum i ≤ ε * S i i` for all `i`,
`((1 + ε) / (1 - ε)) * ‖Shat - S‖ ≤ 1 / 2`, `S *ᵥ x = q`, and `Shat *ᵥ xhat = qhat`, then
`IsUnit Shat` and `‖xhat - x‖ ≤ 2 * ((1 + ε) / (1 - ε)) * (‖qhat - q‖ + ‖Shat - S‖ * ‖x‖)`. -/
theorem isUnit_and_norm_sub_le_rowStochastic_diagDom {S Shat : Matrix n n ℝ}
    {x xhat q qhat : n → ℝ} (hS : S ∈ rowStochastic ℝ n) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hdom : ∀ i, S.offDiagRowSum i ≤ ε * S i i)
    (hbudget : ((1 + ε) / (1 - ε)) * ‖Shat - S‖ ≤ 1 / 2)
    (hx : S *ᵥ x = q) (hxhat : Shat *ᵥ xhat = qhat) :
    IsUnit Shat ∧ ‖xhat - x‖ ≤ 2 * ((1 + ε) / (1 - ε)) * (‖qhat - q‖ + ‖Shat - S‖ * ‖x‖) := by
  have hS_unit := isUnit_of_rowStochastic_diagDom hS hε₁ hdom
  have hS_inv := linfty_opNorm_inv_le_of_rowStochastic_diagDom hS hε₀ hε₁ hdom
  have hhalf : ‖S⁻¹‖ * ‖Shat - S‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hS_inv (norm_nonneg _)).trans hbudget
  obtain ⟨hShat, _, hnorm⟩ := isUnit_and_norm_sub_le_half_budget hS_unit hhalf hx hxhat
  refine ⟨hShat, hnorm.trans ?_⟩
  have hfac_nn : 0 ≤ ‖qhat - q‖ + ‖Shat - S‖ * ‖x‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  gcongr

/-- **Diagonally dominant row-stochastic linear-system perturbation bound (relative-RHS /
bounded-solution form)**: under the hypotheses of `isUnit_and_norm_sub_le_rowStochastic_diagDom`
together with `q ≠ 0` and `‖x‖ ≤ 1`, `IsUnit Shat` and
`‖xhat - x‖ ≤ 2 * ((1 + ε) / (1 - ε)) * (‖Shat - S‖ + ‖qhat - q‖ / ‖q‖)`. -/
theorem isUnit_and_norm_sub_le_rel_rowStochastic_diagDom {S Shat : Matrix n n ℝ}
    {x xhat q qhat : n → ℝ} (hS : S ∈ rowStochastic ℝ n) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hdom : ∀ i, S.offDiagRowSum i ≤ ε * S i i)
    (hbudget : ((1 + ε) / (1 - ε)) * ‖Shat - S‖ ≤ 1 / 2)
    (hx : S *ᵥ x = q) (hxhat : Shat *ᵥ xhat = qhat) (hq : q ≠ 0) (hx_le : ‖x‖ ≤ 1) :
    IsUnit Shat ∧ ‖xhat - x‖ ≤ 2 * ((1 + ε) / (1 - ε)) * (‖Shat - S‖ + ‖qhat - q‖ / ‖q‖) := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hq
  have : Nonempty n := ⟨i₀⟩
  have hS_unit := isUnit_of_rowStochastic_diagDom hS hε₁ hdom
  have hS_inv := linfty_opNorm_inv_le_of_rowStochastic_diagDom hS hε₀ hε₁ hdom
  have hhalf : ‖S⁻¹‖ * ‖Shat - S‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hS_inv (norm_nonneg _)).trans hbudget
  obtain ⟨hShat, hnorm⟩ := isUnit_and_norm_sub_le_rel_half_budget hS_unit hhalf hx hxhat hq
  have hS_norm : ‖S‖ = 1 := linfty_opNorm_eq_one_of_mem_rowStochastic hS
  have hS_cond : S.linftyCondNumber ≤ (1 + ε) / (1 - ε) :=
    linftyCondNumber_le_of_rowStochastic_diagDom hS hε₀ hε₁ hdom
  rw [hS_norm, div_one] at hnorm
  refine ⟨hShat, hnorm.trans ?_⟩
  have hfac_nn : 0 ≤ ‖Shat - S‖ + ‖qhat - q‖ / ‖q‖ :=
    add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    2 * S.linftyCondNumber * (‖Shat - S‖ + ‖qhat - q‖ / ‖q‖) * ‖x‖
        ≤ 2 * ((1 + ε) / (1 - ε)) * (‖Shat - S‖ + ‖qhat - q‖ / ‖q‖) * ‖x‖ := by
      gcongr
    _ ≤ 2 * ((1 + ε) / (1 - ε)) * (‖Shat - S‖ + ‖qhat - q‖ / ‖q‖) * 1 := by
      have hcoef_nn : 0 ≤ 2 * ((1 + ε) / (1 - ε)) * (‖Shat - S‖ + ‖qhat - q‖ / ‖q‖) :=
        mul_nonneg (mul_nonneg zero_le_two
          (div_nonneg (by linarith) (sub_pos.mpr hε₁).le)) hfac_nn
      exact mul_le_mul_of_nonneg_left hx_le hcoef_nn
    _ = 2 * ((1 + ε) / (1 - ε)) * (‖Shat - S‖ + ‖qhat - q‖ / ‖q‖) := mul_one _

end RowStochasticPerturb

end LinearSystemPerturb

/-! ### Sharpness and perturbation-budget witnesses on `Fin 2` -/

section Witnesses

/-- Symmetric doubly stochastic witness `Matrix.of ![![3/4, 1/4], ![1/4, 3/4]]` on `Fin 2`,
having dominance factor `ε = 1 / 3` and `κ_∞ = 2 = (1 + 1 / 3) / (1 - 1 / 3)`. -/
noncomputable def rowStochasticCondWitnessFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 / 4
    | 0, 1 => 1 / 4
    | 1, 0 => 1 / 4
    | 1, 1 => 3 / 4

theorem rowStochasticCondWitnessFinTwo_def :
    rowStochasticCondWitnessFinTwo =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 3 / 4
        | 0, 1 => 1 / 4
        | 1, 0 => 1 / 4
        | 1, 1 => 3 / 4 := by rfl

@[simp, grind =] theorem rowStochasticCondWitnessFinTwo_apply (i j : Fin 2) :
    rowStochasticCondWitnessFinTwo i j =
      (match i, j with | 0, 0 => 3 / 4 | 0, 1 => 1 / 4 | 1, 0 => 1 / 4 | 1, 1 => 3 / 4) := by rfl

/-- **Condition-number sharpness witness on `Fin 2`**: `rowStochasticCondWitnessFinTwo` is
row-stochastic with dominance factor `ε = 1 / 3`, inverse `![![3/2, -1/2], ![-1/2, 3/2]]`,
`‖S‖ = 1`, `‖S⁻¹‖ = 2`, and `S.linftyCondNumber = (1 + 1 / 3) / (1 - 1 / 3) = 2`. -/
theorem rowStochastic_cond_sharpness_witness_fin_two :
    let S := rowStochasticCondWitnessFinTwo
    let Sinv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 3 / 2
        | 0, 1 => -1 / 2
        | 1, 0 => -1 / 2
        | 1, 1 => 3 / 2
    S ∈ rowStochastic ℝ (Fin 2) ∧
      (∀ i, S.offDiagRowSum i ≤ (1 / 3 : ℝ) * S i i) ∧
      S⁻¹ = Sinv ∧ ‖S‖ = 1 ∧ ‖S⁻¹‖ = 2 ∧
      S.linftyCondNumber = (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) := by
  dsimp only
  set S := rowStochasticCondWitnessFinTwo
  set Sinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 3 / 2
      | 0, 1 => -1 / 2
      | 1, 0 => -1 / 2
      | 1, 1 => 3 / 2
  have hS_mem : S ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [S] <;> norm_num
    · fin_cases i <;> simp [S, Fin.sum_univ_two] <;> norm_num
  have hS_dom : ∀ i, S.offDiagRowSum i ≤ (1 / 3 : ℝ) * S i i := fun i ↦ by
    fin_cases i <;>
      simp [S, offDiagRowSum_def, Fin.sum_univ_two, Finset.erase_eq] <;> norm_num
  have hmul : S * Sinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv : S⁻¹ = Sinv := inv_eq_right_inv hmul
  have hnorm_S : ‖S‖ = 1 := linfty_opNorm_eq_one_of_mem_rowStochastic hS_mem
  have hnorm_Sinv : ‖S⁻¹‖ = 2 := by
    rw [hinv, linfty_opNorm_def]
    refine le_antisymm ?_ ?_
    · exact_mod_cast (Finset.sup_le fun i _ ↦ by
        change ∑ j : Fin 2, ‖Sinv i j‖₊ ≤ (2 : NNReal)
        apply NNReal.coe_le_coe.mp
        push_cast
        fin_cases i <;> simp [Sinv, Fin.sum_univ_two] <;> norm_num)
    · have h0 : (2 : ℝ) ≤ ((∑ j : Fin 2, ‖Sinv 0 j‖₊ : NNReal) : ℝ) := by
        push_cast
        simp [Sinv, Fin.sum_univ_two]
        norm_num
      exact h0.trans (NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖Sinv i j‖₊) (Finset.mem_univ 0)))
  refine ⟨hS_mem, hS_dom, hinv, hnorm_S, hnorm_Sinv, ?_⟩
  rw [linftyCondNumber_def, hnorm_S, hnorm_Sinv]
  norm_num

/-- **Perturbation-budget necessity witnesses on `Fin 2`**: taking `S = 1` (`ε = 0`) and
`x = q = qhat = ![1, 0]`:
1. At `Shat₁ = diag(0, 1)` (`‖Shat₁ - S‖ = 1`), `Shat₁` is singular (`¬ IsUnit Shat₁`).
2. At `Shat₂ = diag(1/2, 1)` (`‖Shat₂ - S‖ = 1/2`, satisfying the half-budget),
   `‖xhat₂ - x‖ = 1 > 1 / 2 = S.linftyCondNumber * (‖Shat₂ - S‖ + ‖qhat - q‖ / ‖q‖)`,
   refuting the unguarded factor `κ_∞(S)` without the factor of `2`.
3. At `Shat₃ = diag(1/4, 1)` (`‖Shat₃ - S‖ = 3/4`, violating the half-budget),
   `‖xhat₃ - x‖ = 3 > 3 / 2 = 2 * ((1 + 0) / (1 - 0)) * (‖Shat₃ - S‖ + ‖qhat - q‖ / ‖q‖)`,
   proving that the half-budget hypothesis cannot be omitted. -/
theorem perturbed_mulVec_budget_witness_fin_two :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → ℝ := ![1, 0]
    let Shat₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    let Shat₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
    let xhat₂ : Fin 2 → ℝ := ![2, 0]
    let Shat₃ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 4, 1]
    let xhat₃ : Fin 2 → ℝ := ![4, 0]
    (S ∈ rowStochastic ℝ (Fin 2) ∧ (∀ i, S.offDiagRowSum i ≤ (0 : ℝ) * S i i)) ∧
      (¬ IsUnit Shat₁ ∧ ‖Shat₁ - S‖ = 1) ∧
      (S *ᵥ x = x ∧ Shat₂ *ᵥ xhat₂ = x ∧ ‖Shat₂ - S‖ = 1 / 2 ∧
        S.linftyCondNumber * (‖Shat₂ - S‖ + ‖x - x‖ / ‖x‖) < ‖xhat₂ - x‖) ∧
      (Shat₃ *ᵥ xhat₃ = x ∧ ‖Shat₃ - S‖ = 3 / 4 ∧
        2 * ((1 + (0 : ℝ)) / (1 - 0)) * (‖Shat₃ - S‖ + ‖x - x‖ / ‖x‖) < ‖xhat₃ - x‖) := by
  dsimp only
  set S : Matrix (Fin 2) (Fin 2) ℝ := 1
  set x : Fin 2 → ℝ := ![1, 0]
  set Shat₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  set Shat₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
  set xhat₂ : Fin 2 → ℝ := ![2, 0]
  set Shat₃ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 4, 1]
  set xhat₃ : Fin 2 → ℝ := ![4, 0]
  have hS_mem : S ∈ rowStochastic ℝ (Fin 2) := Submonoid.one_mem _
  have hS_dom : ∀ i, S.offDiagRowSum i ≤ (0 : ℝ) * S i i := fun i ↦ by
    fin_cases i <;> simp [S, offDiagRowSum_def, Fin.sum_univ_two, Finset.erase_eq]
  have hS_cond : S.linftyCondNumber = 1 := by
    rw [linftyCondNumber_def, inv_one, linfty_opNorm_eq_one_of_mem_rowStochastic hS_mem, mul_one]
  have hShat₁_not : ¬ IsUnit Shat₁ := by
    intro h
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h
    simp [Shat₁, det_diagonal] at hdet
  have hnorm_diag : ∀ a : ℝ, ‖diagonal ![a, (1 : ℝ)] - 1‖ = |a - 1| := fun a ↦ by
    have hsub : diagonal ![a, (1 : ℝ)] - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        diagonal ![a - 1, (0 : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hsub, linfty_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm ![a - 1, (0 : ℝ)] 0
  refine ⟨⟨hS_mem, hS_dom⟩, ⟨hShat₁_not, ?_⟩, ⟨one_mulVec x, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simpa using hnorm_diag 0
  · ext i; fin_cases i <;> simp [Shat₂, xhat₂, x, mulVec_diagonal]
  · rw [hnorm_diag (1 / 2)]; norm_num
  · rw [hS_cond, hnorm_diag (1 / 2)]
    have hdx : ‖xhat₂ - x‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [xhat₂, x]; norm_num
      · exact (by norm_num : (1 : ℝ) ≤ |2 - 1|).trans
          (by simpa [xhat₂, x] using norm_le_pi_norm (xhat₂ - x) 0)
    rw [hdx, sub_self, norm_zero, zero_div, add_zero]
    norm_num
  · ext i; fin_cases i <;> simp [Shat₃, xhat₃, x, mulVec_diagonal]
  · rw [hnorm_diag (1 / 4)]; norm_num
  · rw [hnorm_diag (1 / 4)]
    have hdx : ‖xhat₃ - x‖ = 3 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [xhat₃, x]; norm_num
      · exact (by norm_num : (3 : ℝ) ≤ |4 - 1|).trans
          (by simpa [xhat₃, x] using norm_le_pi_norm (xhat₃ - x) 0)
    rw [hdx, sub_self, norm_zero, zero_div, add_zero]
    norm_num

end Witnesses

end Matrix
