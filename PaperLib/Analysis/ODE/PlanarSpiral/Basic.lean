module

public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Planar Focus Invariants, Spiral Normal Form, and Autonomous Equilibrium Avoidance

Algebraic invariants and explicit real normal-form equivalences for `2 × 2` planar focus matrices
(`M.trace ^ 2 < 4 * M.det`), together with two-sided equilibrium uniqueness and finite-time
equilibrium avoidance for autonomous differential equations in arbitrary real normed spaces.

## Main declarations

* **Planar focus invariants and canonical spiral operator**:
  `ODE.focusRealPart`, `ODE.focusFreq`, `ODE.focusSpiralCLM`,
  `ODE.focusFreq_pos`, `ODE.focusRealPart_lt_zero`, `ODE.focusFreq_sq`,
  `ODE.focusRealPart_sq_add_focusFreq_sq`, `ODE.det_pos_of_focus`,
  `ODE.sub_sq_add_four_mul_offDiag_lt_zero`, `ODE.offDiag_mul_neg_of_focus`,
  `ODE.apply_zero_one_ne_zero_of_focus`, `ODE.apply_one_zero_ne_zero_of_focus`,
  `ODE.charpoly_finTwo_focus`.
* **Explicit real spiral normal forms**:
  `ODE.focusNormalCLE`, `ODE.focusNormalCLE_conj_prodMatrixCLM`,
  `ODE.focusNormalCLE_conj_eq_focusSpiralCLM`,
  `ODE.focusNormalFinTwoCLE`, `ODE.focusNormalFinTwoCLE_conj_mulVec`,
  `ODE.focusNormalFinTwoCLE_conj_mulVecLin`.
* **Two-sided autonomous ODE equilibrium avoidance**:
  `ODE.eq_equilibrium_on_of_isOpen_isPreconnected_of_locallyLipschitz`,
  `ODE.eq_equilibrium_on_Ioi_of_locallyLipschitz`,
  `ODE.eq_equilibrium_of_locallyLipschitz`,
  `ODE.ne_equilibrium_on_Ioi_of_locallyLipschitz`,
  `ODE.ne_equilibrium_on_Ioi_of_contDiffAt`,
  `ODE.ne_equilibrium_of_locallyLipschitz`,
  `ODE.ne_equilibrium_of_contDiffAt`,
  `ODE.ne_equilibrium_of_tendsto_atBot_ne_of_locallyLipschitz`,
  `ODE.ne_equilibrium_of_tendsto_atBot_ne`,
  `ODE.exists_nonLipschitz_equilibrium_extinction`.

## References

* Valentin Pellhammer, *Oscillating Shock Profiles in Relativistic Fluid Dynamics*,
  arXiv:2301.11743 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Planar Focus Invariants and Canonical Spiral Operator -/

section FocusInvariants

/-- Real part `M.trace / 2` of the eigenvalues of a `2 × 2` real matrix `M` in the focus regime. -/
noncomputable def focusRealPart (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  M.trace / 2

/-- Explicit defining formula for `ODE.focusRealPart`. -/
theorem focusRealPart_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    focusRealPart M = M.trace / 2 := rfl

@[simp, grind =]
theorem focusRealPart_zero : focusRealPart 0 = 0 := by
  simp [focusRealPart_def]

@[simp, grind =]
theorem focusRealPart_neg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    focusRealPart (-M) = -focusRealPart M := by
  simp only [focusRealPart_def, Matrix.trace_neg, neg_div]

@[simp, grind =]
theorem focusRealPart_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) :
    focusRealPart Mᵀ = focusRealPart M := by
  simp only [focusRealPart_def, Matrix.trace_transpose]

@[simp, grind =]
theorem focusRealPart_lt_zero_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    focusRealPart M < 0 ↔ M.trace < 0 := by
  rw [focusRealPart_def]
  constructor <;> intro h <;> linarith

/-- The focus real part `M.trace / 2` is strictly negative whenever `M.trace < 0`. -/
theorem focusRealPart_lt_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : M.trace < 0) :
    focusRealPart M < 0 :=
  focusRealPart_lt_zero_iff.mpr htr

/-- Angular frequency `√(M.det - M.trace ^ 2 / 4)` of a `2 × 2` real matrix `M` in the focus
regime (`0` outside `M.trace ^ 2 < 4 * M.det` by totalization of `Real.sqrt`). -/
noncomputable def focusFreq (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (M.det - M.trace ^ 2 / 4)

/-- Explicit defining formula for `ODE.focusFreq`. -/
theorem focusFreq_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    focusFreq M = Real.sqrt (M.det - M.trace ^ 2 / 4) := rfl

/-- `ODE.focusFreq` is always nonnegative. -/
theorem focusFreq_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ focusFreq M :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem focusFreq_zero : focusFreq 0 = 0 := by
  simp [focusFreq_def]

@[simp, grind =]
theorem focusFreq_neg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    focusFreq (-M) = focusFreq M := by
  simp only [focusFreq_def, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.neg_apply]
  congr 1
  ring

@[simp, grind =]
theorem focusFreq_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) :
    focusFreq Mᵀ = focusFreq M := by
  simp only [focusFreq_def, Matrix.det_transpose, Matrix.trace_transpose]

@[simp, grind =]
theorem focusFreq_pos_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    0 < focusFreq M ↔ M.trace ^ 2 < 4 * M.det := by
  rw [focusFreq_def, Real.sqrt_pos]
  constructor <;> intro h <;> linarith

/-- In the strict focus regime `M.trace ^ 2 < 4 * M.det`, `ODE.focusFreq M` is strictly
positive. -/
theorem focusFreq_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hdisc : M.trace ^ 2 < 4 * M.det) :
    0 < focusFreq M :=
  focusFreq_pos_iff.mpr hdisc

/-- In the strict focus regime `M.trace ^ 2 < 4 * M.det`, `ODE.focusFreq M` is nonzero. -/
theorem focusFreq_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hdisc : M.trace ^ 2 < 4 * M.det) :
    focusFreq M ≠ 0 :=
  (focusFreq_pos hdisc).ne'

/-- When `M.trace ^ 2 ≤ 4 * M.det`, squaring `ODE.focusFreq M` recovers `M.det - M.trace ^ 2 / 4`.
-/
theorem focusFreq_sq_of_le {M : Matrix (Fin 2) (Fin 2) ℝ} (hdisc : M.trace ^ 2 ≤ 4 * M.det) :
    focusFreq M ^ 2 = M.det - M.trace ^ 2 / 4 :=
  Real.sq_sqrt (by linarith)

/-- In the strict focus regime `M.trace ^ 2 < 4 * M.det`,
`focusFreq M ^ 2 = M.det - M.trace ^ 2 / 4`. -/
theorem focusFreq_sq {M : Matrix (Fin 2) (Fin 2) ℝ} (hdisc : M.trace ^ 2 < 4 * M.det) :
    focusFreq M ^ 2 = M.det - M.trace ^ 2 / 4 :=
  focusFreq_sq_of_le hdisc.le

/-- When `M.trace ^ 2 ≤ 4 * M.det`, `focusRealPart M ^ 2 + focusFreq M ^ 2 = M.det`. -/
theorem focusRealPart_sq_add_focusFreq_sq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 ≤ 4 * M.det) :
    focusRealPart M ^ 2 + focusFreq M ^ 2 = M.det := by
  rw [focusRealPart_def, focusFreq_sq_of_le hdisc]
  ring

@[simp, grind =]
theorem focusRealPart_stableFocusMatrix : focusRealPart stableFocusMatrix = -1 := by
  rw [focusRealPart_def, stableFocusMatrix_trace]
  norm_num

@[simp, grind =]
theorem focusFreq_stableFocusMatrix : focusFreq stableFocusMatrix = 1 := by
  rw [focusFreq_def, stableFocusMatrix_det, stableFocusMatrix_trace]
  norm_num

/-- Every `2 × 2` real matrix satisfying `M.trace ^ 2 < 4 * M.det` has strictly positive
determinant. -/
theorem det_pos_of_focus {M : Matrix (Fin 2) (Fin 2) ℝ} (hdisc : M.trace ^ 2 < 4 * M.det) :
    0 < M.det := by
  nlinarith [sq_nonneg M.trace]

/-- Entrywise expansion `(M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 < 0` of the focus condition
`M.trace ^ 2 < 4 * M.det`. -/
theorem sub_sq_add_four_mul_offDiag_lt_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 < 4 * M.det) :
    (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 < 0 := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hdisc
  linarith

/-- In the focus regime `M.trace ^ 2 < 4 * M.det`, the off-diagonal entries of `M` have strictly
negative product `M 0 1 * M 1 0 < 0`. -/
theorem offDiag_mul_neg_of_focus {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 < 4 * M.det) :
    M 0 1 * M 1 0 < 0 := by
  nlinarith [sub_sq_add_four_mul_offDiag_lt_zero hdisc, sq_nonneg (M 0 0 - M 1 1)]

/-- In the focus regime `M.trace ^ 2 < 4 * M.det`, the upper-right entry `M 0 1` is nonzero. -/
theorem apply_zero_one_ne_zero_of_focus {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 < 4 * M.det) :
    M 0 1 ≠ 0 :=
  left_ne_zero_of_mul (offDiag_mul_neg_of_focus hdisc).ne

/-- In the focus regime `M.trace ^ 2 < 4 * M.det`, the lower-left entry `M 1 0` is nonzero. -/
theorem apply_one_zero_ne_zero_of_focus {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 < 4 * M.det) :
    M 1 0 ≠ 0 :=
  right_ne_zero_of_mul (offDiag_mul_neg_of_focus hdisc).ne

/-- **Characteristic roots of a planar focus**: whenever `M.trace ^ 2 < 4 * M.det` (whether stable,
center, or unstable), the complex characteristic polynomial of `M` has the exact conjugate pair of
roots `focusRealPart M ± i * focusFreq M`. -/
theorem charpoly_finTwo_focus {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 < 4 * M.det) (μ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ⟨focusRealPart M, focusFreq M⟩ ∨ μ = ⟨focusRealPart M, -focusFreq M⟩ := by
  let μ₁ : ℂ := ⟨focusRealPart M, focusFreq M⟩
  let μ₂ : ℂ := ⟨focusRealPart M, -focusFreq M⟩
  have hsum : μ₁ + μ₂ = (M.trace : ℂ) := by
    apply Complex.ext
    · simp only [μ₁, μ₂, Complex.add_re, Complex.ofReal_re, focusRealPart_def]
      ring
    · simp only [μ₁, μ₂, Complex.add_im, Complex.ofReal_im, add_neg_cancel]
  have hprod : μ₁ * μ₂ = (M.det : ℂ) := by
    apply Complex.ext
    · simp only [μ₁, μ₂, Complex.mul_re, Complex.ofReal_re]
      linarith [focusRealPart_sq_add_focusFreq_sq hdisc.le]
    · simp only [μ₁, μ₂, Complex.mul_im, Complex.ofReal_im]
      ring
  rw [isPlanarCharRoot_iff_charpoly, isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two,
    show μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = (μ - μ₁) * (μ - μ₂) by
      rw [← hsum, ← hprod]; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Canonical planar spiral continuous linear map on `ℝ × ℝ` with radial rate `α` and angular
frequency `ω`, mapping `(p₁, p₂) ↦ (α * p₁ - ω * p₂, ω * p₁ + α * p₂)`. -/
def focusSpiralCLM (α ω : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (α • ContinuousLinearMap.fst ℝ ℝ ℝ - ω • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ω • ContinuousLinearMap.fst ℝ ℝ ℝ + α • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Explicit defining formula for `ODE.focusSpiralCLM`. -/
theorem focusSpiralCLM_def (α ω : ℝ) :
    focusSpiralCLM α ω =
      (α • ContinuousLinearMap.fst ℝ ℝ ℝ - ω • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ω • ContinuousLinearMap.fst ℝ ℝ ℝ + α • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

@[simp, grind =]
theorem focusSpiralCLM_apply (α ω : ℝ) (p : ℝ × ℝ) :
    focusSpiralCLM α ω p = (α * p.1 - ω * p.2, ω * p.1 + α * p.2) := rfl

@[simp, grind =]
theorem focusSpiralCLM_zero : focusSpiralCLM 0 0 = 0 :=
  ContinuousLinearMap.ext fun p ↦ by simp

end FocusInvariants

/-! ### 2. Explicit Real Spiral Normal Form (`ContinuousLinearEquiv`) -/

section SpiralNormalForm

/-- Explicit continuous linear equivalence on `ℝ × ℝ` conjugating `ODE.prodMatrixCLM M` (for any
`2 × 2` real matrix `M` satisfying `M.trace ^ 2 < 4 * M.det`) to the canonical spiral normal form
`(p₁, p₂) ↦ (focusRealPart M * p₁ - focusFreq M * p₂, focusFreq M * p₁ + focusRealPart M * p₂)`,
constructed from the basis columns `(-M 0 1, (M 0 0 - M 1 1) / 2)` and `(0, focusFreq M)`. -/
noncomputable def focusNormalCLE (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  have hb : M 0 1 ≠ 0 := apply_zero_one_ne_zero_of_focus hdisc
  have hω : focusFreq M ≠ 0 := focusFreq_ne_zero hdisc
  ContinuousLinearEquiv.ofContinuousLinearMap
    (((-M 0 1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((M 0 0 - M 1 1) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        focusFreq M • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (((-1 / M 0 1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((M 0 0 - M 1 1) / (2 * M 0 1 * focusFreq M)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / focusFreq M) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (ContinuousLinearMap.ext fun q ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ext
      · field_simp [hb]
      · field_simp [hb, hω]; ring)
    (ContinuousLinearMap.ext fun p ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ext
      · field_simp [hb]
      · field_simp [hb, hω]; ring)

/-- Explicit defining formula for `ODE.focusNormalCLE` on evaluations. -/
theorem focusNormalCLE_def (M : Matrix (Fin 2) (Fin 2) ℝ) (hdisc : M.trace ^ 2 < 4 * M.det) :
    ⇑(focusNormalCLE M hdisc) =
      fun p : ℝ × ℝ ↦ (-M 0 1 * p.1, (M 0 0 - M 1 1) / 2 * p.1 + focusFreq M * p.2) := rfl

/-- Explicit forward evaluation formula for `ODE.focusNormalCLE`. -/
theorem focusNormalCLE_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (hdisc : M.trace ^ 2 < 4 * M.det)
    (p : ℝ × ℝ) :
    focusNormalCLE M hdisc p =
      (-M 0 1 * p.1, (M 0 0 - M 1 1) / 2 * p.1 + focusFreq M * p.2) := rfl

/-- Explicit inverse evaluation formula for `(ODE.focusNormalCLE M hdisc).symm`. -/
theorem focusNormalCLE_symm_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) (q : ℝ × ℝ) :
    (focusNormalCLE M hdisc).symm q =
      (-1 / M 0 1 * q.1,
        (M 0 0 - M 1 1) / (2 * M 0 1 * focusFreq M) * q.1 + 1 / focusFreq M * q.2) := rfl

/-- **Real spiral normal-form conjugation on `ℝ × ℝ`**: `ODE.focusNormalCLE M hdisc` conjugates
`ODE.prodMatrixCLM M` to the canonical spiral map with parameters `ODE.focusRealPart M` and
`ODE.focusFreq M`. -/
@[grind =]
theorem focusNormalCLE_conj_prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) (p : ℝ × ℝ) :
    (focusNormalCLE M hdisc).symm (prodMatrixCLM M (focusNormalCLE M hdisc p)) =
      (focusRealPart M * p.1 - focusFreq M * p.2,
        focusFreq M * p.1 + focusRealPart M * p.2) := by
  have hω_sq : focusFreq M ^ 2 = M 0 0 * M 1 1 - M 0 1 * M 1 0 - (M 0 0 + M 1 1) ^ 2 / 4 := by
    simpa only [Matrix.det_fin_two, Matrix.trace_fin_two] using focusFreq_sq hdisc
  have hα : focusRealPart M = (M 0 0 + M 1 1) / 2 := by
    simp only [focusRealPart_def, Matrix.trace_fin_two]
  have hcomm : prodMatrixCLM M (focusNormalCLE M hdisc p) =
      focusNormalCLE M hdisc
        (focusRealPart M * p.1 - focusFreq M * p.2,
          focusFreq M * p.1 + focusRealPart M * p.2) := by
    simp only [focusNormalCLE_apply, prodMatrixCLM_apply, hα]
    ext
    · ring
    · linear_combination -p.1 * hω_sq
  rw [hcomm, ContinuousLinearEquiv.symm_apply_apply]

/-- Operator-level conjugation identity between `ODE.prodMatrixCLM M` and `ODE.focusSpiralCLM`. -/
@[simp, grind =]
theorem focusNormalCLE_conj_eq_focusSpiralCLM (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) :
    ((focusNormalCLE M hdisc).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
      ((prodMatrixCLM M).comp (focusNormalCLE M hdisc : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) =
      focusSpiralCLM (focusRealPart M) (focusFreq M) :=
  ContinuousLinearMap.ext fun p ↦ focusNormalCLE_conj_prodMatrixCLM M hdisc p

/-- Explicit continuous linear equivalence on `Fin 2 → ℝ` conjugating
`M.mulVecLin.toContinuousLinearMap` (when `M.trace ^ 2 < 4 * M.det`) to the canonical planar spiral
normal form. -/
noncomputable def focusNormalFinTwoCLE (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans
    ((focusNormalCLE M hdisc).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm)

/-- Explicit defining formula for `ODE.focusNormalFinTwoCLE`. -/
theorem focusNormalFinTwoCLE_def (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) :
    focusNormalFinTwoCLE M hdisc =
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans
        ((focusNormalCLE M hdisc).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm) := rfl

/-- Forward evaluation of `ODE.focusNormalFinTwoCLE` via `ContinuousLinearEquiv.finTwoArrow`. -/
theorem focusNormalFinTwoCLE_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) (y : Fin 2 → ℝ) :
    focusNormalFinTwoCLE M hdisc y =
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
        (focusNormalCLE M hdisc (ContinuousLinearEquiv.finTwoArrow ℝ ℝ y)) := rfl

/-- Inverse evaluation of `(ODE.focusNormalFinTwoCLE M hdisc).symm` via
`ContinuousLinearEquiv.finTwoArrow`. -/
theorem focusNormalFinTwoCLE_symm_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) (z : Fin 2 → ℝ) :
    (focusNormalFinTwoCLE M hdisc).symm z =
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
        ((focusNormalCLE M hdisc).symm (ContinuousLinearEquiv.finTwoArrow ℝ ℝ z)) := rfl

private lemma finTwoArrow_mulVec_symm (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    ContinuousLinearEquiv.finTwoArrow ℝ ℝ
      (M *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p) =
      prodMatrixCLM M p := by
  ext <;> simp [ContinuousLinearEquiv.finTwoArrow_apply,
    ContinuousLinearEquiv.finTwoArrow_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Real spiral normal-form matrix-vector conjugation on `Fin 2 → ℝ`** (`simp`-normal form). -/
@[simp, grind =]
theorem focusNormalFinTwoCLE_conj_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) (y : Fin 2 → ℝ) :
    (focusNormalFinTwoCLE M hdisc).symm (M *ᵥ focusNormalFinTwoCLE M hdisc y) =
      fun i ↦ if i = 0 then focusRealPart M * y 0 - focusFreq M * y 1
        else focusFreq M * y 0 + focusRealPart M * y 1 := by
  rw [focusNormalFinTwoCLE_apply, focusNormalFinTwoCLE_symm_apply, finTwoArrow_mulVec_symm,
    focusNormalCLE_conj_prodMatrixCLM]
  ext i
  fin_cases i <;> simp [ContinuousLinearEquiv.finTwoArrow_apply,
    ContinuousLinearEquiv.finTwoArrow_symm_apply]

/-- **Real spiral normal-form conjugation on `Fin 2 → ℝ`**: `ODE.focusNormalFinTwoCLE M hdisc`
conjugates `M.mulVecLin.toContinuousLinearMap` to
`fun y i ↦ if i = 0 then focusRealPart M * y 0 - focusFreq M * y 1
else focusFreq M * y 0 + focusRealPart M * y 1`. -/
@[grind =]
theorem focusNormalFinTwoCLE_conj_mulVecLin (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 < 4 * M.det) (y : Fin 2 → ℝ) :
    (focusNormalFinTwoCLE M hdisc).symm
        (M.mulVecLin.toContinuousLinearMap (focusNormalFinTwoCLE M hdisc y)) =
      fun i ↦ if i = 0 then focusRealPart M * y 0 - focusFreq M * y 1
        else focusFreq M * y 0 + focusRealPart M * y 1 := by
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecBilin_apply,
    focusNormalFinTwoCLE_conj_mulVec]

end SpiralNormalForm

/-! ### 3. Two-Sided Autonomous ODE Equilibrium Avoidance -/

section EquilibriumAvoidance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two-sided equilibrium uniqueness on open connected intervals**: if `f : E → E` satisfies
`f x₀ = 0` and is locally Lipschitz near `x₀`, and `γ : ℝ → E` solves `γ'(t) = f(γ(t))` on an open
preconnected set `I ⊆ ℝ` with `γ t₀ = x₀` at some `t₀ ∈ I`, then `γ t = x₀` for all `t ∈ I`. -/
theorem eq_equilibrium_on_of_isOpen_isPreconnected_of_locallyLipschitz
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    {f : E → E} {x₀ : E} (hf0 : f x₀ = 0)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    {γ : ℝ → E} (hγ : ∀ t ∈ I, HasDerivAt γ (f (γ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ0 : γ t₀ = x₀) :
    ∀ t ∈ I, γ t = x₀ := by
  obtain ⟨U, hU, K, hK⟩ := hlip
  let I₀ : Set ℝ := {t ∈ I | γ t = x₀}
  let I₁ : Set ℝ := {t ∈ I | γ t ≠ x₀}
  have hI₀_open : IsOpen I₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨htI, ht_eq⟩
    have hI_nhds : I ∈ 𝓝 t := hI_open.mem_nhds htI
    have hγU : ∀ᶠ s in 𝓝 t, γ s ∈ U :=
      (hγ t htI).continuousAt.eventually (ht_eq.symm ▸ hU)
    have h_ev_eq : γ =ᶠ[𝓝 t] fun _ ↦ x₀ :=
      ODE_solution_unique_of_eventually (v := fun _ ↦ f) (s := fun _ ↦ U) (K := K)
        (Eventually.of_forall fun _ ↦ hK)
        (by filter_upwards [hI_nhds, hγU] with s hsI hsU; exact ⟨hγ s hsI, hsU⟩)
        (Eventually.of_forall fun s ↦
          ⟨by rw [hf0]; exact hasDerivAt_const s x₀, mem_of_mem_nhds hU⟩)
        ht_eq
    filter_upwards [hI_nhds, h_ev_eq] with s hsI hs_eq
    exact ⟨hsI, hs_eq⟩
  have hI₁_open : IsOpen I₁ := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨htI, ht_ne⟩
    filter_upwards [hI_open.mem_nhds htI, (hγ t htI).continuousAt.eventually_ne ht_ne]
      with s hsI hs_ne
    exact ⟨hsI, hs_ne⟩
  have hdisj : Disjoint I₀ I₁ := disjoint_left.mpr fun _ h₀ h₁ ↦ h₁.2 h₀.2
  have hcov : I ⊆ I₀ ∪ I₁ := fun t ht ↦
    (em (γ t = x₀)).imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ ⟨ht, h⟩)
  rcases hI_conn.subset_or_subset hI₀_open hI₁_open hdisj hcov with hsub₀ | hsub₁
  · exact fun t ht ↦ (hsub₀ ht).2
  · exact False.elim ((hsub₁ ht₀).2 hγ0)

/-- **Two-sided equilibrium uniqueness on `(a, ∞)`**: if `f x₀ = 0`, `f` is locally Lipschitz near
`x₀`, `γ'(t) = f(γ(t))` on `Ioi a`, and `γ t₀ = x₀` for some `t₀ ∈ Ioi a`, then `γ t = x₀` for all
`t ∈ Ioi a`. -/
theorem eq_equilibrium_on_Ioi_of_locallyLipschitz {a : ℝ} {f : E → E} {x₀ : E}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    {γ : ℝ → E} (hγ : ∀ t ∈ Ioi a, HasDerivAt γ (f (γ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioi a) (hγ0 : γ t₀ = x₀) :
    ∀ t ∈ Ioi a, γ t = x₀ :=
  eq_equilibrium_on_of_isOpen_isPreconnected_of_locallyLipschitz
    isOpen_Ioi isPreconnected_Ioi hf0 hlip hγ ht₀ hγ0

/-- **Global two-sided equilibrium uniqueness on `ℝ`**: if `f x₀ = 0`, `f` is locally Lipschitz
near `x₀`, `γ'(t) = f(γ(t))` for all `t : ℝ`, and `∃ t₀, γ t₀ = x₀`, then `∀ t : ℝ, γ t = x₀`. -/
theorem eq_equilibrium_of_locallyLipschitz {f : E → E} {x₀ : E}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    {γ : ℝ → E} (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (hγ0 : ∃ t₀ : ℝ, γ t₀ = x₀) :
    ∀ t : ℝ, γ t = x₀ := by
  obtain ⟨t₀, ht₀⟩ := hγ0
  intro t
  exact eq_equilibrium_on_of_isOpen_isPreconnected_of_locallyLipschitz
    isOpen_univ isPreconnected_univ hf0 hlip (fun s _ ↦ hγ s) (mem_univ t₀) ht₀ t (mem_univ t)

/-- **Equilibrium avoidance on `(a, ∞)` (locally Lipschitz form)**: if `f x₀ = 0`, `f` is locally
Lipschitz near `x₀`, `γ'(t) = f(γ(t))` on `Ioi a`, and `γ t₁ ≠ x₀` at some `t₁ ∈ Ioi a`, then
`γ t ≠ x₀` for all `t ∈ Ioi a`. -/
theorem ne_equilibrium_on_Ioi_of_locallyLipschitz {a : ℝ} {f : E → E} {x₀ : E}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    {γ : ℝ → E} (hγ : ∀ t ∈ Ioi a, HasDerivAt γ (f (γ t)) t)
    (hne : ∃ t₁ ∈ Ioi a, γ t₁ ≠ x₀) :
    ∀ t ∈ Ioi a, γ t ≠ x₀ := by
  obtain ⟨t₁, ht₁, hγ₁⟩ := hne
  exact fun t ht hγt ↦ hγ₁ (eq_equilibrium_on_Ioi_of_locallyLipschitz hf0 hlip hγ ht hγt t₁ ht₁)

/-- **Equilibrium avoidance on `(a, ∞)` (`C¹` form)**: if `f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`,
`γ'(t) = f(γ(t))` on `Ioi a`, and `γ t₁ ≠ x₀` at some `t₁ ∈ Ioi a`, then `γ t ≠ x₀` for all
`t ∈ Ioi a`. -/
theorem ne_equilibrium_on_Ioi_of_contDiffAt {a : ℝ} {f : E → E} {x₀ : E}
    (hf0 : f x₀ = 0) (hfc1 : ContDiffAt ℝ 1 f x₀)
    {γ : ℝ → E} (hγ : ∀ t ∈ Ioi a, HasDerivAt γ (f (γ t)) t)
    (hne : ∃ t₁ ∈ Ioi a, γ t₁ ≠ x₀) :
    ∀ t ∈ Ioi a, γ t ≠ x₀ :=
  let ⟨K, U, hU, hK⟩ := hfc1.exists_lipschitzOnWith
  ne_equilibrium_on_Ioi_of_locallyLipschitz hf0 ⟨U, hU, K, hK⟩ hγ hne

/-- **Global equilibrium avoidance on `ℝ` (locally Lipschitz form)**: if `f x₀ = 0`, `f` is locally
Lipschitz near `x₀`, `γ'(t) = f(γ(t))` for all `t : ℝ`, and `∃ t₁, γ t₁ ≠ x₀`, then
`∀ t : ℝ, γ t ≠ x₀`. -/
theorem ne_equilibrium_of_locallyLipschitz {f : E → E} {x₀ : E}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    {γ : ℝ → E} (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (hne : ∃ t₁ : ℝ, γ t₁ ≠ x₀) :
    ∀ t : ℝ, γ t ≠ x₀ := by
  obtain ⟨t₁, hγ₁⟩ := hne
  exact fun t hγt ↦ hγ₁ (eq_equilibrium_of_locallyLipschitz hf0 hlip hγ ⟨t, hγt⟩ t₁)

/-- **Global equilibrium avoidance on `ℝ` (`C¹` form)**: if `f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`,
`γ'(t) = f(γ(t))` for all `t : ℝ`, and `∃ t₁, γ t₁ ≠ x₀`, then `∀ t : ℝ, γ t ≠ x₀`. -/
theorem ne_equilibrium_of_contDiffAt {f : E → E} {x₀ : E}
    (hf0 : f x₀ = 0) (hfc1 : ContDiffAt ℝ 1 f x₀)
    {γ : ℝ → E} (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (hne : ∃ t₁ : ℝ, γ t₁ ≠ x₀) :
    ∀ t : ℝ, γ t ≠ x₀ :=
  let ⟨K, U, hU, hK⟩ := hfc1.exists_lipschitzOnWith
  ne_equilibrium_of_locallyLipschitz hf0 ⟨U, hU, K, hK⟩ hγ hne

/-- **Heteroclinic / backward-limit equilibrium avoidance (locally Lipschitz form)**: if `f x₀ = 0`,
`f` is locally Lipschitz near `x₀`, `γ'(t) = f(γ(t))` for all `t : ℝ`, and
`Tendsto γ atBot (𝓝 x₁)` with `x₁ ≠ x₀`, then `γ t ≠ x₀` for all `t : ℝ`. -/
theorem ne_equilibrium_of_tendsto_atBot_ne_of_locallyLipschitz {f : E → E} {x₀ x₁ : E}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    {γ : ℝ → E} (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (hlim : Tendsto γ atBot (𝓝 x₁)) (hne : x₁ ≠ x₀) :
    ∀ t : ℝ, γ t ≠ x₀ := fun t hγt ↦ by
  have hall : γ = fun _ ↦ x₀ := funext (eq_equilibrium_of_locallyLipschitz hf0 hlip hγ ⟨t, hγt⟩)
  exact hne (tendsto_nhds_unique hlim (hall ▸ tendsto_const_nhds))

/-- **Heteroclinic / backward-limit equilibrium avoidance (`C¹` form)**: if `f x₀ = 0`,
`ContDiffAt ℝ 1 f x₀`, `γ'(t) = f(γ(t))` for all `t : ℝ`, and `Tendsto γ atBot (𝓝 x₁)` with
`x₁ ≠ x₀`, then `γ t ≠ x₀` for all `t : ℝ`. -/
theorem ne_equilibrium_of_tendsto_atBot_ne {f : E → E} {x₀ x₁ : E}
    (hf0 : f x₀ = 0) (hfc1 : ContDiffAt ℝ 1 f x₀)
    {γ : ℝ → E} (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (hlim : Tendsto γ atBot (𝓝 x₁)) (hne : x₁ ≠ x₀) :
    ∀ t : ℝ, γ t ≠ x₀ :=
  let ⟨K, U, hU, hK⟩ := hfc1.exists_lipschitzOnWith
  ne_equilibrium_of_tendsto_atBot_ne_of_locallyLipschitz hf0 ⟨U, hU, K, hK⟩ hγ hlim hne

/-- **Sharpness of local Lipschitz regularity for equilibrium avoidance**: the continuous Hölder
scalar vector field `f(u) = -2 * √(max u 0)` satisfies `f 0 = 0`, yet admits a globally
differentiable solution `γ : ℝ → ℝ` of `γ'(t) = f(γ(t))` with `γ 0 = 1 ≠ 0` and `γ 1 = 0`. -/
theorem exists_nonLipschitz_equilibrium_extinction :
    let f : ℝ → ℝ := fun u ↦ -2 * Real.sqrt (max u 0)
    Continuous f ∧ f 0 = 0 ∧
      ∃ γ : ℝ → ℝ, (∀ t : ℝ, HasDerivAt γ (f (γ t)) t) ∧ γ 0 ≠ 0 ∧ γ 1 = 0 := by
  intro f
  refine ⟨by dsimp [f]; fun_prop, by simp [f],
    fun t ↦ if t ≤ 1 then (1 - t) ^ 2 else 0, fun t ↦ ?_, by norm_num, by norm_num⟩
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have h_ev : (fun s : ℝ ↦ if s ≤ 1 then (1 - s) ^ 2 else 0) =ᶠ[𝓝 t] fun s ↦ (1 - s) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact ite_eq_left hs.le
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t := by
      simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring)
    refine (hd.congr_of_eventuallyEq h_ev).congr_deriv ?_
    have hnn : 0 ≤ 1 - t := by linarith
    simp only [f, ite_eq_left hlt.le, max_eq_left (sq_nonneg (1 - t)), Real.sqrt_sq hnn]
  · simp only [f, le_refl, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, max_self, Real.sqrt_zero, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
    simp only [mem_ball_zero_iff, Real.norm_eq_abs, le_refl, ↓reduceIte, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_zero, sub_zero] at hh ⊢
    split_ifs with hle
    · rw [show (1 - (1 + h)) ^ 2 = h ^ 2 by ring, abs_pow, sq]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
    · rw [abs_zero]
      exact mul_nonneg hε.le (abs_nonneg h)
  · have h_ev : (fun s : ℝ ↦ if s ≤ 1 then (1 - s) ^ 2 else 0) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact ite_eq_right (not_le.mpr hs)
    have h0 : f (if t ≤ 1 then (1 - t) ^ 2 else 0) = 0 := by
      simp [f, ite_eq_right (not_le.mpr hgt)]
    rw [h0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev

end EquilibriumAvoidance

end ODE

end
