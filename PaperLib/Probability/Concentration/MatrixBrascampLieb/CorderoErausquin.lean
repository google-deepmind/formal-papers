module

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.Concentration.MatrixBrascampLieb.CompactSupportPoincare
import PaperLib.Probability.Concentration.MatrixBrascampLieb.SmoothApprox
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.PosDef

/-!
# Cordero-Erausquin's $\mathbb{R}^n$ Matrix-Weighted Brascamp--Lieb / Poincaré Inequality

This module proves Cordero-Erausquin's matrix-weighted Brascamp--Lieb / Poincaré inequality on
$\mathbb{R}^n$ (D. Cordero-Erausquin, *"On matrix-valued log-concavity and related Prékopa and
Brascamp--Lieb inequalities"*, *Advances in Mathematics*, Vol. 351 (2019), pp. 96--116,
`doi:10.1016/j.aim.2019.04.046`, Theorem 4) unconditionally under standard Lean axioms, together
with its expanded variance-decomposition corollary, zero-dimensional and constant-function base
cases, 1D Gaussian curvature-sharpness witnesses, and a smooth non-analytic witness.

## Main declarations

- `PaperLib.ProbabilityTheory.corderoErausquin_matrixPoincare`: Cordero-Erausquin's
  matrix-weighted Brascamp--Lieb / Poincaré inequality asserting that for a smooth ($C^\infty$)
  positive-definite integrable matrix weight
  `M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ` with uniform Bakry--Émery curvature
  lower bound `κ • matrixBlockMetric M g ≤ matrixCurvature M g` (`κ > 0`), every $C^1$ vector
  field `f` with integrable weighted quadratic form and Dirichlet energy satisfies
  `matrixWeightedVar M Set.univ f ≤ (1 / κ) * ∫ g, ∑ i, ∂_i f g ⬝ᵥ (M g *ᵥ ∂_i f g)`.
- `PaperLib.ProbabilityTheory.corderoErausquin_matrixPoincare_sub`: expanded second-moment form
  `(∫ g, f g ⬝ᵥ (M g *ᵥ f g)) - mean ⬝ᵥ (Z *ᵥ mean) ≤ (1 / κ) * ∫ g, ...`.
- `PaperLib.ProbabilityTheory.corderoErausquin_matrixPoincare_zero_dim`: direct proof for `n = 0`
  (`EuclideanSpace ℝ (Fin 0)`).
- `PaperLib.ProbabilityTheory.corderoErausquin_matrixPoincare_const`: direct proof for constant
  vector fields `f := fun _ ↦ c`.
- `PaperLib.ProbabilityTheory.corderoErausquin_matrixPoincare_gaussian_sharp`: proof that the 1D
  standard Gaussian weight `M g = (2 * π) ^ (-1 / 2) * exp (-‖g‖ ^ 2 / 2) • 1` and linear
  observable `f g = fun _ ↦ g 0` satisfy all hypotheses at `κ = 1` with exact equality.
- `PaperLib.ProbabilityTheory.not_corderoErausquin_matrixPoincare_of_curv_exceeds`: proof that the
  same 1D standard Gaussian witness refutes the inequality for every `κ > 1`, establishing
  sharpness of the curvature lower bound.
- `PaperLib.ProbabilityTheory.corderoErausquin_matrixPoincare_smooth_nonanalytic_apply`:
  application of `corderoErausquin_matrixPoincare` to the smooth non-analytic
  (`ContDiff ℝ ∞ M`, `¬ ContDiff ℝ ω M`) perturbed Gaussian weight
  `M g = exp (-‖g‖ ^ 2 / 2 - (1 / 100) * expNegInvGlue (g 0)) • 1` at `κ = 1 / 2`
  (with joint-hypothesis verification as an unnamed `example`).

## References

- D. Cordero-Erausquin, *"On matrix-valued log-concavity and related Prékopa and Brascamp--Lieb
  inequalities"*, *Advances in Mathematics*, Vol. 351 (2019), pp. 96--116,
  `doi:10.1016/j.aim.2019.04.046`, Theorem 4.
* Nikhil Bansal, Yunbum Kook, *A simpler proof of the Matrix Spencer Theorem*, arXiv:2609.16100
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Real
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.L2Operator
  MatrixOrder NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Zero-Dimensional and Constant-Function Base Cases -/

private def mulVecRightLM (d : ℕ) (c : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) where
  toFun A := A *ᵥ c
  map_add' A B := add_mulVec A B c
  map_smul' r A := smul_mulVec r A c

private def mulVecRightCLM (d : ℕ) (c : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
  ⟨mulVecRightLM d c, (mulVecRightLM d c).continuous_of_finiteDimensional⟩

/-- Proof under standard Lean axioms of Cordero-Erausquin's matrix-weighted Poincaré inequality in
dimension `n = 0` (`EuclideanSpace ℝ (Fin 0)`). -/
theorem corderoErausquin_matrixPoincare_zero_dim
    {d : ℕ}
    {M : EuclideanSpace ℝ (Fin 0) → Matrix (Fin d) (Fin d) ℝ}
    (hM_pos : ∀ g, (M g).PosDef)
    {κ : ℝ} (hκ : 0 < κ)
    (f : EuclideanSpace ℝ (Fin 0) → Fin d → ℝ) :
    matrixWeightedVar M Set.univ f ≤
      (1 / κ) * ∫ g, ∑ i : Fin 0,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 := by
    have hmap : (volume : Measure (EuclideanSpace ℝ (Fin 0))) =
        Measure.map (WithLp.toLp 2) (volume : Measure (Fin 0 → ℝ)) :=
      (PiLp.volume_preserving_toLp (Fin 0)).map_eq.symm
    rw [hmap, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_of_empty,
      MeasureTheory.Measure.map_dirac]
    congr 1
    exact Subsingleton.elim _ 0
  have hZ : matrixWeightTotal M Set.univ = M 0 := by
    rw [matrixWeightTotal_def, setIntegral_univ, hvol, integral_dirac]
  have hmean : matrixWeightedMean M Set.univ f = f 0 := by
    rw [matrixWeightedMean_def, hZ, setIntegral_univ, hvol, integral_dirac, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (Ne.isUnit (hM_pos 0).det_pos.ne'), one_mulVec]
  have hvar : matrixWeightedVar M Set.univ f = 0 := by
    rw [matrixWeightedVar_def, hmean, setIntegral_univ, hvol, integral_dirac]
    simp
  have hrhs :
      (∫ g : EuclideanSpace ℝ (Fin 0), ∑ i : Fin 0,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) = 0 := by
    simp
  rw [hvar, hrhs]
  exact mul_nonneg (one_div_nonneg.mpr hκ.le) le_rfl

/-- Proof under standard Lean axioms of Cordero-Erausquin's matrix-weighted Poincaré inequality for
any constant vector field `f := fun _ ↦ c`. -/
theorem corderoErausquin_matrixPoincare_const
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M)
    (hM_pos : ∀ g, (M g).PosDef)
    (hM_int : Integrable M volume)
    {κ : ℝ} (hκ : 0 < κ)
    (c : Fin d → ℝ) :
    let f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ := fun _ ↦ c
    matrixWeightedVar M Set.univ f ≤
      (1 / κ) * ∫ g, ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  intro f
  have hZ_pos : (matrixWeightTotal M Set.univ).PosDef :=
    posDef_matrixWeightTotal M Set.univ ⟨0, Set.mem_univ 0⟩ isOpen_univ
      hM_cont.continuousOn hM_int.integrableOn (fun g _ ↦ hM_pos g)
  have hcomm := (mulVecRightCLM d c).integral_comp_comm (hM_int.integrableOn (s := Set.univ))
  have hmean : matrixWeightedMean M Set.univ f = c := by
    rw [matrixWeightedMean_def]
    change (matrixWeightTotal M Set.univ)⁻¹ *ᵥ
      (∫ g in Set.univ, mulVecRightCLM d c (M g)) = c
    rw [hcomm]
    change (matrixWeightTotal M Set.univ)⁻¹ *ᵥ (matrixWeightTotal M Set.univ *ᵥ c) = c
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hZ_pos.det_pos.ne'), one_mulVec]
  have hvar : matrixWeightedVar M Set.univ f = 0 := by
    rw [matrixWeightedVar_def, hmean]
    simp [f]
  have hrhs :
      (∫ g : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) = 0 := by
    have hf_deriv : ∀ g, fderiv ℝ f g = 0 := fun g ↦ fderiv_const_apply c
    simp [hf_deriv]
  rw [hvar, hrhs]
  exact mul_nonneg (one_div_nonneg.mpr hκ.le) le_rfl

/-! ### 2. Cordero-Erausquin's $\mathbb{R}^n$ Matrix-Weighted Poincaré Theorem and Corollary -/

/-- **Cordero-Erausquin matrix-weighted Brascamp--Lieb / Poincaré inequality on `ℝⁿ`**
(D. Cordero-Erausquin, *"On matrix-valued log-concavity and related Prékopa and Brascamp--Lieb
inequalities"*, *Advances in Mathematics*, Vol. 351 (2019), pp. 96--116,
`doi:10.1016/j.aim.2019.04.046`, Theorem 4). If
`M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ` is smooth (`C^∞`), pointwise positive
definite, and Lebesgue integrable on `ℝⁿ` with Bakry--Émery curvature bound
`κ • matrixBlockMetric M g ≤ matrixCurvature M g` for all `g` and some `κ > 0`, then every `C^1`
map `f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ` with integrable weighted quadratic form and
Dirichlet energy satisfies
`matrixWeightedVar M Set.univ f ≤ (1 / κ) * ∫ g, ∑ i, ∂_i f g ⬝ᵥ (M g *ᵥ ∂_i f g)`. -/
theorem corderoErausquin_matrixPoincare
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M)
    (hM_pos : ∀ g, (M g).PosDef)
    (hM_int : Integrable M volume)
    {κ : ℝ} (hκ : 0 < κ)
    (hcurv : ∀ g, κ • matrixBlockMetric M g ≤ matrixCurvature M g)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_diff : ContDiff ℝ 1 f)
    (hf_int : Integrable (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) volume)
    (hgrad_int : Integrable (fun g ↦ ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) volume) :
    matrixWeightedVar M Set.univ f ≤
      (1 / κ) * ∫ g, ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  by_cases hn : n = 0
  · subst hn
    exact corderoErausquin_matrixPoincare_zero_dim hM_pos hκ f
  refine matrixWeightedVar_le_of_forall_contDiff_hasCompactSupport
    hM_diff.continuous hM_pos hM_int (one_div_nonneg.mpr hκ.le) ?_ hf_diff hf_int hgrad_int
  intro φ hφ_diff hφ_supp
  exact matrixWeightedVar_le_of_contDiff_hasCompactSupport_curvature
    hM_diff hM_pos hM_int hκ hcurv hφ_diff hφ_supp

/-- Expanded second-moment form of Cordero-Erausquin's $\mathbb{R}^n$ matrix-weighted Poincaré
inequality. -/
theorem corderoErausquin_matrixPoincare_sub
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M)
    (hM_pos : ∀ g, (M g).PosDef)
    (hM_int : Integrable M volume)
    {κ : ℝ} (hκ : 0 < κ)
    (hcurv : ∀ g, κ • matrixBlockMetric M g ≤ matrixCurvature M g)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_diff : ContDiff ℝ 1 f)
    (hf_int : Integrable (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) volume)
    (hgrad_int : Integrable (fun g ↦ ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) volume) :
    (∫ g, f g ⬝ᵥ (M g *ᵥ f g)) -
        matrixWeightedMean M Set.univ f ⬝ᵥ
          (matrixWeightTotal M Set.univ *ᵥ matrixWeightedMean M Set.univ f) ≤
      (1 / κ) * ∫ g, ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  have h_ineq := corderoErausquin_matrixPoincare hM_diff hM_pos hM_int hκ hcurv
    hf_diff hf_int hgrad_int
  have h_var := matrixWeightedVar_eq_sub M Set.univ f hM_int.integrableOn
    (fun g _ ↦ hM_pos g) hf_diff.continuous.aestronglyMeasurable hf_int.integrableOn
  simp only [Measure.restrict_univ] at h_var
  rw [← h_var]
  exact h_ineq

/-! ### 4. Unmarked 1D Standard Gaussian Sharpness Witness and Curvature Counterexample -/

section GaussianSharpnessHelpers

private def coordZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

@[simp]
private lemma coordZeroCLM_apply (g : EuclideanSpace ℝ (Fin 1)) :
    coordZeroCLM g = g 0 :=
  rfl

private lemma euclideanSpace_fin_one_norm_sq (g : EuclideanSpace ℝ (Fin 1)) :
    ‖g‖ ^ 2 = (g 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

private def realEquivEuclideanFinOne : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

@[simp]
private lemma realEquivEuclideanFinOne_apply (x : ℝ) :
    (realEquivEuclideanFinOne x) 0 = x :=
  rfl

@[simp]
private lemma realEquivEuclideanFinOne_norm_sq (x : ℝ) :
    ‖realEquivEuclideanFinOne x‖ ^ 2 = x ^ 2 := by
  rw [euclideanSpace_fin_one_norm_sq, realEquivEuclideanFinOne_apply]

private lemma measurePreserving_realEquivEuclideanFinOne :
    MeasurePreserving realEquivEuclideanFinOne volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private lemma integral_realEquivEuclideanFinOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ g : EuclideanSpace ℝ (Fin 1), F g = ∫ x : ℝ, F (realEquivEuclideanFinOne x) :=
  (measurePreserving_realEquivEuclideanFinOne.integral_comp' F).symm

private def smulOneLM : ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ where
  toFun x := x • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  map_add' x y := add_smul x y _
  map_smul' r x := (smul_smul r x _).symm

private def smulOneCLM : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
  ⟨smulOneLM, smulOneLM.continuous_of_finiteDimensional⟩

private lemma smulOneCLM_apply (x : ℝ) :
    smulOneCLM x = x • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  rfl

private def coordMat1LM :
    ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ) where
  toFun t := smulOneCLM.comp ((ContinuousLinearMap.toSpanSingleton ℝ t).comp coordZeroCLM)
  map_add' t₁ t₂ := by
    ext v i j
    change ((v 0 * (t₁ + t₂)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j =
      ((v 0 * t₁) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j +
      ((v 0 * t₂) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' r t := by
    ext v i j
    change ((v 0 * (r * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j =
      r * ((v 0 * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

private def coordMat1CLM :
    ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ) :=
  ⟨coordMat1LM, coordMat1LM.continuous_of_finiteDimensional⟩

private lemma coordMat1CLM_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    coordMat1CLM t v = (v 0 * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  rfl

private lemma smul_one_inv {x : ℝ} (hx : x ≠ 0) :
    (x • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = x⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hx, one_smul]

private lemma hasDerivAt_gaussianWeight1D (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * Real.exp (-t ^ 2 / 2))
      (-x * (c * Real.exp (-x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    norm_num
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-t ^ 2 / 2))
      (c * (Real.exp (-x ^ 2 / 2) * (-x))) x :=
    (Real.hasDerivAt_exp _).comp x h1 |>.const_mul c
  convert h2 using 1
  ring

private lemma hasDerivAt_gaussianWeight1D_deriv (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -t * (c * Real.exp (-t ^ 2 / 2)))
      ((x ^ 2 - 1) * (c * Real.exp (-x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have h2 := h1.mul (hasDerivAt_gaussianWeight1D c x)
  convert h2 using 1
  ring

private def gaussian1DWeight : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun g ↦ ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2)) •
    (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def gaussian1DObservable : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ :=
  fun g _ ↦ g 0

private lemma gaussian1DWeight_pdf_eq (x : ℝ) :
    (2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2) = gaussianPDFReal 0 1 x := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  norm_num

private lemma gaussian1DWeight_contDiff : ContDiff ℝ ∞ gaussian1DWeight := by
  have h_eq : gaussian1DWeight =
      ⇑smulOneCLM ∘ fun g : EuclideanSpace ℝ (Fin 1) ↦
        (2 * π) ^ (-(1 : ℝ) / 2) • Real.exp (-(coordZeroCLM g) ^ 2 / 2) := by
    ext g i j
    simp [gaussian1DWeight, smulOneCLM_apply, euclideanSpace_fin_one_norm_sq, smul_eq_mul]
  rw [h_eq]
  have h_inner : ContDiff ℝ ∞ (fun g : EuclideanSpace ℝ (Fin 1) ↦ -(coordZeroCLM g) ^ 2 / 2) :=
    ((coordZeroCLM.contDiff.pow 2).neg).div_const 2
  exact smulOneCLM.contDiff.comp (h_inner.exp.const_smul _)

private lemma gaussian1DWeight_posDef (g : EuclideanSpace ℝ (Fin 1)) :
    (gaussian1DWeight g).PosDef := by
  have hc_pos : 0 < (2 * π) ^ (-(1 : ℝ) / 2) := by positivity
  exact Matrix.PosDef.one.smul (mul_pos hc_pos (Real.exp_pos _))

private lemma gaussian1DWeight_integrable : Integrable gaussian1DWeight volume := by
  rw [← measurePreserving_realEquivEuclideanFinOne.integrable_comp_emb
    realEquivEuclideanFinOne.measurableEmbedding]
  have h_eq : (fun x ↦ gaussian1DWeight (realEquivEuclideanFinOne x)) =
      fun x ↦ smulOneCLM (gaussianPDFReal 0 1 x) := by
    ext x i j
    simp [gaussian1DWeight, smulOneCLM_apply, gaussian1DWeight_pdf_eq x]
  change Integrable (fun x ↦ gaussian1DWeight (realEquivEuclideanFinOne x)) volume
  rw [h_eq]
  exact smulOneCLM.integrable_comp (integrable_gaussianPDFReal 0 1)

private lemma gaussian1DWeight_curv (g : EuclideanSpace ℝ (Fin 1)) :
    (1 : ℝ) • matrixBlockMetric gaussian1DWeight g ≤ matrixCurvature gaussian1DWeight g := by
  set c : ℝ := (2 * π) ^ (-(1 : ℝ) / 2)
  have hc_ne : c ≠ 0 := by positivity
  set ψ : ℝ → ℝ := fun t ↦ c * Real.exp (-t ^ 2 / 2)
  set ψ₁ : ℝ → ℝ := fun t ↦ -t * (c * Real.exp (-t ^ 2 / 2))
  set ψ₂ : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) * (c * Real.exp (-t ^ 2 / 2))
  have hM_eq : gaussian1DWeight = fun y ↦ smulOneCLM (ψ (coordZeroCLM y)) := by
    ext y i j
    simp [gaussian1DWeight, c, ψ, smulOneCLM_apply, euclideanSpace_fin_one_norm_sq]
  have hfderiv_M :
      fderiv ℝ gaussian1DWeight = fun y ↦ coordMat1CLM (ψ₁ (coordZeroCLM y)) := by
    ext y v i j
    have h_comp : HasFDerivAt (fun z ↦ ψ (coordZeroCLM z))
        (ContinuousLinearMap.toSpanSingleton ℝ (ψ₁ (coordZeroCLM y)) ∘SL coordZeroCLM) y :=
      (hasDerivAt_gaussianWeight1D c (coordZeroCLM y)).hasFDerivAt.comp y coordZeroCLM.hasFDerivAt
    have hM_fderiv : HasFDerivAt gaussian1DWeight (coordMat1CLM (ψ₁ (coordZeroCLM y))) y := by
      rw [hM_eq]
      exact smulOneCLM.hasFDerivAt.comp y h_comp
    rw [hM_fderiv.fderiv]
  have h_pd1 :
      partialDerivMatrix gaussian1DWeight 0 g =
        ψ₁ (g 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [partialDerivMatrix_def, hfderiv_M, coordMat1CLM_apply]
    simp
  have h_pd2 :
      secondPartialDerivMatrix gaussian1DWeight 0 0 g =
        ψ₂ (g 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [secondPartialDerivMatrix_def, hfderiv_M]
    have h_comp1 : HasFDerivAt (fun z ↦ ψ₁ (coordZeroCLM z))
        (ContinuousLinearMap.toSpanSingleton ℝ (ψ₂ (coordZeroCLM g)) ∘SL coordZeroCLM) g :=
      (hasDerivAt_gaussianWeight1D_deriv c (coordZeroCLM g)).hasFDerivAt.comp g
        coordZeroCLM.hasFDerivAt
    have h_fderiv2 : HasFDerivAt (fun y ↦ coordMat1CLM (ψ₁ (coordZeroCLM y)))
        (coordMat1CLM.comp
          (ContinuousLinearMap.toSpanSingleton ℝ (ψ₂ (coordZeroCLM g)) ∘SL coordZeroCLM)) g :=
      coordMat1CLM.hasFDerivAt.comp g h_comp1
    rw [h_fderiv2.fderiv]
    simp [coordMat1CLM_apply]
  have hφ_ne : ψ (g 0) ≠ 0 := mul_ne_zero hc_ne (Real.exp_ne_zero _)
  have hMg_smul : gaussian1DWeight g = ψ (g 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [gaussian1DWeight, c, ψ, euclideanSpace_fin_one_norm_sq]
  have h_block : matrixCurvatureBlock gaussian1DWeight g 0 0 = gaussian1DWeight g := by
    rw [matrixCurvatureBlock_def, h_pd1, hMg_smul, smul_one_inv hφ_ne, h_pd2]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sub_smul]
    congr 1
    have h_ne : c * Real.exp (-(g 0) ^ 2 / 2) ≠ 0 := hφ_ne
    dsimp only [ψ, ψ₁, ψ₂]
    field_simp [h_ne]
    ring
  have h_eq :
      (1 : ℝ) • matrixBlockMetric gaussian1DWeight g = matrixCurvature gaussian1DWeight g := by
    ext p q
    rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    fin_cases i
    fin_cases j
    simp [matrixCurvature_apply, matrixBlockMetric_apply, h_block]
  exact h_eq.le

private lemma gaussian1DObservable_contDiff : ContDiff ℝ 1 gaussian1DObservable :=
  (ContinuousLinearMap.pi (fun _ : Fin 1 ↦ coordZeroCLM)).contDiff

private lemma gaussian1DObservable_fderiv (g : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ gaussian1DObservable g = ContinuousLinearMap.pi (fun _ : Fin 1 ↦ coordZeroCLM) :=
  (ContinuousLinearMap.pi (fun _ : Fin 1 ↦ coordZeroCLM)).fderiv

private lemma gaussian1DWeight_zero_zero (g : EuclideanSpace ℝ (Fin 1)) :
    gaussian1DWeight g 0 0 = gaussianPDFReal 0 1 (g 0) := by
  simp [gaussian1DWeight, gaussian1DWeight_pdf_eq, euclideanSpace_fin_one_norm_sq]

private lemma gaussian1DObservable_dirichlet_integrand (g : EuclideanSpace ℝ (Fin 1)) :
    (∑ i : Fin 1,
      fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1) ⬝ᵥ
        (gaussian1DWeight g *ᵥ fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1))) =
      gaussianPDFReal 0 1 (g 0) := by
  rw [gaussian1DObservable_fderiv, Fin.sum_univ_one]
  simp [dotProduct, Matrix.mulVec, gaussian1DWeight_zero_zero]

private lemma gaussian1DObservable_quad_eq :
    (fun x ↦ gaussian1DObservable (realEquivEuclideanFinOne x) ⬝ᵥ
      (gaussian1DWeight (realEquivEuclideanFinOne x) *ᵥ
        gaussian1DObservable (realEquivEuclideanFinOne x))) =
      fun x ↦ gaussianPDFReal 0 1 x * x ^ 2 := by
  ext x
  simp [gaussian1DObservable, gaussian1DWeight, dotProduct, Matrix.mulVec,
    gaussian1DWeight_pdf_eq x]
  ring

private lemma gaussian1DObservable_quad_integrable :
    Integrable
      (fun g ↦ gaussian1DObservable g ⬝ᵥ (gaussian1DWeight g *ᵥ gaussian1DObservable g))
      volume := by
  rw [← measurePreserving_realEquivEuclideanFinOne.integrable_comp_emb
    realEquivEuclideanFinOne.measurableEmbedding]
  change Integrable
    (fun x ↦ gaussian1DObservable (realEquivEuclideanFinOne x) ⬝ᵥ
      (gaussian1DWeight (realEquivEuclideanFinOne x) *ᵥ
        gaussian1DObservable (realEquivEuclideanFinOne x))) volume
  rw [gaussian1DObservable_quad_eq]
  have h_memLp : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have h_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using h_memLp.integrable_norm_rpow two_ne_zero (by norm_num)
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
    integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h_sq_int
  simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using h_sq_int

private lemma gaussian1DObservable_dirichlet_integrable :
    Integrable
      (fun g ↦ ∑ i : Fin 1,
        fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1) ⬝ᵥ
          (gaussian1DWeight g *ᵥ fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1)))
      volume := by
  simp_rw [gaussian1DObservable_dirichlet_integrand]
  rw [← measurePreserving_realEquivEuclideanFinOne.integrable_comp_emb
    realEquivEuclideanFinOne.measurableEmbedding]
  have h_eq :
      ((fun g : EuclideanSpace ℝ (Fin 1) ↦ gaussianPDFReal 0 1 (g 0)) ∘
        realEquivEuclideanFinOne) = gaussianPDFReal 0 1 := rfl
  rw [h_eq]
  exact integrable_gaussianPDFReal 0 1

private lemma gaussian1DObservable_var_eq_one :
    matrixWeightedVar gaussian1DWeight Set.univ gaussian1DObservable = 1 := by
  have h_first : (∫ x : ℝ, gaussianPDFReal 0 1 x * x) = 0 := by
    have h := integral_id_gaussianReal (μ := 0) (v := 1)
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at h
    simpa [smul_eq_mul] using h
  have h_second : (∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 2) = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, NNReal.coe_one] at hvar
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at hvar
    simpa [smul_eq_mul] using hvar
  have h_mean_int : (∫ g in Set.univ, gaussian1DWeight g *ᵥ gaussian1DObservable g) = 0 := by
    rw [setIntegral_univ, integral_realEquivEuclideanFinOne]
    have h_eq :
        (fun x ↦ gaussian1DWeight (realEquivEuclideanFinOne x) *ᵥ
          gaussian1DObservable (realEquivEuclideanFinOne x)) =
          fun x ↦ (gaussianPDFReal 0 1 x * x) • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext x j
      rw [Fin.eq_zero j]
      simp [gaussian1DWeight, gaussian1DObservable, Matrix.mulVec, dotProduct,
        gaussian1DWeight_pdf_eq x]
    rw [h_eq, integral_smul_const, h_first, zero_smul]
  have h_mean : matrixWeightedMean gaussian1DWeight Set.univ gaussian1DObservable = 0 := by
    rw [matrixWeightedMean_def, h_mean_int, mulVec_zero]
  rw [matrixWeightedVar_def, h_mean]
  simp only [sub_zero]
  rw [setIntegral_univ, integral_realEquivEuclideanFinOne, gaussian1DObservable_quad_eq, h_second]

private lemma gaussian1DObservable_dirichlet_eq_one :
    (∫ g, ∑ i : Fin 1,
      fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1) ⬝ᵥ
        (gaussian1DWeight g *ᵥ
          fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1))) = 1 := by
  simp_rw [gaussian1DObservable_dirichlet_integrand]
  rw [integral_realEquivEuclideanFinOne]
  simpa using integral_gaussianPDFReal_eq_one 0 one_ne_zero

end GaussianSharpnessHelpers

/-- Unmarked proof under standard Lean axioms that the one-dimensional standard Gaussian weight
`M g = (2 * π) ^ (-1 / 2) * Real.exp (-‖g‖ ^ 2 / 2) • 1` and linear observable
`f g = fun _ ↦ g 0` satisfy every standing hypothesis of `corderoErausquin_matrixPoincare` at
`κ = 1` with exact equality. -/
theorem corderoErausquin_matrixPoincare_gaussian_sharp :
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun g ↦ ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun g _ ↦ g 0
    ContDiff ℝ ∞ M ∧ (∀ g, (M g).PosDef) ∧ Integrable M volume ∧
      (∀ g, (1 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g) ∧
      ContDiff ℝ 1 f ∧ Integrable (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) volume ∧
      Integrable (fun g ↦ ∑ i : Fin 1,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) volume ∧
      matrixWeightedVar M Set.univ f =
        (1 / 1) * ∫ g, ∑ i : Fin 1,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  intro M f
  refine ⟨gaussian1DWeight_contDiff, gaussian1DWeight_posDef, gaussian1DWeight_integrable,
    gaussian1DWeight_curv, gaussian1DObservable_contDiff, gaussian1DObservable_quad_integrable,
    gaussian1DObservable_dirichlet_integrable, ?_⟩
  change matrixWeightedVar gaussian1DWeight Set.univ gaussian1DObservable =
    (1 / 1) * ∫ g, ∑ i : Fin 1,
      fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1) ⬝ᵥ
        (gaussian1DWeight g *ᵥ fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1))
  rw [gaussian1DObservable_var_eq_one, gaussian1DObservable_dirichlet_eq_one]
  norm_num

/-- Unmarked proof under standard Lean axioms showing sharpness of the Bakry--Émery curvature
lower bound: for the one-dimensional standard Gaussian weight and linear observable, the
matrix-weighted Poincaré inequality fails for every `κ > 1`. -/
theorem not_corderoErausquin_matrixPoincare_of_curv_exceeds
    {κ : ℝ} (hκ : 1 < κ) :
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun g ↦ ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun g _ ↦ g 0
    ¬ (matrixWeightedVar M Set.univ f ≤
      (1 / κ) * ∫ g, ∑ i : Fin 1,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) := by
  intro M f
  change ¬ (matrixWeightedVar gaussian1DWeight Set.univ gaussian1DObservable ≤
    (1 / κ) * ∫ g, ∑ i : Fin 1,
      fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1) ⬝ᵥ
        (gaussian1DWeight g *ᵥ fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1)))
  rw [gaussian1DObservable_var_eq_one, gaussian1DObservable_dirichlet_eq_one, mul_one]
  intro hle
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hle' : κ ≤ 1 := by
    simpa using (le_div_iff₀ hκ_pos).mp hle
  linarith

/-! ### 4. Smooth Non-Analytic Log-Concave Witness (`C^∞` yet `¬ C^ω`) -/

section SmoothNonAnalyticHelpers

private def nonanalyticWeight : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun g ↦ Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0)) •
    (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def glueDeriv1 (x : ℝ) : ℝ :=
  x⁻¹ ^ 2 * expNegInvGlue x

private def glueDeriv2 (x : ℝ) : ℝ :=
  (x⁻¹ ^ 4 - 2 * x⁻¹ ^ 3) * expNegInvGlue x

private lemma hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (glueDeriv1 x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  simpa [glueDeriv1] using h

private lemma hasDerivAt_glueDeriv1 (x : ℝ) :
    HasDerivAt glueDeriv1 (glueDeriv2 x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) x
  have heq : (fun t : ℝ ↦
      (Polynomial.X ^ 2 : Polynomial ℝ).eval t⁻¹ * expNegInvGlue t) = glueDeriv1 := by
    ext t
    simp [glueDeriv1]
  rw [heq] at h
  convert h using 1
  simp only [glueDeriv2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.derivative_X_pow, Polynomial.eval_C, Nat.cast_ofNat]
  ring

private lemma glueDeriv2_ge_neg_twelve (x : ℝ) : (-12 : ℝ) ≤ glueDeriv2 x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [glueDeriv2, expNegInvGlue.zero_of_nonpos hx]
  · set y : ℝ := x⁻¹
    have hy : 0 < y := inv_pos.mpr hx
    have hsum := Real.sum_le_exp_of_nonneg hy.le 4
    have hsum' : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
      simpa [Finset.sum_range_succ, Nat.factorial] using hsum
    have hy3 : y ^ 3 / 6 ≤ Real.exp y := by
      have h1 : 0 ≤ 1 + y + y ^ 2 / 2 := by positivity
      linarith
    have hexp_pos : 0 < Real.exp y := Real.exp_pos y
    have hmul : y ^ 3 * Real.exp (-y) ≤ 6 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ hexp_pos]
      linarith
    have hy4_nn : 0 ≤ y ^ 4 * Real.exp (-y) := by positivity
    have hglue : expNegInvGlue x = Real.exp (-y) := by
      simp [expNegInvGlue, not_le.mpr hx, y]
    rw [glueDeriv2, hglue]
    change -12 ≤ (y ^ 4 - 2 * y ^ 3) * Real.exp (-y)
    linarith

private lemma nonanalyticWeight_contDiff : ContDiff ℝ ∞ nonanalyticWeight := by
  have h_eq : nonanalyticWeight =
      ⇑smulOneCLM ∘ fun g : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-(coordZeroCLM g) ^ 2 / 2 -
          (1 / 100 : ℝ) * expNegInvGlue (coordZeroCLM g)) := by
    ext g i j
    simp [nonanalyticWeight, smulOneCLM_apply, euclideanSpace_fin_one_norm_sq]
  rw [h_eq]
  have h_glue : ContDiff ℝ ∞ (fun g : EuclideanSpace ℝ (Fin 1) ↦
      expNegInvGlue (coordZeroCLM g)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp coordZeroCLM.contDiff
  have h_inner : ContDiff ℝ ∞ (fun g : EuclideanSpace ℝ (Fin 1) ↦
      -(coordZeroCLM g) ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (coordZeroCLM g)) :=
    (((coordZeroCLM.contDiff.pow 2).neg).div_const 2).sub (contDiff_const.mul h_glue)
  exact smulOneCLM.contDiff.comp h_inner.exp

private lemma nonanalyticWeight_not_analytic : ¬ ContDiff ℝ ω nonanalyticWeight := by
  intro hω
  have hanOn : AnalyticOnNhd ℝ nonanalyticWeight Set.univ := hω.analyticOnNhd
  let e0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let entry00LM : Matrix (Fin 1) (Fin 1) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let entry00CLM : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
    ⟨entry00LM, entry00LM.continuous_of_finiteDimensional⟩
  have han_mat : AnalyticAt ℝ (fun x : ℝ ↦ nonanalyticWeight (e0 x)) (0 : ℝ) :=
    (hanOn (e0 0) (Set.mem_univ _)).comp (e0.analyticAt (0 : ℝ))
  have han_entry : AnalyticAt ℝ (fun x : ℝ ↦ entry00CLM (nonanalyticWeight (e0 x))) (0 : ℝ) :=
    (entry00CLM.analyticAt _).comp han_mat
  have han_eq : (fun x : ℝ ↦ entry00CLM (nonanalyticWeight (e0 x))) =
      fun x : ℝ ↦ Real.exp (-x ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue x) := by
    ext x
    have hx0 : e0 x 0 = x := by simp [e0]
    have hnorm : ‖e0 x‖ ^ 2 = x ^ 2 := by
      rw [euclideanSpace_fin_one_norm_sq, hx0]
    change (nonanalyticWeight (e0 x)) 0 0 = _
    simp [nonanalyticWeight, hx0, hnorm]
  rw [han_eq] at han_entry
  have han_log : AnalyticAt ℝ (fun x : ℝ ↦
      Real.log (Real.exp (-x ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue x))) (0 : ℝ) :=
    han_entry.log (Real.exp_pos _)
  have han_exp : (fun x : ℝ ↦
      Real.log (Real.exp (-x ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue x))) =
      fun x : ℝ ↦ -x ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue x := by
    ext x
    exact Real.log_exp _
  rw [han_exp] at han_log
  have han_sq : AnalyticAt ℝ (fun x : ℝ ↦ x ^ 2 / 2) (0 : ℝ) :=
    (analyticAt_id.pow 2).div analyticAt_const (by norm_num)
  have han_scaled : AnalyticAt ℝ (fun x : ℝ ↦
      (-100 : ℝ) * ((-x ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue x) + x ^ 2 / 2)) (0 : ℝ) :=
    analyticAt_const.mul (han_log.add han_sq)
  have han_glue_eq : (fun x : ℝ ↦
      (-100 : ℝ) * ((-x ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue x) + x ^ 2 / 2)) =
      expNegInvGlue := by
    ext x
    ring
  rw [han_glue_eq] at han_scaled
  exact expNegInvGlue.not_analyticAt_zero han_scaled

private lemma nonanalyticWeight_posDef (g : EuclideanSpace ℝ (Fin 1)) :
    (nonanalyticWeight g).PosDef :=
  Matrix.PosDef.one.smul (Real.exp_pos _)

private lemma nonanalyticScalar_le_gaussian (g : EuclideanSpace ℝ (Fin 1)) :
    Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0)) ≤
      (2 * π) ^ ((1 : ℝ) / 2) *
        ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2)) := by
  have hc_pos : 0 < (2 * π : ℝ) := by positivity
  have hcoef : (2 * π) ^ ((1 : ℝ) / 2) * (2 * π) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hc_pos]
    norm_num
  have hexp_le : Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0)) ≤
      Real.exp (-‖g‖ ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ (1 / 100 : ℝ) * expNegInvGlue (g 0) :=
      mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
    linarith
  calc Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0))
      ≤ Real.exp (-‖g‖ ^ 2 / 2) := hexp_le
    _ = ((2 * π) ^ ((1 : ℝ) / 2) * (2 * π) ^ (-(1 : ℝ) / 2)) * Real.exp (-‖g‖ ^ 2 / 2) := by
        rw [hcoef, one_mul]
    _ = (2 * π) ^ ((1 : ℝ) / 2) *
          ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2)) := by ring

private lemma nonanalyticWeight_integrable : Integrable nonanalyticWeight volume := by
  have h_dom : Integrable (fun g ↦ ((2 * π) ^ ((1 : ℝ) / 2)) • gaussian1DWeight g) volume :=
    gaussian1DWeight_integrable.smul ((2 * π) ^ ((1 : ℝ) / 2))
  refine h_dom.mono nonanalyticWeight_contDiff.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  have hc_nn : 0 ≤ (2 * π) ^ ((1 : ℝ) / 2) := by positivity
  have h_le := nonanalyticScalar_le_gaussian g
  calc ‖nonanalyticWeight g‖
      = Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0)) *
          ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ := by
        rw [nonanalyticWeight, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ ((2 * π) ^ ((1 : ℝ) / 2) *
          ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2))) *
          ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ :=
        mul_le_mul_of_nonneg_right h_le (norm_nonneg _)
    _ = ‖((2 * π) ^ ((1 : ℝ) / 2)) • gaussian1DWeight g‖ := by
        rw [gaussian1DWeight, smul_smul, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hc_nn (by positivity))]

private lemma nonanalyticWeight_curv (g : EuclideanSpace ℝ (Fin 1)) :
    (1 / 2 : ℝ) • matrixBlockMetric nonanalyticWeight g ≤
      matrixCurvature nonanalyticWeight g := by
  set φ : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + (1 / 100 : ℝ) * expNegInvGlue t
  set φ₁ : ℝ → ℝ := fun t ↦ t + (1 / 100 : ℝ) * glueDeriv1 t
  set φ₂ : ℝ → ℝ := fun t ↦ 1 + (1 / 100 : ℝ) * glueDeriv2 t
  set ψ : ℝ → ℝ := fun t ↦ Real.exp (-φ t)
  set ψ₁ : ℝ → ℝ := fun t ↦ -φ₁ t * ψ t
  set ψ₂ : ℝ → ℝ := fun t ↦ (φ₁ t ^ 2 - φ₂ t) * ψ t
  have hφ_deriv : ∀ t, HasDerivAt φ (φ₁ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1
      ring
    exact h1.add ((hasDerivAt_expNegInvGlue t).const_mul (1 / 100 : ℝ))
  have hφ₁_deriv : ∀ t, HasDerivAt φ₁ (φ₂ t) t := fun t ↦
    (hasDerivAt_id t).add ((hasDerivAt_glueDeriv1 t).const_mul (1 / 100 : ℝ))
  have hψ_deriv : ∀ t, HasDerivAt ψ (ψ₁ t) t := fun t ↦
    ((hφ_deriv t).neg.exp).congr_deriv (by dsimp only [ψ₁, ψ, Pi.neg_apply]; ring)
  have hψ₁_deriv : ∀ t, HasDerivAt ψ₁ (ψ₂ t) t := fun t ↦
    ((hφ₁_deriv t).neg.mul (hψ_deriv t)).congr_deriv (by dsimp only [ψ₂, ψ₁, Pi.neg_apply]; ring)
  have hM_eq : nonanalyticWeight = fun y ↦ smulOneCLM (ψ (coordZeroCLM y)) := by
    ext y i j
    simp only [nonanalyticWeight, smulOneCLM_apply, euclideanSpace_fin_one_norm_sq,
      coordZeroCLM_apply, Matrix.smul_apply, smul_eq_mul, ψ, φ]
    congr 2
    ring
  have hfderiv_M :
      fderiv ℝ nonanalyticWeight = fun y ↦ coordMat1CLM (ψ₁ (coordZeroCLM y)) := by
    ext y v i j
    have h_comp : HasFDerivAt (fun z ↦ ψ (coordZeroCLM z))
        (ContinuousLinearMap.toSpanSingleton ℝ (ψ₁ (coordZeroCLM y)) ∘SL coordZeroCLM) y :=
      (hψ_deriv (coordZeroCLM y)).hasFDerivAt.comp y coordZeroCLM.hasFDerivAt
    have hM_fderiv : HasFDerivAt nonanalyticWeight (coordMat1CLM (ψ₁ (coordZeroCLM y))) y := by
      rw [hM_eq]
      exact smulOneCLM.hasFDerivAt.comp y h_comp
    rw [hM_fderiv.fderiv]
  have h_pd1 :
      partialDerivMatrix nonanalyticWeight 0 g =
        ψ₁ (g 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [partialDerivMatrix_def, hfderiv_M, coordMat1CLM_apply]
    simp
  have h_pd2 :
      secondPartialDerivMatrix nonanalyticWeight 0 0 g =
        ψ₂ (g 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [secondPartialDerivMatrix_def, hfderiv_M]
    have h_comp1 : HasFDerivAt (fun z ↦ ψ₁ (coordZeroCLM z))
        (ContinuousLinearMap.toSpanSingleton ℝ (ψ₂ (coordZeroCLM g)) ∘SL coordZeroCLM) g :=
      (hψ₁_deriv (coordZeroCLM g)).hasFDerivAt.comp g coordZeroCLM.hasFDerivAt
    have h_fderiv2 : HasFDerivAt (fun y ↦ coordMat1CLM (ψ₁ (coordZeroCLM y)))
        (coordMat1CLM.comp
          (ContinuousLinearMap.toSpanSingleton ℝ (ψ₂ (coordZeroCLM g)) ∘SL coordZeroCLM)) g :=
      coordMat1CLM.hasFDerivAt.comp g h_comp1
    rw [h_fderiv2.fderiv]
    simp [coordMat1CLM_apply]
  have hψ_ne : ψ (g 0) ≠ 0 := Real.exp_ne_zero _
  have hMg_smul : nonanalyticWeight g = ψ (g 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [nonanalyticWeight, ψ, φ, euclideanSpace_fin_one_norm_sq]
    congr 2
    ring
  have h_block : matrixCurvatureBlock nonanalyticWeight g 0 0 =
      (φ₂ (g 0) * ψ (g 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [matrixCurvatureBlock_def, h_pd1, hMg_smul, smul_one_inv hψ_ne, h_pd2]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sub_smul]
    congr 1
    dsimp only [ψ₁, ψ₂]
    field_simp [hψ_ne]
    ring
  have h_diff_eq :
      matrixCurvature nonanalyticWeight g - (1 / 2 : ℝ) • matrixBlockMetric nonanalyticWeight g =
        ((φ₂ (g 0) - 1 / 2) * ψ (g 0)) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    ext p q
    rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    fin_cases i
    fin_cases j
    fin_cases a
    fin_cases b
    simp [matrixCurvature_apply, matrixBlockMetric_apply, h_block, hMg_smul]
    ring
  have hφ₂_ge : (1 / 2 : ℝ) ≤ φ₂ (g 0) := by
    have hg2 := glueDeriv2_ge_neg_twelve (g 0)
    dsimp only [φ₂]
    linarith
  have hcoeff_nn : 0 ≤ (φ₂ (g 0) - 1 / 2) * ψ (g 0) :=
    mul_nonneg (sub_nonneg.mpr hφ₂_ge) (Real.exp_pos _).le
  rw [Matrix.le_iff, h_diff_eq]
  exact Matrix.PosSemidef.one.smul hcoeff_nn

private lemma nonanalyticObservable_quad_integrable :
    Integrable
      (fun g ↦ gaussian1DObservable g ⬝ᵥ (nonanalyticWeight g *ᵥ gaussian1DObservable g))
      volume := by
  have h_dom : Integrable
      (fun g ↦ (2 * π) ^ ((1 : ℝ) / 2) *
        (gaussian1DObservable g ⬝ᵥ (gaussian1DWeight g *ᵥ gaussian1DObservable g))) volume :=
    gaussian1DObservable_quad_integrable.const_mul _
  have h_meas : AEStronglyMeasurable
      (fun g ↦ gaussian1DObservable g ⬝ᵥ (nonanalyticWeight g *ᵥ gaussian1DObservable g))
      volume :=
    (gaussian1DObservable_contDiff.continuous.dotProduct
      (nonanalyticWeight_contDiff.continuous.matrix_mulVec
        gaussian1DObservable_contDiff.continuous)).aestronglyMeasurable
  refine h_dom.mono' h_meas (Filter.Eventually.of_forall fun g ↦ ?_)
  have h_nonneg :
      0 ≤ gaussian1DObservable g ⬝ᵥ (nonanalyticWeight g *ᵥ gaussian1DObservable g) := by
    simpa [star_trivial] using
      (nonanalyticWeight_posDef g).posSemidef.dotProduct_mulVec_nonneg (gaussian1DObservable g)
  rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
  have h_le := nonanalyticScalar_le_gaussian g
  simp only [nonanalyticWeight, gaussian1DWeight, gaussian1DObservable, dotProduct, Matrix.mulVec,
    Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  calc g 0 * (Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0)) * g 0)
      = Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0)) * (g 0) ^ 2 := by ring
    _ ≤ ((2 * π) ^ ((1 : ℝ) / 2) *
          ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2))) * (g 0) ^ 2 :=
        mul_le_mul_of_nonneg_right h_le (sq_nonneg _)
    _ = (2 * π) ^ ((1 : ℝ) / 2) *
          (g 0 * ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2) * g 0)) := by ring

private lemma nonanalyticObservable_dirichlet_integrable :
    Integrable
      (fun g ↦ ∑ i : Fin 1,
        fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1) ⬝ᵥ
          (nonanalyticWeight g *ᵥ
            fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1)))
      volume := by
  have h_eq :
      (fun g ↦ ∑ i : Fin 1,
        fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1) ⬝ᵥ
          (nonanalyticWeight g *ᵥ
            fderiv ℝ gaussian1DObservable g (EuclideanSpace.single i 1))) =
        fun g ↦ Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0)) := by
    ext g
    rw [gaussian1DObservable_fderiv, Fin.sum_univ_one]
    simp [nonanalyticWeight, dotProduct, Matrix.mulVec]
  rw [h_eq]
  have h_dom : Integrable
      (fun g : EuclideanSpace ℝ (Fin 1) ↦ (2 * π) ^ ((1 : ℝ) / 2) *
        ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2))) volume := by
    convert gaussian1DObservable_dirichlet_integrable.const_mul ((2 * π) ^ ((1 : ℝ) / 2)) using 2
    rw [gaussian1DObservable_dirichlet_integrand, ← gaussian1DWeight_pdf_eq,
      euclideanSpace_fin_one_norm_sq]
  have h_meas : AEStronglyMeasurable
      (fun g : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0))) volume := by
    have h_entry : (fun g : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0))) =
        fun g ↦ (nonanalyticWeight g) 0 0 := by
      ext g
      simp [nonanalyticWeight]
    rw [h_entry]
    exact ((continuous_apply 0).comp ((continuous_apply 0).comp
      nonanalyticWeight_contDiff.continuous)).aestronglyMeasurable
  refine h_dom.mono' h_meas (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact nonanalyticScalar_le_gaussian g

end SmoothNonAnalyticHelpers

-- Compiled unmarked witness under standard Lean axioms that the perturbed Gaussian weight
-- `M g = Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100) * expNegInvGlue (g 0)) • 1` is genuinely `C^∞`
-- (`ContDiff ℝ ∞ M`) while failing real-analyticity (`¬ ContDiff ℝ ω M`), and satisfies every
-- standing hypothesis of `corderoErausquin_matrixPoincare` at `κ = 1 / 2`.
example :
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun g ↦ Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun g _ ↦ g 0
    ContDiff ℝ ∞ M ∧ ¬ ContDiff ℝ ω M ∧ (∀ g, (M g).PosDef) ∧ Integrable M volume ∧
      (∀ g, (1 / 2 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g) ∧
      ContDiff ℝ 1 f ∧ Integrable (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) volume ∧
      Integrable (fun g ↦ ∑ i : Fin 1,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) volume :=
  ⟨nonanalyticWeight_contDiff, nonanalyticWeight_not_analytic, nonanalyticWeight_posDef,
    nonanalyticWeight_integrable, nonanalyticWeight_curv, gaussian1DObservable_contDiff,
    nonanalyticObservable_quad_integrable, nonanalyticObservable_dirichlet_integrable⟩

/-- Application of `corderoErausquin_matrixPoincare` to the smooth non-analytic witness
(`ContDiff ℝ ∞ M` with `¬ ContDiff ℝ ω M`) at curvature lower bound `κ = 1 / 2`. -/
theorem corderoErausquin_matrixPoincare_smooth_nonanalytic_apply :
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun g ↦ Real.exp (-‖g‖ ^ 2 / 2 - (1 / 100 : ℝ) * expNegInvGlue (g 0)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun g _ ↦ g 0
    ¬ ContDiff ℝ ω M ∧
      matrixWeightedVar M Set.univ f ≤
        (1 / (1 / 2 : ℝ)) * ∫ g, ∑ i : Fin 1,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  intro M f
  refine ⟨nonanalyticWeight_not_analytic, ?_⟩
  exact corderoErausquin_matrixPoincare nonanalyticWeight_contDiff nonanalyticWeight_posDef
    nonanalyticWeight_integrable (by norm_num : (0 : ℝ) < 1 / 2) nonanalyticWeight_curv
    gaussian1DObservable_contDiff nonanalyticObservable_quad_integrable
    nonanalyticObservable_dirichlet_integrable

end PaperLib.ProbabilityTheory
