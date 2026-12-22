/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.VarentropyCutoff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Covariance-Weighted Gradient Norms, Anisotropic Lipschitz Pullback, and Coordinate Maxima

This module develops the covariance-weighted gradient supremum geometry underlying anisotropic
Gaussian concentration, Poincaré, and covariance-interpolation inequalities on
`EuclideanSpace ℝ ι`:

1. **Gradient and covariance-weighted gradient supremum norms**: the extended supremum norm
   `gradSupENorm`, its covariance-weighted counterpart `covGradSupENorm`, the real squared
   covariance-weighted supremum `covGradSupSq`, scaling and translation invariances, and
   quadratic-form identities `‖(CFC.sqrt S) (∇f(x))‖² = ⟪∇f(x), S (∇f(x))⟫_ℝ` for
   positive-semidefinite `S`.
2. **Anisotropic Lipschitz pullback and symmetric truncation**: Rademacher–Tonelli–FTC proof that
   for any `S.PosSemidef` and `K`-Lipschitz `f`, the affine square-root pullback
   `z ↦ f (μ + (CFC.sqrt S) z)` is Lipschitz with constant `(covGradSupSq S f).sqrt`, together
   with Lipschitz stability, `covGradSupSq` contraction, and dominated `L¹` convergence for
   symmetric truncations `symmTrunc n f`.
3. **Spectral weak-second-moment bound and coordinate-maximum geometry**: unit-sphere Rayleigh
   supremum `maxEigenvalueQuad S`, spectral eigenvalue maximum identity, isotropic gradient-norm
   comparison `covGradSupSq S f ≤ maxEigenvalueQuad S * ⨆ x, ‖gradient f x‖ ^ 2`, and exact
   diagonal-variance formula `covGradSupSq S coordMax = sup_i S_{ii}` for `coordMax x = max_i x_i`.

## Main declarations

* `PaperLib.ProbabilityTheory.gradSupENorm`, `PaperLib.ProbabilityTheory.gradSupENorm_def`,
  `PaperLib.ProbabilityTheory.gradSupENorm_lt_top_iff`,
  `PaperLib.ProbabilityTheory.norm_gradient_le_of_lipschitzWith`,
  `PaperLib.ProbabilityTheory.gradSupENorm_le_of_lipschitzWith`.
* `PaperLib.ProbabilityTheory.covGradSupENorm`, `PaperLib.ProbabilityTheory.covGradSupENorm_def`,
  `PaperLib.ProbabilityTheory.covGradSupSq`, `PaperLib.ProbabilityTheory.covGradSupSq_def`,
  `PaperLib.ProbabilityTheory.covGradSupSq_nonneg`,
  `PaperLib.ProbabilityTheory.bddAbove_range_norm_sqrt_gradient_sq`,
  `PaperLib.ProbabilityTheory.bddAbove_range_norm_sqrt_gradient_sq_of_lipschitzWith`,
  `PaperLib.ProbabilityTheory.le_covGradSupSq_of_bddAbove`,
  `PaperLib.ProbabilityTheory.le_covGradSupSq`,
  `PaperLib.ProbabilityTheory.le_covGradSupSq_of_lipschitzWith`,
  `PaperLib.ProbabilityTheory.covGradSupSq_le_of_forall`,
  `PaperLib.ProbabilityTheory.covGradSupSq_neg`,
  `PaperLib.ProbabilityTheory.covGradSupSq_add_const`,
  `PaperLib.ProbabilityTheory.covGradSupSq_sub_const`,
  `PaperLib.ProbabilityTheory.covGradSupSq_const_mul`.
* `PaperLib.ProbabilityTheory.norm_sqrt_toEuclideanLin_sq_eq_inner`,
  `PaperLib.ProbabilityTheory.covGradSupSq_eq_iSup_inner`,
  `PaperLib.ProbabilityTheory.covGradSupSq_eq_sSup_inner`,
  `PaperLib.ProbabilityTheory.covGradSupSq_eq_sSup_norm_sq`.
* `PaperLib.ProbabilityTheory.lipschitzWith_comp_sqrt_of_lipschitzWith`,
  `PaperLib.ProbabilityTheory.abs_symmTrunc_sub_le`,
  `PaperLib.ProbabilityTheory.lipschitzWith_symmTrunc`,
  `PaperLib.ProbabilityTheory.covGradSupSq_symmTrunc_le`,
  `PaperLib.ProbabilityTheory.tendsto_integral_symmTrunc`.
* `PaperLib.ProbabilityTheory.maxEigenvalueQuad`,
  `PaperLib.ProbabilityTheory.maxEigenvalueQuad_def`,
  `PaperLib.ProbabilityTheory.maxEigenvalueQuad_nonneg`,
  `PaperLib.ProbabilityTheory.inner_toEuclideanLin_le_maxEigenvalueQuad_mul_norm_sq`,
  `PaperLib.ProbabilityTheory.covGradSupSq_le_maxEigenvalueQuad_mul`,
  `PaperLib.ProbabilityTheory.maxEigenvalueQuad_eq_sup_eigenvalues`.
* `PaperLib.ProbabilityTheory.coordMax`, `PaperLib.ProbabilityTheory.coordMax_def`,
  `PaperLib.ProbabilityTheory.abs_coordMax_sub_le_sup_abs`,
  `PaperLib.ProbabilityTheory.lipschitzWith_coordMax`,
  `PaperLib.ProbabilityTheory.coordMax_add_smul_ones`,
  `PaperLib.ProbabilityTheory.hasGradientAt_coordMax_of_unique_max`,
  `PaperLib.ProbabilityTheory.gradient_coordMax_of_unique_max`,
  `PaperLib.ProbabilityTheory.not_differentiableAt_coordMax_of_tie`,
  `PaperLib.ProbabilityTheory.gradient_coordMax_eq_zero_of_tie`,
  `PaperLib.ProbabilityTheory.gradient_coordMax_mul_eq_zero_of_ne`,
  `PaperLib.ProbabilityTheory.sum_gradient_coordMax_sq_le_one`,
  `PaperLib.ProbabilityTheory.norm_sqrt_gradient_coordMax_sq_eq_sum`,
  `PaperLib.ProbabilityTheory.covGradSupSq_coordMax_eq_sup_diag`.

## References

* S. G. Bobkov, F. Götze, and C. Houdré, *On Gaussian and Bernoulli Covariance Representations*,
  Bernoulli 7 (2001), 439–451, doi:10.2307/3318495.
* S. Kwapień, *A Remark on the Median and the Expectation of Convex Functions of Gaussian Vectors*,
  Probability in Banach Spaces, 9, Birkhäuser, 1994, 271–272, doi:10.1007/978-1-4612-0253-0_17.
* S. Chatterjee, *Superconcentration and Related Topics*, Springer, 2014,
  doi:10.1007/978-3-319-03886-5.
* M. Ledoux, *The Concentration of Measure Phenomenon*, American Mathematical Society, 2005,
  doi:10.1090/surv/089.
* Christian Houdré, *A covariance representation and an elementary proof of the Gaussian
  concentration inequality*, arXiv:2410.06937 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal Gradient Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
open scoped RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Gradient and Covariance-Weighted Gradient Supremum Norms -/

section GradSupENorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Extended nonnegative supremum norm `⨆ x : E, (‖gradient f x‖₊ : ℝ≥0∞)` of the gradient of a
real-valued function `f : E → ℝ` on a real Hilbert space. -/
def gradSupENorm (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ x : E, (‖gradient f x‖₊ : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.gradSupENorm`. -/
theorem gradSupENorm_def (f : E → ℝ) :
    gradSupENorm f = ⨆ x : E, (‖gradient f x‖₊ : ℝ≥0∞) := by
  rfl

/-- `gradSupENorm f` is finite if and only if the gradient norm `‖gradient f x‖` is uniformly
bounded on `E`. -/
theorem gradSupENorm_lt_top_iff {f : E → ℝ} :
    gradSupENorm f < ⊤ ↔ ∃ M : ℝ, ∀ x, ‖gradient f x‖ ≤ M := by
  constructor
  · intro h
    refine ⟨(gradSupENorm f).toReal, fun x ↦ ?_⟩
    have hle := ENNReal.toReal_mono h.ne (le_iSup (fun y ↦ (‖gradient f y‖₊ : ℝ≥0∞)) x)
    simpa only [ENNReal.coe_toReal, coe_nnNorm] using hle
  · rintro ⟨M, hM⟩
    let M' : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
    have hle : gradSupENorm f ≤ (M' : ℝ≥0∞) := iSup_le fun x ↦
      ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp ((hM x).trans (le_max_left M 0)))
    exact hle.trans_lt ENNReal.coe_lt_top

/-- On a real Hilbert space, the gradient of a `K`-Lipschitz real-valued function has norm at most
`K` at every point. -/
theorem norm_gradient_le_of_lipschitzWith {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x : E) :
    ‖gradient f x‖ ≤ K := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ hf

/-- For a `K`-Lipschitz real-valued function `f : E → ℝ`, `gradSupENorm f ≤ K`. -/
theorem gradSupENorm_le_of_lipschitzWith {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    gradSupENorm f ≤ K := by
  exact iSup_le fun x ↦ ENNReal.coe_le_coe.mpr (norm_gradient_le_of_lipschitzWith hf x)

end GradSupENorm

section CovGradSup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariance-weighted extended gradient supremum norm
`⨆ x : EuclideanSpace ℝ ι, (‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖₊ : ℝ≥0∞)`. -/
def covGradSupENorm (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) : ℝ≥0∞ :=
  ⨆ x : EuclideanSpace ℝ ι, (‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖₊ : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.covGradSupENorm`. -/
theorem covGradSupENorm_def (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    covGradSupENorm S f =
      ⨆ x : EuclideanSpace ℝ ι, (‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖₊ : ℝ≥0∞) := by
  rfl

/-- Covariance-weighted squared gradient supremum
`⨆ x : EuclideanSpace ℝ ι, ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2`. -/
def covGradSupSq (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ⨆ x : EuclideanSpace ℝ ι, ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.covGradSupSq`. -/
theorem covGradSupSq_def (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    covGradSupSq S f =
      ⨆ x : EuclideanSpace ℝ ι, ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2 := by
  rfl

/-- The covariance-weighted squared gradient supremum is always nonnegative. -/
theorem covGradSupSq_nonneg (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    0 ≤ covGradSupSq S f := by
  exact Real.iSup_nonneg fun _ ↦ sq_nonneg _

/-- Whenever `gradSupENorm f < ⊤`, the range of
`x ↦ ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2` is bounded above in `ℝ`. -/
theorem bddAbove_range_norm_sqrt_gradient_sq (S : Matrix ι ι ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : gradSupENorm f < ⊤) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ ι ↦
      ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2) := by
  obtain ⟨M, hM⟩ := gradSupENorm_lt_top_iff.mp hf
  let M' : ℝ := max M 0
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  refine ⟨(‖L‖ * M') ^ 2, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hnorm : ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ≤ ‖L‖ * M' := by
    rw [← Matrix.toEuclideanCLM_apply]
    exact (L.le_opNorm (gradient f x)).trans
      (mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (norm_nonneg L))
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Lipschitz specialization of `bddAbove_range_norm_sqrt_gradient_sq`. -/
theorem bddAbove_range_norm_sqrt_gradient_sq_of_lipschitzWith (S : Matrix ι ι ℝ)
    {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ ι ↦
      ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2) :=
  bddAbove_range_norm_sqrt_gradient_sq S
    ((gradSupENorm_le_of_lipschitzWith hf).trans_lt ENNReal.coe_lt_top)

/-- Pointwise upper bound by `covGradSupSq S f` under `BddAbove`. -/
theorem le_covGradSupSq_of_bddAbove {S : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hbdd : BddAbove (Set.range fun y : EuclideanSpace ℝ ι ↦
      ‖(CFC.sqrt S).toEuclideanLin (gradient f y)‖ ^ 2))
    (x : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2 ≤ covGradSupSq S f := by
  exact le_ciSup hbdd x

/-- Pointwise upper bound `‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2 ≤ covGradSupSq S f`
whenever `gradSupENorm f < ⊤`. -/
theorem le_covGradSupSq {S : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : gradSupENorm f < ⊤) (x : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2 ≤ covGradSupSq S f :=
  le_covGradSupSq_of_bddAbove (bddAbove_range_norm_sqrt_gradient_sq S hf) x

/-- Pointwise upper bound by `covGradSupSq S f` for any `K`-Lipschitz function `f`. -/
theorem le_covGradSupSq_of_lipschitzWith {S : Matrix ι ι ℝ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (x : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2 ≤ covGradSupSq S f :=
  le_covGradSupSq ((gradSupENorm_le_of_lipschitzWith hf).trans_lt ENNReal.coe_lt_top) x

/-- Upper bound criterion for `covGradSupSq S f`: if `0 ≤ M` bounds every pointwise squared
covariance-weighted gradient norm, then `covGradSupSq S f ≤ M`. -/
theorem covGradSupSq_le_of_forall {S : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2 ≤ M) :
    covGradSupSq S f ≤ M := by
  exact Real.iSup_le h hM

@[simp]
theorem covGradSupSq_neg (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    covGradSupSq S (-f) = covGradSupSq S f := by
  simp only [covGradSupSq_def, TauCeti.gradient_neg, map_neg, norm_neg]

@[simp]
theorem covGradSupSq_add_const (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ) :
    covGradSupSq S (fun x ↦ f x + c) = covGradSupSq S f := by
  have hgrad : ∀ x, gradient (fun y ↦ f y + c) x = gradient f x := fun x ↦ by
    simp only [gradient, fderiv_add_const]
  simp_rw [covGradSupSq_def, hgrad]

@[simp]
theorem covGradSupSq_sub_const (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ) :
    covGradSupSq S (fun x ↦ f x - c) = covGradSupSq S f := by
  have hgrad : ∀ x, gradient (fun y ↦ f y - c) x = gradient f x := fun x ↦ by
    simp only [gradient, fderiv_sub_const]
  simp_rw [covGradSupSq_def, hgrad]

/-- Homogeneous quadratic scaling of `covGradSupSq` under scalar multiplication of `f`. -/
theorem covGradSupSq_const_mul (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ) :
    covGradSupSq S (fun x ↦ c * f x) = c ^ 2 * covGradSupSq S f := by
  have hgrad : ∀ x, gradient (fun y ↦ c * f y) x = c • gradient f x := fun x ↦ by
    have hsm : (fun y ↦ c * f y) = c • f := rfl
    rw [hsm]
    simpa only [conj_trivial] using TauCeti.gradient_const_smul (f := f) (x := x) c
  rw [covGradSupSq_def, covGradSupSq_def, Real.mul_iSup_of_nonneg (sq_nonneg c)]
  refine iSup_congr fun x ↦ ?_
  rw [hgrad x, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- For positive-semidefinite `S`, the squared Euclidean norm of `(CFC.sqrt S) v` equals the
quadratic form `⟪v, S v⟫_ℝ`. -/
theorem norm_sqrt_toEuclideanLin_sq_eq_inner {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (v : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2 = ⟪v, S.toEuclideanLin v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt S) (1 : Matrix ι ι ℝ) v
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one]
    at hquad
  have hherm : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [hherm, CFC.sqrt_mul_sqrt_self S hS.nonneg] at hquad
  exact hquad

/-- Indexed-supremum quadratic-form representation of `covGradSupSq S f` for `S.PosSemidef`. -/
theorem covGradSupSq_eq_iSup_inner {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (f : EuclideanSpace ℝ ι → ℝ) :
    covGradSupSq S f =
      ⨆ x : EuclideanSpace ℝ ι, ⟪gradient f x, S.toEuclideanLin (gradient f x)⟫_ℝ := by
  simp_rw [covGradSupSq_def, norm_sqrt_toEuclideanLin_sq_eq_inner hS]

/-- Set-supremum quadratic-form representation of `covGradSupSq S f` for `S.PosSemidef`. -/
theorem covGradSupSq_eq_sSup_inner {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (f : EuclideanSpace ℝ ι → ℝ) :
    covGradSupSq S f =
      sSup (Set.range fun x : EuclideanSpace ℝ ι ↦
        ⟪gradient f x, S.toEuclideanLin (gradient f x)⟫_ℝ) := by
  rw [covGradSupSq_eq_iSup_inner hS, sSup_range]

/-- Set-supremum representation of `covGradSupSq S f` in terms of `‖(CFC.sqrt S) (∇f(x))‖²`. -/
theorem covGradSupSq_eq_sSup_norm_sq (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    covGradSupSq S f =
      sSup (Set.range fun x : EuclideanSpace ℝ ι ↦
        ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2) := by
  rw [covGradSupSq_def, sSup_range]

end CovGradSup

/-! ### 2. Anisotropic Lipschitz Pullback and Symmetric Truncation -/

section AnisotropicLipschitz

private lemma ae_ae_differentiableAt_add_smul {ι : Type*} [Fintype ι]
    {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (v : EuclideanSpace ℝ ι) :
    ∀ᵐ y : EuclideanSpace ℝ ι ∂volume, ∀ᵐ t : ℝ ∂volume,
      DifferentiableAt ℝ f (y + t • v) := by
  let E := EuclideanSpace ℝ ι
  have hnull : (volume : Measure E) {p : E | ¬ DifferentiableAt ℝ f p} = 0 :=
    ae_iff.mp hf.ae_differentiableAt
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  have hm : MeasurableSet {q : ℝ × E | q.2 + q.1 • v ∉ N} :=
    hN_meas.compl.preimage (continuous_snd.add (continuous_fst.smul continuous_const)).measurable
  have hcomm : ∀ᵐ y : E ∂volume, ∀ᵐ t : ℝ ∂volume, y + t • v ∉ N := by
    refine (Measure.ae_ae_comm hm).mp (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [ae_iff]
    have hpre : {y : E | ¬ y + t • v ∉ N} = (fun y : E ↦ y + t • v) ⁻¹' N := by ext; simp
    rw [hpre, measure_preimage_add_right, hN_zero]
  filter_upwards [hcomm] with y hy
  filter_upwards [hy] with t ht
  exact by_contra fun hnd ↦ ht (hN_sub hnd)

/-- **Anisotropic Lipschitz pullback theorem**: for any positive-semidefinite matrix
`S : Matrix ι ι ℝ`, mean vector `μ : EuclideanSpace ℝ ι`, and `K`-Lipschitz function
`f : EuclideanSpace ℝ ι → ℝ`, the affine square-root pullback
`z ↦ f (μ + (CFC.sqrt S).toEuclideanLin z)` is Lipschitz with constant
`Real.toNNReal (Real.sqrt (covGradSupSq S f))`. -/
theorem lipschitzWith_comp_sqrt_of_lipschitzWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (μ : EuclideanSpace ℝ ι) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith (Real.toNNReal (Real.sqrt (covGradSupSq S f)))
      (fun z : EuclideanSpace ℝ ι ↦ f (μ + (CFC.sqrt S).toEuclideanLin z)) := by
  let E := EuclideanSpace ℝ ι
  let L : ℝ := Real.sqrt (covGradSupSq S f)
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal L (Real.sqrt_nonneg _), Real.dist_eq, dist_eq_norm]
  let x₀ : E := μ + (CFC.sqrt S).toEuclideanLin z₁
  let v : E := (CFC.sqrt S).toEuclideanLin (z₂ - z₁)
  have hshift : μ + (CFC.sqrt S).toEuclideanLin z₂ = x₀ + v := by
    dsimp only [x₀, v]; rw [map_sub]; abel
  rw [hshift, abs_sub_comm]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hae := ae_ae_differentiableAt_add_smul hf v
  have hball_pos : 0 < (volume : Measure E) (Metric.ball x₀ δ) :=
    Metric.measure_ball_pos volume x₀ hδ
  obtain ⟨y, hy_ball, hy_ae⟩ :
      ∃ y ∈ Metric.ball x₀ δ, ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ f (y + t • v) := by
    by_contra! hcontra
    exact hball_pos.ne' (measure_mono_null (fun y hy ↦ by simpa using hcontra y hy)
      (ae_iff.mp hae))
  let γ : ℝ → ℝ := fun t ↦ f (y + t • v)
  have hline_lip : LipschitzWith (Real.toNNReal ‖v‖) (fun t : ℝ ↦ y + t • v) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [Real.coe_toNNReal _ (norm_nonneg v), dist_eq_norm, Real.dist_eq,
        add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  have hftc : f (y + v) - f y = ∫ t in (0 : ℝ)..1, deriv γ t := by
    have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 :=
      ((hf.comp hline_lip).lipschitzOnWith (s := Set.uIcc 0 1)).absolutelyContinuousOnInterval
    simpa [γ] using hγ_ac.integral_deriv_eq_sub.symm
  have hsym : (CFC.sqrt S).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hderiv_le : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc 0 1)),
      ‖deriv γ t‖ ≤ L * ‖z₂ - z₁‖ := by
    refine ae_restrict_of_ae (hy_ae.mono fun t ht ↦ ?_)
    have hcurve : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have hcomp : HasDerivAt γ ⟪gradient f (y + t • v), v⟫_ℝ t := by
      rw [inner_gradient_left]
      simpa only [Function.comp_def, γ] using ht.hasFDerivAt.comp_hasDerivAt t hcurve
    rw [hcomp.deriv, Real.norm_eq_abs, show ⟪gradient f (y + t • v), v⟫_ℝ =
        ⟪(CFC.sqrt S).toEuclideanLin (gradient f (y + t • v)), z₂ - z₁⟫_ℝ from
      (hsym (gradient f (y + t • v)) (z₂ - z₁)).symm]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hsq : ‖(CFC.sqrt S).toEuclideanLin (gradient f (y + t • v))‖ ^ 2 ≤ covGradSupSq S f := by
      rw [covGradSupSq_eq_iSup_inner hS, norm_sqrt_toEuclideanLin_sq_eq_inner hS]
      have hbdd : BddAbove (Set.range fun w : E ↦
          ⟪gradient f w, S.toEuclideanLin (gradient f w)⟫_ℝ) := by
        simpa only [← norm_sqrt_toEuclideanLin_sq_eq_inner hS] using
          bddAbove_range_norm_sqrt_gradient_sq_of_lipschitzWith S hf
      exact le_ciSup hbdd (y + t • v)
    simpa only [L, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hy_sub_le : |f (y + v) - f y| ≤ L * ‖z₂ - z₁‖ := by
    rw [hftc, intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
    simpa [Real.volume_real_Ioc_of_le zero_le_one] using
      MeasureTheory.norm_integral_le_of_norm_le_const hderiv_le
  have hd1 : |f (x₀ + v) - f (y + v)| ≤ (K : ℝ) * δ := by
    have h1 := hf.dist_le_mul (x₀ + v) (y + v)
    rw [Real.dist_eq, dist_add_right, dist_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy_ball).le (NNReal.coe_nonneg K))
  have hd2 : |f y - f x₀| ≤ (K : ℝ) * δ := by
    have h2 := hf.dist_le_mul y x₀
    rw [Real.dist_eq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy_ball).le (NNReal.coe_nonneg K))
  have h2Kδ : 2 * ((K : ℝ) * δ) ≤ ε := by
    dsimp only [δ]
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    calc 2 * ((K : ℝ) * (ε / (2 * ((K : ℝ) + 1))))
        = ε * ((K : ℝ) / ((K : ℝ) + 1)) := by field_simp [hKpos.ne']
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hKpos).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  calc |f (x₀ + v) - f x₀|
      = |(f (x₀ + v) - f (y + v)) + (f (y + v) - f y) + (f y - f x₀)| := by ring_nf
    _ ≤ |f (x₀ + v) - f (y + v)| + |f (y + v) - f y| + |f y - f x₀| := abs_add_three _ _ _
    _ ≤ (K : ℝ) * δ + L * ‖z₂ - z₁‖ + (K : ℝ) * δ := add_le_add (add_le_add hd1 hy_sub_le) hd2
    _ = L * ‖z₂ - z₁‖ + 2 * ((K : ℝ) * δ) := by ring
    _ ≤ L * ‖z₂ - z₁‖ + ε := add_le_add_right h2Kδ (L * ‖z₂ - z₁‖)
    _ = L * ‖z₁ - z₂‖ + ε := by rw [norm_sub_rev]

end AnisotropicLipschitz

section SymmTruncExtensions

/-- Symmetric `[-n, n]`-truncation is `1`-Lipschitz in the observable values:
`|symmTrunc n f x - symmTrunc n f y| ≤ |f x - f y|`. -/
theorem abs_symmTrunc_sub_le {α : Type*} (n : ℕ) (f : α → ℝ) (x y : α) :
    |symmTrunc n f x - symmTrunc n f y| ≤ |f x - f y| := by
  rw [symmTrunc_apply, symmTrunc_apply]
  have hmin : |min (f x) (n : ℝ) - min (f y) (n : ℝ)| ≤ |f x - f y| := by
    rw [abs_le]
    rcases le_total (f x) (n : ℝ) with hx | hx <;> rcases le_total (f y) (n : ℝ) with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]
      exact abs_le.mp le_rfl
    · rw [min_eq_left hx, min_eq_right hy]
      exact ⟨by linarith [neg_abs_le (f x - f y)], by linarith [abs_nonneg (f x - f y)]⟩
    · rw [min_eq_right hx, min_eq_left hy]
      exact ⟨by linarith [abs_nonneg (f x - f y)], by linarith [le_abs_self (f x - f y)]⟩
    · rw [min_eq_right hx, min_eq_right hy, sub_self]
      exact ⟨by linarith [abs_nonneg (f x - f y)], abs_nonneg _⟩
  exact (abs_max_sub_max_le_abs _ _ _).trans hmin

/-- Composing a `K`-Lipschitz function with `ProbabilityTheory.symmTrunc n` preserves `K`-Lipschitz
continuity. -/
theorem lipschitzWith_symmTrunc {X : Type*} [PseudoEMetricSpace X] {K : ℝ≥0}
    {f : X → ℝ} (hf : LipschitzWith K f) (n : ℕ) :
    LipschitzWith K (symmTrunc n f) := by
  have hclamp : LipschitzWith 1 (fun u : ℝ ↦ max (min u (n : ℝ)) (-(n : ℝ))) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, symmTrunc_apply, id_eq]
      using abs_symmTrunc_sub_le n id a b
  simpa only [Function.comp_def, symmTrunc_def, one_mul] using hclamp.comp hf

/-- Symmetric `[-n, n]`-truncation does not increase the covariance-weighted squared gradient
supremum `covGradSupSq S f` for positive-semidefinite `S` and Lipschitz `f`. -/
theorem covGradSupSq_symmTrunc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (n : ℕ) :
    covGradSupSq S (symmTrunc n f) ≤ covGradSupSq S f := by
  have hquad0 : 0 ≤ ⟪gradient f 0, S.toEuclideanLin (gradient f 0)⟫_ℝ := by
    rw [← norm_sqrt_toEuclideanLin_sq_eq_inner hS]
    exact sq_nonneg _
  have hcov_nn : 0 ≤ covGradSupSq S f := by
    refine hquad0.trans ?_
    rw [← norm_sqrt_toEuclideanLin_sq_eq_inner hS]
    exact le_covGradSupSq_of_lipschitzWith hf 0
  refine covGradSupSq_le_of_forall hcov_nn fun x ↦ ?_
  have _hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hd : DifferentiableAt ℝ (symmTrunc n f) x
  · rcases le_or_gt (f x) (-(n : ℝ)) with hlow | hgt
    · have hfx : symmTrunc n f x = -(n : ℝ) := by
        rw [symmTrunc_apply, min_eq_left (hlow.trans (by linarith)), max_eq_right hlow]
      have hmin : IsLocalMin (symmTrunc n f) x := Filter.Eventually.of_forall fun y ↦ by
        rw [hfx, symmTrunc_apply]; exact le_max_right _ _
      rw [TauCeti.gradient_eq_zero_iff.mpr hmin.fderiv_eq_zero, map_zero, norm_zero,
        zero_pow two_ne_zero]
      exact hcov_nn
    · rcases le_or_gt (n : ℝ) (f x) with htop | hmid
      · have hfx : symmTrunc n f x = (n : ℝ) := by
          rw [symmTrunc_apply, min_eq_right htop, max_eq_left (by linarith)]
        have hmax : IsLocalMax (symmTrunc n f) x := Filter.Eventually.of_forall fun y ↦ by
          rw [hfx, symmTrunc_apply]; exact max_le (min_le_right _ _) (by linarith)
        rw [TauCeti.gradient_eq_zero_iff.mpr hmax.fderiv_eq_zero, map_zero, norm_zero,
          zero_pow two_ne_zero]
        exact hcov_nn
      · have hopen : IsOpen {y : EuclideanSpace ℝ ι | f y ∈ Set.Ioo (-(n : ℝ)) (n : ℝ)} :=
          isOpen_Ioo.preimage hf.continuous
        have hev : symmTrunc n f =ᶠ[𝓝 x] f := by
          filter_upwards [hopen.mem_nhds ⟨hgt, hmid⟩] with y hy
          rw [symmTrunc_apply, min_eq_left hy.2.le, max_eq_left hy.1.le]
        rw [hev.gradient_eq]
        exact le_covGradSupSq_of_lipschitzWith hf x
  · rw [gradient_eq_zero_of_not_differentiableAt hd, map_zero, norm_zero, zero_pow two_ne_zero]
    exact hcov_nn

/-- Dominated `L¹` convergence of symmetric truncations `symmTrunc n f` to `f` as `n → ∞` for any
`P`-integrable observable `f : Ω → ℝ`. -/
theorem tendsto_integral_symmTrunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) :
    Tendsto (fun n : ℕ ↦ ∫ ω, symmTrunc n f ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖) ?_ hf.norm ?_ ?_
  · intro n
    have hcont : Continuous (fun u : ℝ ↦ max (min u (n : ℝ)) (-(n : ℝ))) :=
      (continuous_id.min continuous_const).max continuous_const
    simpa only [Function.comp_def, symmTrunc_def] using
      hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, symmTrunc_apply]
    rcases lt_or_ge (f ω) (-(n : ℝ)) with hlt | hge
    · rw [min_eq_left (hlt.le.trans (by linarith)), max_eq_right hlt.le, abs_neg,
        abs_of_nonneg hn_nn]
      linarith [neg_le_abs (f ω)]
    · rcases le_or_gt (f ω) (n : ℝ) with hle | hgt
      · rw [min_eq_left hle, max_eq_left hge]
      · rw [min_eq_right hgt.le, max_eq_left (by linarith), abs_of_nonneg hn_nn]
        exact hgt.le.trans (le_abs_self (f ω))
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |f ω|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hfn : |f ω| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    obtain ⟨hlow, hhigh⟩ := abs_le.mp hfn
    rw [symmTrunc_apply, min_eq_left hhigh, max_eq_left hlow]

end SymmTruncExtensions

/-! ### 3. Spectral Weak-Second-Moment Bound and Coordinate-Maximum Geometry -/

section MaxEigenvalueQuad

private lemma unitSphere_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] :
    (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
  simp [PiLp.norm_single]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximum Rayleigh quadratic form of `S` on the Euclidean unit sphere:
`sSup ((fun u : EuclideanSpace ℝ ι ↦ ⟪S.toEuclideanLin u, u⟫_ℝ) ''
  Metric.sphere (0 : EuclideanSpace ℝ ι) 1)`. -/
def maxEigenvalueQuad (S : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ ι ↦ ⟪S.toEuclideanLin u, u⟫_ℝ) ''
    Metric.sphere (0 : EuclideanSpace ℝ ι) 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.maxEigenvalueQuad`. -/
theorem maxEigenvalueQuad_def (S : Matrix ι ι ℝ) :
    maxEigenvalueQuad S =
      sSup ((fun u : EuclideanSpace ℝ ι ↦ ⟪S.toEuclideanLin u, u⟫_ℝ) ''
        Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  rfl

private lemma bddAbove_image_sphere_rayleigh (S : Matrix ι ι ℝ) :
    BddAbove ((fun u : EuclideanSpace ℝ ι ↦ ⟪S.toEuclideanLin u, u⟫_ℝ) ''
      Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ ⟪S.toEuclideanLin u, u⟫_ℝ) := by
    have heq : (fun u : EuclideanSpace ℝ ι ↦ ⟪S.toEuclideanLin u, u⟫_ℝ) =
        fun u ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) S u, u⟫_ℝ := by
      ext u; rw [Matrix.toEuclideanCLM_apply]
    rw [heq]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous).inner continuous_id
  exact ((isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).image hcont).bddAbove

/-- On a nonempty index type, `maxEigenvalueQuad S ≥ 0` for every positive-semidefinite `S`. -/
theorem maxEigenvalueQuad_nonneg [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    0 ≤ maxEigenvalueQuad S := by
  obtain ⟨u₀, hu₀⟩ := unitSphere_nonempty (ι := ι)
  have hnn : 0 ≤ ⟪S.toEuclideanLin u₀, u₀⟫_ℝ := by
    rw [real_inner_comm, ← norm_sqrt_toEuclideanLin_sq_eq_inner hS]
    exact sq_nonneg _
  exact hnn.trans (le_csSup (bddAbove_image_sphere_rayleigh S) (Set.mem_image_of_mem _ hu₀))

/-- Rayleigh quotient upper bound `⟪S.toEuclideanLin v, v⟫_ℝ ≤ maxEigenvalueQuad S * ‖v‖ ^ 2`
for any positive-semidefinite matrix `S` on a nonempty finite index type. -/
theorem inner_toEuclideanLin_le_maxEigenvalueQuad_mul_norm_sq [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (v : EuclideanSpace ℝ ι) :
    ⟪S.toEuclideanLin v, v⟫_ℝ ≤ maxEigenvalueQuad S * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero, inner_zero_left]
    exact mul_nonneg (maxEigenvalueQuad_nonneg hS) (sq_nonneg _)
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hu_le : ⟪S.toEuclideanLin u, u⟫_ℝ ≤ maxEigenvalueQuad S :=
      le_csSup (bddAbove_image_sphere_rayleigh S) (Set.mem_image_of_mem _ hu_mem)
    have hid : ⟪S.toEuclideanLin u, u⟫_ℝ * ‖v‖ ^ 2 = ⟪S.toEuclideanLin v, v⟫_ℝ := by
      dsimp only [u]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      have hne : ‖v‖ ≠ 0 := hnorm_pos.ne'
      field_simp [hne]
    rw [← hid]
    exact mul_le_mul_of_nonneg_right hu_le (sq_nonneg ‖v‖)

/-- Isotropic spectral comparison: for `S.PosSemidef` and `K`-Lipschitz `f`,
`covGradSupSq S f ≤ maxEigenvalueQuad S * ⨆ x, ‖gradient f x‖ ^ 2`. -/
theorem covGradSupSq_le_maxEigenvalueQuad_mul [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    covGradSupSq S f ≤ maxEigenvalueQuad S * ⨆ x, ‖gradient f x‖ ^ 2 := by
  have hbdd_grad : BddAbove (Set.range fun x : EuclideanSpace ℝ ι ↦ ‖gradient f x‖ ^ 2) := by
    refine ⟨(K : ℝ) ^ 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_le_of_lipschitzWith hf x) 2
  have hrhs_nn : 0 ≤ maxEigenvalueQuad S * ⨆ x, ‖gradient f x‖ ^ 2 :=
    mul_nonneg (maxEigenvalueQuad_nonneg hS) (Real.iSup_nonneg fun _ ↦ sq_nonneg _)
  refine covGradSupSq_le_of_forall hrhs_nn fun x ↦ ?_
  calc ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2
      = ⟪S.toEuclideanLin (gradient f x), gradient f x⟫_ℝ := by
          rw [norm_sqrt_toEuclideanLin_sq_eq_inner hS, real_inner_comm]
    _ ≤ maxEigenvalueQuad S * ‖gradient f x‖ ^ 2 :=
          inner_toEuclideanLin_le_maxEigenvalueQuad_mul_norm_sq hS (gradient f x)
    _ ≤ maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (le_ciSup hbdd_grad x) (maxEigenvalueQuad_nonneg hS)

/-- Spectral variational identity: on a nonempty finite index type, `maxEigenvalueQuad S` equals the
maximum eigenvalue `Finset.univ.sup' Finset.univ_nonempty hS.isHermitian.eigenvalues`. -/
theorem maxEigenvalueQuad_eq_sup_eigenvalues [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    maxEigenvalueQuad S = Finset.univ.sup' Finset.univ_nonempty hS.isHermitian.eigenvalues := by
  let b := hS.isHermitian.eigenvectorBasis
  let eigMax : ℝ := Finset.univ.sup' Finset.univ_nonempty hS.isHermitian.eigenvalues
  refine le_antisymm ?_ ?_
  · refine csSup_le (unitSphere_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have heig (i : ι) : S.toEuclideanLin (b i) = hS.isHermitian.eigenvalues i • b i := by
      apply WithLp.ofLp_injective 2
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, b] using
        hS.isHermitian.mulVec_eigenvectorBasis i
    have hquad : ⟪S.toEuclideanLin u, u⟫_ℝ =
        ∑ i, hS.isHermitian.eigenvalues i * (b.repr u i) ^ 2 := by
      have hu_sum : S.toEuclideanLin u = ∑ i, b.repr u i • S.toEuclideanLin (b i) := by
        conv_lhs => rw [← b.sum_repr u]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hu_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [heig i, smul_smul, real_inner_smul_left, b.repr_apply_apply]
      ring
    have hsum_sq : ∑ i, (b.repr u i) ^ 2 = 1 := by
      have h1 : ‖b.repr u‖ ^ 2 = 1 := by rw [b.repr.norm_map, hu_norm, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq] at h1
    rw [hquad]
    calc ∑ i, hS.isHermitian.eigenvalues i * (b.repr u i) ^ 2
        ≤ ∑ i, eigMax * (b.repr u i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact Finset.le_sup' hS.isHermitian.eigenvalues (Finset.mem_univ i)
      _ = eigMax * ∑ i, (b.repr u i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = eigMax := by rw [hsum_sq, mul_one]
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hbi_mem : b i ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
      rw [mem_sphere_zero_iff_norm, b.norm_eq_one]
    have hbi_val : ⟪S.toEuclideanLin (b i), b i⟫_ℝ = hS.isHermitian.eigenvalues i := by
      have heig : S.toEuclideanLin (b i) = hS.isHermitian.eigenvalues i • b i := by
        apply WithLp.ofLp_injective 2
        simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, b] using
          hS.isHermitian.mulVec_eigenvectorBasis i
      rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
    rw [← hbi_val]
    exact le_csSup (bddAbove_image_sphere_rayleigh S) (Set.mem_image_of_mem _ hbi_mem)

end MaxEigenvalueQuad

section CoordMax

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Coordinate maximum functional `coordMax x = max_{i ∈ ι} x_i` on `EuclideanSpace ℝ ι`. -/
def coordMax (x : EuclideanSpace ℝ ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.coordMax`. -/
theorem coordMax_def (x : EuclideanSpace ℝ ι) :
    coordMax x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i := by
  rfl

private lemma apply_le_coordMax (x : EuclideanSpace ℝ ι) (i : ι) :
    x i ≤ coordMax x :=
  Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)

/-- The difference of coordinate maxima is bounded in absolute value by the maximum coordinatewise
difference `sup_i |x_i - y_i|`. -/
theorem abs_coordMax_sub_le_sup_abs (x y : EuclideanSpace ℝ ι) :
    |coordMax x - coordMax y| ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i - y i| := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i - y i|
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hi : |x i - y i| ≤ M := Finset.le_sup' (fun j ↦ |x j - y j|) (Finset.mem_univ i)
    linarith [apply_le_coordMax y i, le_abs_self (x i - y i)]
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hi : |x i - y i| ≤ M := Finset.le_sup' (fun j ↦ |x j - y j|) (Finset.mem_univ i)
    linarith [apply_le_coordMax x i, neg_le_abs (x i - y i)]

/-- `coordMax` is `1`-Lipschitz with respect to the Euclidean `ℓ²` metric. -/
theorem lipschitzWith_coordMax : LipschitzWith 1 (coordMax (ι := ι)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  refine (abs_coordMax_sub_le_sup_abs x y).trans ?_
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i

/-- Translation equivariance of `coordMax` along the all-ones vector `(1, …, 1)`. -/
@[simp]
theorem coordMax_add_smul_ones (x : EuclideanSpace ℝ ι) (t : ℝ) :
    coordMax (x + t • WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))) = coordMax x + t := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simpa using add_le_add_right (apply_le_coordMax x i) t
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ x i)
    have hval : (x + t • WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))) i₀ = coordMax x + t := by
      simp [coordMax_def, ← hi₀]
    rw [← hval]
    exact apply_le_coordMax _ i₀

/-- At any point `x` where coordinate `i₀` strictly dominates all other coordinates, `coordMax`
has gradient `EuclideanSpace.single i₀ 1` at `x`. -/
theorem hasGradientAt_coordMax_of_unique_max [DecidableEq ι] {x : EuclideanSpace ℝ ι}
    {i₀ : ι} (h : ∀ j, j ≠ i₀ → x j < x i₀) :
    HasGradientAt coordMax (EuclideanSpace.single i₀ 1) x := by
  have hev : coordMax =ᶠ[𝓝 x] (fun y : EuclideanSpace ℝ ι ↦ y i₀) := by
    have hall : ∀ᶠ y : EuclideanSpace ℝ ι in 𝓝 x,
        ∀ j ∈ Finset.univ.erase i₀, y j < y i₀ := by
      refine (Finset.univ.erase i₀).eventually_all.mpr fun j hj ↦ ?_
      have hopen : IsOpen {y : EuclideanSpace ℝ ι | y j < y i₀} :=
        isOpen_lt (PiLp.continuous_apply 2 _ j) (PiLp.continuous_apply 2 _ i₀)
      exact hopen.mem_nhds (h j (Finset.ne_of_mem_erase hj))
    filter_upwards [hall] with y hy
    refine le_antisymm ?_ (apply_le_coordMax y i₀)
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rcases eq_or_ne j i₀ with rfl | hj
    · exact le_rfl
    · exact (hy j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).le
  have hlin : HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ y i₀)
      (EuclideanSpace.single i₀ 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : (fun y : EuclideanSpace ℝ ι ↦ y i₀) =
        ⇑(toDual ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single i₀ 1)) := by
      ext y
      simp [toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [hfun]
    exact (toDual ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single i₀ 1)).hasFDerivAt
  exact hlin.congr_of_eventuallyEq hev

/-- At any point `x` with unique maximizing coordinate `i₀`, `gradient coordMax x = single i₀ 1`. -/
theorem gradient_coordMax_of_unique_max [DecidableEq ι] {x : EuclideanSpace ℝ ι}
    {i₀ : ι} (h : ∀ j, j ≠ i₀ → x j < x i₀) :
    gradient coordMax x = EuclideanSpace.single i₀ 1 :=
  (hasGradientAt_coordMax_of_unique_max h).gradient

/-- At any point `x` where two distinct coordinates `i₁ ≠ i₂` both attain `coordMax x`, `coordMax`
is not Fréchet differentiable at `x`. -/
theorem not_differentiableAt_coordMax_of_tie {x : EuclideanSpace ℝ ι} {i₁ i₂ : ι}
    (hne : i₁ ≠ i₂) (h₁ : x i₁ = coordMax x) (h₂ : x i₂ = coordMax x) :
    ¬ DifferentiableAt ℝ coordMax x := by
  classical
  intro hd
  let e₁ : EuclideanSpace ℝ ι := EuclideanSpace.single i₁ 1
  let L := fderiv ℝ coordMax x
  have hdir (v : EuclideanSpace ℝ ι) :
      HasDerivAt (fun t : ℝ ↦ coordMax (x + t • v)) (L v) 0 := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd : HasFDerivAt coordMax L (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt 0 hcurve
  have hright : 1 ≤ L e₁ := by
    refine ge_of_tendsto (hdir e₁).tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hge : coordMax x + t ≤ coordMax (x + (0 + t) • e₁) := by
      have hi₁ : (x + (0 + t) • e₁) i₁ = coordMax x + t := by simp [e₁, h₁]
      exact hi₁ ▸ apply_le_coordMax (x + (0 + t) • e₁) i₁
    simp only [zero_smul, add_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht, mul_one]; linarith
  have hleft : L e₁ ≤ 0 := by
    have hneg_nonneg : 0 ≤ L (-e₁) := by
      refine ge_of_tendsto (hdir (-e₁)).tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hge : coordMax x ≤ coordMax (x + (0 + t) • (-e₁)) := by
        have hi₂ : (x + (0 + t) • (-e₁)) i₂ = coordMax x := by simp [e₁, hne.symm, h₂]
        exact hi₂ ▸ apply_le_coordMax (x + (0 + t) • (-e₁)) i₂
      simp only [zero_smul, add_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hge)
    rw [map_neg] at hneg_nonneg; linarith
  linarith

/-- Whenever two distinct coordinates `i₁ ≠ i₂` attain `coordMax x`, `gradient coordMax x = 0`. -/
theorem gradient_coordMax_eq_zero_of_tie {x : EuclideanSpace ℝ ι} {i₁ i₂ : ι}
    (hne : i₁ ≠ i₂) (h₁ : x i₁ = coordMax x) (h₂ : x i₂ = coordMax x) :
    gradient coordMax x = 0 :=
  gradient_eq_zero_of_not_differentiableAt (not_differentiableAt_coordMax_of_tie hne h₁ h₂)

private lemma gradient_coordMax_eq_zero_or_exists_single [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    gradient coordMax x = 0 ∨ ∃ i₀ : ι, gradient coordMax x = EuclideanSpace.single i₀ 1 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ x k)
  have hi₀_eq : x i₀ = coordMax x := hi₀.symm
  by_cases huniq : ∀ j, j ≠ i₀ → x j < x i₀
  · exact Or.inr ⟨i₀, gradient_coordMax_of_unique_max huniq⟩
  · push Not at huniq
    obtain ⟨j, hj_ne, hj_ge⟩ := huniq
    have hj_eq : x j = coordMax x := le_antisymm (apply_le_coordMax x j) (hi₀_eq ▸ hj_ge)
    exact Or.inl (gradient_coordMax_eq_zero_of_tie hj_ne hj_eq hi₀_eq)

/-- Distinct coordinates of `gradient coordMax x` never simultaneously fail to vanish:
`gradient coordMax x i * gradient coordMax x j = 0` whenever `i ≠ j`. -/
theorem gradient_coordMax_mul_eq_zero_of_ne (x : EuclideanSpace ℝ ι) {i j : ι}
    (hij : i ≠ j) :
    gradient coordMax x i * gradient coordMax x j = 0 := by
  classical
  rcases gradient_coordMax_eq_zero_or_exists_single x with hzero | ⟨i₀, hsingle⟩
  · simp [hzero]
  · rw [hsingle]
    by_cases hi : i = i₀
    · subst hi
      have hj : j ≠ i := hij.symm
      simp [hj]
    · simp [hi]

/-- At every point `x`, the sum of squared coordinates of `gradient coordMax x` is at most `1`. -/
theorem sum_gradient_coordMax_sq_le_one (x : EuclideanSpace ℝ ι) :
    ∑ i, (gradient coordMax x i) ^ 2 ≤ 1 := by
  classical
  rcases gradient_coordMax_eq_zero_or_exists_single x with hzero | ⟨i₀, hsingle⟩
  · simp [hzero]
  · rw [hsingle]
    have hsum : ∑ i : ι, (EuclideanSpace.single i₀ (1 : ℝ) i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    exact hsum.le

/-- Because `gradient coordMax x` has at most one nonzero coordinate, the quadratic form
`‖(CFC.sqrt S) (gradient coordMax x)‖²` collapses to the diagonal sum
`∑ i, S i i * (gradient coordMax x i) ^ 2`. -/
theorem norm_sqrt_gradient_coordMax_sq_eq_sum [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin (gradient coordMax x)‖ ^ 2 =
      ∑ i, S i i * (gradient coordMax x i) ^ 2 := by
  rw [norm_sqrt_toEuclideanLin_sq_eq_inner hS, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLpLin_apply, star_trivial, dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    have hzero : gradient coordMax x i * gradient coordMax x j = 0 :=
      gradient_coordMax_mul_eq_zero_of_ne x hji.symm
    calc (gradient coordMax x).ofLp i * (S i j * (gradient coordMax x).ofLp j)
        = S i j * (gradient coordMax x i * gradient coordMax x j) := by ring
      _ = 0 := by rw [hzero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact diagonal-variance formula for the coordinate maximum: for any positive-semidefinite
matrix `S`, `covGradSupSq S coordMax = max_i S_{ii}`. -/
theorem covGradSupSq_coordMax_eq_sup_diag [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    covGradSupSq S coordMax = Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i := by
  let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i
  obtain ⟨i₁⟩ := ‹Nonempty ι›
  have hdmax_nn : 0 ≤ dmax :=
    hS.diag_nonneg.trans (Finset.le_sup' (fun i ↦ S i i) (Finset.mem_univ i₁))
  refine le_antisymm ?_ ?_
  · refine covGradSupSq_le_of_forall hdmax_nn fun x ↦ ?_
    rw [norm_sqrt_gradient_coordMax_sq_eq_sum hS x]
    calc ∑ i, S i i * (gradient coordMax x i) ^ 2
        ≤ ∑ i, dmax * (gradient coordMax x i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact Finset.le_sup' (fun j ↦ S j j) (Finset.mem_univ i)
      _ = dmax * ∑ i, (gradient coordMax x i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ dmax * 1 := mul_le_mul_of_nonneg_left (sum_gradient_coordMax_sq_le_one x) hdmax_nn
      _ = dmax := mul_one dmax
  · refine Finset.sup'_le _ _ fun i₀ _ ↦ ?_
    let x₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
    have huniq : ∀ j, j ≠ i₀ → x₀ j < x₀ i₀ := fun j hj ↦ by simp [x₀, hj]
    have hgrad : gradient coordMax x₀ = EuclideanSpace.single i₀ 1 :=
      gradient_coordMax_of_unique_max huniq
    have hval : ‖(CFC.sqrt S).toEuclideanLin (gradient coordMax x₀)‖ ^ 2 = S i₀ i₀ := by
      rw [norm_sqrt_gradient_coordMax_sq_eq_sum hS x₀, hgrad, Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    rw [← hval]
    exact le_covGradSupSq_of_lipschitzWith lipschitzWith_coordMax x₀

end CoordMax

end PaperLib.ProbabilityTheory
