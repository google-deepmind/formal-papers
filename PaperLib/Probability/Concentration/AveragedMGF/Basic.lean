module

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Probability.Concentration.MatrixChernoff
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Weighted Euclidean Norms and Averaged Moment Generating Functions

This module develops spectral geometry, power-series representation, smoothness, monotonicity,
and exact second-order differential calculus for the Averaged Moment Generating Function (AMGF)
built on `Matrix.weightedNorm` (`PaperLib.Analysis.Matrix.WeightedNorm`):

1. **Spectral bounds on `Matrix.weightedNorm`**: relates `M.weightedNorm x` to
   `‖(CFC.sqrt M).toEuclideanLin x‖` for positive semidefinite `M`, and proves definiteness
   characterizations for positive definite `M`, Rayleigh-quotient spectral bounds via
   `Matrix.lambdaMin` and `Matrix.lambdaMax`, and Loewner monotonicity.
2. **Spherical and weighted AMGF**: defines `ProbabilityTheory.sphericalAMGF`,
   `ProbabilityTheory.weightedSphericalAMGF`, the canonical radial profile
   `ProbabilityTheory.sphericalAMGFRadial`, even sphere-coordinate moments
   `ProbabilityTheory.sphereMomentCoeff`, and the radial power series
   `ProbabilityTheory.sphericalAMGFKernel`, establishing orthogonal invariance, radial reduction via
   `TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval`, termwise power-series identities,
   global $C^\infty$ smoothness, derivative positivity, convexity (`K'' ≥ 0`), the slope bound
   `K'(q) ≤ (1 / 2) * K(q)`, and monotonicity in the weighted norm.
3. **Exact second-order spherical AMGF identity**: establishes
   `ProbabilityTheory.deriv_sphericalAMGFKernel_mul_add_two_mul_deriv2_eq` relating
   `lam ^ 2 * K'(lam ^ 2 * ‖x‖ ^ 2) * ‖u‖ ^ 2 + 2 * lam ^ 4 * K''(lam ^ 2 * ‖x‖ ^ 2) * ⟪x, u⟫_ℝ ^ 2`
   to `(1 / 2) * lam ^ 2 * ∫ l, exp (lam * ⟪l, x⟫_ℝ) * ⟪l, u⟫_ℝ ^ 2 ∂uniformSphereMeasure`.

## Main declarations

* `Matrix.PosSemidef.weightedNorm_eq_norm_sqrt`,
  `Matrix.PosSemidef.sq_weightedNorm_eq_inner`,
  `Matrix.PosDef.weightedNorm_pos_iff`, `Matrix.PosDef.weightedNorm_eq_zero_iff`,
  `Matrix.PosSemidef.sq_weightedNorm_le_lambdaMax_mul_sq`,
  `Matrix.PosSemidef.weightedNorm_le_sqrt_lambdaMax_mul_norm`,
  `Matrix.PosSemidef.lambdaMin_mul_sq_le_sq_weightedNorm`,
  `Matrix.PosDef.norm_le_div_sqrt_lambdaMin_of_weightedNorm_le`,
  `Matrix.PosSemidef.weightedNorm_le_of_loewner`.
* `ProbabilityTheory.sphericalAMGF`, `ProbabilityTheory.weightedSphericalAMGF`,
  `ProbabilityTheory.sphericalAMGFRadial`, `ProbabilityTheory.sphereMomentCoeff`,
  `ProbabilityTheory.sphericalAMGFKernel`.
* `ProbabilityTheory.sphericalAMGF_pos`, `ProbabilityTheory.sphericalAMGF_zero_vec`,
  `ProbabilityTheory.sphericalAMGF_zero_lam`, `ProbabilityTheory.sphericalAMGF_neg_lam`,
  `ProbabilityTheory.sphericalAMGF_eq_of_norm_eq`,
  `ProbabilityTheory.sphericalAMGF_eq_sphericalAMGFRadial`.
* `ProbabilityTheory.summable_sphereMomentCoeff_mul_pow`,
  `ProbabilityTheory.sphericalAMGFRadial_eq_sphericalAMGFKernel`,
  `ProbabilityTheory.weightedSphericalAMGF_eq_sphericalAMGFKernel`,
  `ProbabilityTheory.contDiff_sphericalAMGFKernel`,
  `ProbabilityTheory.contDiff_sphericalAMGFRadial`,
  `ProbabilityTheory.sphericalAMGFKernel_zero`, `ProbabilityTheory.sphericalAMGFKernel_pos`,
  `ProbabilityTheory.deriv_sphericalAMGFKernel_pos`,
  `ProbabilityTheory.deriv_deriv_sphericalAMGFKernel_nonneg`,
  `ProbabilityTheory.deriv_sphericalAMGFKernel_le_half_self`,
  `ProbabilityTheory.sphericalAMGFKernel_le_exp_half`,
  `ProbabilityTheory.weightedSphericalAMGF_eq_of_weightedNorm_eq`,
  `ProbabilityTheory.weightedSphericalAMGF_le_of_weightedNorm_le`,
  `ProbabilityTheory.deriv_sphericalAMGFKernel_mul_add_two_mul_deriv2_eq`.

## References

* Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin Chen, *Concentration of Stochastic System
  Trajectories with Time-varying Contraction Conditions*, arXiv:2604.01403 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Nat Set
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace Topology

/-! ### 1. Spectral Bounds on `Matrix.weightedNorm` -/

namespace Matrix

section WeightedNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive semidefinite matrix `M`, `M.weightedNorm x = ‖(CFC.sqrt M).toEuclideanLin x‖`. -/
theorem PosSemidef.weightedNorm_eq_norm_sqrt {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    M.weightedNorm x = ‖(CFC.sqrt M).toEuclideanLin x‖ := by
  have hsq : ‖(CFC.sqrt M).toEuclideanLin x‖ ^ 2 = ⟪x, M.toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← toEuclideanCLM_apply (CFC.sqrt M) x]
    have h1 := inner_toEuclideanCLM_sqrt_toEuclideanLin (𝕜 := ℝ) M (1 : Matrix ι ι ℝ) x
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self M hM.nonneg] using h1
  rw [weightedNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For a positive semidefinite matrix `M`, `M.weightedNorm x ^ 2 = ⟪x, M.toEuclideanLin x⟫_ℝ`. -/
theorem PosSemidef.sq_weightedNorm_eq_inner {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    M.weightedNorm x ^ 2 = ⟪x, M.toEuclideanLin x⟫_ℝ :=
  weightedNorm_sq_of_posSemidef hM x

private lemma PosSemidef.inner_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [← hM.sq_weightedNorm_eq_inner x]
  exact sq_nonneg _

/-- For a positive definite matrix `M`, `0 < M.weightedNorm x ↔ x ≠ 0`. -/
theorem PosDef.weightedNorm_pos_iff {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ ι) : 0 < M.weightedNorm x ↔ x ≠ 0 := by
  constructor
  · intro hpos hx
    subst hx
    simp at hpos
  · intro hx
    have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
    have hq : 0 < star x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
      simpa only [RCLike.re_to_real] using hM.re_dotProduct_pos hx'
    have hinner : ⟪x, M.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply]
    have hsq : 0 < M.weightedNorm x ^ 2 := by
      rw [hM.posSemidef.sq_weightedNorm_eq_inner x, hinner]
      exact hq
    exact lt_of_not_ge fun hle ↦ by
      have h0 : M.weightedNorm x = 0 := le_antisymm hle (weightedNorm_nonneg M x)
      rw [h0] at hsq
      norm_num at hsq

/-- For a positive definite matrix `M`, `M.weightedNorm x = 0 ↔ x = 0`. -/
theorem PosDef.weightedNorm_eq_zero_iff {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ ι) : M.weightedNorm x = 0 ↔ x = 0 := by
  have hiff := hM.weightedNorm_pos_iff x
  constructor
  · intro h0
    by_contra hne
    exact lt_irrefl 0 (h0 ▸ hiff.mpr hne)
  · rintro rfl
    exact weightedNorm_zero M

/-- Spectral upper bound on the squared weighted norm:
`M.weightedNorm x ^ 2 ≤ M.lambdaMax * ‖x‖ ^ 2` for any positive semidefinite matrix `M`. -/
theorem PosSemidef.sq_weightedNorm_le_lambdaMax_mul_sq {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    M.weightedNorm x ^ 2 ≤ M.lambdaMax * ‖x‖ ^ 2 := by
  by_cases hι : Nonempty ι
  · have hle : M ≤ M.lambdaMax • (1 : Matrix ι ι ℝ) :=
      (hM.isHermitian.lambdaMax_le_iff_le_smul_one M.lambdaMax).mp le_rfl
    have hdiff : (M.lambdaMax • (1 : Matrix ι ι ℝ) - M).PosSemidef := Matrix.le_iff.mp hle
    have hnn := hdiff.inner_nonneg x
    rw [map_sub, map_smul, toEuclideanLin, toLpLin_one, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, sub_nonneg] at hnn
    change ⟪x, M.toEuclideanLin x⟫_ℝ ≤ M.lambdaMax * ‖x‖ ^ 2 at hnn
    rwa [← hM.sq_weightedNorm_eq_inner x] at hnn
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp

/-- Spectral upper bound on the weighted norm: `M.weightedNorm x ≤ Real.sqrt M.lambdaMax * ‖x‖`
for any positive semidefinite matrix `M`. -/
theorem PosSemidef.weightedNorm_le_sqrt_lambdaMax_mul_norm {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    M.weightedNorm x ≤ Real.sqrt M.lambdaMax * ‖x‖ := by
  calc M.weightedNorm x = Real.sqrt (M.weightedNorm x ^ 2) :=
        (Real.sqrt_sq (weightedNorm_nonneg M x)).symm
    _ ≤ Real.sqrt (M.lambdaMax * ‖x‖ ^ 2) :=
        Real.sqrt_le_sqrt (hM.sq_weightedNorm_le_lambdaMax_mul_sq x)
    _ = Real.sqrt M.lambdaMax * ‖x‖ := by
        rw [Real.sqrt_mul hM.lambdaMax_nonneg, Real.sqrt_sq (norm_nonneg x)]

/-- Spectral lower bound on the squared weighted norm:
`M.lambdaMin * ‖x‖ ^ 2 ≤ M.weightedNorm x ^ 2` for PSD `M` on nonempty `ι`. -/
theorem PosSemidef.lambdaMin_mul_sq_le_sq_weightedNorm [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    M.lambdaMin * ‖x‖ ^ 2 ≤ M.weightedNorm x ^ 2 := by
  have hle : M.lambdaMin • (1 : Matrix ι ι ℝ) ≤ M :=
    (hM.isHermitian.le_lambdaMin_iff_smul_one_le M.lambdaMin).mp le_rfl
  have hdiff : (M - M.lambdaMin • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.le_iff.mp hle
  have hnn := hdiff.inner_nonneg x
  rw [map_sub, map_smul, toEuclideanLin, toLpLin_one, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, sub_nonneg] at hnn
  change M.lambdaMin * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ at hnn
  rwa [← hM.sq_weightedNorm_eq_inner x] at hnn

/-- The smallest eigenvalue of a positive definite real matrix on a nonempty index type is
strictly positive. -/
private theorem PosDef.lambdaMin_pos [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < M.lambdaMin := by
  obtain ⟨i, hi⟩ := hM.isHermitian.exists_eigenvalues_eq_lambdaMin
  rw [← hi]
  exact hM.eigenvalues_pos i

/-- Euclidean norm bound from a weighted norm bound for a positive definite matrix `M` on a
nonempty index type: `M.weightedNorm x ≤ r` implies `‖x‖ ≤ r / Real.sqrt M.lambdaMin`. -/
theorem PosDef.norm_le_div_sqrt_lambdaMin_of_weightedNorm_le [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {x : EuclideanSpace ℝ ι} {r : ℝ} (hxr : M.weightedNorm x ≤ r) :
    ‖x‖ ≤ r / Real.sqrt M.lambdaMin := by
  have hlam : 0 < Real.sqrt M.lambdaMin := Real.sqrt_pos.mpr hM.lambdaMin_pos
  rw [le_div_iff₀ hlam, mul_comm]
  calc Real.sqrt M.lambdaMin * ‖x‖
      = Real.sqrt (M.lambdaMin * ‖x‖ ^ 2) := by
          rw [Real.sqrt_mul hM.posSemidef.lambdaMin_nonneg, Real.sqrt_sq (norm_nonneg x)]
    _ ≤ Real.sqrt (M.weightedNorm x ^ 2) :=
          Real.sqrt_le_sqrt (hM.posSemidef.lambdaMin_mul_sq_le_sq_weightedNorm x)
    _ = M.weightedNorm x := Real.sqrt_sq (weightedNorm_nonneg M x)
    _ ≤ r := hxr

/-- Loewner monotonicity of the weighted Euclidean norm: if `0 ≤ M₁` and `M₁ ≤ M₂`, then
`M₁.weightedNorm x ≤ M₂.weightedNorm x`. -/
theorem PosSemidef.weightedNorm_le_of_loewner {M₁ M₂ : Matrix ι ι ℝ} (h₁ : M₁.PosSemidef)
    (hle : M₁ ≤ M₂) (x : EuclideanSpace ℝ ι) :
    M₁.weightedNorm x ≤ M₂.weightedNorm x := by
  have hdiff : (M₂ - M₁).PosSemidef := Matrix.le_iff.mp hle
  have h₂ : M₂.PosSemidef := by
    have heq : M₂ = M₁ + (M₂ - M₁) := by abel
    rw [heq]
    exact h₁.add hdiff
  have hnn := hdiff.inner_nonneg x
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, sub_nonneg,
    ← h₁.sq_weightedNorm_eq_inner x, ← h₂.sq_weightedNorm_eq_inner x] at hnn
  calc M₁.weightedNorm x = Real.sqrt (M₁.weightedNorm x ^ 2) :=
        (Real.sqrt_sq (weightedNorm_nonneg M₁ x)).symm
    _ ≤ Real.sqrt (M₂.weightedNorm x ^ 2) := Real.sqrt_le_sqrt hnn
    _ = M₂.weightedNorm x := Real.sqrt_sq (weightedNorm_nonneg M₂ x)

end WeightedNorm

end Matrix

/-! ### 2. Averaged Moment Generating Function & Radial Power Series -/

namespace ProbabilityTheory

open TauCeti.Probability

section Definitions

/-- Spherical Averaged Moment Generating Function (AMGF) energy
`Φ(λ, x) = ∫_{l ∈ S(0, 1)} exp (λ * ⟪l, x⟫_ℝ) dσ(l)` with respect to the uniform probability
measure on the unit sphere of a finite-dimensional real inner product space `E`. -/
def sphericalAMGF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (lam : ℝ) (x : E) : ℝ :=
  ∫ l : Metric.sphere (0 : E) 1, Real.exp (lam * ⟪(l : E), x⟫_ℝ) ∂uniformSphereMeasure E

/-- Definitional unfolding of `ProbabilityTheory.sphericalAMGF`. -/
lemma sphericalAMGF_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (lam : ℝ) (x : E) :
    sphericalAMGF lam x =
      ∫ l : Metric.sphere (0 : E) 1,
        Real.exp (lam * ⟪(l : E), x⟫_ℝ) ∂uniformSphereMeasure E := by rfl

/-- Weighted Spherical AMGF `Φ_M(λ, x) = Φ(λ, M^{1/2} x)` on `EuclideanSpace ℝ ι`. -/
def weightedSphericalAMGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  sphericalAMGF lam ((CFC.sqrt M).toEuclideanLin x)

/-- Definitional unfolding of `ProbabilityTheory.weightedSphericalAMGF`. -/
lemma weightedSphericalAMGF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    weightedSphericalAMGF M lam x = sphericalAMGF lam ((CFC.sqrt M).toEuclideanLin x) := by rfl

/-- Canonical one-dimensional radial profile of the `d`-dimensional spherical AMGF evaluated at
radius `r`, guarded to `0` when `d = 0`. -/
def sphericalAMGFRadial (d : ℕ) (r : ℝ) : ℝ :=
  if h : 0 < d then
    ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Real.exp (r * (l : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.sphericalAMGFRadial`. -/
lemma sphericalAMGFRadial_def (d : ℕ) (r : ℝ) :
    sphericalAMGFRadial d r =
      if h : 0 < d then
        ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.exp (r * (l : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      else 0 := by rfl

/-- Normalized even sphere-coordinate moment coefficient `E[l_0^{2k}] / (2k)!` in dimension `d`,
guarded to `0` when `d = 0`. -/
def sphereMomentCoeff (d k : ℕ) : ℝ :=
  (if h : 0 < d then
    ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ((l : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩) ^ (2 * k)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  else 0) / ((2 * k).factorial : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.sphereMomentCoeff`. -/
lemma sphereMomentCoeff_def (d k : ℕ) :
    sphereMomentCoeff d k =
      (if h : 0 < d then
        ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ((l : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩) ^ (2 * k)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      else 0) / ((2 * k).factorial : ℝ) := by rfl

/-- Entire radial power-series kernel `K_d(q) = ∑' k, sphereMomentCoeff d k * q ^ k`, satisfying
`sphericalAMGFRadial d r = K_d (r ^ 2)`. -/
def sphericalAMGFKernel (d : ℕ) (q : ℝ) : ℝ :=
  ∑' k : ℕ, sphereMomentCoeff d k * q ^ k

/-- Definitional unfolding of `ProbabilityTheory.sphericalAMGFKernel`. -/
lemma sphericalAMGFKernel_def (d : ℕ) (q : ℝ) :
    sphericalAMGFKernel d q = ∑' k : ℕ, sphereMomentCoeff d k * q ^ k := by rfl

end Definitions

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sphericalAMGF_eq_integral_inner (lam : ℝ) (x : E) :
    sphericalAMGF lam x =
      ∫ l : Metric.sphere (0 : E) 1, Real.exp ⟪lam • x, (l : E)⟫_ℝ ∂uniformSphereMeasure E := by
  rw [sphericalAMGF_def]
  congr 1
  ext l
  rw [real_inner_smul_left, real_inner_comm]

/-- The spherical AMGF is always nonnegative. -/
lemma sphericalAMGF_nonneg (lam : ℝ) (x : E) : 0 ≤ sphericalAMGF lam x := by
  rw [sphericalAMGF_def]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- On a nontrivial finite-dimensional real inner product space, the spherical AMGF is strictly
positive. -/
theorem sphericalAMGF_pos [Nontrivial E] (lam : ℝ) (x : E) : 0 < sphericalAMGF lam x := by
  rw [sphericalAMGF_eq_integral_inner]
  exact integral_exp_inner_uniformSphereMeasure_pos (lam • x)

/-- At the zero vector on a nontrivial space, `sphericalAMGF lam 0 = 1`. -/
@[simp, grind =]
lemma sphericalAMGF_zero_vec [Nontrivial E] (lam : ℝ) : sphericalAMGF lam (0 : E) = 1 := by
  simp [sphericalAMGF_def]

/-- At `lam = 0` on a nontrivial space, `sphericalAMGF 0 x = 1`. -/
@[simp, grind =]
lemma sphericalAMGF_zero_lam [Nontrivial E] (x : E) : sphericalAMGF (0 : ℝ) x = 1 := by
  simp [sphericalAMGF_def]

/-- Evenness in `lam`: `sphericalAMGF (-lam) x = sphericalAMGF lam x`. -/
@[simp, grind =]
lemma sphericalAMGF_neg_lam (lam : ℝ) (x : E) :
    sphericalAMGF (-lam) x = sphericalAMGF lam x := by
  rw [sphericalAMGF_def, sphericalAMGF_def]
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map f fun v hv ↦ by simpa [f] using hv
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  have hmap := f.map_uniformSphereMeasure
  change (uniformSphereMeasure E).map g = uniformSphereMeasure E at hmap
  calc ∫ l : Metric.sphere (0 : E) 1, Real.exp (-lam * ⟪(l : E), x⟫_ℝ) ∂uniformSphereMeasure E
      = ∫ l : Metric.sphere (0 : E) 1,
          Real.exp (-lam * ⟪(l : E), x⟫_ℝ) ∂((uniformSphereMeasure E).map g) := by rw [hmap]
    _ = ∫ l : Metric.sphere (0 : E) 1,
          Real.exp (-lam * ⟪(g l : E), x⟫_ℝ) ∂uniformSphereMeasure E := by
          rw [integral_map hg.aemeasurable (by fun_prop)]
    _ = ∫ l : Metric.sphere (0 : E) 1,
          Real.exp (lam * ⟪(l : E), x⟫_ℝ) ∂uniformSphereMeasure E := by
          congr 1; ext l
          have hgl : (g l : E) = -(l : E) := by
            change f (l : E) = -(l : E)
            simp [f]
          rw [hgl, inner_neg_left, mul_neg, neg_mul, neg_neg]

/-- Evenness in the vector argument: `sphericalAMGF lam (-x) = sphericalAMGF lam x`. -/
@[simp, grind =]
lemma sphericalAMGF_neg_vec (lam : ℝ) (x : E) :
    sphericalAMGF lam (-x) = sphericalAMGF lam x := by
  have heq : (fun l : Metric.sphere (0 : E) 1 ↦ Real.exp (lam * ⟪(l : E), -x⟫_ℝ)) =
      fun l : Metric.sphere (0 : E) 1 ↦ Real.exp (-lam * ⟪(l : E), x⟫_ℝ) := by
    ext l; rw [inner_neg_right, mul_neg, neg_mul]
  rw [sphericalAMGF_def, heq, ← sphericalAMGF_def, sphericalAMGF_neg_lam]

/-- Scaling invariance: `sphericalAMGF lam (c • x) = sphericalAMGF (lam * c) x`. -/
lemma sphericalAMGF_smul (lam c : ℝ) (x : E) :
    sphericalAMGF lam (c • x) = sphericalAMGF (lam * c) x := by
  simp only [sphericalAMGF_def, real_inner_smul_right, mul_assoc]

/-- Radial reduction of `sphericalAMGF` when `0 < Module.finrank ℝ E`:
`sphericalAMGF lam x = sphericalAMGFRadial (Module.finrank ℝ E) (lam * ‖x‖)`. -/
theorem sphericalAMGF_eq_sphericalAMGFRadial (hdim : 0 < Module.finrank ℝ E) (lam : ℝ) (x : E) :
    sphericalAMGF lam x = sphericalAMGFRadial (Module.finrank ℝ E) (lam * ‖x‖) := by
  let d := Module.finrank ℝ E
  let i₀ : Fin d := ⟨0, hdim⟩
  obtain ⟨f, hcoord⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval x i₀
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map f fun v hv ↦ by simpa using hv
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure E).map g =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := f.map_uniformSphereMeasure
  have heq : (fun l : Metric.sphere (0 : E) 1 ↦ Real.exp (lam * ⟪(l : E), x⟫_ℝ)) =
      fun l : Metric.sphere (0 : E) 1 ↦
        Real.exp ((lam * ‖x‖) * (g l : EuclideanSpace ℝ (Fin d)) i₀) := by
    ext l
    have hxl : ⟪(l : E), x⟫_ℝ = ‖x‖ * (g l : EuclideanSpace ℝ (Fin d)) i₀ := by
      rw [real_inner_comm]
      exact hcoord (l : E)
    rw [hxl, mul_assoc]
  rw [sphericalAMGF_def, heq, sphericalAMGFRadial_def]
  simp only [hdim, ↓reduceDIte]
  rw [← hmap, integral_map hg.aemeasurable (by fun_prop)]

/-- Orthogonal invariance of the spherical AMGF: equal norms yield equal AMGF values. -/
theorem sphericalAMGF_eq_of_norm_eq (lam : ℝ) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    sphericalAMGF lam x = sphericalAMGF lam y := by
  by_cases hdim : 0 < Module.finrank ℝ E
  · rw [sphericalAMGF_eq_sphericalAMGFRadial hdim lam x,
      sphericalAMGF_eq_sphericalAMGFRadial hdim lam y, hxy]
  · have h0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp h0
    rw [Subsingleton.elim x y]

end BasicProperties

section RadialAndMoments

/-- In dimension `0`, `sphericalAMGFRadial 0 r = 0`. -/
@[simp, grind =]
lemma sphericalAMGFRadial_zero_dim (r : ℝ) : sphericalAMGFRadial 0 r = 0 := by
  simp [sphericalAMGFRadial_def]

/-- In positive dimension, `sphericalAMGFRadial d 0 = 1`. -/
@[simp, grind =]
lemma sphericalAMGFRadial_zero_arg {d : ℕ} (hd : 0 < d) : sphericalAMGFRadial d 0 = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact hd
  simp [sphericalAMGFRadial_def, hd]

/-- `sphericalAMGFRadial` is even in its radius argument. -/
@[simp, grind =]
lemma sphericalAMGFRadial_neg (d : ℕ) (r : ℝ) :
    sphericalAMGFRadial d (-r) = sphericalAMGFRadial d r := by
  by_cases hd : 0 < d
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hcoord (v : EuclideanSpace ℝ (Fin d)) : ⟪v, e₀⟫_ℝ = v ⟨0, hd⟩ := by
      rw [real_inner_comm]
      simp [e₀, EuclideanSpace.inner_single_left]
    have hlhs : sphericalAMGFRadial d (-r) = sphericalAMGF (-r) e₀ := by
      rw [sphericalAMGFRadial_def, sphericalAMGF_def]
      simp only [hd, ↓reduceDIte]
      congr 1; ext l; rw [hcoord]
    have hrhs : sphericalAMGFRadial d r = sphericalAMGF r e₀ := by
      rw [sphericalAMGFRadial_def, sphericalAMGF_def]
      simp only [hd, ↓reduceDIte]
      congr 1; ext l; rw [hcoord]
    rw [hlhs, hrhs, sphericalAMGF_neg_lam]
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    simp

/-- `sphericalAMGFRadial` is always nonnegative. -/
lemma sphericalAMGFRadial_nonneg (d : ℕ) (r : ℝ) : 0 ≤ sphericalAMGFRadial d r := by
  by_cases hd : 0 < d
  · rw [sphericalAMGFRadial_def]
    simp only [hd, ↓reduceDIte]
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  · rw [sphericalAMGFRadial_def]
    simp only [hd, ↓reduceDIte, le_refl]

/-- In positive dimension, `sphericalAMGFRadial d r > 0`. -/
theorem sphericalAMGFRadial_pos {d : ℕ} (hd : 0 < d) (r : ℝ) :
    0 < sphericalAMGFRadial d r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact hd
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have h1 := sphericalAMGF_pos (E := EuclideanSpace ℝ (Fin d)) r e₀
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact hd
  rw [sphericalAMGF_eq_sphericalAMGFRadial hdim] at h1
  simpa [e₀] using h1

/-- In dimension `0`, `sphereMomentCoeff 0 k = 0`. -/
@[simp, grind =]
lemma sphereMomentCoeff_zero_dim (k : ℕ) : sphereMomentCoeff 0 k = 0 := by
  simp [sphereMomentCoeff_def]

/-- In positive dimension, `sphereMomentCoeff d 0 = 1`. -/
@[simp, grind =]
lemma sphereMomentCoeff_zero_order {d : ℕ} (hd : 0 < d) : sphereMomentCoeff d 0 = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact hd
  simp [sphereMomentCoeff_def, hd]

/-- Every normalized moment coefficient is nonnegative. -/
lemma sphereMomentCoeff_nonneg (d k : ℕ) : 0 ≤ sphereMomentCoeff d k := by
  rw [sphereMomentCoeff_def]
  split_ifs with hd
  · refine div_nonneg (integral_nonneg fun l ↦ ?_) (Nat.cast_nonneg _)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) k
  · norm_num

private lemma abs_coord_le_one_of_mem_sphere {d : ℕ} (hd : 0 < d)
    (l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |(l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩| ≤ 1 := by
  have h1 : ‖(l : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp l.property
  simpa only [Real.norm_eq_abs, h1] using
    PiLp.norm_apply_le (l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩

private lemma integrable_coord_pow_uniformSphereMeasure {d : ℕ} (hd : 0 < d) (m : ℕ) :
    Integrable (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ m)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun l ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_coord_le_one_of_mem_sphere hd l)

/-- In positive dimension, `sphereMomentCoeff d 1 = 1 / (2 * d)`. -/
lemma sphereMomentCoeff_one {d : ℕ} (hd : 0 < d) :
    sphereMomentCoeff d 1 = 1 / (2 * (d : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hcoord (l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 =
        ⟪e₀, (l : EuclideanSpace ℝ (Fin d))⟫_ℝ * ⟪e₀, (l : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    simp [e₀, EuclideanSpace.inner_single_left, sq]
  rw [sphereMomentCoeff_def]
  simp only [hd, ↓reduceDIte]
  simp_rw [mul_one, hcoord]
  rw [integral_inner_mul_inner_uniformSphereMeasure e₀ e₀, real_inner_self_eq_norm_sq,
    finrank_euclideanSpace_fin]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [he₀, one_pow]
  norm_num [Nat.factorial]
  ring

/-- Upper bound `sphereMomentCoeff d k ≤ 1 / ((2 * k)! : ℝ)`. -/
lemma sphereMomentCoeff_le_inv_factorial (d k : ℕ) :
    sphereMomentCoeff d k ≤ 1 / ((2 * k).factorial : ℝ) := by
  rw [sphereMomentCoeff_def]
  split_ifs with hd
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
      exact hd
    calc ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ (2 * k)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
          refine integral_mono (integrable_coord_pow_uniformSphereMeasure hd (2 * k))
            (integrable_const 1) fun l ↦ ?_
          rw [pow_mul]
          have hsq : ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 ≤ 1 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
              (abs_coord_le_one_of_mem_sphere hd l) 2
          exact pow_le_one₀ (sq_nonneg _) hsq
      _ = 1 := by simp
  · rw [zero_div]
    exact one_div_nonneg.mpr (Nat.cast_nonneg _)

/-- Monotonicity ratio bound on moment coefficients in positive dimension:
`(2 * k + 2) * (2 * k + 1) * sphereMomentCoeff d (k + 1) ≤ sphereMomentCoeff d k`. -/
lemma mul_sphereMomentCoeff_succ_le {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * sphereMomentCoeff d (k + 1) ≤
      sphereMomentCoeff d k := by
  rw [sphereMomentCoeff_def, sphereMomentCoeff_def]
  simp only [hd, ↓reduceDIte]
  have hfac : ((2 * (k + 1)).factorial : ℝ) =
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hne1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hne2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  rw [hfac]
  have hdiv : (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) *
      ((∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ (2 * (k + 1))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) /
      ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))) =
      (∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ (2 * (k + 1))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) / ((2 * k).factorial : ℝ) := by
    field_simp [hne1, hne2]
  rw [hdiv]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine integral_mono (integrable_coord_pow_uniformSphereMeasure hd (2 * (k + 1)))
    (integrable_coord_pow_uniformSphereMeasure hd (2 * k)) fun l ↦ ?_
  have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h2k, pow_add, pow_mul ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) 2 k]
  have hsq : ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_coord_le_one_of_mem_sphere hd l) 2
  exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) k) hsq

/-- For every `q : ℝ`, the radial AMGF power series `∑' k, sphereMomentCoeff d k * q ^ k` is
summable (in fact, uniformly on bounded sets). -/
theorem summable_sphereMomentCoeff_mul_pow (d : ℕ) (q : ℝ) :
    Summable fun k : ℕ ↦ sphereMomentCoeff d k * q ^ k := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |q|) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphereMomentCoeff_nonneg d k), abs_pow]
  have hfac : (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : k ≤ 2 * k)
  have h1 : sphereMomentCoeff d k ≤ 1 / (k.factorial : ℝ) :=
    (sphereMomentCoeff_le_inv_factorial d k).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac)
  calc sphereMomentCoeff d k * |q| ^ k
      ≤ (1 / (k.factorial : ℝ)) * |q| ^ k :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg q) k)
    _ = |q| ^ k / (k.factorial : ℝ) := by ring

/-- Exact power-series identity for `sphericalAMGFRadial`:
`sphericalAMGFRadial d r = sphericalAMGFKernel d (r ^ 2)`. -/
theorem sphericalAMGFRadial_eq_sphericalAMGFKernel (d : ℕ) (r : ℝ) :
    sphericalAMGFRadial d r = sphericalAMGFKernel d (r ^ 2) := by
  by_cases hd : 0 < d
  · let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
    let i₀ : Fin d := ⟨0, hd⟩
    have hsymm : ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.exp ((-r) * (l : EuclideanSpace ℝ (Fin d)) i₀) ∂μ =
        ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.exp (r * (l : EuclideanSpace ℝ (Fin d)) i₀) ∂μ := by
      have h := sphericalAMGFRadial_neg d r
      rw [sphericalAMGFRadial_def, sphericalAMGFRadial_def] at h
      simpa only [hd, ↓reduceDIte] using h
    have hint (s : ℝ) :
        Integrable (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          Real.exp (s * (l : EuclideanSpace ℝ (Fin d)) i₀)) μ := by
      refine Integrable.of_bound (by fun_prop) (Real.exp |s|)
        (Filter.Eventually.of_forall fun l ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hle : |(l : EuclideanSpace ℝ (Fin d)) i₀| ≤ 1 := abs_coord_le_one_of_mem_sphere hd l
      calc s * (l : EuclideanSpace ℝ (Fin d)) i₀
          ≤ |s * (l : EuclideanSpace ℝ (Fin d)) i₀| := le_abs_self _
        _ = |s| * |(l : EuclideanSpace ℝ (Fin d)) i₀| := abs_mul _ _
        _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg s)
        _ = |s| := mul_one _
    have hcosh : ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.exp (r * (l : EuclideanSpace ℝ (Fin d)) i₀) ∂μ =
        ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.cosh (r * (l : EuclideanSpace ℝ (Fin d)) i₀) ∂μ := by
      simp_rw [Real.cosh_eq]
      have hneg : (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            Real.exp (-(r * (l : EuclideanSpace ℝ (Fin d)) i₀))) =
          fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            Real.exp ((-r) * (l : EuclideanSpace ℝ (Fin d)) i₀) := by
        ext l; rw [neg_mul]
      rw [integral_div, integral_add (hint r) (hneg ▸ hint (-r)), hneg, hsymm]
      ring
    set F : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
      fun k l ↦ (r * (l : EuclideanSpace ℝ (Fin d)) i₀) ^ (2 * k) / ((2 * k).factorial : ℝ)
    have hF_nonneg (k : ℕ) (l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : 0 ≤ F k l := by
      simp only [F, pow_mul]
      positivity
    have hF_int (k : ℕ) : Integrable (F k) μ := by
      refine Integrable.of_bound (by fun_prop) ((r ^ 2) ^ k / ((2 * k).factorial : ℝ))
        (Filter.Eventually.of_forall fun l ↦ ?_)
      rw [Real.norm_of_nonneg (hF_nonneg k l)]
      simp only [F, mul_pow, pow_mul]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hle : ((l : EuclideanSpace ℝ (Fin d)) i₀) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_coord_le_one_of_mem_sphere hd l) 2
      exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg r) k) (pow_le_one₀ (sq_nonneg _) hle)
    have hF_int_eq (k : ℕ) :
        ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, F k l ∂μ =
          sphereMomentCoeff d k * (r ^ 2) ^ k := by
      have hFeq : F k = fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ((r ^ 2) ^ k / ((2 * k).factorial : ℝ)) *
            ((l : EuclideanSpace ℝ (Fin d)) i₀) ^ (2 * k) := by
        ext l; simp only [F, mul_pow, pow_mul]; ring
      rw [hFeq, integral_const_mul, sphereMomentCoeff_def]
      simp only [hd, ↓reduceDIte]
      ring
    have hsum := hasSum_integral_of_summable_integral_norm hF_int (by
      simp_rw [Real.norm_of_nonneg (hF_nonneg _ _), hF_int_eq]
      exact summable_sphereMomentCoeff_mul_pow d (r ^ 2))
    have hcosh_eq : (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ∑' k : ℕ, F k l) =
        fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          Real.cosh (r * (l : EuclideanSpace ℝ (Fin d)) i₀) :=
      funext fun l ↦ (Real.cosh_eq_tsum (r * (l : EuclideanSpace ℝ (Fin d)) i₀)).symm
    rw [hcosh_eq, ← hcosh] at hsum
    simp_rw [hF_int_eq] at hsum
    rw [sphericalAMGFRadial_def, sphericalAMGFKernel_def]
    simp only [hd, ↓reduceDIte]
    exact hsum.tsum_eq.symm
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    simp [sphericalAMGFKernel_def]

/-- `sphericalAMGF` expressed via `sphericalAMGFKernel` when `0 < Module.finrank ℝ E`. -/
theorem sphericalAMGF_eq_sphericalAMGFKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 0 < Module.finrank ℝ E) (lam : ℝ) (x : E) :
    sphericalAMGF lam x = sphericalAMGFKernel (Module.finrank ℝ E) (lam ^ 2 * ‖x‖ ^ 2) := by
  rw [sphericalAMGF_eq_sphericalAMGFRadial hdim, sphericalAMGFRadial_eq_sphericalAMGFKernel,
    mul_pow]

/-- `weightedSphericalAMGF` expressed via `sphericalAMGFRadial` when `0 < Fintype.card ι`
for positive semidefinite `M`. -/
theorem weightedSphericalAMGF_eq_sphericalAMGFRadial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 0 < Fintype.card ι) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    weightedSphericalAMGF M lam x =
      sphericalAMGFRadial (Fintype.card ι) (lam * M.weightedNorm x) := by
  rw [weightedSphericalAMGF_def, hM.weightedNorm_eq_norm_sqrt]
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rwa [finrank_euclideanSpace]
  have h1 := sphericalAMGF_eq_sphericalAMGFRadial hdim lam ((CFC.sqrt M).toEuclideanLin x)
  rwa [finrank_euclideanSpace] at h1

/-- `weightedSphericalAMGF` expressed via `sphericalAMGFKernel` in terms of
`M.weightedNorm x ^ 2` for positive semidefinite `M`. -/
theorem weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    weightedSphericalAMGF M lam x =
      sphericalAMGFKernel (Fintype.card ι) (lam ^ 2 * M.weightedNorm x ^ 2) := by
  by_cases hcard : 0 < Fintype.card ι
  · rw [weightedSphericalAMGF_eq_sphericalAMGFRadial hcard hM,
      sphericalAMGFRadial_eq_sphericalAMGFKernel, mul_pow]
  · have h0 : Fintype.card ι = 0 := Nat.eq_zero_of_not_pos hcard
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hsub : Subsingleton (EuclideanSpace ℝ ι) := inferInstance
    have hzero : uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := Subsingleton.elim _ _
    simp [weightedSphericalAMGF_def, sphericalAMGF_def, sphericalAMGFKernel_def]

/-- `weightedSphericalAMGF` expressed via `sphericalAMGFKernel` in terms of
`⟪x, M.toEuclideanLin x⟫_ℝ` for positive semidefinite `M`. -/
theorem weightedSphericalAMGF_eq_sphericalAMGFKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    weightedSphericalAMGF M lam x =
      sphericalAMGFKernel (Fintype.card ι) (lam ^ 2 * ⟪x, M.toEuclideanLin x⟫_ℝ) := by
  rw [weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm hM, hM.sq_weightedNorm_eq_inner x]

section WeightedAMGFAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weighted spherical AMGF is always nonnegative. -/
lemma weightedSphericalAMGF_nonneg (M : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ weightedSphericalAMGF M lam x :=
  sphericalAMGF_nonneg lam ((CFC.sqrt M).toEuclideanLin x)

/-- On a nonempty index type, `weightedSphericalAMGF M lam x > 0`. -/
theorem weightedSphericalAMGF_pos [Nonempty ι] (M : Matrix ι ι ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) : 0 < weightedSphericalAMGF M lam x :=
  sphericalAMGF_pos lam ((CFC.sqrt M).toEuclideanLin x)

/-- At the zero vector on a nonempty index type, `weightedSphericalAMGF M lam 0 = 1`. -/
@[simp, grind =]
lemma weightedSphericalAMGF_zero_vec [Nonempty ι] (M : Matrix ι ι ℝ) (lam : ℝ) :
    weightedSphericalAMGF M lam 0 = 1 := by
  simp [weightedSphericalAMGF_def]

/-- At `lam = 0` on a nonempty index type, `weightedSphericalAMGF M 0 x = 1`. -/
@[simp, grind =]
lemma weightedSphericalAMGF_zero_lam [Nonempty ι] (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedSphericalAMGF M 0 x = 1 := by
  simp [weightedSphericalAMGF_def]

/-- Evenness of `weightedSphericalAMGF` in `lam`. -/
@[simp, grind =]
lemma weightedSphericalAMGF_neg_lam (M : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    weightedSphericalAMGF M (-lam) x = weightedSphericalAMGF M lam x := by
  simp [weightedSphericalAMGF_def]

/-- Evenness of `weightedSphericalAMGF` in `x`. -/
@[simp, grind =]
lemma weightedSphericalAMGF_neg_vec (M : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    weightedSphericalAMGF M lam (-x) = weightedSphericalAMGF M lam x := by
  simp [weightedSphericalAMGF_def]

end WeightedAMGFAPI

end RadialAndMoments

section SmoothnessAndCalculus

/-- The radial kernel `sphericalAMGFKernel d` is `C^∞` on `ℝ` for every `d : ℕ`. -/
theorem contDiff_sphericalAMGFKernel (d : ℕ) : ContDiff ℝ ⊤ (sphericalAMGFKernel d) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (sphereMomentCoeff d)
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r ↦ ?_
    have hs := (summable_sphereMomentCoeff_mul_pow d (r : ℝ)).norm
    refine hs.congr fun n ↦ ?_
    simp [p, norm_mul, norm_pow]
  have hfps : HasFPowerSeriesOnBall (sphericalAMGFKernel d) p 0 ⊤ := by
    have h0 : 0 < p.radius := by simp [hrad]
    have hp := p.hasFPowerSeriesOnBall h0
    rw [hrad] at hp
    refine hp.congr fun q _ ↦ ?_
    change FormalMultilinearSeries.ofScalarsSum (sphereMomentCoeff d) q = sphericalAMGFKernel d q
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp [sphericalAMGFKernel_def]
  have han : AnalyticOnNhd ℝ (sphericalAMGFKernel d) Set.univ :=
    fun q _ ↦ hfps.analyticOnNhd q (by simp)
  exact han.contDiff

/-- The radial AMGF profile `sphericalAMGFRadial d` is `C^∞` on `ℝ` for every `d : ℕ`. -/
theorem contDiff_sphericalAMGFRadial (d : ℕ) : ContDiff ℝ ⊤ (sphericalAMGFRadial d) := by
  have heq : sphericalAMGFRadial d = fun r ↦ sphericalAMGFKernel d (r ^ 2) :=
    funext (sphericalAMGFRadial_eq_sphericalAMGFKernel d)
  rw [heq]
  exact (contDiff_sphericalAMGFKernel d).comp (contDiff_id.pow 2)

/-- For any `M`, `weightedSphericalAMGF M lam x` is continuous in `x`. -/
lemma continuous_weightedSphericalAMGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (lam : ℝ) : Continuous (weightedSphericalAMGF M lam) := by
  by_cases hcard : 0 < Fintype.card ι
  · have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by rwa [finrank_euclideanSpace]
    have heq : weightedSphericalAMGF M lam =
        fun x ↦ sphericalAMGFKernel (Fintype.card ι)
          (lam ^ 2 * ‖(CFC.sqrt M).toEuclideanLin x‖ ^ 2) := by
      ext x
      rw [weightedSphericalAMGF_def, sphericalAMGF_eq_sphericalAMGFKernel hdim,
        finrank_euclideanSpace]
    rw [heq]
    have hlin : Continuous (CFC.sqrt M).toEuclideanLin :=
      LinearMap.continuous_of_finiteDimensional _
    exact (contDiff_sphericalAMGFKernel _).continuous.comp
      (continuous_const.mul (hlin.norm.pow 2))
  · have h0 : Fintype.card ι = 0 := Nat.eq_zero_of_not_pos hcard
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have : Subsingleton (EuclideanSpace ℝ ι) := inferInstance
    exact continuous_of_discreteTopology

/-- In dimension `0`, `sphericalAMGFKernel 0 q = 0`. -/
@[simp, grind =]
lemma sphericalAMGFKernel_zero_dim (q : ℝ) : sphericalAMGFKernel 0 q = 0 := by
  simp [sphericalAMGFKernel_def]

/-- At `q = 0` in positive dimension, `sphericalAMGFKernel d 0 = 1`. -/
@[simp, grind =]
lemma sphericalAMGFKernel_zero {d : ℕ} (hd : 0 < d) : sphericalAMGFKernel d 0 = 1 := by
  rw [← zero_pow (two_ne_zero), ← sphericalAMGFRadial_eq_sphericalAMGFKernel,
    sphericalAMGFRadial_zero_arg hd]

/-- For `0 < d` and `0 ≤ q`, `1 ≤ sphericalAMGFKernel d q`. -/
lemma one_le_sphericalAMGFKernel {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) :
    1 ≤ sphericalAMGFKernel d q := by
  rw [sphericalAMGFKernel_def]
  have hterm0 : (1 : ℝ) = sphereMomentCoeff d 0 * q ^ 0 := by
    simp [sphereMomentCoeff_zero_order hd]
  rw [hterm0]
  exact le_hasSum (summable_sphereMomentCoeff_mul_pow d q).hasSum 0 fun k _ ↦
    mul_nonneg (sphereMomentCoeff_nonneg d k) (pow_nonneg hq k)

/-- For `0 < d` and `0 ≤ q`, `0 < sphericalAMGFKernel d q`. -/
theorem sphericalAMGFKernel_pos {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) :
    0 < sphericalAMGFKernel d q :=
  lt_of_lt_of_le zero_lt_one (one_le_sphericalAMGFKernel hd hq)

/-- In positive dimension, `1 ≤ sphericalAMGFRadial d r` for every `r : ℝ`. -/
lemma one_le_sphericalAMGFRadial {d : ℕ} (hd : 0 < d) (r : ℝ) :
    1 ≤ sphericalAMGFRadial d r := by
  rw [sphericalAMGFRadial_eq_sphericalAMGFKernel]
  exact one_le_sphericalAMGFKernel hd (sq_nonneg r)

/-- On a nonempty index type, `1 ≤ weightedSphericalAMGF M lam x`. -/
lemma one_le_weightedSphericalAMGF {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    1 ≤ weightedSphericalAMGF M lam x := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]; exact Fintype.card_pos
  rw [weightedSphericalAMGF_def, sphericalAMGF_eq_sphericalAMGFRadial hdim]
  exact one_le_sphericalAMGFRadial hdim _

private lemma hasDerivAt_sphericalAMGFKernel_aux (d : ℕ) (q : ℝ) :
    HasDerivAt (sphericalAMGFKernel d)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k) q ∧
      Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k := by
  set R : ℝ := |q| + 1
  have hR : 0 < R := by positivity
  have hfac_bound (k : ℕ) :
      ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) ≤ 1 / (k.factorial : ℝ) := by
    have h2 : sphereMomentCoeff d (k + 1) ≤ 1 / ((2 * (k + 1)).factorial : ℝ) :=
      sphereMomentCoeff_le_inv_factorial d (k + 1)
    have hle : (k + 1) * k.factorial ≤ (2 * (k + 1)).factorial := by
      rw [← Nat.factorial_succ]
      exact Nat.factorial_le (by omega)
    have hleR : ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ≤ ((2 * (k + 1)).factorial : ℝ) := by
      exact_mod_cast hle
    have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hkfacpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    calc ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1)
        ≤ ((k + 1 : ℕ) : ℝ) * (1 / ((2 * (k + 1)).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hk1pos.le
      _ ≤ ((k + 1 : ℕ) : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (mul_pos hk1pos hkfacpos) hleR) hk1pos.le
      _ = 1 / (k.factorial : ℝ) := by field_simp [hk1pos.ne']
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else R ^ (k - 1) / ((k - 1).factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using Real.summable_pow_div_factorial R
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball 0 R) (y₀ := 0) (y := q)
    hu isOpen_ball (convex_ball 0 R).isPreconnected
    (g := fun k z ↦ sphereMomentCoeff d k * z ^ k)
    (g' := fun k z ↦ (k : ℝ) * sphereMomentCoeff d k * z ^ (k - 1))
    (fun k z _ ↦ by
      have hpow := hasDerivAt_pow k z
      simpa only [mul_assoc, mul_left_comm] using hpow.const_mul (sphereMomentCoeff d k))
    (fun k z hz ↦ by
      rcases k with _ | k
      · simp [u]
      · have hzR : |z| ≤ R := (mem_ball_zero_iff.mp hz).le.trans (by simp [R])
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (sphereMomentCoeff_nonneg d (k + 1)), abs_pow]
        have hb := hfac_bound k
        calc ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * |z| ^ k
            ≤ (1 / (k.factorial : ℝ)) * R ^ k :=
              mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg z) hzR k)
                (pow_nonneg (abs_nonneg z) k) (by positivity)
          _ = u (k + 1) := by simp [u, div_eq_mul_inv, mul_comm])
    (mem_ball_self hR) (summable_sphereMomentCoeff_mul_pow d 0)
    (mem_ball_zero_iff.mpr (by simp [R]))
  have hsum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |q|) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (sphereMomentCoeff_nonneg d (k + 1)), abs_pow]
    calc ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * |q| ^ k
        ≤ (1 / (k.factorial : ℝ)) * |q| ^ k :=
          mul_le_mul_of_nonneg_right (hfac_bound k) (pow_nonneg (abs_nonneg q) k)
      _ = |q| ^ k / (k.factorial : ℝ) := by ring
  have hshift : HasSum (fun k : ℕ ↦ (k : ℝ) * sphereMomentCoeff d k * q ^ (k - 1))
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa using hsum.hasSum
  have htsum_eq : ∑' k : ℕ, (k : ℝ) * sphereMomentCoeff d k * q ^ (k - 1) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k := hshift.tsum_eq
  have hkfun : (fun z ↦ ∑' k : ℕ, sphereMomentCoeff d k * z ^ k) = sphericalAMGFKernel d :=
    (funext (sphericalAMGFKernel_def d)).symm
  rw [hkfun, htsum_eq] at hd
  exact ⟨hd, hsum⟩

/-- Termwise series representation for the first derivative of `sphericalAMGFKernel d`. -/
theorem hasSum_deriv_sphericalAMGFKernel (d : ℕ) (q : ℝ) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k)
      (deriv (sphericalAMGFKernel d) q) := by
  obtain ⟨hd, hsum⟩ := hasDerivAt_sphericalAMGFKernel_aux d q
  rw [hd.deriv]
  exact hsum.hasSum

/-- Termwise series representation for the second derivative of `sphericalAMGFKernel d`. -/
theorem hasSum_deriv_deriv_sphericalAMGFKernel (d : ℕ) (q : ℝ) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 2) * q ^ k)
      (deriv (deriv (sphericalAMGFKernel d)) q) := by
  set R : ℝ := |q| + 1
  have hR : 0 < R := by positivity
  have hfac_bound (k : ℕ) :
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 2) ≤
        1 / (k.factorial : ℝ) := by
    have h2 : sphereMomentCoeff d (k + 2) ≤ 1 / ((2 * (k + 2)).factorial : ℝ) :=
      sphereMomentCoeff_le_inv_factorial d (k + 2)
    have hle : (k + 2) * (k + 1) * k.factorial ≤ (2 * (k + 2)).factorial := by
      have h1 : (k + 2) * (k + 1) * k.factorial = (k + 2).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      rw [h1]
      exact Nat.factorial_le (by omega)
    have hleR : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ≤
        ((2 * (k + 2)).factorial : ℝ) := by exact_mod_cast hle
    have hpos1 : (0 : ℝ) < (k + 2 : ℕ) * (k + 1 : ℕ) := by positivity
    have hkfacpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 2)
        ≤ (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (1 / ((2 * (k + 2)).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hpos1.le
      _ ≤ (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            (1 / ((((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (k.factorial : ℝ))) := by
          refine mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (mul_pos hpos1 hkfacpos) ?_) hpos1.le
          simpa only [mul_assoc] using hleR
      _ = 1 / (k.factorial : ℝ) := by field_simp [hpos1.ne']
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else R ^ (k - 1) / ((k - 1).factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using Real.summable_pow_div_factorial R
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball 0 R) (y₀ := 0) (y := q)
    hu isOpen_ball (convex_ball 0 R).isPreconnected
    (g := fun k z ↦ ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * z ^ k)
    (g' := fun k z ↦ ((k + 1 : ℕ) : ℝ) * (k : ℝ) * sphereMomentCoeff d (k + 1) * z ^ (k - 1))
    (fun k z _ ↦ by
      have hpow := hasDerivAt_pow k z
      simpa only [mul_assoc, mul_left_comm] using
        hpow.const_mul (((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1)))
    (fun k z hz ↦ by
      rcases k with _ | k
      · simp [u]
      · have hzR : |z| ≤ R := (mem_ball_zero_iff.mp hz).le.trans (by simp [R])
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sphereMomentCoeff_nonneg d (k + 2)),
          abs_pow]
        have hb := hfac_bound k
        calc ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 2) * |z| ^ k
            ≤ (1 / (k.factorial : ℝ)) * R ^ k := by
              refine mul_le_mul (by simpa [Nat.add_assoc] using hb)
                (pow_le_pow_left₀ (abs_nonneg z) hzR k)
                (pow_nonneg (abs_nonneg z) k) (by positivity)
          _ = u (k + 1) := by simp [u, div_eq_mul_inv, mul_comm])
    (mem_ball_self hR) (hasSum_deriv_sphericalAMGFKernel d 0).summable
    (mem_ball_zero_iff.mpr (by simp [R]))
  have hderiv_eq : deriv (sphericalAMGFKernel d) =
      fun z ↦ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * z ^ k :=
    funext fun z ↦ (hasSum_deriv_sphericalAMGFKernel d z).tsum_eq.symm
  rw [← hderiv_eq] at hd
  have hsum : Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 2) * q ^ k := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |q|) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sphereMomentCoeff_nonneg d (k + 2)),
      abs_pow]
    calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 2) * |q| ^ k
        ≤ (1 / (k.factorial : ℝ)) * |q| ^ k :=
          mul_le_mul_of_nonneg_right (hfac_bound k) (pow_nonneg (abs_nonneg q) k)
      _ = |q| ^ k / (k.factorial : ℝ) := by ring
  have hshift : HasSum (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * (n : ℝ) * sphereMomentCoeff d (n + 1) * q ^ (n - 1))
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 2) * q ^ k) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    convert hsum.hasSum using 1
    · ext k; push_cast; ring
    · simp
  rw [hd.deriv, hshift.tsum_eq]
  exact hsum.hasSum

/-- For `0 < d` and `0 ≤ q`, `0 < deriv (sphericalAMGFKernel d) q`. -/
theorem deriv_sphericalAMGFKernel_pos {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) :
    0 < deriv (sphericalAMGFKernel d) q := by
  have hs := hasSum_deriv_sphericalAMGFKernel d q
  have h0 : 0 < ((0 + 1 : ℕ) : ℝ) * sphereMomentCoeff d (0 + 1) * q ^ 0 := by
    rw [pow_zero, mul_one, zero_add, Nat.cast_one, one_mul, sphereMomentCoeff_one hd]
    positivity
  have hle : ((0 + 1 : ℕ) : ℝ) * sphereMomentCoeff d (0 + 1) * q ^ 0 ≤
      deriv (sphericalAMGFKernel d) q :=
    le_hasSum hs 0 fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sphereMomentCoeff_nonneg d (k + 1)))
        (pow_nonneg hq k)
  exact lt_of_lt_of_le h0 hle

/-- For every `d : ℕ` and `0 ≤ q`, `0 ≤ deriv (deriv (sphericalAMGFKernel d)) q`. -/
theorem deriv_deriv_sphericalAMGFKernel_nonneg (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ deriv (deriv (sphericalAMGFKernel d)) q := by
  rw [← (hasSum_deriv_deriv_sphericalAMGFKernel d q).tsum_eq]
  exact tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sphereMomentCoeff_nonneg d (k + 2))) (pow_nonneg hq k)

/-- First-derivative linear slope bound: for `0 < d` and `0 ≤ q`,
`deriv (sphericalAMGFKernel d) q ≤ (1 / 2) * sphericalAMGFKernel d q`, since
`(2 * k + 2) * (2 * k + 1) * sphereMomentCoeff d (k + 1) ≤ sphereMomentCoeff d k`. -/
theorem deriv_sphericalAMGFKernel_le_half_self {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) :
    deriv (sphericalAMGFKernel d) q ≤ (1 / 2) * sphericalAMGFKernel d q := by
  have h1 := hasSum_deriv_sphericalAMGFKernel d q
  have h2 := ((summable_sphereMomentCoeff_mul_pow d q).hasSum).mul_left (1 / 2 : ℝ)
  rw [← sphericalAMGFKernel_def] at h2
  refine hasSum_le (fun k ↦ ?_) h1 h2
  have hcoeff := mul_sphereMomentCoeff_succ_le hd k
  have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2k : (2 * ((k + 1 : ℕ) : ℝ)) * sphereMomentCoeff d (k + 1) ≤ sphereMomentCoeff d k := by
    calc (2 * ((k + 1 : ℕ) : ℝ)) * sphereMomentCoeff d (k + 1)
        = (2 * (k : ℝ) + 2) * 1 * sphereMomentCoeff d (k + 1) := by push_cast; ring
      _ ≤ (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * sphereMomentCoeff d (k + 1) := by
          gcongr
          exact sphereMomentCoeff_nonneg d (k + 1)
      _ ≤ sphereMomentCoeff d k := hcoeff
  have hdiv :
      ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) ≤ (1 / 2) * sphereMomentCoeff d k := by
    linarith
  calc ((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k
      ≤ ((1 / 2) * sphereMomentCoeff d k) * q ^ k :=
        mul_le_mul_of_nonneg_right hdiv (pow_nonneg hq k)
    _ = (1 / 2) * (sphereMomentCoeff d k * q ^ k) := by ring

/-- Global Gaussian upper bound on the radial AMGF kernel: for `0 < d` and `0 ≤ q`,
`sphericalAMGFKernel d q ≤ Real.exp (q / 2)`. -/
theorem sphericalAMGFKernel_le_exp_half {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) :
    sphericalAMGFKernel d q ≤ Real.exp (q / 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t / 2) * sphericalAMGFKernel d t
  have hKdiff : Differentiable ℝ (sphericalAMGFKernel d) :=
    (contDiff_sphericalAMGFKernel d).differentiable (by simp)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousOn.mul
        (contDiff_sphericalAMGFKernel d).continuous.continuousOn
    · intro t _
      exact ((Real.differentiable_exp.comp (differentiable_id.neg.div_const 2)).mul
        hKdiff).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
      have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2))
          ((-1 / 2 : ℝ) * Real.exp (-t / 2)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).neg.div_const 2).exp
      have hd_K : HasDerivAt (sphericalAMGFKernel d) (deriv (sphericalAMGFKernel d) t) t :=
        (hKdiff t).hasDerivAt
      rw [show deriv g t = (-1 / 2 : ℝ) * Real.exp (-t / 2) * sphericalAMGFKernel d t +
          Real.exp (-t / 2) * deriv (sphericalAMGFKernel d) t from (hd_exp.mul hd_K).deriv]
      have hle := deriv_sphericalAMGFKernel_le_half_self hd ht0
      have hexp_pos : 0 < Real.exp (-t / 2) := Real.exp_pos _
      nlinarith
  have hle0 := hg_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) hq hq
  simp only [g, neg_zero, zero_div, Real.exp_zero, one_mul, sphericalAMGFKernel_zero hd] at hle0
  calc sphericalAMGFKernel d q
      = Real.exp (q / 2) * (Real.exp (-q / 2) * sphericalAMGFKernel d q) := by
          rw [← mul_assoc, ← Real.exp_add]
          have hzero : q / 2 + -q / 2 = 0 := by ring
          rw [hzero, Real.exp_zero, one_mul]
    _ ≤ Real.exp (q / 2) * 1 := mul_le_mul_of_nonneg_left hle0 (Real.exp_pos _).le
    _ = Real.exp (q / 2) := mul_one _

/-- The radial kernel `sphericalAMGFKernel d` is monotone on `[0, ∞)`. -/
theorem monotoneOn_sphericalAMGFKernel (d : ℕ) :
    MonotoneOn (sphericalAMGFKernel d) (Set.Ici 0) := by
  intro q₁ hq₁ q₂ hq₂ hle
  rw [sphericalAMGFKernel_def, sphericalAMGFKernel_def]
  exact (summable_sphereMomentCoeff_mul_pow d q₁).tsum_le_tsum (fun k ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₁ hle k) (sphereMomentCoeff_nonneg d k))
    (summable_sphereMomentCoeff_mul_pow d q₂)

/-- The radial AMGF profile `sphericalAMGFRadial d` is monotone on `[0, ∞)`. -/
theorem monotoneOn_sphericalAMGFRadial (d : ℕ) :
    MonotoneOn (sphericalAMGFRadial d) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [sphericalAMGFRadial_eq_sphericalAMGFKernel, sphericalAMGFRadial_eq_sphericalAMGFKernel]
  exact monotoneOn_sphericalAMGFKernel d (sq_nonneg r₁) (sq_nonneg r₂)
    (sq_le_sq.mpr (by rwa [abs_of_nonneg hr₁, abs_of_nonneg hr₂]))

/-- Weighted-norm invariance of `weightedSphericalAMGF`: equal weighted norms yield equal
weighted AMGF values, even across different positive semidefinite weight matrices. -/
theorem weightedSphericalAMGF_eq_of_weightedNorm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef)
    (lam : ℝ) {x₁ x₂ : EuclideanSpace ℝ ι}
    (heq : M₁.weightedNorm x₁ = M₂.weightedNorm x₂) :
    weightedSphericalAMGF M₁ lam x₁ = weightedSphericalAMGF M₂ lam x₂ := by
  rw [weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm hM₁,
    weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm hM₂, heq]

/-- Monotonicity of `weightedSphericalAMGF` with respect to the weighted Euclidean norm
for positive semidefinite weight matrices. -/
theorem weightedSphericalAMGF_le_of_weightedNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef)
    (lam : ℝ) {x₁ x₂ : EuclideanSpace ℝ ι}
    (hle : M₁.weightedNorm x₁ ≤ M₂.weightedNorm x₂) :
    weightedSphericalAMGF M₁ lam x₁ ≤ weightedSphericalAMGF M₂ lam x₂ := by
  rw [weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm hM₁,
    weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm hM₂]
  have hsq : lam ^ 2 * M₁.weightedNorm x₁ ^ 2 ≤ lam ^ 2 * M₂.weightedNorm x₂ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg lam)
    exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (Matrix.weightedNorm_nonneg M₁ x₁),
        abs_of_nonneg (Matrix.weightedNorm_nonneg M₂ x₂)])
  exact monotoneOn_sphericalAMGFKernel (Fintype.card ι)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsq

/-- **Exact second-order spherical AMGF identity**: differentiating
`s ↦ sphericalAMGF lam (x + s • u)` twice at `s = 0` yields the identity
`lam ^ 2 * K'(lam ^ 2 * ‖x‖ ^ 2) * ‖u‖ ^ 2 + 2 * lam ^ 4 * K''(lam ^ 2 * ‖x‖ ^ 2) * ⟪x, u⟫_ℝ ^ 2`
`= (1 / 2) * lam ^ 2 * ∫ l, exp (lam * ⟪l, x⟫_ℝ) * ⟪l, u⟫_ℝ ^ 2 ∂σ`. -/
theorem deriv_sphericalAMGFKernel_mul_add_two_mul_deriv2_eq {d : ℕ} (hd : 0 < d) (lam : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    lam ^ 2 * deriv (sphericalAMGFKernel d) (lam ^ 2 * ‖x‖ ^ 2) * ‖u‖ ^ 2 +
        2 * lam ^ 4 * deriv (deriv (sphericalAMGFKernel d)) (lam ^ 2 * ‖x‖ ^ 2) * ⟪x, u⟫_ℝ ^ 2 =
      (1 / 2) * lam ^ 2 *
        ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.exp (lam * ⟪(l : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) *
            ⟪(l : EuclideanSpace ℝ (Fin d)), u⟫_ℝ ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := uniformSphereMeasure E
  have hdim : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  let K := sphericalAMGFKernel d
  have hKdiff : ContDiff ℝ ⊤ K := contDiff_sphericalAMGFKernel d
  have hK1 : Differentiable ℝ K := hKdiff.differentiable (by simp)
  have hK2 : Differentiable ℝ (deriv K) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (hKdiff.of_le (by simp))).2.2.differentiable (by simp)
  let q : ℝ → ℝ := fun s ↦ lam ^ 2 * (‖x‖ ^ 2 + 2 * s * ⟪x, u⟫_ℝ + s ^ 2 * ‖u‖ ^ 2)
  let q' : ℝ → ℝ := fun s ↦ lam ^ 2 * (2 * ⟪x, u⟫_ℝ + 2 * s * ‖u‖ ^ 2)
  have hq_eq (s : ℝ) : lam ^ 2 * ‖x + s • u‖ ^ 2 = q s := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    simp only [q]
    ring
  have hq_deriv (s : ℝ) : HasDerivAt q (q' s) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ‖x‖ ^ 2 + 2 * t * ⟪x, u⟫_ℝ + t ^ 2 * ‖u‖ ^ 2)
        (0 + (2 * 1 * ⟪x, u⟫_ℝ) + (2 * s ^ (2 - 1)) * ‖u‖ ^ 2) s := by
      refine ((hasDerivAt_const s (‖x‖ ^ 2)).add
        ((hasDerivAt_id s).const_mul 2 |>.mul_const _)).add ?_
      exact (hasDerivAt_pow 2 s).mul_const _
    simpa [q, q', mul_add, add_mul, mul_assoc] using h1.const_mul (lam ^ 2)
  have hq'_deriv (s : ℝ) : HasDerivAt q' (2 * lam ^ 2 * ‖u‖ ^ 2) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * ⟪x, u⟫_ℝ + 2 * t * ‖u‖ ^ 2)
        (0 + 2 * 1 * ‖u‖ ^ 2) s :=
      (hasDerivAt_const s (2 * ⟪x, u⟫_ℝ)).add ((hasDerivAt_id s).const_mul 2 |>.mul_const _)
    simpa [q', mul_add, mul_assoc] using (h1.const_mul (lam ^ 2)).congr_deriv (by ring)
  let f : ℝ → ℝ := fun s ↦ sphericalAMGF lam (x + s • u)
  have hf_eq (s : ℝ) : f s = K (q s) := by
    have h1 := sphericalAMGF_eq_sphericalAMGFKernel hdim lam (x + s • u)
    rw [finrank_euclideanSpace_fin] at h1
    simpa [f, K, hq_eq s] using h1
  have hf_deriv1 (s : ℝ) : HasDerivAt f (deriv K (q s) * q' s) s := by
    rw [show f = fun t ↦ K (q t) from funext hf_eq]
    exact (hK1 (q s)).hasDerivAt.comp s (hq_deriv s)
  have hf_deriv2 :
      HasDerivAt (deriv f)
        (deriv (deriv K) (q 0) * (q' 0) ^ 2 + deriv K (q 0) * (2 * lam ^ 2 * ‖u‖ ^ 2)) 0 := by
    have hfeq : deriv f = fun s ↦ deriv K (q s) * q' s := funext fun s ↦ (hf_deriv1 s).deriv
    rw [hfeq]
    have hd1 : HasDerivAt (fun s ↦ deriv K (q s)) (deriv (deriv K) (q 0) * q' 0) 0 :=
      (hK2 (q 0)).hasDerivAt.comp 0 (hq_deriv 0)
    convert hd1.mul (hq'_deriv 0) using 1
    ring
  let F₀ : ℝ → Metric.sphere (0 : E) 1 → ℝ :=
    fun s l ↦ Real.exp (lam * ⟪(l : E), x + s • u⟫_ℝ)
  let F₁ : ℝ → Metric.sphere (0 : E) 1 → ℝ :=
    fun s l ↦ (lam * ⟪(l : E), u⟫_ℝ) * Real.exp (lam * ⟪(l : E), x + s • u⟫_ℝ)
  let F₂ : ℝ → Metric.sphere (0 : E) 1 → ℝ :=
    fun s l ↦ (lam * ⟪(l : E), u⟫_ℝ) ^ 2 * Real.exp (lam * ⟪(l : E), x + s • u⟫_ℝ)
  have h_inner_u (l : Metric.sphere (0 : E) 1) : |⟪(l : E), u⟫_ℝ| ≤ ‖u‖ := by
    simpa [mem_sphere_zero_iff_norm.mp l.property] using abs_real_inner_le_norm (l : E) u
  have h_inner_xsu {s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) 1) (l : Metric.sphere (0 : E) 1) :
      |lam * ⟪(l : E), x + s • u⟫_ℝ| ≤ |lam| * (‖x‖ + ‖u‖) := by
    have hs1 : |s| ≤ 1 := (mem_ball_zero_iff.mp hs).le.trans (by simp)
    have h1 : |⟪(l : E), x + s • u⟫_ℝ| ≤ ‖x + s • u‖ := by
      simpa [mem_sphere_zero_iff_norm.mp l.property] using abs_real_inner_le_norm (l : E) (x +
          s • u)
    have h2 : ‖x + s • u‖ ≤ ‖x‖ + ‖u‖ := by
      calc ‖x + s • u‖ ≤ ‖x‖ + ‖s • u‖ := norm_add_le x (s • u)
        _ = ‖x‖ + |s| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖x‖ + 1 * ‖u‖ := by gcongr
        _ = ‖x‖ + ‖u‖ := by rw [one_mul]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg lam)
  let B₁ : ℝ := |lam| * ‖u‖ * Real.exp (|lam| * (‖x‖ + ‖u‖))
  let B₂ : ℝ := (|lam| * ‖u‖) ^ 2 * Real.exp (|lam| * (‖x‖ + ‖u‖))
  have hF₀_deriv (s : ℝ) (l : Metric.sphere (0 : E) 1) :
      HasDerivAt (fun t ↦ F₀ t l) (F₁ s l) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ lam * ⟪(l : E), x + t • u⟫_ℝ)
        (lam * ⟪(l : E), u⟫_ℝ) s := by
      have heq : (fun t : ℝ ↦ lam * ⟪(l : E), x + t • u⟫_ℝ) =
          fun t ↦ lam * ⟪(l : E), x⟫_ℝ + t * (lam * ⟪(l : E), u⟫_ℝ) := by
        ext t; rw [inner_add_right, real_inner_smul_right]; ring
      rw [heq]
      simpa using ((hasDerivAt_id s).mul_const (lam * ⟪(l : E), u⟫_ℝ)).const_add
        (lam * ⟪(l : E), x⟫_ℝ)
    simpa [F₀, F₁, mul_comm] using hlin.exp
  have hF₁_deriv (s : ℝ) (l : Metric.sphere (0 : E) 1) :
      HasDerivAt (fun t ↦ F₁ t l) (F₂ s l) s := by
    simpa [F₀, F₁, F₂, pow_two, mul_assoc] using (hF₀_deriv s l).const_mul (lam * ⟪(l : E), u⟫_ℝ)
  have hInt₀ (s : ℝ) : Integrable (F₀ s) μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (|lam| * ‖x + s • u‖))
      (Filter.Eventually.of_forall fun l ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h1 : |⟪(l : E), x + s • u⟫_ℝ| ≤ ‖x + s • u‖ := by
      simpa [mem_sphere_zero_iff_norm.mp l.property] using abs_real_inner_le_norm (l : E) (x +
          s • u)
    calc lam * ⟪(l : E), x + s • u⟫_ℝ ≤ |lam * ⟪(l : E), x + s • u⟫_ℝ| := le_abs_self _
      _ = |lam| * |⟪(l : E), x + s • u⟫_ℝ| := abs_mul _ _
      _ ≤ |lam| * ‖x + s • u‖ := mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)
  have hInt₁ (s : ℝ) : Integrable (F₁ s) μ := by
    refine Integrable.of_bound (by fun_prop) (|lam| * ‖u‖ * Real.exp (|lam| * ‖x + s • u‖))
      (Filter.Eventually.of_forall fun l ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |⟪(l : E), x + s • u⟫_ℝ| ≤ ‖x + s • u‖ := by
      simpa [mem_sphere_zero_iff_norm.mp l.property] using abs_real_inner_le_norm (l : E) (x +
          s • u)
    have hexp : Real.exp (lam * ⟪(l : E), x + s • u⟫_ℝ) ≤ Real.exp (|lam| * ‖x + s • u‖) := by
      rw [Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h_inner_u l) (abs_nonneg lam)) hexp
      (Real.exp_pos _).le (by positivity)
  have h_deriv_int1 : ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt f (∫ l : Metric.sphere (0 : E) 1, F₁ s l ∂μ) s := by
    intro s hs
    have hmem : Metric.ball (0 : ℝ) 1 ∈ 𝓝 s := isOpen_ball.mem_nhds hs
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F₀) (F' := F₁)
      (x₀ := s) (bound := fun _ ↦ B₁) hmem
      (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F₀ t)).aestronglyMeasurable)
      (hInt₀ s) (by fun_prop : Continuous (F₁ s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun l t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (lam * ⟪(l : E), x + t • u⟫_ℝ) ≤ Real.exp (|lam| * (‖x‖ + ‖u‖)) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (h_inner_xsu ht l))
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h_inner_u l) (abs_nonneg lam)) hexp
          (Real.exp_pos _).le (by positivity))
      (integrable_const B₁)
      (Filter.Eventually.of_forall fun l t _ ↦ hF₀_deriv t l)
    simpa [f, sphericalAMGF_def, F₀] using hres.2
  have h_deriv_int2 :
      HasDerivAt (fun s ↦ ∫ l : Metric.sphere (0 : E) 1, F₁ s l ∂μ)
        (∫ l : Metric.sphere (0 : E) 1, F₂ 0 l ∂μ) 0 := by
    have hmem : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
      isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F₁) (F' := F₂)
      (x₀ := 0) (bound := fun _ ↦ B₂) hmem
      (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F₁ t)).aestronglyMeasurable)
      (hInt₁ 0) (by fun_prop : Continuous (F₂ 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun l t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (lam * ⟪(l : E), x + t • u⟫_ℝ) ≤ Real.exp (|lam| * (‖x‖ + ‖u‖)) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (h_inner_xsu ht l))
        have hsq : (|lam| * |⟪(l : E), u⟫_ℝ|) ^ 2 ≤ (|lam| * ‖u‖) ^ 2 := by
          gcongr; exact h_inner_u l
        exact mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity))
      (integrable_const B₂)
      (Filter.Eventually.of_forall fun l t _ ↦ hF₁_deriv t l)
    exact hres.2
  have hf_deriv2_int :
      HasDerivAt (deriv f) (∫ l : Metric.sphere (0 : E) 1, F₂ 0 l ∂μ) 0 := by
    refine h_deriv_int2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with s hs
    exact (h_deriv_int1 s hs).deriv
  have heq_deriv := hf_deriv2.unique hf_deriv2_int
  have hRHS : ∫ l : Metric.sphere (0 : E) 1, F₂ 0 l ∂μ =
      lam ^ 2 * ∫ l : Metric.sphere (0 : E) 1,
        Real.exp (lam * ⟪(l : E), x⟫_ℝ) * ⟪(l : E), u⟫_ℝ ^ 2 ∂μ := by
    have hF2eq : F₂ 0 = fun l : Metric.sphere (0 : E) 1 ↦
        lam ^ 2 * (Real.exp (lam * ⟪(l : E), x⟫_ℝ) * ⟪(l : E), u⟫_ℝ ^ 2) := by
      ext l; simp only [F₂, zero_smul, add_zero, mul_pow]; ring
    rw [hF2eq, integral_const_mul]
  rw [hRHS] at heq_deriv
  simp only [q, q', mul_zero, zero_mul, add_zero, zero_pow two_ne_zero] at heq_deriv
  linarith

end SmoothnessAndCalculus

end ProbabilityTheory
