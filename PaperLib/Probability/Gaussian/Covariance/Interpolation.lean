module

public import PaperLib.Probability.LogSobolev.Hypercontractivity
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Multivariate Gaussian Covariance Interpolation and Ornstein–Uhlenbeck Representation

We construct the correlated Gaussian pair law `gaussianInterpLaw μ S α` on
`EuclideanSpace ℝ (ι ⊕ ι)` with block covariance `Matrix.fromBlocks S (α • S) (α • S) S` for
`α ∈ [-1, 1]`, establish its marginal laws, independent and diagonal endpoint specializations, and
characteristic function interpolation, and prove the exact Gaussian covariance identity for
differentiable functions with bounded gradients under positive-semidefinite covariance as well as
for Lipschitz functions under positive-definite covariance, together with the Ornstein–Uhlenbeck
(`stdGaussianMehler`) improper-integral covariance representations on standard Gaussian space.

## Main declarations

* `PaperLib.ProbabilityTheory.gaussianInterpMean`, `PaperLib.ProbabilityTheory.gaussianInterpCov`,
  `PaperLib.ProbabilityTheory.posSemidef_gaussianInterpCov`,
  `PaperLib.ProbabilityTheory.gaussianInterpLaw`
* `PaperLib.ProbabilityTheory.map_stdGaussian_prod_eq_gaussianInterpLaw`,
  `PaperLib.ProbabilityTheory.measurePreserving_fst_gaussianInterpLaw`,
  `PaperLib.ProbabilityTheory.measurePreserving_snd_gaussianInterpLaw`,
  `PaperLib.ProbabilityTheory.indepFun_fst_snd_gaussianInterpLaw_zero`,
  `PaperLib.ProbabilityTheory.integral_mul_gaussianInterpLaw_zero`,
  `PaperLib.ProbabilityTheory.map_diag_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.ae_fst_eq_snd_gaussianInterpLaw_one`,
  `PaperLib.ProbabilityTheory.integral_mul_gaussianInterpLaw_one`
* `PaperLib.ProbabilityTheory.charFun_gaussianInterpLaw`,
  `PaperLib.ProbabilityTheory.charFun_gaussianInterpLaw_zero`,
  `PaperLib.ProbabilityTheory.charFun_gaussianInterpLaw_one`,
  `PaperLib.ProbabilityTheory.charFun_gaussianInterpLaw_zero_mean_cpow`,
  `PaperLib.ProbabilityTheory.hasDerivWithinAt_charFun_gaussianInterpLaw`,
  `PaperLib.ProbabilityTheory.hasDerivAt_charFun_gaussianInterpLaw`,
  `PaperLib.ProbabilityTheory.charFun_gaussianInterpLaw_one_sub_zero`
* `PaperLib.ProbabilityTheory.covariance_multivariateGaussian_eq_integral_inner_gradient`,
  `PaperLib.ProbabilityTheory.covariance_multivariateGaussian_eq_integral_inner_gradient_of_posDef`
* `PaperLib.ProbabilityTheory.hasGradientAt_stdGaussianMehler`,
  `PaperLib.ProbabilityTheory.gradient_stdGaussianMehler`,
  `PaperLib.ProbabilityTheory.map_ouCoupling_stdGaussian`,
  `PaperLib.ProbabilityTheory.covariance_stdGaussian_eq_integral_stdGaussianMehler`,
  `PaperLib.ProbabilityTheory.covariance_stdGaussian_eq_integral_exp_neg_stdGaussianMehler`

## References

* S. G. Bobkov, F. Götze, and C. Houdré, *On Gaussian and Bernoulli Covariance Representations*,
  Bernoulli 7 (2001), 439–451, doi:10.2307/3318495.
* G. Brigati, J. Dolbeault, and N. Simonov, *On Gaussian interpolation inequalities*,
  Comptes Rendus. Mathématique 362 (2024), 21–44, doi:10.5802/crmath.488.
* K. Tanguy, *Some superconcentration inequalities for extrema of stationary Gaussian processes*,
  Statistics & Probability Letters 106 (2015), 239–246, doi:10.1016/j.spl.2015.07.028.
* S. Chatterjee, *Superconcentration and Related Topics*, Springer, 2014,
  doi:10.1007/978-3-319-03886-5.
* V. Bogachev, *Gaussian Measures*, American Mathematical Society, 1998,
  doi:10.1090/surv/062.
* Christian Houdré, *A covariance representation and an elementary proof of the Gaussian
  concentration inequality*, arXiv:2410.06937 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex ContinuousLinearMap EuclideanSpace Filter InnerProductSpace Matrix MeasureTheory
open Metric ProbabilityTheory Real Set WithLp TauCeti.Probability
open scoped ContDiff Convolution ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Interpolated Gaussian pair -/

section InterpParams
variable {ι : Type*}
/-- Duplicated mean vector `(μ, μ)` in `EuclideanSpace ℝ (ι ⊕ ι)` for the interpolated pair. -/
def gaussianInterpMean (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ ι) :=
  toLp 2 (Sum.elim μ.ofLp μ.ofLp)

/-- Definitional unfolding of `gaussianInterpMean`. -/
theorem gaussianInterpMean_def (μ : EuclideanSpace ℝ ι) :
    gaussianInterpMean μ = toLp 2 (Sum.elim μ.ofLp μ.ofLp) := by rw [gaussianInterpMean]

@[simp, grind =] theorem gaussianInterpMean_inl (μ : EuclideanSpace ℝ ι) (i : ι) :
    gaussianInterpMean μ (Sum.inl i) = μ i := by rw [gaussianInterpMean]; rfl

@[simp, grind =] theorem gaussianInterpMean_inr (μ : EuclideanSpace ℝ ι) (i : ι) :
    gaussianInterpMean μ (Sum.inr i) = μ i := by rw [gaussianInterpMean]; rfl

/-- Under `EuclideanSpace.sumEquivProd`, `gaussianInterpMean μ` corresponds to `(μ, μ)`. -/
theorem sumEquivProd_gaussianInterpMean [Fintype ι] (μ : EuclideanSpace ℝ ι) :
    sumEquivProd (gaussianInterpMean μ) = (μ, μ) := by ext i <;> rfl

/-- Block covariance matrix `[[S, α • S], [α • S, S]]` on `ι ⊕ ι`. -/
def gaussianInterpCov (S : Matrix ι ι ℝ) (α : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks S (α • S) (α • S) S

/-- Definitional unfolding of `gaussianInterpCov`. -/
theorem gaussianInterpCov_def (S : Matrix ι ι ℝ) (α : ℝ) :
    gaussianInterpCov S α = fromBlocks S (α • S) (α • S) S := by rw [gaussianInterpCov]

@[simp, grind =] theorem gaussianInterpCov_inl_inl (S : Matrix ι ι ℝ) (α : ℝ) (i j : ι) :
    gaussianInterpCov S α (Sum.inl i) (Sum.inl j) = S i j := by rw [gaussianInterpCov]; rfl

@[simp, grind =] theorem gaussianInterpCov_inl_inr (S : Matrix ι ι ℝ) (α : ℝ) (i j : ι) :
    gaussianInterpCov S α (Sum.inl i) (Sum.inr j) = α * S i j := by rw [gaussianInterpCov]; rfl

@[simp, grind =] theorem gaussianInterpCov_inr_inl (S : Matrix ι ι ℝ) (α : ℝ) (i j : ι) :
    gaussianInterpCov S α (Sum.inr i) (Sum.inl j) = α * S i j := by rw [gaussianInterpCov]; rfl

@[simp, grind =] theorem gaussianInterpCov_inr_inr (S : Matrix ι ι ℝ) (α : ℝ) (i j : ι) :
    gaussianInterpCov S α (Sum.inr i) (Sum.inr j) = S i j := by rw [gaussianInterpCov]; rfl

@[simp, grind =] theorem submatrix_inl_inl_gaussianInterpCov (S : Matrix ι ι ℝ) (α : ℝ) :
    (gaussianInterpCov S α).submatrix Sum.inl Sum.inl = S := by ext i j; simp

@[simp, grind =] theorem submatrix_inl_inr_gaussianInterpCov (S : Matrix ι ι ℝ) (α : ℝ) :
    (gaussianInterpCov S α).submatrix Sum.inl Sum.inr = α • S := by ext i j; simp

@[simp, grind =] theorem submatrix_inr_inl_gaussianInterpCov (S : Matrix ι ι ℝ) (α : ℝ) :
    (gaussianInterpCov S α).submatrix Sum.inr Sum.inl = α • S := by ext i j; simp

@[simp, grind =] theorem submatrix_inr_inr_gaussianInterpCov (S : Matrix ι ι ℝ) (α : ℝ) :
    (gaussianInterpCov S α).submatrix Sum.inr Sum.inr = S := by ext i j; simp

/-- Affine decomposition of `gaussianInterpCov S α` into `α = 1` and `α = 0` blocks. -/
theorem gaussianInterpCov_eq_convex_comb (S : Matrix ι ι ℝ) (α : ℝ) :
    gaussianInterpCov S α = α • fromBlocks S S S S + (1 - α) • fromBlocks S 0 0 S := by
  ext (i | i) (j | j) <;> simp <;> ring

private lemma posSemidef_fromBlocks_same {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (fromBlocks S S S S).PosSemidef :=
  (by ext (i | i) (j | j) <;> rfl :
    S.submatrix (Sum.elim id id) (Sum.elim id id) = fromBlocks S S S S) ▸
      hS.submatrix (Sum.elim id id)

private lemma posSemidef_fromBlocks_neg {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (fromBlocks S (-S) (-S) S).PosSemidef := by
  classical
  let P := fromBlocks S S S S; let Q := fromBlocks S (-S) (-S) S
  have hS_symm (i j : ι) : S j i = S i j := by simpa using (hS.isHermitian.apply j i).symm
  refine ⟨by ext (i | i) (j | j) <;> dsimp [Q] <;> simp [hS_symm], fun x ↦ ?_⟩
  let d : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let y : ι ⊕ ι →₀ ℝ := Finsupp.onFinset x.support (fun k ↦ d k * x k)
    (fun k hk ↦ x.mem_support_iff.mpr (right_ne_zero_of_mul hk))
  have hsupp : y.support = x.support := by
    ext k; simp only [y, Finsupp.mem_support_iff, Finsupp.onFinset_apply, ne_eq, mul_eq_zero,
      not_or]; exact ⟨fun h ↦ h.2, fun hx ↦ ⟨by cases k <;> simp [d], hx⟩⟩
  have hdQ (a b : ι ⊕ ι) : d a * P a b * d b = Q a b := by cases a <;> cases b <;> simp [d, P, Q]
  have hsum_eq : y.sum (fun i yi ↦ y.sum fun j yj ↦ star yi * P i j * yj) =
      x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * Q i j * xj) := by
    simp only [Finsupp.sum, hsupp]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl ?_
    intro j _; simp only [y, Finsupp.onFinset_apply, star_trivial]
    linear_combination (x i * x j) * hdQ i j
  exact hsum_eq ▸ (posSemidef_fromBlocks_same hS).2 y

/-- Whenever `S` is positive semidefinite and `α ∈ [-1, 1]`, `gaussianInterpCov S α` is positive
semidefinite. -/
theorem posSemidef_gaussianInterpCov {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {α : ℝ}
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) : (gaussianInterpCov S α).PosSemidef := by
  rw [show gaussianInterpCov S α = ((1 + α) / 2) • fromBlocks S S S S +
    ((1 - α) / 2) • fromBlocks S (-S) (-S) S by ext (i | i) (j | j) <;> simp <;> ring]
  exact ((posSemidef_fromBlocks_same hS).smul (by linarith [hα.1])).add
    ((posSemidef_fromBlocks_neg hS).smul (by linarith [hα.2]))

private def gaussianReflPair (θ : ℝ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (Real.cos θ • p.1 + Real.sin θ • p.2, Real.sin θ • p.1 - Real.cos θ • p.2)

private lemma gaussianReflPair_involutive (θ : ℝ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    gaussianReflPair θ (gaussianReflPair θ p) = p := by
  have hcs := Real.cos_sq_add_sin_sq θ; ext i
  · change Real.cos θ * (Real.cos θ * p.1 i + Real.sin θ * p.2 i) +
      Real.sin θ * (Real.sin θ * p.1 i - Real.cos θ * p.2 i) = p.1 i; linear_combination p.1 i * hcs
  · change Real.sin θ * (Real.cos θ * p.1 i + Real.sin θ * p.2 i) -
      Real.cos θ * (Real.sin θ * p.1 i - Real.cos θ * p.2 i) = p.2 i; linear_combination p.2 i * hcs
end InterpParams

section SumProdStdGaussian
variable {ι : Type*} [Fintype ι]
private lemma inner_sumEquivProd_symm (p q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ⟪sumEquivProd.symm p, sumEquivProd.symm q⟫_ℝ = ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type]; rfl

private lemma map_sumEquivProd_symm_stdGaussian_prod :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).map
      sumEquivProd.symm = stdGaussian (EuclideanSpace ℝ (ι ⊕ ι)) := by
  apply Measure.ext_of_charFun; ext z; obtain ⟨⟨t, s⟩, rfl⟩ := sumEquivProd.symm.surjective z
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_stdGaussian]
  simp_rw [show ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      Complex.exp ((⟪sumEquivProd.symm p, sumEquivProd.symm (t, s)⟫_ℝ : ℂ) * I) =
        Complex.exp ((⟪p.1, t⟫_ℝ : ℂ) * I) * Complex.exp ((⟪p.2, s⟫_ℝ : ℂ) * I) from
    fun p ↦ by rw [inner_sumEquivProd_symm, ofReal_add, add_mul, Complex.exp_add]]
  rw [integral_prod_mul (μ := stdGaussian _) (ν := stdGaussian _)
      (fun x ↦ Complex.exp ((⟪x, t⟫_ℝ : ℂ) * I)) (fun y ↦ Complex.exp ((⟪y, s⟫_ℝ : ℂ) * I)),
    ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1; rw [← ofReal_pow, ← ofReal_pow, ← ofReal_pow, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sumEquivProd_symm]
  push_cast; ring
end SumProdStdGaussian

section InterpLaw
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma ofLp_toEuclideanLin {κ γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : Matrix κ γ ℝ) (v : EuclideanSpace ℝ γ) : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp :=
  Matrix.ofLp_toLpLin (p := 2) (q := 2) M v

/-- Joint multivariate Gaussian law on `EuclideanSpace ℝ (ι ⊕ ι)` with mean `(μ, μ)` and
interpolated block covariance `[[S, α • S], [α • S, S]]`. -/
def gaussianInterpLaw (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) :
    Measure (EuclideanSpace ℝ (ι ⊕ ι)) :=
  multivariateGaussian (gaussianInterpMean μ) (gaussianInterpCov S α)

/-- Definitional unfolding of `gaussianInterpLaw`. -/
theorem gaussianInterpLaw_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) :
    gaussianInterpLaw μ S α =
      multivariateGaussian (gaussianInterpMean μ) (gaussianInterpCov S α) := by
  rw [gaussianInterpLaw]

/-- `gaussianInterpLaw μ S α` is a Gaussian measure for all `μ`, `S`, and `α`. -/
instance instIsGaussianGaussianInterpLaw (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) :
    IsGaussian (gaussianInterpLaw μ S α) := by rw [gaussianInterpLaw_def]; infer_instance

/-- Pushing the product of two independent standard Gaussian laws on `EuclideanSpace ℝ ι` forward
along `(z₁, z₂) ↦ (μ + √S z₁, μ + √S (α z₁ + √(1 - α²) z₂))` yields `gaussianInterpLaw μ S α`
whenever `S` is positive semidefinite and `α ∈ [-1, 1]`. -/
theorem map_stdGaussian_prod_eq_gaussianInterpLaw (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).map
      (fun p ↦ sumEquivProd.symm (μ + (CFC.sqrt S).toEuclideanLin p.1,
        μ + (CFC.sqrt S).toEuclideanLin (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2))) =
      gaussianInterpLaw μ S α := by
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_symm : R.transpose = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks R 0 (α • R) (Real.sqrt (1 - α ^ 2) • R)
  have hcomp : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ sumEquivProd.symm
      (μ + R.toEuclideanLin p.1, μ + R.toEuclideanLin (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2))) =
      (fun z ↦ L.toEuclideanLin z + gaussianInterpMean μ) ∘ sumEquivProd.symm := by
    funext p
    have hp : (sumEquivProd.symm p).ofLp = Sum.elim p.1.ofLp p.2.ofLp := by ext (i | i) <;> rfl
    have hLp : (L.toEuclideanLin (sumEquivProd.symm p)).ofLp = Sum.elim (R *ᵥ p.1.ofLp)
        ((α • R) *ᵥ p.1.ofLp + (Real.sqrt (1 - α ^ 2) • R) *ᵥ p.2.ofLp) := by
      rw [ofLp_toEuclideanLin L, hp, fromBlocks_mulVec]; simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext (i | i)
    · change (μ + R.toEuclideanLin p.1).ofLp i =
        (L.toEuclideanLin (sumEquivProd.symm p)).ofLp (Sum.inl i) + μ.ofLp i
      rw [WithLp.ofLp_add, ofLp_toEuclideanLin R, hLp]; dsimp; ring
    · change (μ + R.toEuclideanLin (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2)).ofLp i =
        (L.toEuclideanLin (sumEquivProd.symm p)).ofLp (Sum.inr i) + μ.ofLp i
      rw [WithLp.ofLp_add, ofLp_toEuclideanLin R, hLp]
      simp [mulVec_add, mulVec_smul, smul_mulVec]; ring
  have hLcov : L * 1 * L.transpose = gaussianInterpCov S α := by
    have hsq : α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by nlinarith [hα.1, hα.2])]; ring
    have hb22 : (α • R) * (α • R) +
        (Real.sqrt (1 - α ^ 2) • R) * (Real.sqrt (1 - α ^ 2) • R) = S := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hRR, smul_smul,
        smul_smul, ← sq, ← sq, ← add_smul, hsq, one_smul]
    simp only [L, Matrix.mul_one, fromBlocks_transpose, transpose_zero, transpose_smul, hR_symm,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, hb22, gaussianInterpCov_def]
    rw [Matrix.mul_smul, Matrix.smul_mul, hRR]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_sumEquivProd_symm_stdGaussian_prod,
    ← multivariateGaussian_zero_one,
    map_affine_multivariateGaussian 0 PosSemidef.one L (gaussianInterpMean μ),
    map_zero, zero_add, hLcov, gaussianInterpLaw_def]

/-- For positive-semidefinite `S` and `α ∈ [-1, 1]`, the first coordinate block of
`gaussianInterpLaw μ S α` has marginal law `multivariateGaussian μ S`. -/
theorem measurePreserving_fst_gaussianInterpLaw (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    MeasurePreserving (fun z ↦ (sumEquivProd z).1)
      (gaussianInterpLaw μ S α) (multivariateGaussian μ S) where
  measurable := by fun_prop
  map_eq := by
    simpa [gaussianInterpLaw_def] using map_comp_multivariateGaussian (gaussianInterpMean μ)
      (posSemidef_gaussianInterpCov hS hα) Sum.inl

/-- For positive-semidefinite `S` and `α ∈ [-1, 1]`, the second coordinate block of
`gaussianInterpLaw μ S α` has marginal law `multivariateGaussian μ S`. -/
theorem measurePreserving_snd_gaussianInterpLaw (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    MeasurePreserving (fun z ↦ (sumEquivProd z).2)
      (gaussianInterpLaw μ S α) (multivariateGaussian μ S) where
  measurable := by fun_prop
  map_eq := by
    simpa [gaussianInterpLaw_def] using map_comp_multivariateGaussian (gaussianInterpMean μ)
      (posSemidef_gaussianInterpCov hS hα) Sum.inr

/-- For positive-semidefinite `S`, the two coordinate blocks of `gaussianInterpLaw μ S 0` are
independent. -/
theorem indepFun_fst_snd_gaussianInterpLaw_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    IndepFun (fun z ↦ (sumEquivProd z).1) (fun z ↦ (sumEquivProd z).2)
      (gaussianInterpLaw μ S 0) := by
  rw [gaussianInterpLaw_def, indepFun_sumEquivProd_multivariateGaussian_iff (gaussianInterpMean μ)
    (posSemidef_gaussianInterpCov hS (by norm_num))]; simp

/-- For positive-semidefinite `S` and functions `f, g` integrable under `multivariateGaussian μ S`,
the expectation of `f(X) g(Y)` under `gaussianInterpLaw μ S 0` factors into the product of marginal
expectations. -/
theorem integral_mul_gaussianInterpLaw_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : Integrable f (multivariateGaussian μ S)) (hg : Integrable g (multivariateGaussian μ S)) :
    ∫ z, f (sumEquivProd z).1 * g (sumEquivProd z).2 ∂gaussianInterpLaw μ S 0 =
      (∫ x, f x ∂multivariateGaussian μ S) * ∫ x, g x ∂multivariateGaussian μ S := by
  have hmp1 := measurePreserving_fst_gaussianInterpLaw μ hS (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
  have hmp2 := measurePreserving_snd_gaussianInterpLaw μ hS (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
  have hprod : (gaussianInterpLaw μ S 0).map sumEquivProd =
      (multivariateGaussian μ S).prod (multivariateGaussian μ S) := by
    have hind := (indepFun_iff_map_prod_eq_prod_map_map hmp1.measurable.aemeasurable
      hmp2.measurable.aemeasurable).mp (indepFun_fst_snd_gaussianInterpLaw_zero μ hS)
    rwa [hmp1.map_eq, hmp2.map_eq] at hind
  rw [← integral_prod_mul (μ := multivariateGaussian μ S) (ν := multivariateGaussian μ S) f g,
    ← hprod]
  exact (integral_map (φ := sumEquivProd) (f := fun p ↦ f p.1 * g p.2) (by fun_prop)
    (by rw [hprod]; exact
      (hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd))).symm

/-- For positive-semidefinite `S`, pushing `multivariateGaussian μ S` forward along `x ↦ (x, x)`
yields `gaussianInterpLaw μ S 1`. -/
theorem map_diag_multivariateGaussian (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (fun x ↦ sumEquivProd.symm (x, x)) =
      gaussianInterpLaw μ S 1 := by
  have h := map_comp_multivariateGaussian μ hS (Sum.elim (id : ι → ι) id)
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ toLp 2 fun k ↦ x (Sum.elim id id k)) =
      fun x ↦ sumEquivProd.symm (x, x) := by funext x; ext (i | i) <;> rfl
  have hμ : (toLp 2 fun k ↦ μ (Sum.elim id id k)) = gaussianInterpMean μ := by ext (i | i) <;> simp
  have hcov : S.submatrix (Sum.elim id id) (Sum.elim id id) = gaussianInterpCov S 1 := by
    ext (i | i) (j | j) <;> simp
  rwa [hfun, hμ, hcov, ← gaussianInterpLaw_def] at h

/-- For positive-semidefinite `S`, the two coordinate blocks of `gaussianInterpLaw μ S 1` agree
almost everywhere. -/
theorem ae_fst_eq_snd_gaussianInterpLaw_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    (fun z ↦ (sumEquivProd z).1) =ᵐ[gaussianInterpLaw μ S 1] (fun z ↦ (sumEquivProd z).2) := by
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ (ι ⊕ ι) | (sumEquivProd z).1 ≠
      (sumEquivProd z).2} := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.compl
  rw [Filter.EventuallyEq, ae_iff, ← map_diag_multivariateGaussian μ hS]
  change (Measure.map (fun x ↦ sumEquivProd.symm (x, x)) (multivariateGaussian μ S))
    {z | (sumEquivProd z).1 ≠ (sumEquivProd z).2} = 0
  rw [Measure.map_apply (by fun_prop) hmeas]
  convert measure_empty (μ := multivariateGaussian μ S); ext x; simp

/-- For positive-semidefinite `S` and functions `f, g` whose pointwise product is a.e. strongly
measurable under `multivariateGaussian μ S`, integrating `f(X) g(Y)` under
`gaussianInterpLaw μ S 1` reduces to integrating `f(X) g(X)` under `multivariateGaussian μ S`. -/
theorem integral_mul_gaussianInterpLaw_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {f g : EuclideanSpace ℝ ι → ℝ}
    (hfg : AEStronglyMeasurable (fun x ↦ f x * g x) (multivariateGaussian μ S)) :
    ∫ z, f (sumEquivProd z).1 * g (sumEquivProd z).2 ∂gaussianInterpLaw μ S 1 =
      ∫ x, f x * g x ∂multivariateGaussian μ S := by
  have hae : (fun z ↦ f (sumEquivProd z).1 * g (sumEquivProd z).2) =ᵐ[gaussianInterpLaw μ S 1]
      fun z ↦ f (sumEquivProd z).1 * g (sumEquivProd z).1 :=
    (ae_fst_eq_snd_gaussianInterpLaw_one μ hS).mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz]
  rw [integral_congr_ae hae]
  exact (measurePreserving_fst_gaussianInterpLaw μ hS
    (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)).hasLaw.integral_comp hfg
end InterpLaw

/-! ### Characteristic function interpolation -/

section CharFun
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (u v : EuclideanSpace ℝ ι) : u.ofLp ⬝ᵥ S *ᵥ v.ofLp = ⟪S.toEuclideanLin u, v⟫_ℝ := by
  have hsymm : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.eq
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  change _ = v.ofLp ⬝ᵥ (S.toEuclideanLin u).ofLp
  rw [ofLp_toEuclideanLin S, dotProduct_mulVec, ← mulVec_transpose, hsymm, _root_.dotProduct_comm]

private lemma inner_toEuclideanLin_comm {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (u v : EuclideanSpace ℝ ι) : ⟪S.toEuclideanLin u, v⟫_ℝ = ⟪S.toEuclideanLin v, u⟫_ℝ := by
  have hS' : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.eq
  rw [← dotProduct_mulVec_eq_inner_toEuclideanLin hS,
    ← dotProduct_mulVec_eq_inner_toEuclideanLin hS,
    dotProduct_mulVec, ← mulVec_transpose, hS', _root_.dotProduct_comm]

private lemma quadForm_gaussianInterpCov {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (α : ℝ)
    (t s : EuclideanSpace ℝ ι) : (sumEquivProd.symm (t, s)).ofLp ⬝ᵥ
      gaussianInterpCov S α *ᵥ (sumEquivProd.symm (t, s)).ofLp =
      ⟪S.toEuclideanLin t, t⟫_ℝ + 2 * α * ⟪S.toEuclideanLin t, s⟫_ℝ +
        ⟪S.toEuclideanLin s, s⟫_ℝ := by
  rw [show (sumEquivProd.symm (t, s)).ofLp = Sum.elim t.ofLp s.ofLp by ext (i | i) <;> rfl,
    gaussianInterpCov_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  change t.ofLp ⬝ᵥ (S *ᵥ t.ofLp + (α • S) *ᵥ s.ofLp) +
    s.ofLp ⬝ᵥ ((α • S) *ᵥ t.ofLp + S *ᵥ s.ofLp) = _
  simp only [smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_eq_inner_toEuclideanLin hS.isHermitian,
    inner_toEuclideanLin_comm hS.isHermitian s t]; ring

/-- Closed-form characteristic function of `gaussianInterpLaw μ S α` at `(t, s)` for
positive-semidefinite `S` and `α ∈ [-1, 1]`. -/
theorem charFun_gaussianInterpLaw (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (t s : EuclideanSpace ℝ ι) :
    charFun (gaussianInterpLaw μ S α) (sumEquivProd.symm (t, s)) =
      Complex.exp ((⟪t + s, μ⟫_ℝ : ℂ) * I - ((⟪S.toEuclideanLin t, t⟫_ℝ +
        2 * α * ⟪S.toEuclideanLin t, s⟫_ℝ + ⟪S.toEuclideanLin s, s⟫_ℝ : ℝ) : ℂ) / 2) := by
  rw [gaussianInterpLaw_def, charFun_multivariateGaussian (posSemidef_gaussianInterpCov hS hα),
    show gaussianInterpMean μ = sumEquivProd.symm (μ, μ) by ext (i | i) <;> simp,
    inner_sumEquivProd_symm, ← inner_add_left, quadForm_gaussianInterpCov hS α t s]

/-- For positive-semidefinite `S`, the characteristic function of `gaussianInterpLaw μ S 0` at
`(t, s)` factors into the product of the marginal characteristic functions at `t` and `s`. -/
theorem charFun_gaussianInterpLaw_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t s : EuclideanSpace ℝ ι) :
    charFun (gaussianInterpLaw μ S 0) (sumEquivProd.symm (t, s)) =
      charFun (multivariateGaussian μ S) t * charFun (multivariateGaussian μ S) s := by
  rw [charFun_gaussianInterpLaw μ hS (by norm_num) t s, charFun_multivariateGaussian hS t,
    charFun_multivariateGaussian hS s, dotProduct_mulVec_eq_inner_toEuclideanLin hS.isHermitian,
    dotProduct_mulVec_eq_inner_toEuclideanLin hS.isHermitian, ← Complex.exp_add, inner_add_left]
  congr 1; push_cast; ring

/-- For positive-semidefinite `S`, the characteristic function of `gaussianInterpLaw μ S 1` at
`(t, s)` equals the marginal characteristic function at `t + s`. -/
theorem charFun_gaussianInterpLaw_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t s : EuclideanSpace ℝ ι) :
    charFun (gaussianInterpLaw μ S 1) (sumEquivProd.symm (t, s)) =
      charFun (multivariateGaussian μ S) (t + s) := by
  rw [charFun_gaussianInterpLaw μ hS (by norm_num) t s, charFun_multivariateGaussian hS (t + s),
    dotProduct_mulVec_eq_inner_toEuclideanLin hS.isHermitian, map_add]
  simp only [inner_add_left, inner_add_right, inner_toEuclideanLin_comm hS.isHermitian s t]
  congr 1; push_cast; ring

/-- For positive-semidefinite `S`, centered Gaussians (`μ = 0`), and `α ∈ [0, 1]`, the interpolated
characteristic function is the geometric interpolation of its endpoint values at `α = 1` and `0`. -/
theorem charFun_gaussianInterpLaw_zero_mean_cpow {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (t s : EuclideanSpace ℝ ι) :
    charFun (gaussianInterpLaw 0 S α) (sumEquivProd.symm (t, s)) =
      charFun (gaussianInterpLaw 0 S 1) (sumEquivProd.symm (t, s)) ^ (α : ℂ) *
        charFun (gaussianInterpLaw 0 S 0) (sumEquivProd.symm (t, s)) ^ ((1 - α : ℝ) : ℂ) := by
  have hcpow (x r : ℝ) : (Complex.exp (x : ℂ)) ^ (r : ℂ) = Complex.exp ((x * r : ℝ) : ℂ) := by
    rw [← ofReal_exp, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero x)),
      ← ofReal_log (Real.exp_pos x).le, Real.log_exp, ofReal_mul]
  rw [charFun_gaussianInterpLaw 0 hS ⟨by linarith [hα.1], hα.2⟩ t s,
    charFun_gaussianInterpLaw 0 hS (by norm_num) t s,
    charFun_gaussianInterpLaw 0 hS (by norm_num) t s]
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub]
  have hexp (q : ℝ) : -((q : ℂ) / 2) = ((-q / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, hexp, hexp, hcpow, hcpow, ← Complex.exp_add]; congr 1; push_cast; ring

private def interpCharExp (μ t s : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) : ℂ :=
  Complex.exp ((⟪t + s, μ⟫_ℝ : ℂ) * I - ((⟪S.toEuclideanLin t, t⟫_ℝ +
    2 * α * ⟪S.toEuclideanLin t, s⟫_ℝ + ⟪S.toEuclideanLin s, s⟫_ℝ : ℝ) : ℂ) / 2)

private lemma hasDerivAt_charFun_exp_formula (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (α : ℝ) (t s : EuclideanSpace ℝ ι) :
    HasDerivAt (interpCharExp μ t s S) (-(⟪S.toEuclideanLin t, s⟫_ℝ : ℂ) *
      interpCharExp μ t s S α) α := by
  let c₀ : ℂ := (⟪t + s, μ⟫_ℝ : ℂ) * I -
    ((⟪S.toEuclideanLin t, t⟫_ℝ + ⟪S.toEuclideanLin s, s⟫_ℝ : ℝ) : ℂ) / 2
  let c₁ : ℂ := -(⟪S.toEuclideanLin t, s⟫_ℝ : ℂ)
  rw [show interpCharExp μ t s S = fun β : ℝ ↦ Complex.exp (c₀ + (β : ℂ) * c₁) from
    funext fun _ ↦ congrArg Complex.exp (by dsimp [c₀, c₁]; push_cast; ring)]
  have hd : HasDerivAt (fun β : ℝ ↦ c₀ + (β : ℂ) * c₁) c₁ α := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := α)).mul_const c₁).const_add c₀
  exact hd.cexp.congr_deriv (by dsimp [c₁]; ring)

/-- For positive-semidefinite `S` and `α ∈ [-1, 1]`, derivative of
`β ↦ charFun (gaussianInterpLaw μ S β) (t, s)` within `[-1, 1]` at `α`. -/
theorem hasDerivWithinAt_charFun_gaussianInterpLaw (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (t s : EuclideanSpace ℝ ι) :
    HasDerivWithinAt (fun β ↦ charFun (gaussianInterpLaw μ S β) (sumEquivProd.symm (t, s)))
      (-(⟪S.toEuclideanLin t, s⟫_ℝ : ℂ) *
        charFun (gaussianInterpLaw μ S α) (sumEquivProd.symm (t, s)))
      (Set.Icc (-1 : ℝ) 1) α := by
  rw [charFun_gaussianInterpLaw μ hS hα t s]
  exact (hasDerivAt_charFun_exp_formula μ S α t s).hasDerivWithinAt.congr
    (fun β hβ ↦ charFun_gaussianInterpLaw μ hS hβ t s)
    (charFun_gaussianInterpLaw μ hS hα t s)

/-- For positive-semidefinite `S` and `α ∈ (-1, 1)`, derivative of
`β ↦ charFun (gaussianInterpLaw μ S β) (t, s)` at `α`. -/
theorem hasDerivAt_charFun_gaussianInterpLaw (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1) (t s : EuclideanSpace ℝ ι) :
    HasDerivAt (fun β ↦ charFun (gaussianInterpLaw μ S β) (sumEquivProd.symm (t, s)))
      (-(⟪S.toEuclideanLin t, s⟫_ℝ : ℂ) *
        charFun (gaussianInterpLaw μ S α) (sumEquivProd.symm (t, s))) α := by
  have hα' : α ∈ Set.Icc (-1 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
  rw [charFun_gaussianInterpLaw μ hS hα' t s]
  refine (hasDerivAt_charFun_exp_formula μ S α t s).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hα.1 hα.2] with β hβ
  exact charFun_gaussianInterpLaw μ hS ⟨hβ.1.le, hβ.2.le⟩ t s

/-- For positive-semidefinite `S`, integral interpolation identity between `α = 1` and `α = 0` for
the characteristic function of `gaussianInterpLaw μ S α`. -/
theorem charFun_gaussianInterpLaw_one_sub_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t s : EuclideanSpace ℝ ι) :
    charFun (gaussianInterpLaw μ S 1) (sumEquivProd.symm (t, s)) -
        charFun (gaussianInterpLaw μ S 0) (sumEquivProd.symm (t, s)) =
      ∫ α in (0 : ℝ)..1, -(⟪S.toEuclideanLin t, s⟫_ℝ : ℂ) *
        charFun (gaussianInterpLaw μ S α) (sumEquivProd.symm (t, s)) := by
  have hcongr : ∫ α in (0 : ℝ)..1, -(⟪S.toEuclideanLin t, s⟫_ℝ : ℂ) *
        charFun (gaussianInterpLaw μ S α) (sumEquivProd.symm (t, s)) =
      ∫ α in (0 : ℝ)..1, -(⟪S.toEuclideanLin t, s⟫_ℝ : ℂ) * interpCharExp μ t s S α :=
    intervalIntegral.integral_congr fun α hα ↦ by
      rw [uIcc_of_le zero_le_one] at hα
      exact congrArg _ (charFun_gaussianInterpLaw μ hS ⟨by linarith [hα.1], hα.2⟩ t s)
  rw [hcongr, charFun_gaussianInterpLaw μ hS (by norm_num) t s,
    charFun_gaussianInterpLaw μ hS (by norm_num) t s]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun α _ ↦ hasDerivAt_charFun_exp_formula μ S α t s)
    (Continuous.intervalIntegrable (by unfold interpCharExp; fun_prop) 0 1)).symm
end CharFun

/-! ### Gaussian covariance representation -/

private lemma intervalIntegral_comp_arccos {ψ K J : ℝ → ℝ}
    (hψ : ∀ θ, HasDerivAt ψ (-Real.sin θ * K θ) θ)
    (hKJ : ∀ α ∈ Set.Ioo (0 : ℝ) 1, K (Real.arccos α) = J α)
    (hJ : IntervalIntegrable J volume 0 1) : ψ 0 - ψ (π / 2) = ∫ α in (0 : ℝ)..1, J α := by
  let Φ : ℝ → ℝ := ψ ∘ Real.arccos
  have hcont : ContinuousOn Φ (Set.Icc 0 1) :=
    ((continuous_iff_continuousAt.mpr fun θ ↦ (hψ θ).continuousAt).comp
      Real.continuous_arccos).continuousOn
  have hderiv (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt Φ (J α) α := by
    have h1 : -1 < α := by linarith [hα.1]
    have hpos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr (by nlinarith [h1, hα.2])
    exact (HasDerivAt.comp (𝕜 := ℝ) α (hψ (Real.arccos α))
      (Real.hasDerivAt_arccos h1.ne' hα.2.ne)).congr_deriv
        (by rw [Real.sin_arccos α, hKJ α hα]; field_simp [hpos.ne'])
  simpa only [Φ, Function.comp_apply, Real.arccos_one, Real.arccos_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hJ).symm

section StdGaussianCovariance
variable {ι : Type*} [Fintype ι]
local notation "Eᵢ" => EuclideanSpace ℝ ι
local notation "ν₂" => Measure.prod (stdGaussian (EuclideanSpace ℝ ι))
  (stdGaussian (EuclideanSpace ℝ ι))
@[fun_prop] private lemma measurable_gradient_euclidean (f : Eᵢ → ℝ) : Measurable (gradient f) :=
  (toDual ℝ Eᵢ).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

@[fun_prop] private lemma measurable_gradient_comp {α : Type*} [MeasurableSpace α] (f : Eᵢ → ℝ)
    {φ : α → Eᵢ} (hφ : Measurable φ) : Measurable (fun a ↦ gradient f (φ a)) :=
  (measurable_gradient_euclidean f).comp hφ

@[fun_prop] private lemma measurable_fderiv_comp {α : Type*} [MeasurableSpace α] (f : Eᵢ → ℝ)
    {φ : α → Eᵢ} (hφ : Measurable φ) : Measurable (fun a ↦ fderiv ℝ f (φ a)) :=
  (measurable_fderiv ℝ f).comp hφ

@[fun_prop] private lemma measurable_toEuclideanLin_comp [DecidableEq ι] {α : Type*}
    [MeasurableSpace α] (S : Matrix ι ι ℝ) {φ : α → Eᵢ} (hφ : Measurable φ) :
    Measurable (fun a ↦ S.toEuclideanLin (φ a)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.measurable.comp hφ

private lemma gradient_coord_eq_fderiv_single [DecidableEq ι] (h : Eᵢ → ℝ) (x : Eᵢ) (i : ι) :
    (gradient h x).ofLp i = fderiv ℝ h x (single i 1) := by
  rw [← inner_gradient_left, inner_single_right]; simp

private lemma gradient_comp_const_add_selfAdjoint {h : Eᵢ → ℝ} (hh : Differentiable ℝ h) (c : Eᵢ)
    {A : Eᵢ →L[ℝ] Eᵢ} (hA : IsSelfAdjoint A) (x : Eᵢ) :
    gradient (fun y ↦ h (c + A y)) x = A (gradient h (c + A x)) := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine ((hh (c + A x)).hasGradientAt.hasFDerivAt.comp x
    (by simpa using A.hasFDerivAt.const_add c)).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, hA.adjoint_eq]

private lemma abs_le_of_norm_gradient_le {f : Eᵢ → ℝ} {M : ℝ} (hf : Differentiable ℝ f)
    (hM : ∀ x, ‖gradient f x‖ ≤ M) (x : Eᵢ) : |f x| ≤ |f 0| + M * ‖x‖ := by
  have hfderiv (z : Eᵢ) : ‖fderiv ℝ f z‖ ≤ M := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]; exact hM z
  have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
    (fun z _ ↦ hf z) (fun z _ ↦ hfderiv z) convex_univ (mem_univ 0) (mem_univ x)
  rw [Real.norm_eq_abs, sub_zero] at hsub; linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

private lemma memLp_two_of_linear_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsGaussian ν]
    {f : E → ℝ} {C M : ℝ} (hf : Continuous f) (hbound : ∀ x, |f x| ≤ C + M * ‖x‖) : MemLp f 2 ν :=
  ((memLp_const C).add (((IsGaussian.memLp_two_id (μ := ν)).norm).const_mul M)).mono'
    hf.aestronglyMeasurable (.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, Pi.add_apply, id_eq] using hbound x)

private lemma integrable_smul_id_stdGaussian {h : Eᵢ → ℝ} {B : ℝ} (hh : Differentiable ℝ h)
    (hB : ∀ x, ‖gradient h x‖ ≤ B) : Integrable (fun x : Eᵢ ↦ h x • x) (stdGaussian Eᵢ) :=
  ((memLp_two_of_linear_growth hh.continuous
    (abs_le_of_norm_gradient_le hh hB)).norm.integrable_mul
    (IsGaussian.memLp_two_id (μ := stdGaussian Eᵢ)).norm).mono'
    (hh.continuous.aestronglyMeasurable.smul aestronglyMeasurable_id)
    (.of_forall fun x ↦ by simp [norm_smul])

private lemma integrable_inner_gradient_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Eᵢ → ℝ} {Mf Mg : ℝ}
    (hMf : ∀ x, ‖gradient f x‖ ≤ Mf) (hMg : ∀ x, ‖gradient g x‖ ≤ Mg)
    {φ₁ φ₂ : Ω → Eᵢ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    Integrable (fun z ↦ ⟪gradient f (φ₁ z), gradient g (φ₂ z)⟫_ℝ) P :=
  Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (Mf * Mg)
    (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hMf _) (hMg _) (norm_nonneg _) ((norm_nonneg _).trans (hMf 0))))

private lemma measurePreserving_gaussianReflPair (θ : ℝ) :
    MeasurePreserving (gaussianReflPair (ι := ι) θ) ν₂ ν₂ := by
  have hrot : MeasurePreserving (ContinuousLinearMap.rotation θ) ν₂ ν₂ :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (by simp [id_eq]) θ⟩
  have hneg : MeasurePreserving (fun x : Eᵢ ↦ -x) (stdGaussian Eᵢ) (stdGaussian Eᵢ) :=
    ⟨by fun_prop, IsGaussian.map_neg_eq_self _ (by simp)⟩
  convert ((MeasurePreserving.id (stdGaussian Eᵢ)).prod hneg).comp hrot using 1
  funext p; simp [gaussianReflPair, ContinuousLinearMap.rotation_apply, sub_eq_add_neg, add_comm]

private lemma integral_smul_stdGaussian {h : Eᵢ → ℝ} {B : ℝ} (hh : Differentiable ℝ h)
    (hB : ∀ x, ‖gradient h x‖ ≤ B) :
    ∫ x, h x • x ∂stdGaussian Eᵢ = ∫ x, gradient h x ∂stdGaussian Eᵢ := by
  classical
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hint_lhs := integrable_smul_id_stdGaussian hh hB
  have hint_rhs : Integrable (gradient h) (stdGaussian Eᵢ) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) B (.of_forall hB)
  let πγ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmp : MeasurePreserving (toLp 2) πγ (stdGaussian Eᵢ) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hpi_lhs : Integrable (fun w : ι → ℝ ↦ h (toLp 2 w) • toLp 2 w) πγ :=
    hmp.integrable_comp_of_integrable hint_lhs
  have hpi_rhs : Integrable (fun w : ι → ℝ ↦ gradient h (toLp 2 w)) πγ :=
    hmp.integrable_comp_of_integrable hint_rhs
  rw [← hmp.hasLaw.integral_comp hint_lhs.aestronglyMeasurable,
    ← hmp.hasLaw.integral_comp hint_rhs.aestronglyMeasurable]
  ext i; let ei : Eᵢ := single i 1
  change (proj (𝕜 := ℝ) i) (∫ w, h (toLp 2 w) • toLp 2 w ∂πγ) =
    (proj (𝕜 := ℝ) i) (∫ w, gradient h (toLp 2 w) ∂πγ)
  rw [← (proj (𝕜 := ℝ) i).integral_comp_comm hpi_lhs,
    ← (proj (𝕜 := ℝ) i).integral_comp_comm hpi_rhs,
    ← TauCeti.integral_integral_update_pi (fun _ : ι ↦ gaussianReal 0 1) i
      ((proj (𝕜 := ℝ) i).integrable_comp hpi_lhs),
    ← TauCeti.integral_integral_update_pi (fun _ : ι ↦ gaussianReal 0 1) i
      ((proj (𝕜 := ℝ) i).integrable_comp hpi_rhs)]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  let w₀ : Eᵢ := toLp 2 (Function.update w i 0); let ψ : ℝ → ℝ := fun y ↦ h (w₀ + y • ei)
  have hupd (y : ℝ) : toLp 2 (Function.update w i y) = w₀ + y • ei := by
    ext j; by_cases hj : j = i <;> simp [w₀, ei, hj]
  have hψ_deriv (y : ℝ) : HasDerivAt ψ (fderiv ℝ h (w₀ + y • ei) ei) y :=
    (hh (w₀ + y • ei)).hasFDerivAt.comp_hasDerivAt y
      (by simpa using ((hasDerivAt_id y).smul_const ei).const_add w₀)
  have hψ_d_eq : deriv ψ = fun y ↦ fderiv ℝ h (w₀ + y • ei) ei := funext fun y ↦ (hψ_deriv y).deriv
  have hei_norm : ‖ei‖ = 1 := by simpa only [ei] using (orthonormal_single (𝕜 := ℝ) (ι := ι)).1 i
  have hd_bdd (y : ℝ) : |deriv ψ y| ≤ B := by
    rw [hψ_d_eq]; dsimp only; rw [← inner_gradient_left]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hB _) hei_norm.le (norm_nonneg _) hB0).trans_eq (mul_one B))
  have hψ_lin (y : ℝ) : |ψ y| ≤ (|h 0| + B * ‖w₀‖) + B * |y| := by
    calc |h (w₀ + y • ei)| ≤ |h 0| + B * ‖w₀ + y • ei‖ := abs_le_of_norm_gradient_le hh hB _
      _ ≤ |h 0| + B * (‖w₀‖ + ‖y • ei‖) := by gcongr; exact norm_add_le _ _
      _ = (|h 0| + B * ‖w₀‖) + B * |y| := by rw [norm_smul, Real.norm_eq_abs, hei_norm]; ring
  have hint_yψ : Integrable (fun y ↦ y * ψ y) (gaussianReal 0 1) :=
    (((integrable_abs_gaussianReal 0 1).const_mul (|h 0| + B * ‖w₀‖)).add
      (((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq).const_mul B)).mono'
      (continuous_id.mul (hh.continuous.comp (by fun_prop))).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul_of_nonneg_left (hψ_lin y)
          (abs_nonneg y)).trans_eq (by dsimp only [Pi.add_apply, id_eq]; rw [← sq_abs]; ring))
  have hibp := integral_mul_eq_integral_deriv_gaussianReal ψ (fun y ↦ (hψ_deriv y).differentiableAt)
    hint_yψ (Integrable.of_bound (measurable_deriv ψ).aestronglyMeasurable B
      (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hd_bdd y))
  change ∫ y, h (toLp 2 (Function.update w i y)) * Function.update w i y i ∂gaussianReal 0 1 =
    ∫ y, (gradient h (toLp 2 (Function.update w i y))).ofLp i ∂gaussianReal 0 1
  simp_rw [Function.update_self, gradient_coord_eq_fderiv_single, hupd, mul_comm (h _) _]
  rwa [hψ_d_eq] at hibp

private lemma memLp_fst_stdGaussianProd : MemLp (fun p : Eᵢ × Eᵢ ↦ ‖p.1‖) 2 ν₂ :=
  ((IsGaussian.memLp_two_id (μ := stdGaussian Eᵢ)).norm).comp_measurePreserving
    measurePreserving_fst

private lemma memLp_snd_stdGaussianProd : MemLp (fun p : Eᵢ × Eᵢ ↦ ‖p.2‖) 2 ν₂ :=
  ((IsGaussian.memLp_two_id (μ := stdGaussian Eᵢ)).norm).comp_measurePreserving
    measurePreserving_snd

private lemma hasDerivAt_stdGaussian_rotInterp_raw {f g : Eᵢ → ℝ} {Mf Mg : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hMf : ∀ x, ‖gradient f x‖ ≤ Mf) (hMg : ∀ x, ‖gradient g x‖ ≤ Mg) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∫ p, f p.1 * g (Real.cos t • p.1 + Real.sin t • p.2) ∂ν₂)
      (∫ p, f p.1 * ⟪gradient g (Real.cos θ • p.1 + Real.sin θ • p.2),
        (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫_ℝ ∂ν₂) θ := by
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  have hf_lin := abs_le_of_norm_gradient_le hf hMf; have hg_lin := abs_le_of_norm_gradient_le hg hMg
  have hMf_nn (p : Eᵢ × Eᵢ) : 0 ≤ |f 0| + Mf * ‖p.1‖ := (abs_nonneg _).trans (hf_lin p.1)
  have hmem_f1 := (memLp_const |f 0|).add (memLp_fst_stdGaussianProd (ι := ι).const_mul Mf)
  have hmem_s12 := memLp_fst_stdGaussianProd (ι := ι).add memLp_snd_stdGaussianProd
  have hlin_norm (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (p : Eᵢ × Eᵢ) :
      ‖a • p.1 + b • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := (norm_add_le _ _).trans <| by
    simp only [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg p.1, norm_nonneg p.2]
  let F : ℝ → Eᵢ × Eᵢ → ℝ := fun t p ↦ f p.1 * g (Real.cos t • p.1 + Real.sin t • p.2)
  let F' : ℝ → Eᵢ × Eᵢ → ℝ := fun t p ↦ f p.1 *
    ⟪gradient g (Real.cos t • p.1 + Real.sin t • p.2), (-Real.sin t) • p.1 + Real.cos t • p.2⟫_ℝ
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) ν₂ :=
    ((hf.continuous.comp continuous_fst).mul
      (hg.continuous.comp (by fun_prop))).aestronglyMeasurable
  have hF_int : Integrable (F θ) ν₂ := by
    refine (hmem_f1.integrable_mul ((memLp_const |g 0|).add
      (hmem_s12.const_mul Mg))).mono' (hF_meas θ) (.of_forall fun p ↦ ?_)
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
    have hg_bd : |g (Real.cos θ • p.1 + Real.sin θ • p.2)| ≤ |g 0| + Mg * (‖p.1‖ + ‖p.2‖) := by
      linarith [hg_lin (Real.cos θ • p.1 + Real.sin θ • p.2), mul_le_mul_of_nonneg_left
        (hlin_norm _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) p) hMg0]
    exact mul_le_mul (hf_lin p.1) hg_bd (abs_nonneg _) (hMf_nn p)
  have hF'_meas : Measurable (F' θ) := by have := hf.continuous.measurable; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν₂) (F := F) (F' := F') (x₀ := θ)
    (s := Set.univ) univ_mem (bound := fun p ↦ (|f 0| + Mf * ‖p.1‖) * (Mg * (‖p.1‖ + ‖p.2‖)))
    (.of_forall hF_meas) hF_int hF'_meas.aestronglyMeasurable
    (.of_forall fun p t _ ↦ ?_) (hmem_f1.integrable_mul (hmem_s12.const_mul Mg))
    (.of_forall fun p t _ ↦ ?_)).2
  · dsimp only [F']; rw [Real.norm_eq_abs, abs_mul]
    have hw := hlin_norm (-Real.sin t) (Real.cos t) (by simpa using Real.abs_sin_le_one t)
      (Real.abs_cos_le_one t) p
    exact mul_le_mul (hf_lin p.1)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hMg _) hw (norm_nonneg _) hMg0))
      (abs_nonneg _) (hMf_nn p)
  · have h1 := ((Real.hasDerivAt_cos t).smul_const p.1).add ((Real.hasDerivAt_sin t).smul_const p.2)
    have h2 := (hg (Real.cos t • p.1 + Real.sin t • p.2)).hasGradientAt.hasFDerivAt
      |>.comp_hasDerivAt t h1
    exact ((hasDerivAt_const t (f p.1)).mul h2).congr_deriv (by simp [F'])

private lemma integral_stdGaussian_rotInterp_deriv {f g : Eᵢ → ℝ} {Mf Mg : ℝ}
    (hf : Differentiable ℝ f) (hMf : ∀ x, ‖gradient f x‖ ≤ Mf) (hMg : ∀ x, ‖gradient g x‖ ≤ Mg)
    (θ : ℝ) : ∫ p, f p.1 * ⟪gradient g (Real.cos θ • p.1 + Real.sin θ • p.2),
        (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫_ℝ ∂ν₂ =
      -Real.sin θ *
        ∫ p, ⟪gradient f p.1, gradient g (Real.cos θ • p.1 + Real.sin θ • p.2)⟫_ℝ ∂ν₂ := by
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  have hf_lin := abs_le_of_norm_gradient_le hf hMf
  let c := Real.cos θ; let s := Real.sin θ
  let H : Eᵢ × Eᵢ → ℝ := fun q ↦ -⟪gradient g q.1, f (c • q.1 + s • q.2) • q.2⟫_ℝ
  have hH_meas : Measurable H := by have := hf.continuous.measurable; fun_prop
  have hF'_eq (p : Eᵢ × Eᵢ) : f p.1 * ⟪gradient g (c • p.1 + s • p.2), (-s) • p.1 + c • p.2⟫_ℝ =
      H (gaussianReflPair θ p) := by
    have h1 := congrArg Prod.fst (gaussianReflPair_involutive θ p)
    have hsub : (-s) • p.1 + c • p.2 = -(s • p.1 - c • p.2) := by
      rw [neg_smul, neg_sub, sub_eq_add_neg, add_comm]
    dsimp only [H, gaussianReflPair, c, s] at h1 ⊢
    rw [h1, real_inner_smul_right, hsub, inner_neg_right]; ring
  have hH_int : Integrable H ν₂ := by
    refine ((((memLp_const |f 0|).add (memLp_fst_stdGaussianProd.const_mul
      Mf)).comp_measurePreserving (measurePreserving_gaussianReflPair θ)).integrable_mul
      (memLp_snd_stdGaussianProd.const_mul Mg)).mono' hH_meas.aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    dsimp only [H, Function.comp_apply, Pi.mul_apply, Pi.add_apply]; rw [Real.norm_eq_abs, abs_neg]
    have hbd1 : ‖f (c • q.1 + s • q.2) • q.2‖ ≤
        (|f 0| + Mf * ‖(gaussianReflPair θ q).1‖) * ‖q.2‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hf_lin _) (norm_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul (hMg q.1) hbd1 (norm_nonneg _) hMg0).trans_eq (by ring)
  have hrefl1 : ∫ p, H (gaussianReflPair θ p) ∂ν₂ = ∫ q, H q ∂ν₂ :=
    (measurePreserving_gaussianReflPair θ).hasLaw.integral_comp hH_meas.aestronglyMeasurable
  change ∫ p, f p.1 * ⟪gradient g (c • p.1 + s • p.2), (-s) • p.1 + c • p.2⟫_ℝ ∂ν₂ = _
  simp_rw [hF'_eq]; rw [hrefl1, integral_prod _ hH_int]
  have hslice (u : Eᵢ) : ∫ v, H (u, v) ∂stdGaussian Eᵢ =
      -s * ∫ v, ⟪gradient g u, gradient f (c • u + s • v)⟫_ℝ ∂stdGaussian Eᵢ := by
    let hu_fn : Eᵢ → ℝ := fun v ↦ f (c • u + (s • ContinuousLinearMap.id ℝ Eᵢ) v)
    have hs_sa : IsSelfAdjoint (s • ContinuousLinearMap.id ℝ Eᵢ) :=
      (IsSelfAdjoint.all s).smul (IsSelfAdjoint.one (R := Eᵢ →L[ℝ] Eᵢ))
    have hgrad_hu (v : Eᵢ) : gradient hu_fn v = s • gradient f (c • u + s • v) :=
      gradient_comp_const_add_selfAdjoint hf (c • u) hs_sa v
    have hhu_diff : Differentiable ℝ hu_fn := hf.comp (by fun_prop)
    have hhu_bdd (v : Eᵢ) : ‖gradient hu_fn v‖ ≤ |s| * Mf := by
      rw [hgrad_hu, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMf _) (abs_nonneg s)
    have hint_v2 : Integrable (fun v : Eᵢ ↦ gradient f (c • u + s • v)) (stdGaussian Eᵢ) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) Mf
        (.of_forall fun _ ↦ hMf _)
    have hpull1 : ∫ v, H (u, v) ∂stdGaussian Eᵢ =
        -(toDual ℝ Eᵢ (gradient g u)) (∫ v, hu_fn v • v ∂stdGaussian Eᵢ) := by
      simpa only [H, hu_fn, smul_apply, ContinuousLinearMap.id_apply, toDual_apply_apply,
        neg_apply] using (-(toDual ℝ Eᵢ (gradient g u))).integral_comp_comm
          (integrable_smul_id_stdGaussian hhu_diff hhu_bdd)
    rw [hpull1, integral_smul_stdGaussian hhu_diff hhu_bdd]; simp_rw [hgrad_hu]
    rw [integral_smul, map_smul, smul_eq_mul, ← neg_mul,
      ← (toDual ℝ Eᵢ (gradient g u)).integral_comp_comm hint_v2]; rfl
  simp_rw [hslice]; rw [integral_const_mul]; congr 1
  let K : Eᵢ × Eᵢ → ℝ := fun q ↦ ⟪gradient g q.1, gradient f (c • q.1 + s • q.2)⟫_ℝ
  have hK_meas : Measurable K := by fun_prop
  rw [(integral_prod K (integrable_inner_gradient_comp hMg hMf measurable_fst (by fun_prop))).symm,
    ← (measurePreserving_gaussianReflPair θ).hasLaw.integral_comp hK_meas.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have hinv := congrArg Prod.fst (gaussianReflPair_involutive θ p)
  dsimp only [Function.comp_apply, K, gaussianReflPair, c, s] at hinv ⊢; rw [hinv, real_inner_comm]

private lemma covariance_stdGaussian_eq_intervalIntegral_prod {f g : Eᵢ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfb : ∃ M, ∀ x, ‖gradient f x‖ ≤ M) (hgb : ∃ M, ∀ x, ‖gradient g x‖ ≤ M) :
    ∫ x, f x * g x ∂stdGaussian Eᵢ - (∫ x, f x ∂stdGaussian Eᵢ) * ∫ x, g x ∂stdGaussian Eᵢ =
      ∫ α in (0 : ℝ)..1, ∫ p, ⟪gradient f p.1,
        gradient g (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2)⟫_ℝ ∂ν₂ := by
  obtain ⟨Mf, hMf⟩ := hfb; obtain ⟨Mg, hMg⟩ := hgb
  let ψ : ℝ → ℝ := fun θ ↦ ∫ p, f p.1 * g (Real.cos θ • p.1 + Real.sin θ • p.2) ∂ν₂
  let K : ℝ → ℝ :=
    fun θ ↦ ∫ p, ⟪gradient f p.1, gradient g (Real.cos θ • p.1 + Real.sin θ • p.2)⟫_ℝ ∂ν₂
  let J : ℝ → ℝ :=
    fun α ↦ ∫ p, ⟪gradient f p.1, gradient g (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2)⟫_ℝ ∂ν₂
  have hJ_meas : StronglyMeasurable J :=
    (by fun_prop : Measurable fun q : ℝ × (Eᵢ × Eᵢ) ↦
      ⟪gradient f q.2.1, gradient g (q.1 • q.2.1 + Real.sqrt (1 - q.1 ^ 2) • q.2.2)⟫_ℝ)
      |>.stronglyMeasurable.integral_prod_right'
  have hJ_int : IntervalIntegrable J volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (C := Mf * Mg) (hs := by simp)).mono'
      hJ_meas.aestronglyMeasurable (.of_forall fun α ↦ ?_)
    simpa [J] using norm_integral_le_of_norm_le_const (μ := ν₂)
      (f := fun p ↦ ⟪gradient f p.1, gradient g (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2)⟫_ℝ)
      (C := Mf * Mg) (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hMf _) (hMg _) (norm_nonneg _) ((norm_nonneg _).trans (hMf 0))))
  have hftc := intervalIntegral_comp_arccos (ψ := ψ) (K := K) (J := J)
    (fun θ ↦ (hasDerivAt_stdGaussian_rotInterp_raw hf hg hMf hMg θ).congr_deriv
      (integral_stdGaussian_rotInterp_deriv hf hMf hMg θ))
    (fun α hα ↦ by
      dsimp only [K, J]; rw [Real.cos_arccos (by linarith [hα.1]) hα.2.le, Real.sin_arccos α])
    hJ_int
  have hψ0 : ψ 0 = ∫ x, f x * g x ∂stdGaussian Eᵢ := by
    dsimp only [ψ]; simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    exact (measurePreserving_fst (μ := stdGaussian Eᵢ) (ν := stdGaussian Eᵢ)).hasLaw.integral_comp
      (hf.continuous.mul hg.continuous).aestronglyMeasurable
  have hψpi : ψ (π / 2) = (∫ x, f x ∂stdGaussian Eᵢ) * ∫ x, g x ∂stdGaussian Eᵢ := by
    dsimp only [ψ]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
    exact integral_prod_mul (μ := stdGaussian Eᵢ) (ν := stdGaussian Eᵢ) f g
  rw [← hψ0, ← hψpi]; exact hftc

private def lipShrinkConv (f : Eᵢ → ℝ) (n : ℕ) : Eᵢ → ℝ :=
  (ContDiffBump.shrinking (c := (0 : Eᵢ)) one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] f

private lemma ae_tendsto_gradient_lipShrinkConv {K : ℝ≥0} {f : Eᵢ → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂(volume : Measure Eᵢ),
      Tendsto (fun n ↦ gradient (lipShrinkConv f n) x) atTop (𝓝 (gradient f x)) := by
  classical
  have hρ := ContDiffBump.tendsto_rOut_shrinking (c := (0 : Eᵢ)) one_pos
  have h'ρ : ∀ᶠ n in atTop, (ContDiffBump.shrinking (c := (0 : Eᵢ)) one_pos n).rOut ≤
      2 * (ContDiffBump.shrinking (c := (0 : Eᵢ)) one_pos n).rIn :=
    .of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le
  have hcoord := ae_all_iff.mpr fun i : ι ↦ hf.ae_tendsto_fderiv_normed_convolution_apply
    (μ := volume) hρ h'ρ (single i 1)
  filter_upwards [hcoord, hf.ae_differentiableAt (μ := volume)] with x hx hxdiff
  have hpi : Tendsto (fun n ↦ (equiv ι ℝ) (gradient (lipShrinkConv f n) x))
      atTop (𝓝 ((equiv ι ℝ) (gradient f x))) := by
    rw [tendsto_pi_nhds]; intro i
    change Tendsto (fun n ↦ (gradient (lipShrinkConv f n) x).ofLp i)
      atTop (𝓝 ((gradient f x).ofLp i))
    simp_rw [gradient_coord_eq_fderiv_single _ x i]; rw [← hxdiff.lineDeriv_eq_fderiv]; exact hx i
  have hcomp := (equiv ι ℝ).symm.continuous.continuousAt.tendsto.comp hpi
  rw [ContinuousLinearEquiv.symm_apply_apply] at hcomp
  exact hcomp.congr fun _ ↦ ContinuousLinearEquiv.symm_apply_apply _ _

private lemma lipschitz_lipShrinkConv_abs_le {K : ℝ≥0} {f : Eᵢ → ℝ}
    (hf : LipschitzWith K f) (n : ℕ) (x : Eᵢ) : |lipShrinkConv f n x| ≤ |f x| + K := by
  have hrOut : (ContDiffBump.shrinking (c := (0 : Eᵢ)) one_pos n).rOut ≤ 1 := by
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hd : dist (lipShrinkConv f n x) (f x) ≤ K :=
    (ContDiffBump.shrinking (c := (0 : Eᵢ)) one_pos n).dist_normed_convolution_le
      hf.continuous.aestronglyMeasurable fun y hy ↦ (hf.dist_le_mul y x).trans <|
        (mul_le_mul_of_nonneg_left ((Metric.mem_ball.mp hy).le.trans hrOut) K.coe_nonneg).trans_eq
          (mul_one _)
  rw [Real.dist_eq] at hd; linarith [abs_sub_abs_le_abs_sub (lipShrinkConv f n x) (f x)]

private lemma memLp_abs_add_const_of_lipschitz {ν : Measure Eᵢ} [IsGaussian ν]
    {K : ℝ≥0} {f : Eᵢ → ℝ} (hf : LipschitzWith K f) : MemLp (fun x ↦ |f x| + (K : ℝ)) 2 ν :=
  memLp_two_of_linear_growth (hf.continuous.norm.add continuous_const) (C := |f 0| + K) (M := K)
    fun x ↦ by
      have hd := hf.dist_le_mul x 0; rw [Real.dist_eq, dist_zero_right] at hd
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) K.coe_nonneg)]
      linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

private lemma differentiable_lipShrinkConv {K : ℝ≥0} {f : Eᵢ → ℝ} (hf : LipschitzWith K f)
    (n : ℕ) : Differentiable ℝ (lipShrinkConv f n) :=
  ((ContDiffBump.shrinking (c := (0 : Eᵢ)) one_pos
    n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (ContDiffBump.shrinking one_pos n).contDiff_normed hf.continuous.locallyIntegrable
    (n := (⊤ : ℕ∞))).differentiable (by simp)

private lemma norm_gradient_lipShrinkConv_le {K : ℝ≥0} {f : Eᵢ → ℝ} (hf : LipschitzWith K f)
    (n : ℕ) (x : Eᵢ) : ‖gradient (lipShrinkConv f n) x‖ ≤ K := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ (hf.normed_convolution _)

private lemma tendsto_integral_lipShrinkConv {ν : Measure Eᵢ} [IsGaussian ν] {K : ℝ≥0}
    {f : Eᵢ → ℝ} (hf : LipschitzWith K f) :
    Tendsto (fun n ↦ ∫ x, lipShrinkConv f n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) :=
  have hunif := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : Eᵢ)) one_pos) hf.uniformContinuous
  tendsto_integral_of_dominated_convergence (fun x ↦ |f x| + K)
    (fun n ↦ (differentiable_lipShrinkConv hf n).continuous.aestronglyMeasurable)
    ((memLp_abs_add_const_of_lipschitz hf).integrable one_le_two)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact lipschitz_lipShrinkConv_abs_le hf n x)
    (.of_forall fun x ↦ hunif.tendsto_at x)
end StdGaussianCovariance

section MultivariateCovariance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Eᵢ" => EuclideanSpace ℝ ι
private def interpGradInner (μ : Eᵢ) (S : Matrix ι ι ℝ) (f g : Eᵢ → ℝ) (α : ℝ) : ℝ :=
  ∫ z, ⟪S.toEuclideanLin (gradient f (sumEquivProd z).1), gradient g (sumEquivProd z).2⟫_ℝ
    ∂gaussianInterpLaw μ S α

private lemma interpGradInner_eq_stdGaussian (μ : Eᵢ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (f g : Eᵢ → ℝ) :
    interpGradInner μ S f g α =
      ∫ p, ⟪S.toEuclideanLin (gradient f (μ + (CFC.sqrt S).toEuclideanLin p.1)),
        gradient g (μ + (CFC.sqrt S).toEuclideanLin (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2))⟫_ℝ
          ∂(stdGaussian Eᵢ).prod (stdGaussian Eᵢ) := by
  unfold interpGradInner; rw [← map_stdGaussian_prod_eq_gaussianInterpLaw μ hS hα]
  have hm := integral_map (μ := (stdGaussian Eᵢ).prod (stdGaussian Eᵢ))
    (φ := fun p ↦ sumEquivProd.symm (μ + (CFC.sqrt S).toEuclideanLin p.1,
      μ + (CFC.sqrt S).toEuclideanLin (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2)))
    (by fun_prop) (f := fun z ↦ ⟪S.toEuclideanLin (gradient f (sumEquivProd z).1),
      gradient g (sumEquivProd z).2⟫_ℝ) (Measurable.aestronglyMeasurable (by fun_prop))
  rw [hm]; exact integral_congr_ae (.of_forall fun p ↦ by
    simp only [ContinuousLinearEquiv.apply_symm_apply])

/-- **Multivariate Gaussian covariance representation**: for a positive-semidefinite covariance
matrix `S` and differentiable functions `f, g : EuclideanSpace ℝ ι → ℝ` with bounded gradients,
the covariance of `f` and `g` under `multivariateGaussian μ S` equals the `[0, 1]`-integral of
`E[⟪S ∇f(X), ∇g(Y_α)⟫]` under `gaussianInterpLaw μ S α`. -/
theorem covariance_multivariateGaussian_eq_integral_inner_gradient
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfb : ∃ M, ∀ x, ‖gradient f x‖ ≤ M) (hgb : ∃ M, ∀ x, ‖gradient g x‖ ≤ M) :
    ∫ x, f x * g x ∂multivariateGaussian μ S -
        (∫ x, f x ∂multivariateGaussian μ S) * ∫ x, g x ∂multivariateGaussian μ S =
      ∫ α in (0 : ℝ)..1,
        ∫ z, ⟪S.toEuclideanLin (gradient f (sumEquivProd z).1), gradient g (sumEquivProd z).2⟫_ℝ
          ∂gaussianInterpLaw μ S α := by
  obtain ⟨Mf, hMf⟩ := hfb; obtain ⟨Mg, hMg⟩ := hgb
  let A : Eᵢ →L[ℝ] Eᵢ := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hA_self : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have hAA (u v : Eᵢ) : ⟪A u, A v⟫_ℝ = ⟪S.toEuclideanLin u, v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hA_self.adjoint_eq,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self S hS.nonneg]; rfl
  let f₀ : Eᵢ → ℝ := fun x ↦ f (μ + A x); let g₀ : Eᵢ → ℝ := fun x ↦ g (μ + A x)
  have hlaw_std := covariance_stdGaussian_eq_intervalIntegral_prod (f := f₀) (g := g₀)
    (fun x ↦ (hf (μ + A x)).comp x (A.differentiable.const_add μ x))
    (fun x ↦ (hg (μ + A x)).comp x (A.differentiable.const_add μ x))
    ⟨‖A‖ * Mf, fun x ↦ by
      dsimp only [f₀]; rw [gradient_comp_const_add_selfAdjoint hf μ hA_self x]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMf _) (norm_nonneg A))⟩
    ⟨‖A‖ * Mg, fun x ↦ by
      dsimp only [g₀]; rw [gradient_comp_const_add_selfAdjoint hg μ hA_self x]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMg _) (norm_nonneg A))⟩
  have hmap_mg : multivariateGaussian μ S = (stdGaussian Eᵢ).map (fun x ↦ μ + A x) := rfl
  rw [show ∫ x, f x * g x ∂multivariateGaussian μ S = ∫ x, f₀ x * g₀ x ∂stdGaussian Eᵢ from
      hmap_mg ▸ integral_map (by fun_prop) (f := fun x ↦ f x * g x)
        (hf.continuous.mul hg.continuous).aestronglyMeasurable,
    show ∫ x, f x ∂multivariateGaussian μ S = ∫ x, f₀ x ∂stdGaussian Eᵢ from
      hmap_mg ▸ integral_map (by fun_prop) hf.continuous.aestronglyMeasurable,
    show ∫ x, g x ∂multivariateGaussian μ S = ∫ x, g₀ x ∂stdGaussian Eᵢ from
      hmap_mg ▸ integral_map (by fun_prop) hg.continuous.aestronglyMeasurable, hlaw_std]
  refine intervalIntegral.integral_congr fun α hα ↦ ?_
  rw [uIcc_of_le zero_le_one] at hα; change _ = interpGradInner μ S f g α
  rw [interpGradInner_eq_stdGaussian μ hS ⟨by linarith [hα.1], hα.2⟩]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [f₀, g₀]
  rw [gradient_comp_const_add_selfAdjoint hf μ hA_self p.1,
    gradient_comp_const_add_selfAdjoint hg μ hA_self (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2), hAA]
  rfl

/-- **Multivariate Gaussian covariance representation for Lipschitz functions**: when `S` is
positive definite and `f, g : EuclideanSpace ℝ ι → ℝ` are Lipschitz (without assuming everywhere
differentiability), the covariance of `f` and `g` under `multivariateGaussian μ S` equals the
`[0, 1]`-integral of `E[⟪S ∇f(X), ∇g(Y_α)⟫]` under `gaussianInterpLaw μ S α`. -/
theorem covariance_multivariateGaussian_eq_integral_inner_gradient_of_posDef
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {Kf Kg : ℝ≥0}
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    ∫ x, f x * g x ∂multivariateGaussian μ S -
        (∫ x, f x ∂multivariateGaussian μ S) * ∫ x, g x ∂multivariateGaussian μ S =
      ∫ α in (0 : ℝ)..1,
        ∫ z, ⟪S.toEuclideanLin (gradient f (sumEquivProd z).1), gradient g (sumEquivProd z).2⟫_ℝ
          ∂gaussianInterpLaw μ S α := by
  let ν := multivariateGaussian μ S
  have hstep (n : ℕ) := covariance_multivariateGaussian_eq_integral_inner_gradient μ hS.posSemidef
    (differentiable_lipShrinkConv hf n) (differentiable_lipShrinkConv hg n)
    ⟨Kf, norm_gradient_lipShrinkConv_le hf n⟩ ⟨Kg, norm_gradient_lipShrinkConv_le hg n⟩
  have hρ_tend := ContDiffBump.tendsto_rOut_shrinking (c := (0 : Eᵢ)) one_pos
  have hfn_unif :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_tend hf.uniformContinuous
  have hgn_unif :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_tend hg.uniformContinuous
  have hlhs_tend : Tendsto (fun n ↦ ∫ x, lipShrinkConv f n x * lipShrinkConv g n x ∂ν -
      (∫ x, lipShrinkConv f n x ∂ν) * ∫ x, lipShrinkConv g n x ∂ν) atTop
      (𝓝 (∫ x, f x * g x ∂ν - (∫ x, f x ∂ν) * ∫ x, g x ∂ν)) :=
    (tendsto_integral_of_dominated_convergence (fun x ↦ (|f x| + Kf) * (|g x| + Kg))
      (fun n ↦ ((differentiable_lipShrinkConv hf n).continuous.mul
        (differentiable_lipShrinkConv hg n).continuous).aestronglyMeasurable)
      ((memLp_abs_add_const_of_lipschitz hf).integrable_mul (memLp_abs_add_const_of_lipschitz hg))
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact mul_le_mul (lipschitz_lipShrinkConv_abs_le hf n x)
          (lipschitz_lipShrinkConv_abs_le hg n x) (abs_nonneg _) (by positivity))
      (.of_forall fun x ↦ (hfn_unif.tendsto_at x).mul (hgn_unif.tendsto_at x))).sub <|
      (tendsto_integral_lipShrinkConv hf).mul (tendsto_integral_lipShrinkConv hg)
  have hν_ac : ν ≪ volume := by
    dsimp only [ν]; rw [multivariateGaussian_eq_withDensity hS μ]
    exact withDensity_absolutelyContinuous volume (multivariateGaussianPDF μ S)
  have hf_ae_ν := hν_ac.ae_le (ae_tendsto_gradient_lipShrinkConv hf)
  have hg_ae_ν := hν_ac.ae_le (ae_tendsto_gradient_lipShrinkConv hg)
  let A : Eᵢ →L[ℝ] Eᵢ := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hIn_meas (n : ℕ) : AEStronglyMeasurable
      (interpGradInner μ S (lipShrinkConv f n) (lipShrinkConv g n))
      (volume.restrict (Set.uIoc 0 1)) := by
    let AR : Eᵢ →L[ℝ] Eᵢ := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hsm := (by fun_prop : Measurable fun q : ℝ × (Eᵢ × Eᵢ) ↦
      ⟪A (gradient (lipShrinkConv f n) (μ + AR q.2.1)),
        gradient (lipShrinkConv g n) (μ + AR (q.1 • q.2.1 + Real.sqrt (1 - q.1 ^ 2) • q.2.2))⟫_ℝ)
      |>.stronglyMeasurable.integral_prod_right' (ν := (stdGaussian Eᵢ).prod (stdGaussian Eᵢ))
    refine hsm.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_uIoc fun α hα ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hα
    exact (interpGradInner_eq_stdGaussian μ hS.posSemidef ⟨by linarith [hα.1], hα.2⟩ _ _).symm
  have hbound_z (n : ℕ) (z : EuclideanSpace ℝ (ι ⊕ ι)) :
      ‖⟪S.toEuclideanLin (gradient (lipShrinkConv f n) (sumEquivProd z).1),
        gradient (lipShrinkConv g n) (sumEquivProd z).2⟫_ℝ‖ ≤ ‖A‖ * Kf * Kg := by
    rw [Real.norm_eq_abs]; let u := gradient (lipShrinkConv f n) (sumEquivProd z).1
    have hA_le := (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left
      (norm_gradient_lipShrinkConv_le hf n (sumEquivProd z).1) (norm_nonneg A))
    exact (abs_real_inner_le_norm (A u) _).trans <|
      (mul_le_mul hA_le (norm_gradient_lipShrinkConv_le hg n (sumEquivProd z).2)
        (norm_nonneg _) (mul_nonneg (norm_nonneg A) Kf.coe_nonneg)).trans_eq (by ring)
  have hIn_pt (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n ↦ interpGradInner μ S (lipShrinkConv f n) (lipShrinkConv g n) α) atTop
        (𝓝 (interpGradInner μ S f g α)) := by
    have hα' : α ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
    have hz1 := (measurePreserving_fst_gaussianInterpLaw μ hS.posSemidef
      hα').quasiMeasurePreserving.tendsto_ae.eventually hf_ae_ν
    have hz2 := (measurePreserving_snd_gaussianInterpLaw μ hS.posSemidef
      hα').quasiMeasurePreserving.tendsto_ae.eventually hg_ae_ν
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖A‖ * Kf * Kg)
      (fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
      (integrable_const _) (fun n ↦ .of_forall (hbound_z n))
      ((hz1.and hz2).mono fun z ⟨ht1, ht2⟩ ↦ (A.continuous.continuousAt.tendsto.comp ht1).inner ht2)
  have hrhs_tend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1) (l := atTop) (fun _ ↦ ‖A‖ * Kf * Kg)
    (.of_forall hIn_meas) (.of_forall fun n ↦ .of_forall fun α _ ↦ by
      simpa [interpGradInner] using norm_integral_le_of_norm_le_const
        (μ := gaussianInterpLaw μ S α) (C := ‖A‖ * Kf * Kg) (.of_forall (hbound_z n)))
    intervalIntegrable_const
    (.of_forall fun α hα ↦ by rw [uIoc_of_le zero_le_one] at hα; exact hIn_pt α ⟨hα.1.le, hα.2⟩)
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun n ↦ (hstep n).symm)
end MultivariateCovariance

/-! ### Ornstein–Uhlenbeck semigroup representation -/

section OrnsteinUhlenbeckGrad
variable {ι : Type*} [Fintype ι]
local notation "Eᵢ" => EuclideanSpace ℝ ι
/-- For a differentiable function `g` with bounded gradient, `stdGaussianMehler t g` is
everywhere differentiable with gradient
`e^{-t} E[∇g(e^{-t} x + √(1 - e^{-2t}) Y)]`. -/
theorem hasGradientAt_stdGaussianMehler {g : EuclideanSpace ℝ ι → ℝ} (hg : Differentiable ℝ g)
    (hgb : ∃ M, ∀ x, ‖gradient g x‖ ≤ M) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (stdGaussianMehler t g) (Real.exp (-t) • ∫ y,
      gradient g (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)
        ∂stdGaussian (EuclideanSpace ℝ ι)) x := by
  obtain ⟨M, hM⟩ := hgb; have hg_lin := abs_le_of_norm_gradient_le hg hM
  let a := Real.exp (-t); let b := Real.sqrt (1 - Real.exp (-2 * t))
  let F : Eᵢ → Eᵢ → ℝ := fun u y ↦ g (a • u + b • y)
  let F' : Eᵢ → Eᵢ → (Eᵢ →L[ℝ] ℝ) := fun u y ↦ a • fderiv ℝ g (a • u + b • y)
  have hF_int : Integrable (F x) (stdGaussian Eᵢ) :=
    (memLp_two_of_linear_growth (hg.continuous.comp (by fun_prop))
      (C := |g 0| + M * (|a| * ‖x‖)) (M := M * |b|) fun y ↦ by
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
        calc |g (a • x + b • y)| ≤ |g 0| + M * ‖a • x + b • y‖ := hg_lin _
          _ ≤ |g 0| + M * (‖a • x‖ + ‖b • y‖) := by gcongr; exact norm_add_le _ _
          _ = (|g 0| + M * (|a| * ‖x‖)) + M * |b| * ‖y‖ := by
              simp only [norm_smul, Real.norm_eq_abs]; ring).integrable one_le_two
  have hfderiv : HasFDerivAt (stdGaussianMehler t g) (∫ y, F' x y ∂stdGaussian Eᵢ) x := by
    rw [show stdGaussianMehler t g = fun u ↦ ∫ y, F u y ∂stdGaussian Eᵢ from
      funext fun u ↦ stdGaussianMehler_def t g u]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) univ_mem
      (.of_forall fun u ↦ (hg.continuous.comp (by fun_prop)).aestronglyMeasurable)
      hF_int (Measurable.aestronglyMeasurable (by dsimp [F']; fun_prop))
      (.of_forall fun y u _ ↦ ?_) (integrable_const (|a| * M)) (.of_forall fun y u _ ↦ ?_)
    · dsimp only [F']
      rw [norm_smul, Real.norm_eq_abs, ← toDual_gradient, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg a)
    · have hlin :
          HasFDerivAt (fun u : Eᵢ ↦ a • u + b • y) (a • ContinuousLinearMap.id ℝ Eᵢ) u := by
        simpa using ((hasFDerivAt_id u).const_smul a).add_const (b • y)
      exact ((hg (a • u + b • y)).hasFDerivAt.comp u hlin).congr_fderiv (by ext v; simp [F'])
  have hint_grad : Integrable (fun y ↦ gradient g (a • x + b • y)) (stdGaussian Eᵢ) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) M
      (.of_forall fun _ ↦ hM _)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfderiv.congr_fderiv ?_
  dsimp only [F']
  rw [integral_smul, map_smul]
  have hcomm :=
    (toDual ℝ Eᵢ).toLinearIsometry.toContinuousLinearMap.integral_comp_comm hint_grad
  change ∫ y, (toDual ℝ Eᵢ) (gradient g (a • x + b • y)) ∂stdGaussian Eᵢ =
    (toDual ℝ Eᵢ) (∫ y, gradient g (a • x + b • y) ∂stdGaussian Eᵢ) at hcomm
  simp_rw [toDual_gradient] at hcomm
  exact congrArg (Real.exp (-t) • ·) hcomm

/-- For a differentiable function `g` with bounded gradient, interchanging the Euclidean gradient
with the Ornstein–Uhlenbeck semigroup `stdGaussianMehler` gives
`∇(P_t g)(x) = e^{-t} E[∇g(e^{-t} x + √(1 - e^{-2t}) Y)]`. -/
theorem gradient_stdGaussianMehler {g : EuclideanSpace ℝ ι → ℝ} (hg : Differentiable ℝ g)
    (hgb : ∃ M, ∀ x, ‖gradient g x‖ ≤ M) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    gradient (stdGaussianMehler t g) x = Real.exp (-t) • ∫ y,
      gradient g (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)
        ∂stdGaussian (EuclideanSpace ℝ ι) :=
  (hasGradientAt_stdGaussianMehler hg hgb t x).gradient
end OrnsteinUhlenbeckGrad

section OrnsteinUhlenbeckCoupling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- For `0 ≤ t`, the Ornstein–Uhlenbeck transition coupling `(X, e^{-t} X + √(1 - e^{-2t}) Y)` of
independent standard Gaussian vectors has joint law `gaussianInterpLaw 0 1 (e^{-t})`. -/
theorem map_ouCoupling_stdGaussian {t : ℝ} (ht : 0 ≤ t) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).map
      (fun p ↦ sumEquivProd.symm (p.1, Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) •
        p.2)) = gaussianInterpLaw 0 1 (Real.exp (-t)) := by
  have h := map_stdGaussian_prod_eq_gaussianInterpLaw (ι := ι) 0 PosSemidef.one
    (α := Real.exp (-t)) ⟨by linarith [Real.exp_pos (-t)], Real.exp_le_one_iff.mpr (by linarith)⟩
  have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsqrt1 : (CFC.sqrt (1 : Matrix ι ι ℝ)).toEuclideanLin = LinearMap.id := by
    rw [CFC.sqrt_one]; ext v i; simp
  simpa only [zero_add, hsqrt1, LinearMap.id_apply, hsq] using h
end OrnsteinUhlenbeckCoupling

section OrnsteinUhlenbeckCovariance
variable {ι : Type*} [Fintype ι]
local notation "Eᵢ" => EuclideanSpace ℝ ι
/-- **Ornstein–Uhlenbeck kernel covariance identity**: on `stdGaussian (EuclideanSpace ℝ ι)`,
the covariance of Lipschitz functions `f, g` equals the improper time integral over `(0, ∞)` of
`e^{-t} E[⟪∇f(X), E_Y[∇g(e^{-t} X + √(1 - e^{-2t}) Y)]⟫]`. -/
theorem covariance_stdGaussian_eq_integral_exp_neg_stdGaussianMehler
    {f g : EuclideanSpace ℝ ι → ℝ} {Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    ∫ x, f x * g x ∂stdGaussian (EuclideanSpace ℝ ι) -
        (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) *
          ∫ x, g x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * ∫ x, ⟪gradient f x,
        ∫ y, gradient g (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)
          ∂stdGaussian (EuclideanSpace ℝ ι)⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  have hMf : ∀ x, ‖gradient f x‖ ≤ (Kf : ℝ) := fun x ↦ by
    rw [gradient, LinearIsometryEquiv.norm_map]; exact norm_fderiv_le_of_lipschitz ℝ hf
  have hMg : ∀ x, ‖gradient g x‖ ≤ (Kg : ℝ) := fun x ↦ by
    rw [gradient, LinearIsometryEquiv.norm_map]; exact norm_fderiv_le_of_lipschitz ℝ hg
  let J : ℝ → ℝ := fun α ↦
    ∫ p, ⟪gradient f p.1, gradient g (α • p.1 + Real.sqrt (1 - α ^ 2) • p.2)⟫_ℝ
      ∂(stdGaussian Eᵢ).prod (stdGaussian Eᵢ)
  have hcov := covariance_multivariateGaussian_eq_integral_inner_gradient_of_posDef
    (0 : Eᵢ) Matrix.PosDef.one hf hg
  rw [multivariateGaussian_zero_one] at hcov
  have hrhs_eq : (∫ α in (0 : ℝ)..1,
      ∫ z, ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient f (sumEquivProd z).1),
        gradient g (sumEquivProd z).2⟫_ℝ ∂gaussianInterpLaw 0 1 α) =
      ∫ α in (0 : ℝ)..1, J α := by
    refine intervalIntegral.integral_congr fun α hα ↦ ?_
    rw [uIcc_of_le zero_le_one] at hα
    have hmap := map_stdGaussian_prod_eq_gaussianInterpLaw (0 : Eᵢ) Matrix.PosSemidef.one
      ⟨by linarith [hα.1], hα.2⟩
    have hsqrt1 : (CFC.sqrt (1 : Matrix ι ι ℝ)).toEuclideanLin = LinearMap.id := by
      rw [CFC.sqrt_one]; ext v i; simp
    simp only [zero_add, hsqrt1, LinearMap.id_apply] at hmap
    rw [← hmap, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin (gradient f p.1) = gradient f p.1 := by
      ext i; simp [Matrix.toEuclideanLin]
    simp only [ContinuousLinearEquiv.apply_symm_apply, h1]
  rw [hrhs_eq] at hcov
  rw [hcov, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo (0 : ℝ) 1 := by
    ext α; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩,
      fun ⟨h0, h1⟩ ↦ ⟨-Real.log α, neg_pos.mpr (Real.log_neg h0 h1),
        by rw [neg_neg, Real.exp_log h0]⟩⟩
  change ∫ α in Set.Ioo (0 : ℝ) 1, J α = _
  rw [← himg, integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
    (f := fun t ↦ Real.exp (-t)) (f' := fun t ↦ -Real.exp (-t)) measurableSet_Ioi
    (fun t _ ↦ (by simpa using (hasDerivAt_id t).neg.exp :
      HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-t)) t).hasDerivWithinAt)
    (fun t₁ _ t₂ _ h ↦ neg_injective (Real.exp_injective h)) J]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), smul_eq_mul]; congr 1
  have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  dsimp only [J]
  rw [integral_prod _ (integrable_inner_gradient_comp hMf hMg measurable_fst (by fun_prop))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hint_y : Integrable
      (fun y : Eᵢ ↦ gradient g (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y))
      (stdGaussian Eᵢ) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (Kg : ℝ)
      (.of_forall fun _ ↦ hMg _)
  simp_rw [hsq]
  simpa only [toDual_apply_apply] using (toDual ℝ Eᵢ (gradient f x)).integral_comp_comm hint_y

/-- **Ornstein–Uhlenbeck semigroup covariance identity**: on `stdGaussian (EuclideanSpace ℝ ι)`,
for Lipschitz `f` and differentiable `g` with bounded gradient, the covariance of `f` and `g` equals
`∫_{0}^{∞} E[⟪∇f(X), ∇(P_t g)(X)⟫] dt`, where `P_t = stdGaussianMehler t`. -/
theorem covariance_stdGaussian_eq_integral_stdGaussianMehler
    {f g : EuclideanSpace ℝ ι → ℝ} {Kf : ℝ≥0} (hf : LipschitzWith Kf f)
    (hg : Differentiable ℝ g) (hgb : ∃ M, ∀ x, ‖gradient g x‖ ≤ M) :
    ∫ x, f x * g x ∂stdGaussian (EuclideanSpace ℝ ι) -
        (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) *
          ∫ x, g x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x, ⟪gradient f x, gradient (stdGaussianMehler t g) x⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  obtain ⟨M, hM⟩ := hgb
  let Kg : ℝ≥0 := Real.toNNReal (max M 0)
  have hg_lip : LipschitzWith Kg g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_max_right M 0)]
    have hfderiv (z : Eᵢ) : ‖fderiv ℝ g z‖ ≤ max M 0 := by
      rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
      exact (hM z).trans (le_max_left M 0)
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hg z) (fun z _ ↦ hfderiv z)
        convex_univ (mem_univ y) (mem_univ x)
  rw [covariance_stdGaussian_eq_integral_exp_neg_stdGaussianMehler hf hg_lip]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [gradient_stdGaussianMehler hg ⟨M, hM⟩ t x, real_inner_smul_right]
end OrnsteinUhlenbeckCovariance

end PaperLib.ProbabilityTheory
