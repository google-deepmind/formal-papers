module

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Conditional Differential Entropy of Markov Kernels and Mutual Information Bridge

Real-valued conditional differential entropy of Markov transition kernels on Euclidean spaces,
constant-covariance multivariate Gaussian transition kernels, and mutual-information and symmetric
forward–backward disintegration identities:

1. **Relative differential entropy specializations on `EuclideanSpace ℝ ι`**: closed-form
   evaluations of `relDiffEntropy volume (multivariateGaussian m S)` for positive-definite,
   isotropic (`v • 1`), unit (`1`), and degenerate covariances, Dirac boundary `⊥`, and the
   tilted Gaussian Boltzmann–Kullback–Leibler bridge.
2. **Real-valued conditional differential entropy**: `InformationTheory.condDiffEntropyReal`
   defined as `∫ x, (relDiffEntropy m (κ x)).toReal ∂μ`, basic vanishing/Dirac/constant laws,
   the constant-covariance Gaussian transition kernel `InformationTheory.gaussianMeanKernel`, and
   its closed-form conditional differential entropy.
3. **Mutual-information and symmetric disintegration identities**: finiteness and the exact identity
   `(mutualInfo (μ ⊗ₘ κ)).toReal = (relDiffEntropy volume (κ ∘ₘ μ)).toReal -
   condDiffEntropyReal volume μ κ`, together with the forward–backward conditional differential
   entropy symmetry for reversible Gaussian and general Markov disintegrations.

## Main declarations

* `InformationTheory.relDiffEntropy_ne_top_of_memLp_two`,
  `InformationTheory.relDiffEntropy_eq_sub_klDiv_multivariateGaussian`,
  `InformationTheory.relDiffEntropy_multivariateGaussian`,
  `InformationTheory.toReal_relDiffEntropy_multivariateGaussian`,
  `InformationTheory.integrable_rnDeriv_mul_log_multivariateGaussian`,
  `InformationTheory.relDiffEntropy_multivariateGaussian_of_not_posDef`,
  `InformationTheory.relDiffEntropy_volume_dirac_euclideanSpace`,
  `InformationTheory.relDiffEntropy_multivariateGaussian_mean_eq`,
  `InformationTheory.posDef_smul_one`,
  `InformationTheory.relDiffEntropy_multivariateGaussian_smul_one`,
  `InformationTheory.toReal_relDiffEntropy_multivariateGaussian_smul_one`,
  `InformationTheory.relDiffEntropy_multivariateGaussian_one`,
  `InformationTheory.toReal_relDiffEntropy_multivariateGaussian_one`.
* `InformationTheory.condDiffEntropyReal`,
  `InformationTheory.condDiffEntropyReal_def`,
  `InformationTheory.condDiffEntropyReal_zero_measure`,
  `InformationTheory.condDiffEntropyReal_zero_kernel`,
  `InformationTheory.condDiffEntropyReal_dirac`,
  `InformationTheory.condDiffEntropyReal_of_forall_eq`,
  `InformationTheory.condDiffEntropyReal_const`.
* `InformationTheory.gaussianMeanKernel`,
  `InformationTheory.gaussianMeanKernel_def`,
  `InformationTheory.gaussianMeanKernel_apply`,
  `InformationTheory.instIsMarkovKernelGaussianMeanKernel`,
  `InformationTheory.condDiffEntropyReal_gaussianMeanKernel`,
  `InformationTheory.condDiffEntropyReal_gaussianMeanKernel_smul_one`,
  `InformationTheory.condDiffEntropyReal_gaussianMeanKernel_one`.
* `InformationTheory.toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy`,
  `InformationTheory.mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot`,
  `InformationTheory.toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal`,
  `InformationTheory.memLp_id_two_comp_gaussianMeanKernel`,
  `InformationTheory.toReal_mutualInfo_compProd_gaussianMeanKernel`,
  `InformationTheory.sub_condDiffEntropyReal_eq_of_compProd_eq_map_swap`,
  `InformationTheory.sub_condDiffEntropyReal_gaussianMeanKernel_eq_of_compProd_eq_map_swap`,
  `InformationTheory.sub_condDiffEntropyReal_multivariateGaussian_eq`,
  `InformationTheory.log_det_div_eq_of_multivariateGaussian_compProd_eq_map_swap`.

## References

* Ting Wang, Petr Plechac, Jaroslaw Knap, *Generative diffusion learning for parametric partial
  differential equations*, arXiv:2305.14703 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace InformationTheory

/-! ### 1. Relative Differential Entropy Specializations on Euclidean Spaces -/

section GaussianDifferentialEntropy

/-- Any square-integrable Borel probability measure `P` on `EuclideanSpace ℝ ι` has differential
entropy bounded away from `⊤` (`relDiffEntropy volume P ≠ ⊤`). -/
theorem relDiffEntropy_ne_top_of_memLp_two {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    relDiffEntropy volume P ≠ ⊤ :=
  multivariateDiffEntropy_def P ▸ multivariateDiffEntropy_ne_top_of_memLp_two hP

/-- Every positive scalar multiple `v • (1 : Matrix ι ι ℝ)` (`0 < v`) of the identity matrix is
positive definite. -/
theorem posDef_smul_one {ι : Type*} [DecidableEq ι] {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix ι ι ℝ)).PosDef :=
  Matrix.PosDef.one.smul hv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Tilted multivariate Gaussian Boltzmann–Kullback–Leibler bridge**: for every Borel probability
measure `P` on `EuclideanSpace ℝ ι` with `MemLp id 2 P`, every center `m₀`, and every
positive-definite matrix `S`, `relDiffEntropy volume P` equals the Gaussian quadratic cross-entropy
minus `klDiv P (multivariateGaussian m₀ S)` in `EReal`. -/
theorem relDiffEntropy_eq_sub_klDiv_multivariateGaussian {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (m₀ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    relDiffEntropy volume P =
      ((2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det +
        (S⁻¹ * TauCeti.covMatrix P).trace +
        ⟪(∫ x, x ∂P) - m₀, S⁻¹.toEuclideanLin ((∫ x, x ∂P) - m₀)⟫) : ℝ) : EReal) -
        (klDiv P (multivariateGaussian m₀ S) : EReal) := by
  have hbridge := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add hP m₀ hS
  rw [multivariateDiffEntropy_def] at hbridge
  have hneg := congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)
  rw [EReal.neg_sub_coe, neg_neg, eq_comm] at hneg
  refine hneg.trans ?_
  congr 1
  norm_cast
  ring

/-- **Closed-form multivariate Gaussian differential entropy**: for any mean `m` and
positive-definite covariance `S` on `EuclideanSpace ℝ ι`,
`relDiffEntropy volume (multivariateGaussian m S)` equals
`2⁻¹ * (Fintype.card ι * log (2πe) + log S.det)` in `EReal`. -/
theorem relDiffEntropy_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    relDiffEntropy volume (multivariateGaussian m S) =
      ((2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1) +
        Real.log S.det) : ℝ) : EReal) := by
  rw [← multivariateDiffEntropy_def, multivariateDiffEntropy_multivariateGaussian m hS]
  congr 1
  norm_cast
  ring

/-- Real-valued closed form for the Lebesgue differential entropy of a nondegenerate multivariate
Gaussian measure on `EuclideanSpace ℝ ι`. -/
theorem toReal_relDiffEntropy_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    (relDiffEntropy volume (multivariateGaussian m S)).toReal =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + Real.log S.det) := by
  rw [relDiffEntropy_multivariateGaussian m hS, EReal.toReal_coe]

/-- For every mean `m` and positive-definite covariance `S` on `EuclideanSpace ℝ ι`, the Boltzmann
integrand `x ↦ ρ(x) log ρ(x)` of `multivariateGaussian m S` with respect to Lebesgue measure is
integrable. -/
theorem integrable_rnDeriv_mul_log_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦ ((multivariateGaussian m S).rnDeriv volume x).toReal *
      Real.log ((multivariateGaussian m S).rnDeriv volume x).toReal) volume := by
  have hac := multivariateGaussian_absolutelyContinuous_volume m hS
  have hboltz : TauCeti.boltzmannEntropy volume (multivariateGaussian m S) =
      ((-(2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1) +
        Real.log S.det)) : ℝ) : EReal) := by
    simpa [relDiffEntropy_def] using congrArg Neg.neg (relDiffEntropy_multivariateGaussian m hS)
  exact (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac).mpr
    (by rw [hboltz]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)

/-- Every multivariate Gaussian measure whose covariance parameter `S` is not positive definite is
singular with respect to Lebesgue measure and therefore has differential entropy `⊥`. -/
theorem relDiffEntropy_multivariateGaussian_of_not_posDef (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : ¬ S.PosDef) :
    relDiffEntropy volume (multivariateGaussian m S) = ⊥ :=
  multivariateDiffEntropy_def (ι := ι) _ ▸
    multivariateDiffEntropy_multivariateGaussian_of_not_posDef m hS

/-- **Unconditional mean invariance of multivariate Gaussian differential entropy**: for every
matrix parameter `S : Matrix ι ι ℝ` (whether positive definite, degenerate, or non-semidefinite)
and all centers `m₁, m₂`, `multivariateGaussian m₁ S` and `multivariateGaussian m₂ S` have identical
differential entropy. -/
theorem relDiffEntropy_multivariateGaussian_mean_eq (m₁ m₂ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    relDiffEntropy volume (multivariateGaussian m₁ S) =
      relDiffEntropy volume (multivariateGaussian m₂ S) := by
  by_cases hS : S.PosDef
  · rw [relDiffEntropy_multivariateGaussian m₁ hS, relDiffEntropy_multivariateGaussian m₂ hS]
  · rw [relDiffEntropy_multivariateGaussian_of_not_posDef m₁ hS,
      relDiffEntropy_multivariateGaussian_of_not_posDef m₂ hS]

/-- Closed-form differential entropy of an isotropic multivariate Gaussian measure
`multivariateGaussian m (v • 1)` (`0 < v`) in `EReal`. -/
theorem relDiffEntropy_multivariateGaussian_smul_one (m : EuclideanSpace ℝ ι) {v : ℝ}
    (hv : 0 < v) :
    relDiffEntropy volume (multivariateGaussian m (v • (1 : Matrix ι ι ℝ))) =
      ((2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v)) : ℝ) : EReal) := by
  rw [relDiffEntropy_multivariateGaussian m (posDef_smul_one hv), Matrix.det_smul, Matrix.det_one,
    mul_one, Real.log_pow, Real.log_mul (by positivity) hv.ne']
  congr 1
  ring

/-- Real-valued closed-form differential entropy of an isotropic multivariate Gaussian measure
`multivariateGaussian m (v • 1)` (`0 < v`). -/
theorem toReal_relDiffEntropy_multivariateGaussian_smul_one (m : EuclideanSpace ℝ ι) {v : ℝ}
    (hv : 0 < v) :
    (relDiffEntropy volume (multivariateGaussian m (v • (1 : Matrix ι ι ℝ)))).toReal =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v)) := by
  rw [relDiffEntropy_multivariateGaussian_smul_one m hv, EReal.toReal_coe]

/-- Closed-form differential entropy of a unit-covariance multivariate Gaussian measure
`multivariateGaussian m 1` in `EReal`. -/
theorem relDiffEntropy_multivariateGaussian_one (m : EuclideanSpace ℝ ι) :
    relDiffEntropy volume (multivariateGaussian m (1 : Matrix ι ι ℝ)) =
      ((2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1)) : ℝ) : EReal) := by
  simpa [one_smul, mul_one] using relDiffEntropy_multivariateGaussian_smul_one m zero_lt_one

/-- Real-valued closed-form differential entropy of a unit-covariance multivariate Gaussian measure
`multivariateGaussian m 1`. -/
theorem toReal_relDiffEntropy_multivariateGaussian_one (m : EuclideanSpace ℝ ι) :
    (relDiffEntropy volume (multivariateGaussian m (1 : Matrix ι ι ℝ))).toReal =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1)) := by
  rw [relDiffEntropy_multivariateGaussian_one m, EReal.toReal_coe]

end GaussianDifferentialEntropy

section DiracDifferentialEntropy

/-- On a positive-dimensional Euclidean space `EuclideanSpace ℝ ι` (`[Nonempty ι]`), every Dirac
point mass `Measure.dirac m` has Lebesgue differential entropy `⊥`. -/
@[simp, grind =]
theorem relDiffEntropy_volume_dirac_euclideanSpace {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : EuclideanSpace ℝ ι) :
    relDiffEntropy volume (Measure.dirac m) = ⊥ :=
  multivariateDiffEntropy_def (ι := ι) _ ▸ multivariateDiffEntropy_dirac m

end DiracDifferentialEntropy

/-! ### 2. Conditional Differential Entropy of Markov Kernels -/

section CondDiffEntropy

/-- The real-valued **conditional differential entropy** of a transition kernel `κ : Kernel X Y`
under an input measure `μ` on `X` relative to a reference measure `m` on `Y`, defined as
`∫ x, (relDiffEntropy m (κ x)).toReal ∂μ`. -/
@[expose]
noncomputable def condDiffEntropyReal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure Y) (μ : Measure X) (κ : Kernel X Y) : ℝ :=
  ∫ x, (relDiffEntropy m (κ x)).toReal ∂μ

/-- Definitional unfolding of `condDiffEntropyReal`. -/
theorem condDiffEntropyReal_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure Y) (μ : Measure X) (κ : Kernel X Y) :
    condDiffEntropyReal m μ κ = ∫ x, (relDiffEntropy m (κ x)).toReal ∂μ :=
  rfl

/-- Conditional differential entropy vanishes under the zero input measure. -/
@[simp, grind =]
theorem condDiffEntropyReal_zero_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure Y) (κ : Kernel X Y) :
    condDiffEntropyReal m (0 : Measure X) κ = 0 := by
  simp [condDiffEntropyReal_def]

/-- Conditional differential entropy vanishes for the zero kernel. -/
@[simp, grind =]
theorem condDiffEntropyReal_zero_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure Y) (μ : Measure X) :
    condDiffEntropyReal m μ (0 : Kernel X Y) = 0 := by
  simp [condDiffEntropyReal_def]

/-- Under a Dirac input `Measure.dirac x` on a measurable singleton space `X`,
`condDiffEntropyReal` evaluates to the fiber differential entropy `(relDiffEntropy m (κ x)).toReal`.
-/
@[simp, grind =]
theorem condDiffEntropyReal_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (m : Measure Y) (x : X) (κ : Kernel X Y) :
    condDiffEntropyReal m (Measure.dirac x) κ = (relDiffEntropy m (κ x)).toReal := by
  simp [condDiffEntropyReal_def]

/-- If every fiber `κ x` has the same real-valued differential entropy `c`, then
`condDiffEntropyReal m μ κ = c` under any probability measure `μ`. -/
theorem condDiffEntropyReal_of_forall_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure Y} {μ : Measure X} [IsProbabilityMeasure μ] {κ : Kernel X Y} {c : ℝ}
    (h : ∀ x, (relDiffEntropy m (κ x)).toReal = c) :
    condDiffEntropyReal m μ κ = c := by
  simp [condDiffEntropyReal_def, h]

/-- Conditional differential entropy of a constant kernel `Kernel.const X ν` under a probability
measure `μ` equals `(relDiffEntropy m ν).toReal`. -/
@[simp, grind =]
theorem condDiffEntropyReal_const {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure Y) (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) :
    condDiffEntropyReal m μ (Kernel.const X ν) = (relDiffEntropy m ν).toReal :=
  condDiffEntropyReal_of_forall_eq fun _ ↦ rfl

end CondDiffEntropy

section GaussianMeanKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constant-covariance multivariate Gaussian transition kernel mapping `x : X` to
`multivariateGaussian (f x) S` on `EuclideanSpace ℝ ι` for a measurable mean map `f`. -/
@[expose] noncomputable def gaussianMeanKernel {X : Type*} [MeasurableSpace X]
    (f : X → EuclideanSpace ℝ ι) (hf : Measurable f) (S : Matrix ι ι ℝ) :
    Kernel X (EuclideanSpace ℝ ι) where
  toFun x := multivariateGaussian (f x) S
  measurable' := measurable_multivariateGaussian.comp (hf.prodMk measurable_const)

/-- Definitional evaluation of `gaussianMeanKernel`. -/
theorem gaussianMeanKernel_def {X : Type*} [MeasurableSpace X]
    (f : X → EuclideanSpace ℝ ι) (hf : Measurable f) (S : Matrix ι ι ℝ) (x : X) :
    gaussianMeanKernel f hf S x = multivariateGaussian (f x) S :=
  rfl

/-- Applying `gaussianMeanKernel f hf S` at `x` yields `multivariateGaussian (f x) S`. -/
@[simp, grind =]
theorem gaussianMeanKernel_apply {X : Type*} [MeasurableSpace X]
    (f : X → EuclideanSpace ℝ ι) (hf : Measurable f) (S : Matrix ι ι ℝ) (x : X) :
    gaussianMeanKernel f hf S x = multivariateGaussian (f x) S :=
  rfl

/-- `gaussianMeanKernel f hf S` is a Markov kernel for every measurable `f` and matrix `S`. -/
instance instIsMarkovKernelGaussianMeanKernel {X : Type*} [MeasurableSpace X]
    (f : X → EuclideanSpace ℝ ι) (hf : Measurable f) (S : Matrix ι ι ℝ) :
    IsMarkovKernel (gaussianMeanKernel f hf S) :=
  ⟨fun x ↦ by rw [gaussianMeanKernel_apply]; infer_instance⟩

/-- Under any input probability measure `μ`, the conditional differential entropy of
`gaussianMeanKernel f hf S` (`S.PosDef`) equals the constant Gaussian fiber entropy
`2⁻¹ * (Fintype.card ι * log (2πe) + log S.det)`. -/
theorem condDiffEntropyReal_gaussianMeanKernel {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → EuclideanSpace ℝ ι} (hf : Measurable f)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    condDiffEntropyReal volume μ (gaussianMeanKernel f hf S) =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + Real.log S.det) :=
  condDiffEntropyReal_of_forall_eq fun x ↦ by
    rw [gaussianMeanKernel_apply, toReal_relDiffEntropy_multivariateGaussian (f x) hS]

/-- Isotropic covariance specialization of `condDiffEntropyReal_gaussianMeanKernel` for
`v • (1 : Matrix ι ι ℝ)` (`0 < v`). -/
theorem condDiffEntropyReal_gaussianMeanKernel_smul_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → EuclideanSpace ℝ ι} (hf : Measurable f)
    {v : ℝ} (hv : 0 < v) :
    condDiffEntropyReal volume μ (gaussianMeanKernel f hf (v • (1 : Matrix ι ι ℝ))) =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v)) :=
  condDiffEntropyReal_of_forall_eq fun x ↦ by
    rw [gaussianMeanKernel_apply, toReal_relDiffEntropy_multivariateGaussian_smul_one (f x) hv]

/-- Unit-covariance specialization of `condDiffEntropyReal_gaussianMeanKernel` for `1`. -/
theorem condDiffEntropyReal_gaussianMeanKernel_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → EuclideanSpace ℝ ι} (hf : Measurable f) :
    condDiffEntropyReal volume μ (gaussianMeanKernel f hf (1 : Matrix ι ι ℝ)) =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1)) := by
  simpa [one_smul, mul_one] using condDiffEntropyReal_gaussianMeanKernel_smul_one (μ := μ) hf
    zero_lt_one

end GaussianMeanKernel

/-! ### 3. Mutual-Information Bridge and Symmetric Disintegration -/

section MutualInfoBridge

private lemma inner_one_toEuclideanLin_eq_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : EuclideanSpace ℝ ι) :
    ⟪y, (1 : Matrix ι ι ℝ).toEuclideanLin y⟫ = ‖y‖ ^ 2 := by
  have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin y = y := by
    ext i
    simp
  rw [h1, real_inner_self_eq_norm_sq]

private lemma integral_norm_sq_eq_trace_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) :
    ∫ y, ‖y‖ ^ 2 ∂Q =
      ((1 : Matrix ι ι ℝ)⁻¹ * TauCeti.covMatrix Q).trace +
        ⟪(∫ y, y ∂Q) - 0, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin ((∫ y, y ∂Q) - 0)⟫ := by
  have hfun : (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) =
      fun y ↦ ⟪y - 0, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (y - 0)⟫ := funext fun y ↦ by
    rw [sub_zero, inv_one, inner_one_toEuclideanLin_eq_norm_sq]
  rw [hfun, integral_inner_toEuclideanLin_sub_eq_trace_add hQ Matrix.PosDef.one.inv.isHermitian 0]

/-- **Standard-Gaussian relative-entropy / differential-entropy identity**: for any
square-integrable Borel probability measure `Q` on `EuclideanSpace ℝ ι`, `relDiffEntropy volume Q ≠
⊥` holds iff `klDiv Q (multivariateGaussian 0 1) ≠ ∞`, and when either holds,
`(klDiv Q (multivariateGaussian 0 1)).toReal` equals
`2⁻¹ * (Fintype.card ι * log (2π) + ∫ y, ‖y‖ ^ 2 ∂Q) - (relDiffEntropy volume Q).toReal`. -/
theorem toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q]
    (hQ : MemLp id 2 Q) :
    (relDiffEntropy volume Q ≠ ⊥ ↔
        klDiv Q (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) ≠ ∞) ∧
      (relDiffEntropy volume Q ≠ ⊥ →
        (klDiv Q (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).toReal =
          2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + ∫ y, ‖y‖ ^ 2 ∂Q) -
            (relDiffEntropy volume Q).toReal) := by
  have hbridge := relDiffEntropy_eq_sub_klDiv_multivariateGaussian hQ 0
    (Matrix.PosDef.one (n := ι))
  rw [Matrix.det_one, Real.log_one, add_zero, add_assoc, ← integral_norm_sq_eq_trace_add hQ]
    at hbridge
  set C := 2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + ∫ y, ‖y‖ ^ 2 ∂Q)
  set D := klDiv Q (multivariateGaussian 0 (1 : Matrix ι ι ℝ))
  have hiff : relDiffEntropy volume Q ≠ ⊥ ↔ D ≠ ∞ := by
    rw [hbridge]
    refine ⟨fun hne hD ↦ hne ?_, fun hD ↦ ?_⟩
    · rw [hD, EReal.coe_ennreal_top, EReal.sub_top]
    · rw [← EReal.coe_ennreal_toReal hD, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  refine ⟨hiff, fun hne ↦ ?_⟩
  have hD := hiff.mp hne
  rw [hbridge, ← EReal.coe_ennreal_toReal hD, ← EReal.coe_sub, EReal.toReal_coe]
  ring

/-- Under `MemLp id 2 (κ ∘ₘ μ)`, `∀ᵐ x ∂μ, relDiffEntropy volume (κ x) ≠ ⊥`, and `L¹(μ)`
integrability of `x ↦ (relDiffEntropy volume (κ x)).toReal`, the joint mutual information
`mutualInfo (μ ⊗ₘ κ)` is finite and the marginal differential entropy
`relDiffEntropy volume (κ ∘ₘ μ)` is neither `⊥` nor `⊤`. -/
theorem mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot {ι : Type*} [Fintype ι]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : Kernel X (EuclideanSpace ℝ ι)} [IsMarkovKernel κ]
    (h2 : MemLp id 2 (κ ∘ₘ μ))
    (hae : ∀ᵐ x ∂μ, relDiffEntropy volume (κ x) ≠ ⊥)
    (hint : Integrable (fun x ↦ (relDiffEntropy volume (κ x)).toReal) μ) :
    mutualInfo (μ ⊗ₘ κ) ≠ ∞ ∧ relDiffEntropy volume (κ ∘ₘ μ) ≠ ⊥ ∧
      relDiffEntropy volume (κ ∘ₘ μ) ≠ ⊤ := by
  classical
  let N₂ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  have hnorm_comp : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (κ ∘ₘ μ) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp h2
  have hae_norm : ∀ᵐ x ∂μ, Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (κ x) :=
    Measure.ae_integrable_of_integrable_comp hnorm_comp
  have hint_norm : Integrable (fun x ↦ ∫ y, ‖y‖ ^ 2 ∂κ x) μ := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp hnorm_comp
  have hae_memLp : ∀ᵐ x ∂μ, MemLp id 2 (κ x) :=
    hae_norm.mono fun x hx ↦ (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hx
  have hae_kl : ∀ᵐ x ∂μ, klDiv (κ x) N₂ ≠ ∞ ∧
      (klDiv (κ x) N₂).toReal =
        2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + ∫ y, ‖y‖ ^ 2 ∂κ x) -
          (relDiffEntropy volume (κ x)).toReal := by
    filter_upwards [hae_memLp, hae] with x hx_mem hx_ne
    have hbr := toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy hx_mem
    exact ⟨hbr.1.mp hx_ne, hbr.2 hx_ne⟩
  have hint_kl : Integrable (fun x ↦ (klDiv (κ x) N₂).toReal) μ :=
    ((((integrable_const _).add hint_norm).const_mul 2⁻¹).sub hint).congr
      (hae_kl.mono fun _ hx ↦ hx.2.symm)
  have hlint_eq : ∫⁻ x, klDiv (κ x) N₂ ∂μ =
      ENNReal.ofReal (∫ x, (klDiv (κ x) N₂).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_kl (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hae_kl.mono fun _ hx ↦ (ENNReal.ofReal_toReal hx.1).symm)
  have hgolden : mutualInfo (μ ⊗ₘ κ) + klDiv (κ ∘ₘ μ) N₂ = ∫⁻ x, klDiv (κ x) N₂ ∂μ := by
    have hg := klDiv_fst_prod_eq_mutualInfo_add (μ ⊗ₘ κ) N₂
    rw [Measure.fst_compProd, Measure.snd_compProd, ← Measure.compProd_const,
      TauCeti.klDiv_compProd_right] at hg
    simpa only [Kernel.const_apply] using hg.symm
  have hsum_ne : mutualInfo (μ ⊗ₘ κ) + klDiv (κ ∘ₘ μ) N₂ ≠ ∞ := by
    rw [hgolden, hlint_eq]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hmi_ne, hkl_ne⟩ := ENNReal.add_ne_top.mp hsum_ne
  exact ⟨hmi_ne,
    (toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy h2).1.mpr hkl_ne,
    relDiffEntropy_ne_top_of_memLp_two h2⟩

/-- **Mutual-information / conditional-differential-entropy bridge**: for any input probability
measure `μ` on an arbitrary measurable space `X` and any Markov kernel `κ : Kernel X
(EuclideanSpace ℝ ι)` with `MemLp id 2 (κ ∘ₘ μ)`, `∀ᵐ x ∂μ, relDiffEntropy volume (κ x) ≠ ⊥`, and
`Integrable (fun x ↦ (relDiffEntropy volume (κ x)).toReal) μ`,
`(mutualInfo (μ ⊗ₘ κ)).toReal` equals `(relDiffEntropy volume (κ ∘ₘ μ)).toReal -
condDiffEntropyReal volume μ κ`. -/
theorem toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal {ι : Type*} [Fintype ι]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : Kernel X (EuclideanSpace ℝ ι)} [IsMarkovKernel κ]
    (h2 : MemLp id 2 (κ ∘ₘ μ))
    (hae : ∀ᵐ x ∂μ, relDiffEntropy volume (κ x) ≠ ⊥)
    (hint : Integrable (fun x ↦ (relDiffEntropy volume (κ x)).toReal) μ) :
    (mutualInfo (μ ⊗ₘ κ)).toReal =
      (relDiffEntropy volume (κ ∘ₘ μ)).toReal - condDiffEntropyReal volume μ κ := by
  classical
  let N₂ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  obtain ⟨hmi_ne, hent_ne_bot, _⟩ :=
    mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot h2 hae hint
  have hbr_marg := toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy h2
  have hkl_marg_ne : klDiv (κ ∘ₘ μ) N₂ ≠ ∞ := hbr_marg.1.mp hent_ne_bot
  have hnorm_comp : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (κ ∘ₘ μ) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp h2
  have hae_norm : ∀ᵐ x ∂μ, Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (κ x) :=
    Measure.ae_integrable_of_integrable_comp hnorm_comp
  have hint_norm : Integrable (fun x ↦ ∫ y, ‖y‖ ^ 2 ∂κ x) μ := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp hnorm_comp
  have hfubini_norm : ∫ x, (∫ y, ‖y‖ ^ 2 ∂κ x) ∂μ = ∫ y, ‖y‖ ^ 2 ∂(κ ∘ₘ μ) := by
    have hcompProd_int : Integrable (fun p : X × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2) (μ ⊗ₘ κ) :=
      (Measure.integrable_compProd_snd_iff hnorm_comp.aestronglyMeasurable).mpr hnorm_comp
    rw [← Measure.integral_compProd hcompProd_int, ← Measure.snd_compProd, Measure.snd,
      integral_map measurable_snd.aemeasurable
        (by rw [← Measure.snd, Measure.snd_compProd]; exact hnorm_comp.aestronglyMeasurable)]
  have hae_memLp : ∀ᵐ x ∂μ, MemLp id 2 (κ x) :=
    hae_norm.mono fun x hx ↦ (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hx
  have hae_kl : ∀ᵐ x ∂μ, klDiv (κ x) N₂ ≠ ∞ ∧
      (klDiv (κ x) N₂).toReal =
        2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + ∫ y, ‖y‖ ^ 2 ∂κ x) -
          (relDiffEntropy volume (κ x)).toReal := by
    filter_upwards [hae_memLp, hae] with x hx_mem hx_ne
    have hbr := toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy hx_mem
    exact ⟨hbr.1.mp hx_ne, hbr.2 hx_ne⟩
  have hint_c_norm : Integrable (fun x ↦
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + ∫ y, ‖y‖ ^ 2 ∂κ x)) μ :=
    ((integrable_const _).add hint_norm).const_mul 2⁻¹
  have hint_kl : Integrable (fun x ↦ (klDiv (κ x) N₂).toReal) μ :=
    (hint_c_norm.sub hint).congr (hae_kl.mono fun _ hx ↦ hx.2.symm)
  have hlint_eq : ∫⁻ x, klDiv (κ x) N₂ ∂μ =
      ENNReal.ofReal (∫ x, (klDiv (κ x) N₂).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_kl (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hae_kl.mono fun _ hx ↦ (ENNReal.ofReal_toReal hx.1).symm)
  have hgolden : mutualInfo (μ ⊗ₘ κ) + klDiv (κ ∘ₘ μ) N₂ = ∫⁻ x, klDiv (κ x) N₂ ∂μ := by
    have hg := klDiv_fst_prod_eq_mutualInfo_add (μ ⊗ₘ κ) N₂
    rw [Measure.fst_compProd, Measure.snd_compProd, ← Measure.compProd_const,
      TauCeti.klDiv_compProd_right] at hg
    simpa only [Kernel.const_apply] using hg.symm
  have htoReal_sum : (mutualInfo (μ ⊗ₘ κ)).toReal + (klDiv (κ ∘ₘ μ) N₂).toReal =
      ∫ x, (klDiv (κ x) N₂).toReal ∂μ := by
    have hnn : 0 ≤ ∫ x, (klDiv (κ x) N₂).toReal ∂μ :=
      integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    rw [← ENNReal.toReal_add hmi_ne hkl_marg_ne, hgolden, hlint_eq, ENNReal.toReal_ofReal hnn]
  have hint_kl_eval : ∫ x, (klDiv (κ x) N₂).toReal ∂μ =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + ∫ y, ‖y‖ ^ 2 ∂(κ ∘ₘ μ)) -
        condDiffEntropyReal volume μ κ := by
    rw [integral_congr_ae (hae_kl.mono fun _ hx ↦ hx.2), integral_sub hint_c_norm hint,
      integral_const_mul, integral_add (integrable_const _) hint_norm,
      integral_const, probReal_univ, one_smul, hfubini_norm, condDiffEntropyReal_def]
  rw [hbr_marg.2 hent_ne_bot, hint_kl_eval] at htoReal_sum
  linarith

/-- Pushing a square-integrable input measure `μ` (`MemLp f 2 μ`) through `gaussianMeanKernel f hf
S` yields a square-integrable output measure (`MemLp id 2 (gaussianMeanKernel f hf S ∘ₘ μ)`). -/
theorem memLp_id_two_comp_gaussianMeanKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → EuclideanSpace ℝ ι} (hf : Measurable f) (hf2 : MemLp f 2 μ)
    (S : Matrix ι ι ℝ) :
    MemLp id 2 (gaussianMeanKernel f hf S ∘ₘ μ) := by
  let κ := gaussianMeanKernel f hf S
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  refine (Measure.integrable_comp_iff
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2).aestronglyMeasurable).mpr ?_
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · rw [gaussianMeanKernel_apply]
    simpa only [id_eq] using
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
        (IsGaussian.memLp_two_id (μ := multivariateGaussian (f x) S))
  · let c₀ : ℝ := ∫ z : EuclideanSpace ℝ ι, ‖z‖ ^ 2 ∂multivariateGaussian 0 S
    have hshift : ∀ x : X,
        (∫ y : EuclideanSpace ℝ ι, ‖y - f x‖ ^ 2 ∂multivariateGaussian (f x) S) = c₀ := by
      intro x
      have hmap : (multivariateGaussian (f x) S).map (fun y ↦ y - f x) =
          multivariateGaussian 0 S := by
        rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1; funext z; simp
      have hsub_meas : AEMeasurable (fun y : EuclideanSpace ℝ ι ↦ y - f x)
          (multivariateGaussian (f x) S) := (measurable_id.sub measurable_const).aemeasurable
      have hint_z : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2)
          ((multivariateGaussian (f x) S).map (fun y ↦ y - f x)) := by fun_prop
      simpa [hmap] using (integral_map hsub_meas hint_z).symm
    have hbound : ∀ x : X, ∫ y, ‖‖y‖ ^ 2‖ ∂κ x ≤ 2 * c₀ + 2 * ‖f x‖ ^ 2 := by
      intro x
      rw [gaussianMeanKernel_apply]
      have hpt : ∀ y : EuclideanSpace ℝ ι, ‖‖y‖ ^ 2‖ ≤ 2 * ‖y - f x‖ ^ 2 + 2 * ‖f x‖ ^ 2 := by
        intro y
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖y‖ ≤ ‖y - f x‖ + ‖f x‖ := by
          simpa using norm_add_le (y - f x) (f x)
        nlinarith [sq_nonneg (‖y - f x‖ - ‖f x‖), norm_nonneg y,
          norm_nonneg (y - f x), norm_nonneg (f x)]
      have hint_sub : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - f x‖ ^ 2)
          (multivariateGaussian (f x) S) := by
        simpa only [id_eq, Pi.sub_apply] using ((IsGaussian.memLp_two_id
          (μ := multivariateGaussian (f x) S)).sub (memLp_const (f x))).integrable_norm_pow
          (by norm_num)
      have hint_y : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖‖y‖ ^ 2‖)
          (multivariateGaussian (f x) S) := by
        simpa only [id_eq] using ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
          (IsGaussian.memLp_two_id (μ := multivariateGaussian (f x) S))).norm
      calc ∫ y, ‖‖y‖ ^ 2‖ ∂multivariateGaussian (f x) S
          ≤ ∫ y, (2 * ‖y - f x‖ ^ 2 + 2 * ‖f x‖ ^ 2) ∂multivariateGaussian (f x) S :=
            integral_mono hint_y ((hint_sub.const_mul 2).add (integrable_const _)) hpt
        _ = 2 * c₀ + 2 * ‖f x‖ ^ 2 := by
            rw [integral_add (hint_sub.const_mul 2) (integrable_const _), integral_const_mul,
              hshift x, integral_const, probReal_univ, one_smul]
    have hsm_int : StronglyMeasurable (fun x : X ↦ ∫ y, ‖‖y‖ ^ 2‖ ∂κ x) :=
      (by fun_prop : StronglyMeasurable fun p : X × EuclideanSpace ℝ ι ↦
        ‖‖p.2‖ ^ 2‖).integral_kernel_prod_right
    have hf_int : Integrable (fun x : X ↦ ‖f x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf2
    refine ((integrable_const (2 * c₀)).add (hf_int.const_mul 2)).mono'
      hsm_int.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ ∫ y, ‖‖y‖ ^ 2‖ ∂κ x := integral_nonneg fun _ ↦ norm_nonneg _
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg hnn]
    exact hbound x

/-- **Mutual-information bridge for constant-covariance Gaussian kernels**: for any input
probability measure `μ` on `X`, any square-integrable measurable mean map `f : X → EuclideanSpace ℝ
ι`, and any positive-definite covariance `S`,
`(mutualInfo (μ ⊗ₘ gaussianMeanKernel f hf S)).toReal` equals `(relDiffEntropy volume
(gaussianMeanKernel f hf S ∘ₘ μ)).toReal - condDiffEntropyReal volume μ (gaussianMeanKernel f hf
S)`. -/
theorem toReal_mutualInfo_compProd_gaussianMeanKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → EuclideanSpace ℝ ι} (hf : Measurable f) (hf2 : MemLp f 2 μ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (mutualInfo (μ ⊗ₘ gaussianMeanKernel f hf S)).toReal =
      (relDiffEntropy volume (gaussianMeanKernel f hf S ∘ₘ μ)).toReal -
        condDiffEntropyReal volume μ (gaussianMeanKernel f hf S) := by
  refine toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal
    (memLp_id_two_comp_gaussianMeanKernel hf hf2 S) (ae_of_all _ fun x ↦ ?_) ?_
  · rw [gaussianMeanKernel_apply, relDiffEntropy_multivariateGaussian (f x) hS]
    exact EReal.coe_ne_bot _
  · have hconst : (fun x : X ↦ (relDiffEntropy volume (gaussianMeanKernel f hf S x)).toReal) =
        fun _ ↦ 2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1) +
          Real.log S.det) := funext fun x ↦ by
      rw [gaussianMeanKernel_apply, toReal_relDiffEntropy_multivariateGaussian (f x) hS]
    rw [hconst]
    exact integrable_const _

end MutualInfoBridge

section SymmetricDisintegration

/-- **Symmetric forward–backward conditional differential entropy identity**: if a joint law `ρ` on
`EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂` admits both `ρ = μ₁ ⊗ₘ κ₁₂` and
`ρ = (μ₂ ⊗ₘ κ₂₁).map Prod.swap` for square-integrable marginals `μ₁, μ₂` and Markov kernels
`κ₁₂, κ₂₁` with a.e. non-`⊥` integrable fiber entropies, then
`(relDiffEntropy volume μ₂).toReal - condDiffEntropyReal volume μ₁ κ₁₂ =
(relDiffEntropy volume μ₁).toReal - condDiffEntropyReal volume μ₂ κ₂₁`. -/
theorem sub_condDiffEntropyReal_eq_of_compProd_eq_map_swap {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] {ρ : Measure (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂)}
    {μ₁ : Measure (EuclideanSpace ℝ ι₁)} {μ₂ : Measure (EuclideanSpace ℝ ι₂)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h2₁ : MemLp id 2 μ₁) (h2₂ : MemLp id 2 μ₂)
    {κ₁₂ : Kernel (EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂)}
    {κ₂₁ : Kernel (EuclideanSpace ℝ ι₂) (EuclideanSpace ℝ ι₁)}
    [IsMarkovKernel κ₁₂] [IsMarkovKernel κ₂₁]
    (hae₁₂ : ∀ᵐ x ∂μ₁, relDiffEntropy volume (κ₁₂ x) ≠ ⊥)
    (hint₁₂ : Integrable (fun x ↦ (relDiffEntropy volume (κ₁₂ x)).toReal) μ₁)
    (hae₂₁ : ∀ᵐ y ∂μ₂, relDiffEntropy volume (κ₂₁ y) ≠ ⊥)
    (hint₂₁ : Integrable (fun y ↦ (relDiffEntropy volume (κ₂₁ y)).toReal) μ₂)
    (h₁₂ : ρ = μ₁ ⊗ₘ κ₁₂) (h₂₁ : ρ = (μ₂ ⊗ₘ κ₂₁).map Prod.swap) :
    (relDiffEntropy volume μ₂).toReal - condDiffEntropyReal volume μ₁ κ₁₂ =
      (relDiffEntropy volume μ₁).toReal - condDiffEntropyReal volume μ₂ κ₂₁ := by
  have hcomp₁₂ : κ₁₂ ∘ₘ μ₁ = μ₂ := by
    calc κ₁₂ ∘ₘ μ₁ = (μ₁ ⊗ₘ κ₁₂).snd := (Measure.snd_compProd μ₁ κ₁₂).symm
      _ = ((μ₂ ⊗ₘ κ₂₁).map Prod.swap).snd := by rw [← h₁₂, h₂₁]
      _ = (μ₂ ⊗ₘ κ₂₁).fst := Measure.snd_map_swap
      _ = μ₂ := Measure.fst_compProd μ₂ κ₂₁
  have hcomp₂₁ : κ₂₁ ∘ₘ μ₂ = μ₁ := by
    calc κ₂₁ ∘ₘ μ₂ = (μ₂ ⊗ₘ κ₂₁).snd := (Measure.snd_compProd μ₂ κ₂₁).symm
      _ = ((μ₂ ⊗ₘ κ₂₁).map Prod.swap).fst := Measure.fst_map_swap.symm
      _ = (μ₁ ⊗ₘ κ₁₂).fst := by rw [← h₂₁, h₁₂]
      _ = μ₁ := Measure.fst_compProd μ₁ κ₁₂
  have hmi₁₂ := toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal
    (hcomp₁₂.symm ▸ h2₂) hae₁₂ hint₁₂
  have hmi₂₁ := toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal
    (hcomp₂₁.symm ▸ h2₁) hae₂₁ hint₂₁
  have hmi_eq : mutualInfo (μ₁ ⊗ₘ κ₁₂) = mutualInfo (μ₂ ⊗ₘ κ₂₁) := by
    rw [← h₁₂, h₂₁, mutualInfo_swap]
  rw [hcomp₁₂] at hmi₁₂
  rw [hcomp₂₁] at hmi₂₁
  rw [← hmi₁₂, ← hmi₂₁, hmi_eq]

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Specialization of `sub_condDiffEntropyReal_eq_of_compProd_eq_map_swap` to constant-covariance
Gaussian transition kernels `gaussianMeanKernel f₁₂ hf₁₂ S₁₂` and
`gaussianMeanKernel f₂₁ hf₂₁ S₂₁` (`S₁₂.PosDef`, `S₂₁.PosDef`). -/
theorem sub_condDiffEntropyReal_gaussianMeanKernel_eq_of_compProd_eq_map_swap
    {ρ : Measure (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂)}
    {μ₁ : Measure (EuclideanSpace ℝ ι₁)} {μ₂ : Measure (EuclideanSpace ℝ ι₂)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h2₁ : MemLp id 2 μ₁) (h2₂ : MemLp id 2 μ₂)
    {f₁₂ : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} (hf₁₂ : Measurable f₁₂)
    {S₁₂ : Matrix ι₂ ι₂ ℝ} (hS₁₂ : S₁₂.PosDef)
    {f₂₁ : EuclideanSpace ℝ ι₂ → EuclideanSpace ℝ ι₁} (hf₂₁ : Measurable f₂₁)
    {S₂₁ : Matrix ι₁ ι₁ ℝ} (hS₂₁ : S₂₁.PosDef)
    (h₁₂ : ρ = μ₁ ⊗ₘ gaussianMeanKernel f₁₂ hf₁₂ S₁₂)
    (h₂₁ : ρ = (μ₂ ⊗ₘ gaussianMeanKernel f₂₁ hf₂₁ S₂₁).map Prod.swap) :
    (relDiffEntropy volume μ₂).toReal -
        condDiffEntropyReal volume μ₁ (gaussianMeanKernel f₁₂ hf₁₂ S₁₂) =
      (relDiffEntropy volume μ₁).toReal -
        condDiffEntropyReal volume μ₂ (gaussianMeanKernel f₂₁ hf₂₁ S₂₁) := by
  refine sub_condDiffEntropyReal_eq_of_compProd_eq_map_swap h2₁ h2₂
    (ae_of_all _ fun x ↦ ?_) ?_ (ae_of_all _ fun y ↦ ?_) ?_ h₁₂ h₂₁
  · rw [gaussianMeanKernel_apply, relDiffEntropy_multivariateGaussian (f₁₂ x) hS₁₂]
    exact EReal.coe_ne_bot _
  · have hconst : (fun x ↦
        (relDiffEntropy volume (gaussianMeanKernel f₁₂ hf₁₂ S₁₂ x)).toReal) =
        fun _ ↦ 2⁻¹ * ((Fintype.card ι₂ : ℝ) * Real.log (2 * Real.pi * Real.exp 1) +
          Real.log S₁₂.det) := funext fun x ↦ by
      rw [gaussianMeanKernel_apply, toReal_relDiffEntropy_multivariateGaussian (f₁₂ x) hS₁₂]
    rw [hconst]; exact integrable_const _
  · rw [gaussianMeanKernel_apply, relDiffEntropy_multivariateGaussian (f₂₁ y) hS₂₁]
    exact EReal.coe_ne_bot _
  · have hconst : (fun y ↦
        (relDiffEntropy volume (gaussianMeanKernel f₂₁ hf₂₁ S₂₁ y)).toReal) =
        fun _ ↦ 2⁻¹ * ((Fintype.card ι₁ : ℝ) * Real.log (2 * Real.pi * Real.exp 1) +
          Real.log S₂₁.det) := funext fun y ↦ by
      rw [gaussianMeanKernel_apply, toReal_relDiffEntropy_multivariateGaussian (f₂₁ y) hS₂₁]
    rw [hconst]; exact integrable_const _

/-- Symmetric forward–backward conditional differential entropy identity for multivariate Gaussian
marginals `multivariateGaussian m₁ S₁` and `multivariateGaussian m₂ S₂` coupled by nondegenerate
constant-covariance Gaussian transition kernels. -/
theorem sub_condDiffEntropyReal_multivariateGaussian_eq
    {ρ : Measure (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂)}
    {m₁ : EuclideanSpace ℝ ι₁} {S₁ : Matrix ι₁ ι₁ ℝ}
    {m₂ : EuclideanSpace ℝ ι₂} {S₂ : Matrix ι₂ ι₂ ℝ}
    {f₁₂ : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} (hf₁₂ : Measurable f₁₂)
    {S₁₂ : Matrix ι₂ ι₂ ℝ} (hS₁₂ : S₁₂.PosDef)
    {f₂₁ : EuclideanSpace ℝ ι₂ → EuclideanSpace ℝ ι₁} (hf₂₁ : Measurable f₂₁)
    {S₂₁ : Matrix ι₁ ι₁ ℝ} (hS₂₁ : S₂₁.PosDef)
    (h₁₂ : ρ = multivariateGaussian m₁ S₁ ⊗ₘ gaussianMeanKernel f₁₂ hf₁₂ S₁₂)
    (h₂₁ : ρ = (multivariateGaussian m₂ S₂ ⊗ₘ gaussianMeanKernel f₂₁ hf₂₁ S₂₁).map Prod.swap) :
    (relDiffEntropy volume (multivariateGaussian m₂ S₂)).toReal -
        condDiffEntropyReal volume (multivariateGaussian m₁ S₁) (gaussianMeanKernel f₁₂ hf₁₂ S₁₂) =
      (relDiffEntropy volume (multivariateGaussian m₁ S₁)).toReal -
        condDiffEntropyReal volume (multivariateGaussian m₂ S₂) (gaussianMeanKernel f₂₁ hf₂₁ S₂₁) :=
  sub_condDiffEntropyReal_gaussianMeanKernel_eq_of_compProd_eq_map_swap
    IsGaussian.memLp_two_id IsGaussian.memLp_two_id hf₁₂ hS₁₂ hf₂₁ hS₂₁ h₁₂ h₂₁

/-- Closed-form log-determinant symmetry for a joint law `ρ` on `EuclideanSpace ℝ ι₁ ×
EuclideanSpace ℝ ι₂` with nondegenerate Gaussian marginals `S₁.PosDef`, `S₂.PosDef` and
nondegenerate constant-covariance forward/backward Gaussian transition kernels `S₁₂.PosDef`,
`S₂₁.PosDef`: `log (S₂.det / S₁₂.det) = log (S₁.det / S₂₁.det)`. -/
theorem log_det_div_eq_of_multivariateGaussian_compProd_eq_map_swap
    {ρ : Measure (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂)}
    {m₁ : EuclideanSpace ℝ ι₁} {S₁ : Matrix ι₁ ι₁ ℝ} (hS₁ : S₁.PosDef)
    {m₂ : EuclideanSpace ℝ ι₂} {S₂ : Matrix ι₂ ι₂ ℝ} (hS₂ : S₂.PosDef)
    {f₁₂ : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} (hf₁₂ : Measurable f₁₂)
    {S₁₂ : Matrix ι₂ ι₂ ℝ} (hS₁₂ : S₁₂.PosDef)
    {f₂₁ : EuclideanSpace ℝ ι₂ → EuclideanSpace ℝ ι₁} (hf₂₁ : Measurable f₂₁)
    {S₂₁ : Matrix ι₁ ι₁ ℝ} (hS₂₁ : S₂₁.PosDef)
    (h₁₂ : ρ = multivariateGaussian m₁ S₁ ⊗ₘ gaussianMeanKernel f₁₂ hf₁₂ S₁₂)
    (h₂₁ : ρ = (multivariateGaussian m₂ S₂ ⊗ₘ gaussianMeanKernel f₂₁ hf₂₁ S₂₁).map Prod.swap) :
    Real.log (S₂.det / S₁₂.det) = Real.log (S₁.det / S₂₁.det) := by
  have heq := sub_condDiffEntropyReal_multivariateGaussian_eq hf₁₂ hS₁₂ hf₂₁ hS₂₁ h₁₂ h₂₁
  rw [toReal_relDiffEntropy_multivariateGaussian m₂ hS₂,
    toReal_relDiffEntropy_multivariateGaussian m₁ hS₁,
    condDiffEntropyReal_gaussianMeanKernel (μ := multivariateGaussian m₁ S₁) hf₁₂ hS₁₂,
    condDiffEntropyReal_gaussianMeanKernel (μ := multivariateGaussian m₂ S₂) hf₂₁ hS₂₁] at heq
  rw [Real.log_div hS₂.det_pos.ne' hS₁₂.det_pos.ne',
    Real.log_div hS₁.det_pos.ne' hS₂₁.det_pos.ne']
  linarith

end SymmetricDisintegration

end InformationTheory
