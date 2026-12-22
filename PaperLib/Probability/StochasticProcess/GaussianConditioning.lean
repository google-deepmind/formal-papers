module

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Continuous-Index Gaussian Process Conditioning

This module constructs conditional Gaussian processes over an arbitrary index set `T` conditioned
on finitely many real-valued observations indexed by `κ` using generalized (pseudoinverse) Schur
complements, Kolmogorov projective limits, and `EuclideanSpace.gaussianCondKernel`:

1. **Augmented Block Kernels and Conditioning Formulas**: `ProbabilityTheory.augmentedBlockKernel`
   assembles a prior kernel `k`, cross-covariance `c`, and observed matrix `S` into a kernel on
   `T ⊕ κ`; `ProbabilityTheory.condMeanFun` and `ProbabilityTheory.condCovarianceKernel` give the
   Moore–Penrose conditional mean and generalized Schur-complement covariance kernel, with
   ordinary-inverse specializations when `S.PosDef`.
2. **Block Matrix Bridge and Kernel Positivity**: on every finite `I : Finset T`, the `(I ⊕ κ)`
   block matrix of `augmentedBlockKernel k c S` matches `Matrix.gaussianCondCov` and
   `EuclideanSpace.gaussianCondMean`, proving
   `ProbabilityTheory.isCovarianceKernel_condCovarianceKernel` via
   `Matrix.PosSemidef.gaussianCondCov`.
3. **Projective-Limit Realization and Disintegration**: `ProbabilityTheory.condProcessLaw` and the
   Markov kernel `ProbabilityTheory.condProcessKernel` realize the conditional process law on
   `T → ℝ`, identify finite-dimensional marginals with `EuclideanSpace.gaussianCondKernel`,
   establish joint positivity
   `ProbabilityTheory.isCovarianceKernel_augmentedBlockKernel_of_isGaussianProcess` for finite
   linear functionals of any `IsGaussianProcess`, and prove both finite-dimensional `condDistrib`
   formulas and path-space `Measure.compProd` disintegration.
4. **Brownian Bridge and Sharpness Witnesses**: pulling back `isCovarianceKernel_min` yields
   positivity of the Brownian-bridge / 1D Dirichlet Green's kernel on `ℝ≥0` and `Set.Icc 0 1`,
   alongside positive and negative witnesses.

## Main declarations

* `ProbabilityTheory.augmentedBlockKernel`, `ProbabilityTheory.augmentedBlockKernel_def`,
  `ProbabilityTheory.augmentedBlockKernel_inl_inl`,
  `ProbabilityTheory.augmentedBlockKernel_inl_inr`,
  `ProbabilityTheory.augmentedBlockKernel_inr_inl`,
  `ProbabilityTheory.augmentedBlockKernel_inr_inr`.
* `ProbabilityTheory.condMeanFun`, `ProbabilityTheory.condMeanFun_def`,
  `ProbabilityTheory.condMeanFun_apply`, `ProbabilityTheory.condMeanFun_of_posDef`,
  `ProbabilityTheory.condCovarianceKernel`, `ProbabilityTheory.condCovarianceKernel_def`,
  `ProbabilityTheory.condCovarianceKernel_apply`,
  `ProbabilityTheory.condCovarianceKernel_of_posDef`.
* `ProbabilityTheory.posSemidef_augmentedBlockKernel`,
  `ProbabilityTheory.gaussianCondCov_augmentedBlockKernel`,
  `ProbabilityTheory.gaussianCondMean_augmentedBlockKernel`,
  `ProbabilityTheory.isCovarianceKernel_condCovarianceKernel`.
* `ProbabilityTheory.condProcessLaw`, `ProbabilityTheory.condProcessLaw_def`,
  `ProbabilityTheory.isGaussianProcess_eval_condProcessLaw`,
  `ProbabilityTheory.integral_eval_condProcessLaw`,
  `ProbabilityTheory.covariance_eval_condProcessLaw`,
  `ProbabilityTheory.variance_eval_condProcessLaw`,
  `ProbabilityTheory.map_restrict_condProcessLaw_eq_gaussianCondKernel`,
  `ProbabilityTheory.measurable_condProcessLaw`, `ProbabilityTheory.condProcessKernel`,
  `ProbabilityTheory.condProcessKernel_def`, `ProbabilityTheory.condProcessKernel_apply`.
* `ProbabilityTheory.isCovarianceKernel_augmentedBlockKernel_of_isGaussianProcess`,
  `ProbabilityTheory.isCovarianceKernel_augmentedBlockKernel_of_weights`,
  `ProbabilityTheory.condDistrib_toLp_restrict_linearFunctional`,
  `ProbabilityTheory.condDistrib_restrict_linearFunctional`,
  `ProbabilityTheory.map_linearFunctional_prod_eq_compProd_condProcessKernel`.
* `ProbabilityTheory.isCovarianceKernel_augmentedBlockKernel_min`,
  `ProbabilityTheory.isCovarianceKernel_brownianBridge`,
  `ProbabilityTheory.isCovarianceKernel_brownianBridge_Icc`.
* `ProbabilityTheory.exists_condProcess_bridge_witness`,
  `ProbabilityTheory.exists_not_isCovarianceKernel_augmentedBlockKernel`.

## References

* Anne Poot, Pierre Kerfriden, Iuri Rocha, Frans van der Meer, *A Bayesian Approach to Modeling
  Finite Element Discretization Error*, arXiv:2306.05993 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Finset Matrix MeasureTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Augmented block kernels and conditioning formulas -/

section AugmentedAndConditionalFormulas

variable {T κ : Type*}

/-- Augmented symmetric block kernel on `T ⊕ κ` assembling a prior kernel `k : T → T → ℝ`,
cross-covariance `c : κ → T → ℝ`, and observed matrix `S : Matrix κ κ ℝ`. -/
def augmentedBlockKernel (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ) :
    (T ⊕ κ) → (T ⊕ κ) → ℝ :=
  Sum.elim (fun x ↦ Sum.elim (k x) (fun i ↦ c i x)) (fun i ↦ Sum.elim (c i) (S i))

/-- Definitional expansion of `augmentedBlockKernel`. -/
theorem augmentedBlockKernel_def (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ) :
    augmentedBlockKernel k c S =
      Sum.elim (fun x ↦ Sum.elim (k x) (fun i ↦ c i x)) (fun i ↦ Sum.elim (c i) (S i)) := by rfl

/-- Evaluation of `augmentedBlockKernel` on two prior indices `(Sum.inl x, Sum.inl x')`. -/
@[simp, grind =]
theorem augmentedBlockKernel_inl_inl (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (x x' : T) : augmentedBlockKernel k c S (Sum.inl x) (Sum.inl x') = k x x' := by rfl

/-- Evaluation of `augmentedBlockKernel` on a prior and observed index `(Sum.inl x, Sum.inr i)`. -/
@[simp, grind =]
theorem augmentedBlockKernel_inl_inr (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (x : T) (i : κ) : augmentedBlockKernel k c S (Sum.inl x) (Sum.inr i) = c i x := by rfl

/-- Evaluation of `augmentedBlockKernel` on an observed and prior index `(Sum.inr i, Sum.inl x')`.
-/
@[simp, grind =]
theorem augmentedBlockKernel_inr_inl (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (i : κ) (x' : T) : augmentedBlockKernel k c S (Sum.inr i) (Sum.inl x') = c i x' := by rfl

/-- Evaluation of `augmentedBlockKernel` on two observed indices `(Sum.inr i, Sum.inr j)`. -/
@[simp, grind =]
theorem augmentedBlockKernel_inr_inr (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (i j : κ) : augmentedBlockKernel k c S (Sum.inr i) (Sum.inr j) = S i j := by rfl

variable [Fintype κ] [DecidableEq κ]

/-- Conditional Gaussian process mean function using the Moore–Penrose pseudoinverse
`S.covariancePseudoInverse`. -/
noncomputable def condMeanFun (m : T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (g₀ g : κ → ℝ) (x : T) : ℝ :=
  m x + ∑ i, ∑ j, c i x * S.covariancePseudoInverse i j * (g j - g₀ j)

/-- Function-level definitional expansion of `condMeanFun`. -/
theorem condMeanFun_def (m : T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ) (g₀ g : κ → ℝ) :
    condMeanFun m c S g₀ g =
      fun x ↦ m x + ∑ i, ∑ j, c i x * S.covariancePseudoInverse i j * (g j - g₀ j) := by rfl

/-- Pointwise evaluation of `condMeanFun`. -/
@[simp, grind =]
theorem condMeanFun_apply (m : T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (g₀ g : κ → ℝ) (x : T) :
    condMeanFun m c S g₀ g x =
      m x + ∑ i, ∑ j, c i x * S.covariancePseudoInverse i j * (g j - g₀ j) := by rfl

/-- When the observed covariance matrix `S` is positive definite, `condMeanFun` uses the ordinary
matrix inverse `S⁻¹`. -/
theorem condMeanFun_of_posDef (m : T → ℝ) (c : κ → T → ℝ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (g₀ g : κ → ℝ) (x : T) :
    condMeanFun m c S g₀ g x = m x + ∑ i, ∑ j, c i x * S⁻¹ i j * (g j - g₀ j) := by
  simp [condMeanFun_apply, Matrix.covariancePseudoInverse_of_posDef hS]

/-- Conditional Gaussian process covariance kernel formed as the generalized Schur complement using
`S.covariancePseudoInverse`. -/
noncomputable def condCovarianceKernel (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (x x' : T) : ℝ :=
  k x x' - ∑ i, ∑ j, c i x * S.covariancePseudoInverse i j * c j x'

/-- Function-level definitional expansion of `condCovarianceKernel`. -/
theorem condCovarianceKernel_def (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ) :
    condCovarianceKernel k c S =
      fun x x' ↦ k x x' - ∑ i, ∑ j, c i x * S.covariancePseudoInverse i j * c j x' := by rfl

/-- Pointwise evaluation of `condCovarianceKernel`. -/
@[simp, grind =]
theorem condCovarianceKernel_apply (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (x x' : T) :
    condCovarianceKernel k c S x x' =
      k x x' - ∑ i, ∑ j, c i x * S.covariancePseudoInverse i j * c j x' := by rfl

/-- When the observed covariance matrix `S` is positive definite, `condCovarianceKernel` uses the
ordinary matrix inverse `S⁻¹`. -/
theorem condCovarianceKernel_of_posDef (k : T → T → ℝ) (c : κ → T → ℝ) {S : Matrix κ κ ℝ}
    (hS : S.PosDef) (x x' : T) :
    condCovarianceKernel k c S x x' = k x x' - ∑ i, ∑ j, c i x * S⁻¹ i j * c j x' := by
  simp [condCovarianceKernel_apply, Matrix.covariancePseudoInverse_of_posDef hS]

end AugmentedAndConditionalFormulas

/-! ### Block matrix bridge and Schur-complement kernel positivity -/

section BlockMatrixBridge

variable {T κ : Type*}

/-- If `augmentedBlockKernel k c S` is a covariance kernel on `T ⊕ κ`, then for every finite
`I : Finset T` and finite `κ`, the induced `(I ⊕ κ)` covariance matrix is positive semidefinite. -/
theorem posSemidef_augmentedBlockKernel {k : T → T → ℝ} {c : κ → T → ℝ} {S : Matrix κ κ ℝ}
    (haug : IsCovarianceKernel (augmentedBlockKernel k c S)) (I : Finset T) [Finite κ] :
    (Matrix.of fun u v : I ⊕ κ ↦
      augmentedBlockKernel k c S (Sum.map Subtype.val id u)
        (Sum.map Subtype.val id v)).PosSemidef := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let J : Finset (T ⊕ κ) := I.disjSum Finset.univ
  let f : I ⊕ κ → J := Sum.elim
    (fun x ↦ ⟨Sum.inl x.val, Finset.inl_mem_disjSum.mpr x.property⟩)
    (fun i ↦ ⟨Sum.inr i, Finset.inr_mem_disjSum.mpr (Finset.mem_univ i)⟩)
  have hsub := (haug J).submatrix f
  convert hsub using 1
  ext (x | i) (y | j) <;> rfl

variable [Fintype κ] [DecidableEq κ]

/-- The generalized Schur complement `Matrix.gaussianCondCov` of the `(I ⊕ κ)` block matrix of
`augmentedBlockKernel k c S` equals the `I × I` matrix of `condCovarianceKernel k c S`. -/
theorem gaussianCondCov_augmentedBlockKernel (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (I : Finset T) :
    (Matrix.of fun u v : I ⊕ κ ↦
        augmentedBlockKernel k c S (Sum.map Subtype.val id u)
          (Sum.map Subtype.val id v)).gaussianCondCov =
      Matrix.of fun x y : I ↦ condCovarianceKernel k c S x y := by
  have hS : (Matrix.of fun u v : I ⊕ κ ↦
      augmentedBlockKernel k c S (Sum.map Subtype.val id u)
        (Sum.map Subtype.val id v)).submatrix Sum.inr Sum.inr = S := by
    ext i j; simp
  ext x y
  rw [Matrix.gaussianCondCov_def, hS]
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.of_apply, Sum.map_inl, Sum.map_inr,
    id_eq, augmentedBlockKernel_inl_inl, augmentedBlockKernel_inl_inr, augmentedBlockKernel_inr_inl,
    condCovarianceKernel_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The conditional mean `EuclideanSpace.gaussianCondMean` of the `(I ⊕ κ)` block system agrees
coordinatewise with `I.restrict (condMeanFun m c S g₀ g)`. -/
theorem gaussianCondMean_augmentedBlockKernel (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (g₀ g : κ → ℝ) (I : Finset T) :
    EuclideanSpace.gaussianCondMean (toLp 2 (Sum.elim (I.restrict m) g₀))
        (Matrix.of fun u v : I ⊕ κ ↦
          augmentedBlockKernel k c S (Sum.map Subtype.val id u) (Sum.map Subtype.val id v))
        (toLp 2 g) =
      toLp 2 (I.restrict (condMeanFun m c S g₀ g)) := by
  have hS : (Matrix.of fun u v : I ⊕ κ ↦
      augmentedBlockKernel k c S (Sum.map Subtype.val id u)
        (Sum.map Subtype.val id v)).submatrix Sum.inr Sum.inr = S := by
    ext i j; simp
  have hfst : (EuclideanSpace.sumEquivProd (toLp 2 (Sum.elim (I.restrict m) g₀))).1 =
      toLp 2 (I.restrict m) := by
    ext y; simp
  have hsnd : (EuclideanSpace.sumEquivProd (toLp 2 (Sum.elim (I.restrict m) g₀))).2 =
      toLp 2 g₀ := by
    ext j; simp
  ext x
  rw [EuclideanSpace.gaussianCondMean_def, hS, hfst, hsnd]
  simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.of_apply, Sum.map_inl, Sum.map_inr, id_eq, augmentedBlockKernel_inl_inr,
    Finset.restrict_def, condMeanFun_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Positivity of the Conditional Covariance Kernel**: whenever `augmentedBlockKernel k c S` is
a covariance kernel on `T ⊕ κ`, the generalized Schur-complement kernel `condCovarianceKernel k c S`
is a covariance kernel on `T`. -/
theorem isCovarianceKernel_condCovarianceKernel {k : T → T → ℝ} {c : κ → T → ℝ}
    {S : Matrix κ κ ℝ} (haug : IsCovarianceKernel (augmentedBlockKernel k c S)) :
    IsCovarianceKernel (condCovarianceKernel k c S) := by
  intro I
  rw [← gaussianCondCov_augmentedBlockKernel k c S I]
  exact Matrix.PosSemidef.gaussianCondCov (posSemidef_augmentedBlockKernel haug I)

end BlockMatrixBridge

/-! ### Conditional Gaussian process realization and Markov kernel -/

section CondProcessLaw

variable {T κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Canonical conditional Gaussian process law** on `T → ℝ` with conditional mean
`condMeanFun m c S g₀ g` and conditional covariance kernel `condCovarianceKernel k c S`, constructed
via Kolmogorov's projective limit. -/
noncomputable def condProcessLaw (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ g : κ → ℝ) : Measure (T → ℝ) :=
  gaussianProcessLaw (condMeanFun m c S g₀ g) (condCovarianceKernel k c S)
    (isCovarianceKernel_condCovarianceKernel haug)

/-- Definitional expansion of `condProcessLaw` in terms of `gaussianProcessLaw`. -/
theorem condProcessLaw_def (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (haug : IsCovarianceKernel (augmentedBlockKernel k c S)) (g₀ g : κ → ℝ) :
    condProcessLaw m k c S haug g₀ g =
      gaussianProcessLaw (condMeanFun m c S g₀ g) (condCovarianceKernel k c S)
        (isCovarianceKernel_condCovarianceKernel haug) := by rfl

/-- `condProcessLaw` is a probability measure on `T → ℝ`. -/
instance instIsProbabilityMeasureCondProcessLaw (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ g : κ → ℝ) : IsProbabilityMeasure (condProcessLaw m k c S haug g₀ g) := by
  rw [condProcessLaw_def]; infer_instance

/-- The coordinate evaluation process `(t, ω) ↦ ω t` under `condProcessLaw` is Gaussian. -/
theorem isGaussianProcess_eval_condProcessLaw (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ g : κ → ℝ) :
    IsGaussianProcess (fun t (ω : T → ℝ) ↦ ω t) (condProcessLaw m k c S haug g₀ g) := by
  rw [condProcessLaw_def]; exact isGaussianProcess_eval_gaussianProcessLaw _ _ _

/-- Coordinate expectation under `condProcessLaw` equals `condMeanFun m c S g₀ g t`. -/
@[simp]
theorem integral_eval_condProcessLaw (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ g : κ → ℝ) (t : T) :
    ∫ ω, ω t ∂condProcessLaw m k c S haug g₀ g = condMeanFun m c S g₀ g t := by
  rw [condProcessLaw_def, integral_eval_gaussianProcessLaw]

/-- Coordinate covariance under `condProcessLaw` equals `condCovarianceKernel k c S s t`. -/
@[simp]
theorem covariance_eval_condProcessLaw (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ g : κ → ℝ) (s t : T) :
    cov[fun ω ↦ ω s, fun ω ↦ ω t; condProcessLaw m k c S haug g₀ g] =
      condCovarianceKernel k c S s t := by
  rw [condProcessLaw_def, covariance_eval_gaussianProcessLaw]

/-- Coordinate variance under `condProcessLaw` equals `condCovarianceKernel k c S t t`. -/
@[simp]
theorem variance_eval_condProcessLaw (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ g : κ → ℝ) (t : T) :
    Var[fun ω ↦ ω t; condProcessLaw m k c S haug g₀ g] = condCovarianceKernel k c S t t := by
  rw [condProcessLaw_def, variance_eval_gaussianProcessLaw]

/-- Pushing `condProcessLaw m k c S haug g₀ g` forward along `toLp 2 ∘ I.restrict` recovers
`EuclideanSpace.gaussianCondKernel` of the `(I ⊕ κ)` block Gaussian evaluated at `toLp 2 g`. -/
theorem map_restrict_condProcessLaw_eq_gaussianCondKernel [DecidableEq T]
    (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ) (S : Matrix κ κ ℝ)
    (haug : IsCovarianceKernel (augmentedBlockKernel k c S)) (g₀ g : κ → ℝ) (I : Finset T) :
    (condProcessLaw m k c S haug g₀ g).map (fun ω : T → ℝ ↦ toLp 2 (I.restrict ω)) =
      EuclideanSpace.gaussianCondKernel (toLp 2 (Sum.elim (I.restrict m) g₀))
        (Matrix.of fun u v : I ⊕ κ ↦
          augmentedBlockKernel k c S (Sum.map Subtype.val id u) (Sum.map Subtype.val id v))
        (toLp 2 g) := by
  have hmap : (condProcessLaw m k c S haug g₀ g).map (fun ω : T → ℝ ↦ toLp 2 (I.restrict ω)) =
      ((condProcessLaw m k c S haug g₀ g).map I.restrict).map (toLp 2) :=
    (Measure.map_map (by fun_prop) (Finset.measurable_restrict I)).symm
  rw [hmap, condProcessLaw_def, map_restrict_gaussianProcessLaw, gaussianProjectiveFamily_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : (toLp 2 ∘ ⇑(MeasurableEquiv.toLp 2 (I → ℝ)).symm) = id := by ext x; simp
  rw [hid, Measure.map_id, EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_augmentedBlockKernel, gaussianCondCov_augmentedBlockKernel]

/-- `condProcessLaw` depends measurably on the observed vector `g : κ → ℝ`. -/
@[fun_prop]
theorem measurable_condProcessLaw (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S)) (g₀ : κ → ℝ) :
    Measurable fun g : κ → ℝ ↦ condProcessLaw m k c S haug g₀ g := by
  classical
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun A _ ↦ Measurable (fun g : κ → ℝ ↦ condProcessLaw m k c S haug g₀ g A))
    (s := measurableCylinders (fun _ : T ↦ ℝ)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) ?cylinder ?compl ?union
  · intro t ht
    obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders t).mp ht
    let eI := MeasurableEquiv.toLp 2 (I → ℝ)
    have heq (g : κ → ℝ) : condProcessLaw m k c S haug g₀ g (cylinder I A) =
        (EuclideanSpace.gaussianCondKernel (toLp 2 (Sum.elim (I.restrict m) g₀))
          (Matrix.of fun u v : I ⊕ κ ↦
            augmentedBlockKernel k c S (Sum.map Subtype.val id u) (Sum.map Subtype.val id v))
          (toLp 2 g)) (eI.symm ⁻¹' A) := by
      rw [← map_restrict_condProcessLaw_eq_gaussianCondKernel m k c S haug g₀ g I,
        Measure.map_apply (by fun_prop) (hA.preimage eI.symm.measurable)]
      congr 1
    simp_rw [heq]
    exact (Kernel.measurable_coe _ (hA.preimage eI.symm.measurable)).comp
      (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable
  · intro t ht ht_meas
    simpa [measure_compl ht (measure_ne_top _ _)] using Measurable.const_sub ht_meas _
  · intro f hdisj hf hf_meas
    simpa [measure_iUnion hdisj hf] using Measurable.tsum hf_meas

/-- **Conditional Gaussian Process Markov Kernel** sending an observed vector `g : κ → ℝ` to the
conditional law `condProcessLaw m k c S haug g₀ g` on `T → ℝ`. -/
noncomputable def condProcessKernel (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ : κ → ℝ) : Kernel (κ → ℝ) (T → ℝ) where
  toFun := condProcessLaw m k c S haug g₀
  measurable' := measurable_condProcessLaw m k c S haug g₀

/-- Definitional unfolding of `condProcessKernel`. -/
theorem condProcessKernel_def (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ : κ → ℝ) :
    condProcessKernel m k c S haug g₀ =
      ⟨condProcessLaw m k c S haug g₀, measurable_condProcessLaw m k c S haug g₀⟩ := by rfl

/-- Pointwise evaluation of `condProcessKernel`. -/
@[simp]
theorem condProcessKernel_apply (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ g : κ → ℝ) :
    condProcessKernel m k c S haug g₀ g = condProcessLaw m k c S haug g₀ g := by rfl

/-- `condProcessKernel` is a Markov kernel. -/
instance instIsMarkovKernelCondProcessKernel (m : T → ℝ) (k : T → T → ℝ) (c : κ → T → ℝ)
    (S : Matrix κ κ ℝ) (haug : IsCovarianceKernel (augmentedBlockKernel k c S))
    (g₀ : κ → ℝ) : IsMarkovKernel (condProcessKernel m k c S haug g₀) :=
  ⟨fun g ↦ by rw [condProcessKernel_apply]; infer_instance⟩

end CondProcessLaw

/-! ### Linear-functional conditioning of Gaussian processes -/

section LinearFunctionalConditioning

private theorem memLp_linearFunctional {T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {J : Finset T} (v : J → ℝ) :
    MemLp (fun ω ↦ ∑ t : J, v t * X t.val ω) 2 P := by
  have hmem : ∀ t ∈ (Finset.univ : Finset J), MemLp (fun ω ↦ v t * X t.val ω) 2 P := fun t _ ↦
    (hX.hasGaussianLaw_eval t.val).memLp_two.const_mul (v t)
  have hsum : (fun ω ↦ ∑ t : J, v t * X t.val ω) = ∑ t : J, fun ω ↦ v t * X t.val ω := by
    ext ω; simp
  rw [hsum]
  exact memLp_finsetSum' Finset.univ hmem

private theorem covariance_linearFunctional_eval {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {J : Finset T}
    (v : J → ℝ) (x : T) :
    cov[fun ω ↦ ∑ t : J, v t * X t.val ω, X x; P] = ∑ t : J, v t * cov[X t.val, X x; P] := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmem : ∀ t : J, MemLp (fun ω ↦ v t * X t.val ω) 2 P := fun t ↦
    (hX.hasGaussianLaw_eval t.val).memLp_two.const_mul (v t)
  rw [covariance_fun_sum_left hmem (hX.hasGaussianLaw_eval x).memLp_two]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact covariance_const_mul_left (v t)

private theorem covariance_linearFunctional_linearFunctional {T Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    {J : Finset T} (v₁ v₂ : J → ℝ) :
    cov[fun ω ↦ ∑ t : J, v₁ t * X t.val ω, fun ω ↦ ∑ s : J, v₂ s * X s.val ω; P] =
      ∑ t : J, ∑ s : J, v₁ t * v₂ s * cov[X t.val, X s.val; P] := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmem₁ : ∀ t : J, MemLp (fun ω ↦ v₁ t * X t.val ω) 2 P := fun t ↦
    (hX.hasGaussianLaw_eval t.val).memLp_two.const_mul (v₁ t)
  have hmem₂ : ∀ s : J, MemLp (fun ω ↦ v₂ s * X s.val ω) 2 P := fun s ↦
    (hX.hasGaussianLaw_eval s.val).memLp_two.const_mul (v₂ s)
  have hmem₂_sum : MemLp (fun ω ↦ ∑ s : J, v₂ s * X s.val ω) 2 P := memLp_linearFunctional hX v₂
  rw [covariance_fun_sum_left hmem₁ hmem₂_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [covariance_fun_sum_right hmem₂ (hmem₁ t)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

/-- For any Gaussian process `X` and finite linear functionals `g ω i = ∑ t : J, w i t * X t.1 ω`,
the empirical covariance kernel of `(X, g)` makes `augmentedBlockKernel` a covariance kernel. -/
theorem isCovarianceKernel_augmentedBlockKernel_of_isGaussianProcess
    {T κ Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (J : Finset T) (w : κ → J → ℝ) :
    IsCovarianceKernel (augmentedBlockKernel
      (fun s t ↦ cov[X s, X t; P])
      (fun i x ↦ cov[fun ω ↦ ∑ t : J, w i t * X t.val ω, X x; P])
      (Matrix.of fun i j ↦ cov[fun ω ↦ ∑ t : J, w i t * X t.val ω,
        fun ω ↦ ∑ s : J, w j s * X s.val ω; P])) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : (T ⊕ κ) → Ω → ℝ := Sum.elim X (fun i ω ↦ ∑ t : J, w i t * X t.val ω)
  have hZ : ∀ u : T ⊕ κ, MemLp (Z u) 2 P := by
    rintro (t | i)
    · exact (hX.hasGaussianLaw_eval t).memLp_two
    · exact memLp_linearFunctional hX (w i)
  have hcov := isCovarianceKernel_covariance P hZ
  have heq : (fun u v : T ⊕ κ ↦ cov[Z u, Z v; P]) =
      augmentedBlockKernel
        (fun s t ↦ cov[X s, X t; P])
        (fun i x ↦ cov[fun ω ↦ ∑ t : J, w i t * X t.val ω, X x; P])
        (Matrix.of fun i j ↦ cov[fun ω ↦ ∑ t : J, w i t * X t.val ω,
          fun ω ↦ ∑ s : J, w j s * X s.val ω; P]) := by
    ext (x | i) (x' | j)
    · rfl
    · simpa [Z] using covariance_comm (X x) (fun ω ↦ ∑ t : J, w j t * X t.val ω) (μ := P)
    · rfl
    · rfl
  exact heq ▸ hcov

/-- Explicit bilinear-weight form of `isCovarianceKernel_augmentedBlockKernel_of_isGaussianProcess`
in terms of any covariance kernel `k` matching `cov[X s, X t; P]`. -/
theorem isCovarianceKernel_augmentedBlockKernel_of_weights
    {T κ Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {k : T → T → ℝ} (hcov : ∀ s t, cov[X s, X t; P] = k s t)
    (J : Finset T) (w : κ → J → ℝ) :
    IsCovarianceKernel (augmentedBlockKernel k
      (fun i x ↦ ∑ t : J, w i t * k t.val x)
      (Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val)) := by
  have hbase := isCovarianceKernel_augmentedBlockKernel_of_isGaussianProcess hX J w
  have heq : augmentedBlockKernel
      (fun s t ↦ cov[X s, X t; P])
      (fun i x ↦ cov[fun ω ↦ ∑ t : J, w i t * X t.val ω, X x; P])
      (Matrix.of fun i j ↦ cov[fun ω ↦ ∑ t : J, w i t * X t.val ω,
        fun ω ↦ ∑ s : J, w j s * X s.val ω; P]) =
      augmentedBlockKernel k
        (fun i x ↦ ∑ t : J, w i t * k t.val x)
        (Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val) := by
    ext (x | i) (x' | j)
    · exact hcov x x'
    · simp only [augmentedBlockKernel_inl_inr]
      rw [covariance_linearFunctional_eval hX]
      simp [hcov]
    · simp only [augmentedBlockKernel_inr_inl]
      rw [covariance_linearFunctional_eval hX]
      simp [hcov]
    · simp only [augmentedBlockKernel_inr_inr, Matrix.of_apply]
      rw [covariance_linearFunctional_linearFunctional hX]
      simp [hcov]
  exact heq ▸ hbase

private theorem hasLaw_joint_linearFunctional {T κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq T] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {m : T → ℝ} {k : T → T → ℝ}
    (hm : ∀ t, ∫ ω, X t ω ∂P = m t) (hcov : ∀ s t, cov[X s, X t; P] = k s t)
    (J : Finset T) (w : κ → J → ℝ) (I : Finset T) :
    HasLaw
      (fun ω ↦ toLp 2 (Sum.elim (I.restrict (X · ω))
        (fun i ↦ ∑ t : J, w i t * X t.val ω)))
      (multivariateGaussian
        (toLp 2 (Sum.elim (I.restrict m) (fun i ↦ ∑ t : J, w i t * m t.val)))
        (Matrix.of fun u v : I ⊕ κ ↦
          augmentedBlockKernel k
            (fun i x ↦ ∑ t : J, w i t * k t.val x)
            (Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val)
            (Sum.map Subtype.val id u) (Sum.map Subtype.val id v)))
      P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Llin : ((I ∪ J : Finset T) → ℝ) →ₗ[ℝ] (I ⊕ κ) → ℝ :=
    { toFun y := Sum.elim (fun x ↦ y ⟨x.val, Finset.mem_union_left J x.property⟩)
        (fun i ↦ ∑ t : J, w i t * y ⟨t.val, Finset.mem_union_right I t.property⟩)
      map_add' y₁ y₂ := by
        ext (x | i)
        · simp
        · simp [mul_add, Finset.sum_add_distrib]
      map_smul' r y := by
        ext (x | i)
        · simp
        · simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inr, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring }
  let L : ((I ∪ J : Finset T) → ℝ) →L[ℝ] (I ⊕ κ) → ℝ :=
    { toLinearMap := Llin
      cont := LinearMap.continuous_of_finiteDimensional Llin }
  let Z : Ω → EuclideanSpace ℝ (I ⊕ κ) := fun ω ↦
    toLp 2 (Sum.elim (I.restrict (X · ω)) (fun i ↦ ∑ t : J, w i t * X t.val ω))
  have hZ_eq : Z = fun ω ↦ toLp 2 (L ((I ∪ J).restrict (X · ω))) := by
    ext ω (x | i) <;> simp [Z, L, Llin, Finset.restrict_def]
  have hL_gauss : HasGaussianLaw (fun ω ↦ L ((I ∪ J).restrict (X · ω))) P :=
    (hX.hasGaussianLaw (I ∪ J)).map_fun L
  have hZ_gauss : HasGaussianLaw Z P := by
    rw [hZ_eq]
    exact hL_gauss.toLp_pi 2
  have : IsGaussian (P.map Z) := hZ_gauss.isGaussian_map
  let g₀ : κ → ℝ := fun i ↦ ∑ t : J, w i t * m t.val
  let c : κ → T → ℝ := fun i x ↦ ∑ t : J, w i t * k t.val x
  let S : Matrix κ κ ℝ := Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val
  let mJoint : EuclideanSpace ℝ (I ⊕ κ) := toLp 2 (Sum.elim (I.restrict m) g₀)
  let M : Matrix (I ⊕ κ) (I ⊕ κ) ℝ := Matrix.of fun u v : I ⊕ κ ↦
    augmentedBlockKernel k c S (Sum.map Subtype.val id u) (Sum.map Subtype.val id v)
  have haug := isCovarianceKernel_augmentedBlockKernel_of_weights hX hcov J w
  have hM : M.PosSemidef := posSemidef_augmentedBlockKernel haug I
  refine ⟨hZ_gauss.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · change ∫ x, id x ∂P.map Z = ∫ x, x ∂multivariateGaussian mJoint M
    rw [integral_map hZ_gauss.aemeasurable aestronglyMeasurable_id,
      integral_id_multivariateGaussian]
    simp only [id_eq]
    ext u
    have hev : (∫ ω, Z ω ∂P).ofLp u = ∫ ω, (Z ω).ofLp u ∂P := by
      have hp : (fun ω ↦ (Z ω).ofLp u) = EuclideanSpace.proj (𝕜 := ℝ) u ∘ Z := rfl
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) u).integral_comp_comm hZ_gauss.integrable
      simpa [hp] using hc.symm
    rw [hev]
    rcases u with x | i
    · simpa [Z, mJoint] using hm x.val
    · have hint_t : ∀ t ∈ (Finset.univ : Finset J), Integrable (fun ω ↦ w i t * X t.val ω) P :=
        fun t _ ↦ (hX.hasGaussianLaw_eval t.val).integrable.const_mul (w i t)
      simp only [Z, Sum.elim_inr, mJoint, g₀]
      rw [integral_finsetSum _ hint_t]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_const_mul, hm t.val]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (I ⊕ κ) ℝ).toBasis fun u v ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hM,
      covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop)) hZ_gauss.aemeasurable]
    have hproj (a : I ⊕ κ) :
        (fun y : EuclideanSpace ℝ (I ⊕ κ) ↦ ⟪(EuclideanSpace.basisFun (I ⊕ κ) ℝ).toBasis a, y⟫) ∘
          Z = fun ω ↦ (Z ω).ofLp a := by
      ext ω; simp [PiLp.inner_apply]
    have hdot (a b : I ⊕ κ) :
        ((EuclideanSpace.basisFun (I ⊕ κ) ℝ).toBasis a).ofLp ⬝ᵥ
          M *ᵥ ((EuclideanSpace.basisFun (I ⊕ κ) ℝ).toBasis b).ofLp = M a b := by
      simp
    rw [hproj u, hproj v, hdot u v]
    rcases u with x | i <;> rcases v with y | j
    · simpa [Z, M] using hcov x.val y.val
    · change cov[fun ω ↦ X x.val ω, fun ω ↦ ∑ t : J, w j t * X t.val ω; P] = c j x.val
      rw [covariance_comm, covariance_linearFunctional_eval hX]
      simp [c, hcov]
    · change cov[fun ω ↦ ∑ t : J, w i t * X t.val ω, fun ω ↦ X y.val ω; P] = c i y.val
      rw [covariance_linearFunctional_eval hX]
      simp [c, hcov]
    · change cov[fun ω ↦ ∑ t : J, w i t * X t.val ω, fun ω ↦ ∑ s : J, w j s * X s.val ω; P] = S i j
      rw [covariance_linearFunctional_linearFunctional hX]
      simp [S, hcov]

private theorem aemeasurable_linearFunctional {T κ Ω : Type*} [Finite κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {m : T → ℝ} {k : T → T → ℝ}
    (hm : ∀ t, ∫ ω, X t ω ∂P = m t) (hcov : ∀ s t, cov[X s, X t; P] = k s t)
    (J : Finset T) (w : κ → J → ℝ) :
    AEMeasurable (fun ω i ↦ ∑ t : J, w i t * X t.val ω) P := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hZ := hasLaw_joint_linearFunctional hX hm hcov J w ∅
  have hfun : (fun ω i ↦ ∑ t : J, w i t * X t.val ω) =
      (fun x : EuclideanSpace ℝ ((∅ : Finset T) ⊕ κ) ↦
        (EuclideanSpace.sumEquivProd x).2.ofLp) ∘
        (fun ω ↦ toLp 2 (Sum.elim ((∅ : Finset T).restrict (X · ω))
          (fun i ↦ ∑ t : J, w i t * X t.val ω))) := by
    ext ω i; simp [EuclideanSpace.sumEquivProd]
  rw [hfun]
  exact (by fun_prop : Measurable _).comp_aemeasurable hZ.aemeasurable

private theorem map_prod_restrict_linearFunctional_eq_compProd {T κ Ω : Type*} [Fintype κ]
    [DecidableEq κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {m : T → ℝ} {k : T → T → ℝ}
    (hm : ∀ t, ∫ ω, X t ω ∂P = m t) (hcov : ∀ s t, cov[X s, X t; P] = k s t)
    (J : Finset T) (w : κ → J → ℝ) (I : Finset T) :
    P.map (fun ω ↦ (fun i ↦ ∑ t : J, w i t * X t.val ω, I.restrict (X · ω))) =
      (P.map fun ω i ↦ ∑ t : J, w i t * X t.val ω) ⊗ₘ
        (condProcessKernel m k
          (fun i x ↦ ∑ t : J, w i t * k t.val x)
          (Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val)
          (isCovarianceKernel_augmentedBlockKernel_of_weights hX hcov J w)
          (fun i ↦ ∑ t : J, w i t * m t.val)).map I.restrict := by
  classical
  let g : Ω → κ → ℝ := fun ω i ↦ ∑ t : J, w i t * X t.val ω
  let g₀ : κ → ℝ := fun i ↦ ∑ t : J, w i t * m t.val
  let c : κ → T → ℝ := fun i x ↦ ∑ t : J, w i t * k t.val x
  let S : Matrix κ κ ℝ := Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val
  have haug := isCovarianceKernel_augmentedBlockKernel_of_weights hX hcov J w
  have hZ := hasLaw_joint_linearFunctional hX hm hcov J w I
  let mJoint : EuclideanSpace ℝ (I ⊕ κ) := toLp 2 (Sum.elim (I.restrict m) g₀)
  let M : Matrix (I ⊕ κ) (I ⊕ κ) ℝ := Matrix.of fun u v : I ⊕ κ ↦
    augmentedBlockKernel k c S (Sum.map Subtype.val id u) (Sum.map Subtype.val id v)
  have hM : M.PosSemidef := posSemidef_augmentedBlockKernel haug I
  have hfact := EuclideanSpace.map_snd_fst_multivariateGaussian mJoint hM
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let eκ := MeasurableEquiv.toLp 2 (κ → ℝ)
  let eI := MeasurableEquiv.toLp 2 (I → ℝ)
  let κLaw : Kernel (κ → ℝ) (I → ℝ) := (condProcessKernel m k c S haug g₀).map I.restrict
  have hg_meas : AEMeasurable g P := aemeasurable_linearFunctional hX hm hcov J w
  have hI_meas : AEMeasurable (fun ω ↦ I.restrict (X · ω)) P :=
    (hX.hasGaussianLaw I).aemeasurable
  have hgLp_meas : AEMeasurable (fun ω ↦ toLp 2 (g ω)) P :=
    (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable.comp_aemeasurable hg_meas
  have hILp_meas : AEMeasurable (fun ω ↦ toLp 2 (I.restrict (X · ω))) P :=
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp_aemeasurable hI_meas
  have hjoint_law : P.map (fun ω ↦ (toLp 2 (g ω), toLp 2 (I.restrict (X · ω)))) =
      multivariateGaussian (EuclideanSpace.sumEquivProd mJoint).2 (M.submatrix Sum.inr Sum.inr) ⊗ₘ
        EuclideanSpace.gaussianCondKernel mJoint M := by
    have hcomp : (fun ω ↦ (toLp 2 (g ω), toLp 2 (I.restrict (X · ω)))) =
        (fun x : EuclideanSpace ℝ (I ⊕ κ) ↦
          ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) ∘
          (fun ω ↦ toLp 2 (Sum.elim (I.restrict (X · ω)) (g ω))) := by
      ext ω <;> simp [EuclideanSpace.sumEquivProd]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable,
      hZ.map_eq, hfact]
  have hsnd_eq : P.map (fun ω ↦ toLp 2 (g ω)) =
      multivariateGaussian (EuclideanSpace.sumEquivProd mJoint).2
        (M.submatrix Sum.inr Sum.inr) := by
    have hfst := congrArg Measure.fst hjoint_law
    rwa [Measure.fst_map_prodMk₀ hgLp_meas hILp_meas, Measure.fst_compProd] at hfst
  have hjoint_eq : P.map (fun ω ↦ (toLp 2 (g ω), toLp 2 (I.restrict (X · ω)))) =
      (P.map fun ω ↦ toLp 2 (g ω)) ⊗ₘ EuclideanSpace.gaussianCondKernel mJoint M := by
    rwa [hsnd_eq]
  have : IsProbabilityMeasure (P.map (fun ω ↦ (g ω, I.restrict (X · ω)))) :=
    (Measure.isProbabilityMeasure_map_iff (hg_meas.prodMk hI_meas)).mpr inferInstance
  have : IsMarkovKernel κLaw := Kernel.IsMarkovKernel.map _ (Finset.measurable_restrict I)
  have : IsProbabilityMeasure ((P.map g) ⊗ₘ κLaw) := by
    have : IsProbabilityMeasure (P.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg_meas).mpr inferInstance
    infer_instance
  refine Measure.ext_prod fun {B C} hB hC ↦ ?_
  have hlhs : P.map (fun ω ↦ (g ω, I.restrict (X · ω))) (B ×ˢ C) =
      (P.map (fun ω ↦ (toLp 2 (g ω), toLp 2 (I.restrict (X · ω)))))
        ((eκ.symm ⁻¹' B) ×ˢ (eI.symm ⁻¹' C)) := by
    rw [Measure.map_apply_of_aemeasurable (hg_meas.prodMk hI_meas) (hB.prod hC),
      Measure.map_apply_of_aemeasurable (hgLp_meas.prodMk hILp_meas)
        ((hB.preimage eκ.symm.measurable).prod (hC.preimage eI.symm.measurable))]
    congr 1
  rw [hlhs, hjoint_eq, Measure.compProd_apply ((hB.preimage eκ.symm.measurable).prod
    (hC.preimage eI.symm.measurable)), Measure.compProd_apply (hB.prod hC)]
  have hpush : P.map (fun ω ↦ toLp 2 (g ω)) = (P.map g).map (toLp 2) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hg_meas]; rfl
  rw [hpush, lintegral_map ?_ (by fun_prop : Measurable (toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ))]
  · refine lintegral_congr fun y ↦ ?_
    have hset₁ : Prod.mk (toLp 2 y) ⁻¹' ((eκ.symm ⁻¹' B) ×ˢ (eI.symm ⁻¹' C)) =
        if y ∈ B then eI.symm ⁻¹' C else ∅ := by
      ext z; by_cases hy : y ∈ B <;> simp [eκ, eI, hy]
    have hset₂ : Prod.mk y ⁻¹' (B ×ˢ C) = if y ∈ B then C else ∅ := by
      ext z; by_cases hy : y ∈ B <;> simp [hy]
    rw [hset₁, hset₂]
    by_cases hy : y ∈ B
    · simp only [hy, ↓reduceIte, Kernel.map_apply _ (Finset.measurable_restrict I),
        condProcessKernel_apply]
      rw [← map_restrict_condProcessLaw_eq_gaussianCondKernel m k c S haug g₀ y I,
        Measure.map_apply (by fun_prop) (hC.preimage eI.symm.measurable),
        Measure.map_apply (Finset.measurable_restrict I) hC]
      congr 1
    · simp [hy]
  · exact Kernel.measurable_kernel_prodMk_left
      ((hB.preimage eκ.symm.measurable).prod (hC.preimage eI.symm.measurable))

/-- For any Gaussian process `X` and finite linear functionals `g ω i = ∑ t : J, w i t * X t.1 ω`,
the regular conditional distribution of `I.restrict (X · ω)` given `g` agrees `(P.map g)`-almost
everywhere with the `I.restrict`-pushforward of `condProcessLaw`. -/
theorem condDistrib_restrict_linearFunctional {T κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {m : T → ℝ} {k : T → T → ℝ}
    (hm : ∀ t, ∫ ω, X t ω ∂P = m t) (hcov : ∀ s t, cov[X s, X t; P] = k s t)
    (J : Finset T) (w : κ → J → ℝ) (I : Finset T) :
    condDistrib (fun ω ↦ I.restrict (X · ω)) (fun ω i ↦ ∑ t : J, w i t * X t.val ω) P =ᵐ[
      P.map fun ω i ↦ ∑ t : J, w i t * X t.val ω]
      fun y ↦ (condProcessLaw m k
        (fun i x ↦ ∑ t : J, w i t * k t.val x)
        (Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val)
        (isCovarianceKernel_augmentedBlockKernel_of_weights hX hcov J w)
        (fun i ↦ ∑ t : J, w i t * m t.val) y).map I.restrict := by
  classical
  let κLaw : Kernel (κ → ℝ) (I → ℝ) :=
    (condProcessKernel m k
      (fun i x ↦ ∑ t : J, w i t * k t.val x)
      (Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val)
      (isCovarianceKernel_augmentedBlockKernel_of_weights hX hcov J w)
      (fun i ↦ ∑ t : J, w i t * m t.val)).map I.restrict
  have : IsMarkovKernel κLaw := Kernel.IsMarkovKernel.map _ (Finset.measurable_restrict I)
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd
    (aemeasurable_linearFunctional hX hm hcov J w) (hX.hasGaussianLaw I).aemeasurable (κ := κLaw)
    (map_prod_restrict_linearFunctional_eq_compProd hX hm hcov J w I)
  filter_upwards [hcd] with y hy
  simpa [κLaw, Kernel.map_apply _ (Finset.measurable_restrict I)] using hy

/-- Euclidean-space version of `condDistrib_restrict_linearFunctional` giving the `condDistrib`
of `toLp 2 (I.restrict (X · ω))` given `toLp 2 (g ω)`. -/
theorem condDistrib_toLp_restrict_linearFunctional {T κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {m : T → ℝ} {k : T → T → ℝ}
    (hm : ∀ t, ∫ ω, X t ω ∂P = m t) (hcov : ∀ s t, cov[X s, X t; P] = k s t)
    (J : Finset T) (w : κ → J → ℝ) (I : Finset T) :
    condDistrib (fun ω ↦ toLp 2 (I.restrict (X · ω)))
        (fun ω ↦ toLp 2 fun i ↦ ∑ t : J, w i t * X t.val ω) P =ᵐ[
      P.map fun ω ↦ toLp 2 fun i ↦ ∑ t : J, w i t * X t.val ω]
      fun y ↦ (condProcessLaw m k
        (fun i x ↦ ∑ t : J, w i t * k t.val x)
        (Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val)
        (isCovarianceKernel_augmentedBlockKernel_of_weights hX hcov J w)
        (fun i ↦ ∑ t : J, w i t * m t.val) y.ofLp).map (fun ω ↦ toLp 2 (I.restrict ω)) := by
  classical
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian
    (fun ω ↦ toLp 2 (Sum.elim (I.restrict (X · ω)) (fun i ↦ ∑ t : J, w i t * X t.val ω)))
    (toLp 2 (Sum.elim (I.restrict m) (fun i ↦ ∑ t : J, w i t * m t.val)))
    (hasLaw_joint_linearFunctional hX hm hcov J w I)
    (posSemidef_augmentedBlockKernel
      (isCovarianceKernel_augmentedBlockKernel_of_weights hX hcov J w) I)
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd
      (toLp 2 (Sum.elim (I.restrict (X · ω)) (fun i ↦ ∑ t : J, w i t * X t.val ω)))).1) =
      fun ω ↦ toLp 2 (I.restrict (X · ω)) := by
    ext ω x; simp [EuclideanSpace.sumEquivProd]
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd
      (toLp 2 (Sum.elim (I.restrict (X · ω)) (fun i ↦ ∑ t : J, w i t * X t.val ω)))).2) =
      fun ω ↦ toLp 2 fun i ↦ ∑ t : J, w i t * X t.val ω := by
    ext ω i; simp [EuclideanSpace.sumEquivProd]
  rw [hfst, hsnd] at hcd
  filter_upwards [hcd] with y hy
  rw [hy, ← map_restrict_condProcessLaw_eq_gaussianCondKernel]

/-- **Path-space Disintegration for Measurable Gaussian Processes**: for any measurable Gaussian
process `X : T → Ω → ℝ` and finite linear functionals `g ω i = ∑ t : J, w i t * X t.1 ω`, the
joint law `P.map (fun ω ↦ (g ω, fun t ↦ X t ω))` disintegrates into
`(P.map g) ⊗ₘ condProcessKernel`. -/
theorem map_linearFunctional_prod_eq_compProd_condProcessKernel {T κ Ω : Type*} [Fintype κ]
    [DecidableEq κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hX : IsGaussianProcess X P) {m : T → ℝ} {k : T → T → ℝ}
    (hm : ∀ t, ∫ ω, X t ω ∂P = m t) (hcov : ∀ s t, cov[X s, X t; P] = k s t)
    (J : Finset T) (w : κ → J → ℝ) :
    P.map (fun ω ↦ (fun i ↦ ∑ t : J, w i t * X t.val ω, fun t ↦ X t ω)) =
      (P.map fun ω i ↦ ∑ t : J, w i t * X t.val ω) ⊗ₘ
        condProcessKernel m k
          (fun i x ↦ ∑ t : J, w i t * k t.val x)
          (Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val)
          (isCovarianceKernel_augmentedBlockKernel_of_weights hX hcov J w)
          (fun i ↦ ∑ t : J, w i t * m t.val) := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let g : Ω → κ → ℝ := fun ω i ↦ ∑ t : J, w i t * X t.val ω
  let Kcond := condProcessKernel m k
    (fun i x ↦ ∑ t : J, w i t * k t.val x)
    (Matrix.of fun i j ↦ ∑ t : J, ∑ s : J, w i t * w j s * k t.val s.val)
    (isCovarianceKernel_augmentedBlockKernel_of_weights hX hcov J w)
    (fun i ↦ ∑ t : J, w i t * m t.val)
  have hg_meas : Measurable g :=
    measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun t _ ↦
      (hX_meas t.val).const_mul (w i t)
  have hX_pi_meas : Measurable (fun ω t ↦ X t ω) := measurable_pi_iff.mpr hX_meas
  have : IsProbabilityMeasure (P.map fun ω ↦ (g ω, fun t ↦ X t ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hg_meas.prodMk hX_pi_meas).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure ((P.map g) ⊗ₘ Kcond) := by
    have : IsProbabilityMeasure (P.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
    infer_instance
  refine Measure.ext_prod fun {B C} hB hC ↦ ?_
  let μB : Measure (T → ℝ) :=
    ((P.map fun ω ↦ (g ω, fun t ↦ X t ω)).restrict (B ×ˢ Set.univ)).map Prod.snd
  let νB : Measure (T → ℝ) := (((P.map g) ⊗ₘ Kcond).restrict (B ×ˢ Set.univ)).map Prod.snd
  have : IsFiniteMeasure μB := by dsimp [μB]; infer_instance
  have : IsFiniteMeasure νB := by dsimp [νB]; infer_instance
  have hB_eval (D : Set (T → ℝ)) (hD : MeasurableSet D) :
      μB D = P.map (fun ω ↦ (g ω, fun t ↦ X t ω)) (B ×ˢ D) ∧
        νB D = ((P.map g) ⊗ₘ Kcond) (B ×ˢ D) := by
    constructor <;>
    · rw [Measure.map_apply measurable_snd hD, Measure.restrict_apply (measurable_snd hD)]
      congr 1; ext ⟨y, ω⟩; simp [and_comm]
  suffices hμν : μB = νB by rw [← (hB_eval C hC).1, ← (hB_eval C hC).2, hμν]
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders (fun _ : T ↦ ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro s hs
    obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders s).mp hs
    rw [(hB_eval (cylinder I A) hA.cylinder).1, (hB_eval (cylinder I A) hA.cylinder).2]
    have hlhs : P.map (fun ω ↦ (g ω, fun t ↦ X t ω)) (B ×ˢ cylinder I A) =
        P.map (fun ω ↦ (g ω, I.restrict (X · ω))) (B ×ˢ A) := by
      have hI_meas : Measurable (fun ω ↦ I.restrict (X · ω)) :=
        (Finset.measurable_restrict I).comp hX_pi_meas
      rw [Measure.map_apply (hg_meas.prodMk hX_pi_meas) (hB.prod hA.cylinder),
        Measure.map_apply (hg_meas.prodMk hI_meas) (hB.prod hA)]; congr 1
    have hrhs : ((P.map g) ⊗ₘ Kcond) (B ×ˢ cylinder I A) =
        ((P.map g) ⊗ₘ Kcond.map I.restrict) (B ×ˢ A) := by
      rw [Measure.compProd_apply (hB.prod hA.cylinder), Measure.compProd_apply (hB.prod hA)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ B
      · have hs1 : Prod.mk y ⁻¹' (B ×ˢ cylinder (α := fun _ : T ↦ ℝ) I A) = cylinder I A := by
          ext ω; simp [hy]
        have hs2 : Prod.mk y ⁻¹' (B ×ˢ A) = A := by ext z; simp [hy]
        rw [hs1, hs2, Kernel.map_apply _ (Finset.measurable_restrict I)]
        exact (Measure.map_apply (Finset.measurable_restrict I) hA).symm
      · have hs1 : Prod.mk y ⁻¹' (B ×ˢ cylinder (α := fun _ : T ↦ ℝ) I A) = ∅ := by
          ext ω; simp [hy]
        have hs2 : Prod.mk y ⁻¹' (B ×ˢ A) = ∅ := by ext z; simp [hy]
        simp [hs1, hs2]
    rw [hlhs, hrhs, map_prod_restrict_linearFunctional_eq_compProd hX hm hcov J w I]
  · rw [(hB_eval Set.univ MeasurableSet.univ).1, (hB_eval Set.univ MeasurableSet.univ).2,
      Measure.map_apply (hg_meas.prodMk hX_pi_meas) (hB.prod MeasurableSet.univ),
      Measure.compProd_apply (hB.prod MeasurableSet.univ)]
    have hpre : (fun ω ↦ (g ω, fun t ↦ X t ω)) ⁻¹' (B ×ˢ Set.univ) = g ⁻¹' B := by ext ω; simp
    rw [hpre, ← Measure.map_apply hg_meas hB, ← setLIntegral_univ]
    have heq : (fun y ↦ Kcond y (Prod.mk y ⁻¹' (B ×ˢ Set.univ))) =
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : y ∈ B <;> simp [hy]
    rw [heq, lintegral_indicator hB]; simp

end LinearFunctionalConditioning

/-! ### Brownian bridge and 1D Dirichlet Green's kernel corollary -/

section BrownianBridge

/-- The augmented Brownian block kernel combining `min s t`, `min s 1`, and `1` on `ℝ≥0 ⊕ Unit`
is a covariance kernel, obtained by pulling back `isCovarianceKernel_min` along
`Sum.elim id (fun _ ↦ 1)`. -/
theorem isCovarianceKernel_augmentedBlockKernel_min :
    IsCovarianceKernel (augmentedBlockKernel
      (fun s t : ℝ≥0 ↦ min (s : ℝ) (t : ℝ))
      (fun (_ : Unit) (s : ℝ≥0) ↦ min (s : ℝ) 1)
      (1 : Matrix Unit Unit ℝ)) := by
  have hcomp := isCovarianceKernel_min.comp (Sum.elim id (fun _ : Unit ↦ (1 : ℝ≥0)))
  have heq : (fun u v : ℝ≥0 ⊕ Unit ↦
      min ((Sum.elim id (fun _ : Unit ↦ (1 : ℝ≥0)) u : ℝ≥0) : ℝ)
        ((Sum.elim id (fun _ : Unit ↦ (1 : ℝ≥0)) v : ℝ≥0) : ℝ)) =
      augmentedBlockKernel
        (fun s t : ℝ≥0 ↦ min (s : ℝ) (t : ℝ))
        (fun (_ : Unit) (s : ℝ≥0) ↦ min (s : ℝ) 1)
        (1 : Matrix Unit Unit ℝ) := by
    ext (s | _) (t | _) <;> simp [min_comm]
  exact heq ▸ hcomp

/-- **Brownian Bridge Covariance Kernel on `ℝ≥0`**: `(s, t) ↦ min s t - min s 1 * min t 1` is a
positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_brownianBridge :
    IsCovarianceKernel (fun s t : ℝ≥0 ↦ min (s : ℝ) (t : ℝ) - min (s : ℝ) 1 * min (t : ℝ) 1) := by
  have hcond := isCovarianceKernel_condCovarianceKernel isCovarianceKernel_augmentedBlockKernel_min
  have heq : condCovarianceKernel
      (fun s t : ℝ≥0 ↦ min (s : ℝ) (t : ℝ))
      (fun (_ : Unit) (s : ℝ≥0) ↦ min (s : ℝ) 1)
      (1 : Matrix Unit Unit ℝ) =
      fun s t : ℝ≥0 ↦ min (s : ℝ) (t : ℝ) - min (s : ℝ) 1 * min (t : ℝ) 1 := by
    ext s t
    simp [Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one]
  exact heq ▸ hcond

/-- **1D Dirichlet Green's Kernel on `[0, 1]`**: `(x, x') ↦ min x x' - x * x'` on
`Set.Icc (0 : ℝ) 1` is a positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_brownianBridge_Icc :
    IsCovarianceKernel (fun x x' : Set.Icc (0 : ℝ) 1 ↦
      min (x : ℝ) (x' : ℝ) - (x : ℝ) * (x' : ℝ)) := by
  have hcomp := isCovarianceKernel_brownianBridge.comp
    (fun x : Set.Icc (0 : ℝ) 1 ↦ (⟨x.val, x.property.1⟩ : ℝ≥0))
  have heq : (fun x x' : Set.Icc (0 : ℝ) 1 ↦
      min ((⟨x.val, x.property.1⟩ : ℝ≥0) : ℝ) ((⟨x'.val, x'.property.1⟩ : ℝ≥0) : ℝ) -
        min ((⟨x.val, x.property.1⟩ : ℝ≥0) : ℝ) 1 * min ((⟨x'.val, x'.property.1⟩ : ℝ≥0) : ℝ) 1) =
      fun x x' : Set.Icc (0 : ℝ) 1 ↦ min (x : ℝ) (x' : ℝ) - (x : ℝ) * (x' : ℝ) := by
    ext x x'
    simp [min_eq_left x.property.2, min_eq_left x'.property.2]
  exact heq ▸ hcomp

end BrownianBridge

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Non-degenerate positive witness for `condProcessLaw`: conditioning centered pre-Brownian motion
on `B 1 = 2` yields a Gaussian process on `ℝ≥0 → ℝ` with mean `1` and variance `1 / 4` at
`t = 1 / 2`, satisfying `ω 1 = 2` almost surely. -/
theorem exists_condProcess_bridge_witness :
    ∃ (m : ℝ≥0 → ℝ) (k : ℝ≥0 → ℝ≥0 → ℝ) (c : Unit → ℝ≥0 → ℝ) (S : Matrix Unit Unit ℝ)
      (haug : IsCovarianceKernel (augmentedBlockKernel k c S)) (g₀ g : Unit → ℝ),
      let μ := condProcessLaw m k c S haug g₀ g
      IsGaussianProcess (fun t ω ↦ ω t) μ ∧
      ∫ ω, ω (1 / 2 : ℝ≥0) ∂μ = 1 ∧
      Var[fun ω ↦ ω (1 / 2 : ℝ≥0); μ] = 1 / 4 ∧
      (∀ᵐ ω ∂μ, ω 1 = 2) := by
  let m : ℝ≥0 → ℝ := 0
  let k : ℝ≥0 → ℝ≥0 → ℝ := fun s t ↦ min (s : ℝ) (t : ℝ)
  let c : Unit → ℝ≥0 → ℝ := fun _ s ↦ min (s : ℝ) 1
  let S : Matrix Unit Unit ℝ := 1
  let haug := isCovarianceKernel_augmentedBlockKernel_min
  let g₀ : Unit → ℝ := 0
  let g : Unit → ℝ := fun _ ↦ 2
  have hS : S.covariancePseudoInverse = 1 := by
    simp [S, Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one]
  refine ⟨m, k, c, S, haug, g₀, g, isGaussianProcess_eval_condProcessLaw m k c S haug g₀ g,
    ?_, ?_, ?_⟩
  · rw [integral_eval_condProcessLaw]; simp [m, c, g₀, g, hS]; norm_num
  · rw [variance_eval_condProcessLaw]; simp [k, c, hS]; norm_num
  · have hm1 : condMeanFun m c S g₀ g 1 = 2 := by simp [m, c, g₀, g, hS]
    have hv1 : condCovarianceKernel k c S 1 1 = 0 := by simp [k, c, hS]
    have hmap : (condProcessLaw m k c S haug g₀ g).map (fun ω ↦ ω 1) = Measure.dirac 2 := by
      rw [condProcessLaw_def, map_eval_gaussianProcessLaw, hm1, hv1]; simp
    have hset : {a : ℝ≥0 → ℝ | ¬a 1 = 2} = (fun ω : ℝ≥0 → ℝ ↦ ω 1) ⁻¹' ({(2 : ℝ)}ᶜ) := by
      ext ω; simp
    rw [ae_iff, hset, ← Measure.map_apply (measurable_pi_apply (1 : ℝ≥0))
      (measurableSet_singleton (2 : ℝ)).compl, hmap]
    simp

/-- Negative witness: even when `k` is a genuine covariance kernel and `S` is positive definite, a
cross-covariance `c` violating Cauchy–Schwarz (`sq_le_mul_diag`) causes
`augmentedBlockKernel k c S` to fail `IsCovarianceKernel` and produces a negative diagonal entry
in `condCovarianceKernel k c S`. -/
theorem exists_not_isCovarianceKernel_augmentedBlockKernel :
    ∃ (k : ℝ≥0 → ℝ≥0 → ℝ) (c : Unit → ℝ≥0 → ℝ) (S : Matrix Unit Unit ℝ),
      IsCovarianceKernel k ∧ S.PosDef ∧
        ¬ IsCovarianceKernel (augmentedBlockKernel k c S) ∧
        condCovarianceKernel k c S 1 1 < 0 ∧
        ¬ IsCovarianceKernel (condCovarianceKernel k c S) := by
  let k : ℝ≥0 → ℝ≥0 → ℝ := fun s t ↦ min (s : ℝ) (t : ℝ)
  let c : Unit → ℝ≥0 → ℝ := fun _ _ ↦ 2
  let S : Matrix Unit Unit ℝ := 1
  refine ⟨k, c, S, isCovarianceKernel_min, Matrix.PosDef.one, ?_, ?_, ?_⟩
  · intro haug
    have hcs := haug.sq_le_mul_diag (Sum.inl (1 : ℝ≥0)) (Sum.inr ())
    simp [k, c, S] at hcs
  · simp [k, c, S, Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one]; norm_num
  · intro hcond
    have hdiag := hcond.diag_nonneg (1 : ℝ≥0)
    simp [k, c, S, Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one] at hdiag
    norm_num at hdiag

end Witnesses

end ProbabilityTheory
