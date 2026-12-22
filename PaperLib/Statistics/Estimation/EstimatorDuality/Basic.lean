module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Posterior

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Hilbert-Space Duality Between Unbiased Estimation and Bayes Conditional Expectation

Hilbert-space $L^2$ duality between the unbiasedness (expectation) operator and the Bayes
(posterior expectation) operator for a prior probability measure $\pi$ on a measurable space
$\Theta$ and a Markov kernel $P : \Theta \to \mathcal{P}(X)$ into a measurable space $X$.

## Main declarations

- `PaperLib.ProbabilityTheory.jointModelMeasure`,
  `PaperLib.ProbabilityTheory.marginalModelMeasure`,
  `PaperLib.ProbabilityTheory.measurePreserving_fst_jointModelMeasure`,
  `PaperLib.ProbabilityTheory.measurePreserving_snd_jointModelMeasure`,
  `PaperLib.ProbabilityTheory.paramLiftL2`,
  `PaperLib.ProbabilityTheory.isClosed_paramLiftL2_range`,
  `PaperLib.ProbabilityTheory.dataLiftL2`,
  `PaperLib.ProbabilityTheory.isClosed_dataLiftL2_range`,
  `PaperLib.ProbabilityTheory.bayesRiskL2`: model laws, closed $L^2$ lifts, and quadratic Bayes
  risk.
- `PaperLib.ProbabilityTheory.unbiasedOp`, `PaperLib.ProbabilityTheory.bayesOp`,
  `PaperLib.ProbabilityTheory.unbiasedOp_const_one`,
  `PaperLib.ProbabilityTheory.bayesOp_const_one`,
  `PaperLib.ProbabilityTheory.norm_unbiasedOp_eq_one`,
  `PaperLib.ProbabilityTheory.norm_bayesOp_eq_one`,
  `PaperLib.ProbabilityTheory.adjoint_unbiasedOp_eq_bayesOp`,
  `PaperLib.ProbabilityTheory.adjoint_bayesOp_eq_unbiasedOp`,
  `PaperLib.ProbabilityTheory.inner_unbiasedOp_eq_inner_bayesOp`: operators, exact norms, and
  duality.
- `PaperLib.ProbabilityTheory.ae_integrable_of_memLp_marginal`,
  `PaperLib.ProbabilityTheory.memLp_integral_kernel_of_memLp_marginal`,
  `PaperLib.ProbabilityTheory.coeFn_unbiasedOp_ae_eq_integral`,
  `PaperLib.ProbabilityTheory.dataLiftL2_bayesOp_ae_eq_condExp`,
  `PaperLib.ProbabilityTheory.paramLiftL2_unbiasedOp_ae_eq_condExp`,
  `PaperLib.ProbabilityTheory.setIntegral_unbiasedOp_eq_joint`,
  `PaperLib.ProbabilityTheory.eq_unbiasedOp_iff_forall_setIntegral_eq`,
  `PaperLib.ProbabilityTheory.setIntegral_bayesOp_eq_joint`,
  `PaperLib.ProbabilityTheory.eq_bayesOp_iff_forall_setIntegral_eq`,
  `PaperLib.ProbabilityTheory.ae_integrable_posterior_of_memLp_prior`,
  `PaperLib.ProbabilityTheory.coeFn_bayesOp_ae_eq_integral_posterior`: integral,
  conditional-expectation, set-integral, and posterior representations.
- `PaperLib.ProbabilityTheory.bayesRiskL2_eq_add_norm_sub_unbiasedOp`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_eq_iInf_param_iff`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_eq_add_norm_sub_bayesOp`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_eq_iInf_data_iff`: Pythagorean optimality and variational
  characterizations.
- `PaperLib.ProbabilityTheory.orthogonal_range_unbiasedOp`,
  `PaperLib.ProbabilityTheory.topologicalClosure_range_unbiasedOp_eq_orthogonal_ker`,
  `PaperLib.ProbabilityTheory.orthogonal_range_bayesOp`,
  `PaperLib.ProbabilityTheory.topologicalClosure_range_bayesOp_eq_orthogonal_ker`,
  `PaperLib.ProbabilityTheory.existsUnique_decomp_param`,
  `PaperLib.ProbabilityTheory.existsUnique_decomp_data`,
  `PaperLib.ProbabilityTheory.isClosed_range_unbiasedOp_iff`,
  `PaperLib.ProbabilityTheory.existsUnique_decomp_param_of_isClosed`,
  `PaperLib.ProbabilityTheory.existsUnique_decomp_data_of_isClosed`,
  `PaperLib.ProbabilityTheory.unbiasedOp_range_eq_top_iff_of_isClosed`,
  `PaperLib.ProbabilityTheory.bayesOp_range_eq_top_iff_of_isClosed`,
  `PaperLib.ProbabilityTheory.isCompl_range_unbiasedOp_ker_of_isClosed`,
  `PaperLib.ProbabilityTheory.isCompl_range_bayesOp_ker_of_isClosed`,
  `PaperLib.ProbabilityTheory.isClosed_range_unbiasedOp_of_finiteDimensional`,
  `PaperLib.ProbabilityTheory.isClosed_range_bayesOp_of_finiteDimensional`,
  `PaperLib.ProbabilityTheory.bayesOp_eq_of_decomp`,
  `PaperLib.ProbabilityTheory.unbiasedOp_eq_of_decomp`,
  `PaperLib.ProbabilityTheory.norm_sub_eq_iInf_topologicalClosure_range_unbiasedOp`,
  `PaperLib.ProbabilityTheory.norm_sub_eq_iInf_topologicalClosure_range_bayesOp`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_bayesOp_add_norm_sq_of_decomp`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_bayesOp_lt_of_decomp`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_bayesOp_eq_inner_bias`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_bayesOp_eq_sub_norm_sq`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_eq_zero_iff_ae_eq`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_bayesOp_eq_zero_iff_ae_eq`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_eq_zero_of_unbiasedOp_bayesOp_eq`: orthogonal
  decompositions, closed-range surjectivity, metric projection, risk reduction, and bias–risk
  identity.

## References

- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, Springer, 1998.
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987.
* Siamak Noorbaloochi, Glen Meeden, *Unbiasedness and Bayes Estimation*, arXiv:1512.03508 (2015)
  (source licensed under CC0 1.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Joint model measure, marginals, $L^2$ lifts, and quadratic Bayes risk -/

section Carriers

variable {X Θ : Type*} [mX : MeasurableSpace X] [mΘ : MeasurableSpace Θ]

/-- Joint data–parameter probability measure `(π ⊗ₘ P).map Prod.swap` on `X × Θ`. -/
@[expose] noncomputable def jointModelMeasure (π : Measure Θ) (P : Kernel Θ X) : Measure (X × Θ) :=
  (π ⊗ₘ P).map Prod.swap

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.jointModelMeasure`. -/
@[grind =] theorem jointModelMeasure_def (π : Measure Θ) (P : Kernel Θ X) :
    jointModelMeasure π P = (π ⊗ₘ P).map Prod.swap := rfl

/-- Marginal data probability measure `P ∘ₘ π` on `X`. -/
@[expose] noncomputable def marginalModelMeasure (π : Measure Θ) (P : Kernel Θ X) : Measure X :=
  P ∘ₘ π

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.marginalModelMeasure`. -/
@[grind =] theorem marginalModelMeasure_def (π : Measure Θ) (P : Kernel Θ X) :
    marginalModelMeasure π P = P ∘ₘ π := rfl

section ModelInstances

variable (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]

/-- `PaperLib.ProbabilityTheory.jointModelMeasure π P` is a probability measure. -/
instance instIsProbabilityMeasureJointModelMeasure :
    IsProbabilityMeasure (jointModelMeasure π P) :=
  ⟨by rw [jointModelMeasure_def, Measure.map_apply measurable_swap .univ, preimage_univ,
    measure_univ]⟩

/-- `PaperLib.ProbabilityTheory.marginalModelMeasure π P` is a probability measure. -/
instance instIsProbabilityMeasureMarginalModelMeasure :
    IsProbabilityMeasure (marginalModelMeasure π P) := by
  rw [marginalModelMeasure_def]; infer_instance

/-- The first marginal of `PaperLib.ProbabilityTheory.jointModelMeasure π P` is `P ∘ₘ π`. -/
@[simp, grind =] theorem jointModelMeasure_map_fst :
    (jointModelMeasure π P).map Prod.fst = P ∘ₘ π := by
  change (jointModelMeasure π P).fst = P ∘ₘ π
  rw [jointModelMeasure_def, Measure.fst_map_swap, Measure.snd_compProd]

/-- The second marginal of `PaperLib.ProbabilityTheory.jointModelMeasure π P` is `π`. -/
@[simp, grind =] theorem jointModelMeasure_map_snd : (jointModelMeasure π P).map Prod.snd = π := by
  change (jointModelMeasure π P).snd = π
  rw [jointModelMeasure_def, Measure.snd_map_swap, Measure.fst_compProd]

/-- `Prod.fst` is measure-preserving from `jointModelMeasure π P` to `marginalModelMeasure π P`.
-/
theorem measurePreserving_fst_jointModelMeasure :
    MeasurePreserving Prod.fst (jointModelMeasure π P) (marginalModelMeasure π P) :=
  ⟨measurable_fst, (jointModelMeasure_map_fst π P).trans (marginalModelMeasure_def π P).symm⟩

/-- `Prod.snd` is measure-preserving from `jointModelMeasure π P` to `π`. -/
theorem measurePreserving_snd_jointModelMeasure :
    MeasurePreserving Prod.snd (jointModelMeasure π P) π :=
  ⟨measurable_snd, jointModelMeasure_map_snd π P⟩

/-- Isometric embedding of `Lp ℝ 2 π` into `Lp ℝ 2 (jointModelMeasure π P)` along `Prod.snd`. -/
@[expose] noncomputable def paramLiftL2 : Lp ℝ 2 π →ₗᵢ[ℝ] Lp ℝ 2 (jointModelMeasure π P) where
  toLinearMap := Lp.compMeasurePreservingₗ ℝ Prod.snd (measurePreserving_snd_jointModelMeasure π P)
  norm_map' γ := Lp.norm_compMeasurePreserving γ (measurePreserving_snd_jointModelMeasure π P)

/-- Definitional characterization of `PaperLib.ProbabilityTheory.paramLiftL2`. -/
@[grind =] theorem paramLiftL2_def (γ : Lp ℝ 2 π) :
    paramLiftL2 π P γ =
      Lp.compMeasurePreserving Prod.snd (measurePreserving_snd_jointModelMeasure π P) γ := rfl

/-- Almost-everywhere evaluation of `PaperLib.ProbabilityTheory.paramLiftL2 π P γ` on `X × Θ`. -/
theorem coeFn_paramLiftL2 (γ : Lp ℝ 2 π) :
    (paramLiftL2 π P γ : X × Θ → ℝ) =ᵐ[jointModelMeasure π P] fun p ↦ γ p.2 :=
  Lp.coeFn_compMeasurePreserving γ (measurePreserving_snd_jointModelMeasure π P)

/-- `PaperLib.ProbabilityTheory.paramLiftL2 π P` preserves the $L^2$ norm. -/
@[grind =] theorem norm_paramLiftL2 (γ : Lp ℝ 2 π) : ‖paramLiftL2 π P γ‖ = ‖γ‖ :=
  (paramLiftL2 π P).norm_map γ

/-- `PaperLib.ProbabilityTheory.paramLiftL2 π P` preserves the $L^2$ inner product. -/
@[grind =] theorem inner_paramLiftL2 (γ₁ γ₂ : Lp ℝ 2 π) :
    ⟪paramLiftL2 π P γ₁, paramLiftL2 π P γ₂⟫_ℝ = ⟪γ₁, γ₂⟫_ℝ := (paramLiftL2 π P).inner_map_map γ₁ γ₂

/-- The range of `PaperLib.ProbabilityTheory.paramLiftL2 π P` is closed in
`Lp ℝ 2 (jointModelMeasure π P)`. -/
theorem isClosed_paramLiftL2_range :
    IsClosed ((paramLiftL2 π P).toLinearMap.range : Set (Lp ℝ 2 (jointModelMeasure π P))) :=
  (paramLiftL2 π P).isometry.isClosedEmbedding.isClosed_range

/-- Isometric embedding of `Lp ℝ 2 (marginalModelMeasure π P)` into
`Lp ℝ 2 (jointModelMeasure π P)` along `Prod.fst`. -/
@[expose] noncomputable def dataLiftL2 :
    Lp ℝ 2 (marginalModelMeasure π P) →ₗᵢ[ℝ] Lp ℝ 2 (jointModelMeasure π P) where
  toLinearMap := Lp.compMeasurePreservingₗ ℝ Prod.fst (measurePreserving_fst_jointModelMeasure π P)
  norm_map' δ := Lp.norm_compMeasurePreserving δ (measurePreserving_fst_jointModelMeasure π P)

/-- Definitional characterization of `PaperLib.ProbabilityTheory.dataLiftL2`. -/
@[grind =] theorem dataLiftL2_def (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    dataLiftL2 π P δ =
      Lp.compMeasurePreserving Prod.fst (measurePreserving_fst_jointModelMeasure π P) δ := rfl

/-- Almost-everywhere evaluation of `PaperLib.ProbabilityTheory.dataLiftL2 π P δ` on `X × Θ`. -/
theorem coeFn_dataLiftL2 (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    (dataLiftL2 π P δ : X × Θ → ℝ) =ᵐ[jointModelMeasure π P] fun p ↦ δ p.1 :=
  Lp.coeFn_compMeasurePreserving δ (measurePreserving_fst_jointModelMeasure π P)

/-- `PaperLib.ProbabilityTheory.dataLiftL2 π P` preserves the $L^2$ norm. -/
@[grind =] theorem norm_dataLiftL2 (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    ‖dataLiftL2 π P δ‖ = ‖δ‖ := (dataLiftL2 π P).norm_map δ

/-- `PaperLib.ProbabilityTheory.dataLiftL2 π P` preserves the $L^2$ inner product. -/
@[grind =] theorem inner_dataLiftL2 (δ₁ δ₂ : Lp ℝ 2 (marginalModelMeasure π P)) :
    ⟪dataLiftL2 π P δ₁, dataLiftL2 π P δ₂⟫_ℝ = ⟪δ₁, δ₂⟫_ℝ := (dataLiftL2 π P).inner_map_map δ₁ δ₂

/-- The range of `PaperLib.ProbabilityTheory.dataLiftL2 π P` is closed in
`Lp ℝ 2 (jointModelMeasure π P)`. -/
theorem isClosed_dataLiftL2_range :
    IsClosed ((dataLiftL2 π P).toLinearMap.range : Set (Lp ℝ 2 (jointModelMeasure π P))) :=
  (dataLiftL2 π P).isometry.isClosedEmbedding.isClosed_range

/-- Quadratic Bayes risk `‖dataLiftL2 π P δ - paramLiftL2 π P γ‖ ^ 2`. -/
@[expose] noncomputable def bayesRiskL2 (δ : Lp ℝ 2 (marginalModelMeasure π P)) (γ : Lp ℝ 2 π) :
    ℝ :=
  ‖dataLiftL2 π P δ - paramLiftL2 π P γ‖ ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.bayesRiskL2`. -/
@[grind =] theorem bayesRiskL2_def (δ : Lp ℝ 2 (marginalModelMeasure π P)) (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P δ γ = ‖dataLiftL2 π P δ - paramLiftL2 π P γ‖ ^ 2 := rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.bayesRiskL2`. -/
theorem bayesRiskL2_nonneg (δ : Lp ℝ 2 (marginalModelMeasure π P)) (γ : Lp ℝ 2 π) :
    0 ≤ bayesRiskL2 π P δ γ := sq_nonneg _

/-- Integral representation of `PaperLib.ProbabilityTheory.bayesRiskL2` against the joint model
measure. -/
theorem bayesRiskL2_eq_integral (δ : Lp ℝ 2 (marginalModelMeasure π P)) (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P δ γ = ∫ p, (δ p.1 - γ p.2) ^ 2 ∂(jointModelMeasure π P) := by
  have hu_ae : ((dataLiftL2 π P δ - paramLiftL2 π P γ : Lp ℝ 2 (jointModelMeasure π P)) :
      X × Θ → ℝ) =ᵐ[jointModelMeasure π P] fun p ↦ δ p.1 - γ p.2 := by
    filter_upwards [Lp.coeFn_sub (dataLiftL2 π P δ) (paramLiftL2 π P γ),
      coeFn_dataLiftL2 π P δ, coeFn_paramLiftL2 π P γ] with p hp h1 h2
    rw [hp, Pi.sub_apply, h1, h2]
  rw [bayesRiskL2_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [hu_ae] with p hp
  rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end ModelInstances

end Carriers

/-! ### Unbiasedness operator, Bayes operator, and Hilbert-space adjoint duality -/

section Operators

variable {X Θ : Type*} [mX : MeasurableSpace X] [mΘ : MeasurableSpace Θ]
  (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]

/-- Unbiasedness (expectation) operator `L²(marginalModelMeasure π P) →L[ℝ] L²(π)`. -/
@[expose] noncomputable def unbiasedOp : Lp ℝ 2 (marginalModelMeasure π P) →L[ℝ] Lp ℝ 2 π :=
  (paramLiftL2 π P).toContinuousLinearMap.adjoint ∘L (dataLiftL2 π P).toContinuousLinearMap

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.unbiasedOp`. -/
@[grind =] theorem unbiasedOp_def :
    unbiasedOp π P =
      (paramLiftL2 π P).toContinuousLinearMap.adjoint ∘L (dataLiftL2 π P).toContinuousLinearMap :=
  rfl

/-- Bayes (posterior expectation) operator `L²(π) →L[ℝ] L²(marginalModelMeasure π P)`. -/
@[expose] noncomputable def bayesOp : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 (marginalModelMeasure π P) :=
  (dataLiftL2 π P).toContinuousLinearMap.adjoint ∘L (paramLiftL2 π P).toContinuousLinearMap

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.bayesOp`. -/
@[grind =] theorem bayesOp_def :
    bayesOp π P =
      (dataLiftL2 π P).toContinuousLinearMap.adjoint ∘L (paramLiftL2 π P).toContinuousLinearMap :=
  rfl

private lemma opNorm_adjoint_comp_linearIsometry_le {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (A : H₃ →ₗᵢ[ℝ] H₂) (B : H₁ →ₗᵢ[ℝ] H₂) :
    ‖A.toContinuousLinearMap.adjoint ∘L B.toContinuousLinearMap‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, ← mul_one 1]
  exact mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
    (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one

/-- `PaperLib.ProbabilityTheory.unbiasedOp π P` has operator norm at most `1`. -/
theorem norm_unbiasedOp_le_one : ‖unbiasedOp π P‖ ≤ 1 :=
  opNorm_adjoint_comp_linearIsometry_le (paramLiftL2 π P) (dataLiftL2 π P)

/-- `PaperLib.ProbabilityTheory.bayesOp π P` has operator norm at most `1`. -/
theorem norm_bayesOp_le_one : ‖bayesOp π P‖ ≤ 1 :=
  opNorm_adjoint_comp_linearIsometry_le (dataLiftL2 π P) (paramLiftL2 π P)

/-- Contraction bound `‖unbiasedOp π P δ‖ ≤ ‖δ‖`. -/
theorem norm_unbiasedOp_apply_le (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    ‖unbiasedOp π P δ‖ ≤ ‖δ‖ :=
  ((unbiasedOp π P).le_opNorm δ).trans <| mul_le_of_le_one_left (norm_nonneg δ)
    (norm_unbiasedOp_le_one π P)

/-- Contraction bound `‖bayesOp π P γ‖ ≤ ‖γ‖`. -/
theorem norm_bayesOp_apply_le (γ : Lp ℝ 2 π) : ‖bayesOp π P γ‖ ≤ ‖γ‖ :=
  ((bayesOp π P).le_opNorm γ).trans <| mul_le_of_le_one_left (norm_nonneg γ)
    (norm_bayesOp_le_one π P)

/-- The Hilbert-space adjoint of `unbiasedOp π P` is `bayesOp π P`. -/
@[simp, grind =] theorem adjoint_unbiasedOp_eq_bayesOp :
    (unbiasedOp π P).adjoint = bayesOp π P := by
  rw [unbiasedOp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    bayesOp_def]

/-- The Hilbert-space adjoint of `bayesOp π P` is `unbiasedOp π P`. -/
@[simp, grind =] theorem adjoint_bayesOp_eq_unbiasedOp :
    (bayesOp π P).adjoint = unbiasedOp π P := by
  rw [← adjoint_unbiasedOp_eq_bayesOp, ContinuousLinearMap.adjoint_adjoint]

/-- Adjoint duality inner-product identity `⟪γ, unbiasedOp π P δ⟫_ℝ = ⟪bayesOp π P γ, δ⟫_ℝ`. -/
theorem inner_unbiasedOp_eq_inner_bayesOp (γ : Lp ℝ 2 π) (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    ⟪γ, unbiasedOp π P δ⟫_ℝ = ⟪bayesOp π P γ, δ⟫_ℝ := by
  rw [← adjoint_bayesOp_eq_unbiasedOp, ContinuousLinearMap.adjoint_inner_right]

private lemma inner_unbiasedOp_eq_inner_lift (γ : Lp ℝ 2 π)
    (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    ⟪γ, unbiasedOp π P δ⟫_ℝ = ⟪paramLiftL2 π P γ, dataLiftL2 π P δ⟫_ℝ := by
  rw [unbiasedOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl

private lemma inner_lift_eq_inner_unbiasedOp (δ : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) : ⟪dataLiftL2 π P δ, paramLiftL2 π P γ⟫_ℝ = ⟪unbiasedOp π P δ, γ⟫_ℝ := by
  rw [real_inner_comm, ← inner_unbiasedOp_eq_inner_lift π P γ δ, real_inner_comm]

private lemma inner_bayesOp_eq_inner_lift (γ : Lp ℝ 2 π) (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    ⟪bayesOp π P γ, δ⟫_ℝ = ⟪paramLiftL2 π P γ, dataLiftL2 π P δ⟫_ℝ :=
  (inner_unbiasedOp_eq_inner_bayesOp π P γ δ).symm.trans (inner_unbiasedOp_eq_inner_lift π P γ δ)

private lemma inner_lift_eq_inner_bayesOp (δ : Lp ℝ 2 (marginalModelMeasure π P)) (γ : Lp ℝ 2 π) :
    ⟪dataLiftL2 π P δ, paramLiftL2 π P γ⟫_ℝ = ⟪δ, bayesOp π P γ⟫_ℝ := by
  rw [real_inner_comm, ← inner_bayesOp_eq_inner_lift π P γ δ, real_inner_comm]

private lemma paramLiftL2_const_one_eq_dataLiftL2_const_one :
    paramLiftL2 π P (Lp.const 2 π (1 : ℝ)) =
      dataLiftL2 π P (Lp.const 2 (marginalModelMeasure π P) (1 : ℝ)) := by
  rw [paramLiftL2_def, dataLiftL2_def, ← indicatorConstLp_univ (μ := π),
    ← indicatorConstLp_univ (μ := marginalModelMeasure π P),
    Lp.indicatorConstLp_compMeasurePreserving, Lp.indicatorConstLp_compMeasurePreserving]
  rfl

/-- `PaperLib.ProbabilityTheory.unbiasedOp π P` maps the constant function `1` in
`Lp ℝ 2 (marginalModelMeasure π P)` to the constant function `1` in `Lp ℝ 2 π`. -/
theorem unbiasedOp_const_one :
    unbiasedOp π P (Lp.const 2 (marginalModelMeasure π P) (1 : ℝ)) = Lp.const 2 π (1 : ℝ) := by
  refine ext_inner_left ℝ fun γ ↦ ?_
  rw [inner_unbiasedOp_eq_inner_lift, ← paramLiftL2_const_one_eq_dataLiftL2_const_one,
    inner_paramLiftL2]

/-- `PaperLib.ProbabilityTheory.bayesOp π P` maps the constant function `1` in `Lp ℝ 2 π` to the
constant function `1` in `Lp ℝ 2 (marginalModelMeasure π P)`. -/
theorem bayesOp_const_one :
    bayesOp π P (Lp.const 2 π (1 : ℝ)) = Lp.const 2 (marginalModelMeasure π P) (1 : ℝ) := by
  refine ext_inner_right ℝ fun δ ↦ ?_
  rw [inner_bayesOp_eq_inner_lift, paramLiftL2_const_one_eq_dataLiftL2_const_one,
    inner_dataLiftL2]

private lemma norm_lp_const_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : ‖Lp.const 2 μ (1 : ℝ)‖ = 1 := by
  rw [Lp.norm_const 2 μ (1 : ℝ) two_ne_zero, norm_one, probReal_univ, Real.one_rpow, mul_one]

/-- `PaperLib.ProbabilityTheory.unbiasedOp π P` has exact operator norm `1`. -/
theorem norm_unbiasedOp_eq_one : ‖unbiasedOp π P‖ = 1 := by
  refine le_antisymm (norm_unbiasedOp_le_one π P) ?_
  have h1 := (unbiasedOp π P).le_opNorm (Lp.const 2 (marginalModelMeasure π P) (1 : ℝ))
  rwa [unbiasedOp_const_one, norm_lp_const_one, norm_lp_const_one, mul_one] at h1

/-- `PaperLib.ProbabilityTheory.bayesOp π P` has exact operator norm `1`. -/
theorem norm_bayesOp_eq_one : ‖bayesOp π P‖ = 1 := by
  rw [← adjoint_unbiasedOp_eq_bayesOp, LinearIsometryEquiv.norm_map, norm_unbiasedOp_eq_one]

end Operators

/-! ### Integral, conditional-expectation, posterior, and variational characterizations -/

section Characterizations

variable {X Θ : Type*} [mX : MeasurableSpace X] [mΘ : MeasurableSpace Θ]

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let m : ℝ := ∫ x, f x ∂μ
  have h1 : ∫ x, ((f x ^ 2 - 2 * m * f x) + m ^ 2) ∂μ =
      (∫ x, f x ^ 2 ∂μ - 2 * m * m) + m ^ 2 := by
    rw [integral_add (f := fun x ↦ f x ^ 2 - 2 * m * f x) (g := fun _ ↦ m ^ 2)
        (hf2.sub (hf.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun x ↦ f x ^ 2) (g := fun x ↦ 2 * m * f x) hf2
        (hf.const_mul (2 * m)), integral_const_mul, integral_const, probReal_univ, one_smul]
  have hnonneg : 0 ≤ ∫ x, ((f x ^ 2 - 2 * m * f x) + m ^ 2) ∂μ :=
    integral_nonneg fun x ↦ by
      rw [show (f x ^ 2 - 2 * m * f x) + m ^ 2 = (f x - m) ^ 2 by ring]; exact sq_nonneg _
  linarith

/-- Any `f ∈ L²(marginalModelMeasure π P)` is `P θ`-integrable for `π`-almost every `θ`, without
requiring standard Borel assumptions. -/
theorem ae_integrable_of_memLp_marginal {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P] {f : X → ℝ}
    (hf : MemLp f 2 (marginalModelMeasure π P)) : ∀ᵐ θ ∂π, Integrable f (P θ) := by
  rw [marginalModelMeasure_def] at hf
  exact Measure.ae_integrable_of_integrable_comp (hf.integrable one_le_two)

/-- If `f ∈ L²(marginalModelMeasure π P)`, then `θ ↦ ∫ x, f x ∂(P θ)` lies in `L²(π)`, without
requiring standard Borel assumptions. -/
theorem memLp_integral_kernel_of_memLp_marginal {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P] {f : X → ℝ}
    (hf : MemLp f 2 (marginalModelMeasure π P)) : MemLp (fun θ ↦ ∫ x, f x ∂(P θ)) 2 π := by
  have hf' : MemLp f 2 (P ∘ₘ π) := by rwa [← marginalModelMeasure_def]
  have hf_int : Integrable f (P ∘ₘ π) := hf'.integrable one_le_two
  have hf2_int : Integrable (fun x ↦ f x ^ 2) (P ∘ₘ π) := hf'.integrable_sq
  have hmeas : AEStronglyMeasurable (fun θ ↦ ∫ x, f x ∂(P θ)) π := by
    have hcomp : AEStronglyMeasurable f ((P ∘ₖ Kernel.const Unit π) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]; exact hf'.aestronglyMeasurable
    simpa [Kernel.const_apply] using hcomp.integral_kernel_comp
  rw [memLp_two_iff_integrable_sq hmeas]
  have hdom : Integrable (fun θ ↦ ∫ x, f x ^ 2 ∂(P θ)) π := by
    simpa [Real.norm_eq_abs, sq_abs] using
      Measure.integrable_integral_norm_of_integrable_comp hf2_int
  refine hdom.mono' (hmeas.pow 2) ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp hf_int,
    Measure.ae_integrable_of_integrable_comp hf2_int] with θ hθ1 hθ2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_integral_le_integral_sq hθ1 hθ2

private lemma inner_lift_ae_prod (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (γ : Lp ℝ 2 π) (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    (fun p : X × Θ ↦ inner ℝ ((paramLiftL2 π P γ : X × Θ → ℝ) p)
      ((dataLiftL2 π P δ : X × Θ → ℝ) p)) =ᵐ[jointModelMeasure π P]
      fun p : X × Θ ↦ γ p.2 * δ p.1 := by
  filter_upwards [coeFn_paramLiftL2 π P γ, coeFn_dataLiftL2 π P δ] with p hp1 hp2
  rw [hp1, hp2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    mul_comm]

/-- Kernel-integral representation of `unbiasedOp π P δ` on general measurable spaces (no
standard Borel assumptions needed). -/
theorem coeFn_unbiasedOp_ae_eq_integral (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    (unbiasedOp π P δ : Θ → ℝ) =ᵐ[π] fun θ ↦ ∫ x, δ x ∂(P θ) := by
  let g : Θ → ℝ := fun θ ↦ ∫ x, δ x ∂(P θ)
  have hg : MemLp g 2 π := memLp_integral_kernel_of_memLp_marginal (Lp.memLp δ)
  let γ₀ : Lp ℝ 2 π := hg.toLp g
  have h_eq : unbiasedOp π P δ = γ₀ := by
    refine ext_inner_left ℝ fun γ ↦ ?_
    rw [inner_unbiasedOp_eq_inner_lift π P γ δ, L2.inner_def, L2.inner_def]
    have hprod_ae := inner_lift_ae_prod π P γ δ
    have hint_joint : Integrable (fun p : X × Θ ↦ γ p.2 * δ p.1) (jointModelMeasure π P) :=
      (L2.integrable_inner (𝕜 := ℝ) (paramLiftL2 π P γ) (dataLiftL2 π P δ)).congr hprod_ae
    have hint_compProd : Integrable (fun q : Θ × X ↦ γ q.1 * δ q.2) (π ⊗ₘ P) := by
      rw [jointModelMeasure_def] at hint_joint
      simpa [Function.comp_def] using (integrable_map_measure hint_joint.aestronglyMeasurable
        measurable_swap.aemeasurable).mp hint_joint
    have hswap : ∫ p : X × Θ, γ p.2 * δ p.1 ∂(jointModelMeasure π P) =
        ∫ q : Θ × X, γ q.1 * δ q.2 ∂(π ⊗ₘ P) := by
      rw [jointModelMeasure_def, integral_map measurable_swap.aemeasurable
        hint_joint.aestronglyMeasurable]; rfl
    have hrhs : ∫ θ, inner ℝ (γ θ) (γ₀ θ) ∂π = ∫ θ, γ θ * g θ ∂π := by
      refine integral_congr_ae ?_; filter_upwards [hg.coeFn_toLp] with θ hθ
      rw [hθ, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    rw [integral_congr_ae hprod_ae, hswap, Measure.integral_compProd hint_compProd, hrhs]
    exact integral_congr_ae <| (ae_integrable_of_memLp_marginal (Lp.memLp δ)).mono fun θ _ ↦
      integral_const_mul (γ θ) _
  exact (Lp.ext_iff.mp h_eq).trans hg.coeFn_toLp

private lemma setIntegral_preimage_eq_inner_lift_indicator {Z Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace Y] {μ : Measure Z} {ν : Measure Y}
    [IsFiniteMeasure ν] {proj : Z → Y} (hproj : MeasurePreserving proj μ ν)
    (L : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (hL_coe : ∀ v : Lp ℝ 2 ν, (L v : Z → ℝ) =ᵐ[μ] fun p ↦ v (proj p))
    (z : Lp ℝ 2 μ) {t : Set Y} (ht : MeasurableSet t) :
    ∫ p in proj ⁻¹' t, (z : Z → ℝ) p ∂μ =
      ⟪L (indicatorConstLp 2 ht (measure_ne_top ν t) (1 : ℝ)), z⟫_ℝ := by
  let ind : Lp ℝ 2 ν := indicatorConstLp 2 ht (measure_ne_top ν t) (1 : ℝ)
  have hind_lift : (L ind : Z → ℝ) =ᵐ[μ] (proj ⁻¹' t).indicator fun _ ↦ (1 : ℝ) := by
    filter_upwards [hL_coe ind, hproj.quasiMeasurePreserving.ae
      (indicatorConstLp_coeFn (μ := ν) (c := (1 : ℝ)) (hs := ht) (hμs := measure_ne_top ν t))]
      with p hp1 hp2; rw [hp1, hp2]; rfl
  rw [L2.inner_def, ← integral_indicator (hproj.measurable ht)]
  refine integral_congr_ae ?_; filter_upwards [hind_lift] with p hp
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, hp, mul_comm]
  by_cases hpt : p ∈ proj ⁻¹' t <;> simp [hpt]

private lemma setIntegral_eq_inner_indicator {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] (y : Lp ℝ 2 ν) {t : Set Y} (ht : MeasurableSet t) :
    ∫ a in t, (y : Y → ℝ) a ∂ν = ⟪indicatorConstLp 2 ht (measure_ne_top ν t) (1 : ℝ), y⟫_ℝ :=
  setIntegral_preimage_eq_inner_lift_indicator (MeasurePreserving.id ν) LinearIsometry.id
    (fun _ ↦ EventuallyEq.rfl) y ht

private lemma lp_eq_of_forall_setIntegral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u v : Lp ℝ 2 μ}
    (h : ∀ s, MeasurableSet s → ∫ a in s, (u : α → ℝ) a ∂μ = ∫ a in s, (v : α → ℝ) a ∂μ) :
    u = v := by
  rw [Lp.ext_iff]
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ ((Lp.memLp u).integrable one_le_two).integrableOn)
    (fun _ _ _ ↦ ((Lp.memLp v).integrable one_le_two).integrableOn)
    fun s hs _ ↦ h s hs

private lemma lift_condExp_of_adjoint {Y : Type*} [mY : MeasurableSpace Y]
    {μ : Measure (X × Θ)} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {proj : X × Θ → Y} (hproj : MeasurePreserving proj μ ν) (L : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (hL_coe : ∀ v : Lp ℝ 2 ν, (L v : X × Θ → ℝ) =ᵐ[μ] fun p ↦ v (proj p))
    (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν) (hadj : ∀ w : Lp ℝ 2 ν, ⟪L w, L v⟫_ℝ = ⟪L w, u⟫_ℝ) :
    (L v : X × Θ → ℝ) =ᵐ[μ] μ[u | mY.comap proj] := by
  have hm : mY.comap proj ≤ Prod.instMeasurableSpace := hproj.measurable.comap_le
  have hu_int : Integrable (u : X × Θ → ℝ) μ := (Lp.memLp u).integrable one_le_two
  have hv_int : Integrable (L v : X × Θ → ℝ) μ := (Lp.memLp (L v)).integrable one_le_two
  have hv_meas : AEStronglyMeasurable[mY.comap proj] (L v : X × Θ → ℝ) μ :=
    ((Lp.stronglyMeasurable v).comp_measurable
      (@Measurable.of_comap_le _ _ (mY.comap proj) mY proj le_rfl)).aestronglyMeasurable.congr
      (hL_coe v).symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hu_int (fun _ _ _ ↦ hv_int.integrableOn)
    (fun s hs _ ↦ ?_) hv_meas
  rcases hs with ⟨t, ht, rfl⟩
  rw [setIntegral_preimage_eq_inner_lift_indicator hproj L hL_coe (L v) ht,
    hadj (indicatorConstLp 2 ht (measure_ne_top ν t) (1 : ℝ)),
    ← setIntegral_preimage_eq_inner_lift_indicator hproj L hL_coe u ht]

/-- Conditional-expectation characterization of `dataLiftL2 π P (bayesOp π P γ)` on `X × Θ` with
respect to `mX.comap Prod.fst`. -/
theorem dataLiftL2_bayesOp_ae_eq_condExp (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (γ : Lp ℝ 2 π) :
    (dataLiftL2 π P (bayesOp π P γ) : X × Θ → ℝ) =ᵐ[jointModelMeasure π P]
      (jointModelMeasure π P)[fun p ↦ γ p.2 | mX.comap Prod.fst] :=
  (lift_condExp_of_adjoint (measurePreserving_fst_jointModelMeasure π P) (dataLiftL2 π P)
    (coeFn_dataLiftL2 π P) (paramLiftL2 π P γ) (bayesOp π P γ) fun w ↦ by
      rw [inner_dataLiftL2, inner_lift_eq_inner_bayesOp]).trans
    (condExp_congr_ae (coeFn_paramLiftL2 π P γ))

/-- Conditional-expectation characterization of `paramLiftL2 π P (unbiasedOp π P δ)` on `X × Θ`
with respect to `mΘ.comap Prod.snd`. -/
theorem paramLiftL2_unbiasedOp_ae_eq_condExp (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    (paramLiftL2 π P (unbiasedOp π P δ) : X × Θ → ℝ) =ᵐ[jointModelMeasure π P]
      (jointModelMeasure π P)[fun p ↦ δ p.1 | mΘ.comap Prod.snd] :=
  (lift_condExp_of_adjoint (measurePreserving_snd_jointModelMeasure π P) (paramLiftL2 π P)
    (coeFn_paramLiftL2 π P) (dataLiftL2 π P δ) (unbiasedOp π P δ) fun w ↦ by
      rw [inner_paramLiftL2, ← inner_unbiasedOp_eq_inner_lift]).trans
    (condExp_congr_ae (coeFn_dataLiftL2 π P δ))

/-- Set-integral characterization of `PaperLib.ProbabilityTheory.unbiasedOp π P δ` against
`PaperLib.ProbabilityTheory.jointModelMeasure π P` over parameter cylinders `univ ×ˢ B`. -/
theorem setIntegral_unbiasedOp_eq_joint (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    ∀ B, MeasurableSet B →
      ∫ θ in B, (unbiasedOp π P δ : Θ → ℝ) θ ∂π =
        ∫ p in univ ×ˢ B, (δ : X → ℝ) p.1 ∂(jointModelMeasure π P) := fun B hB ↦ by
  rw [setIntegral_eq_inner_indicator (unbiasedOp π P δ) hB, inner_unbiasedOp_eq_inner_lift,
    ← setIntegral_preimage_eq_inner_lift_indicator (measurePreserving_snd_jointModelMeasure π P)
      (paramLiftL2 π P) (coeFn_paramLiftL2 π P) (dataLiftL2 π P δ) hB,
    show Prod.snd ⁻¹' B = (univ : Set X) ×ˢ B by ext p; simp]
  exact setIntegral_congr_ae (MeasurableSet.univ.prod hB)
    ((coeFn_dataLiftL2 π P δ).mono fun _ hp _ ↦ hp)

/-- Uniqueness characterization of `PaperLib.ProbabilityTheory.unbiasedOp π P δ` in `Lp ℝ 2 π` via
parameter cylinder set integrals against `PaperLib.ProbabilityTheory.jointModelMeasure π P`. -/
theorem eq_unbiasedOp_iff_forall_setIntegral_eq (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (δ : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) :
    γ = unbiasedOp π P δ ↔
      ∀ B, MeasurableSet B →
        ∫ θ in B, (γ : Θ → ℝ) θ ∂π =
          ∫ p in univ ×ˢ B, (δ : X → ℝ) p.1 ∂(jointModelMeasure π P) :=
  ⟨fun h B hB ↦ h ▸ setIntegral_unbiasedOp_eq_joint π P δ B hB,
    fun h ↦ lp_eq_of_forall_setIntegral_eq fun B hB ↦
      (h B hB).trans (setIntegral_unbiasedOp_eq_joint π P δ B hB).symm⟩

/-- Set-integral characterization of `PaperLib.ProbabilityTheory.bayesOp π P γ` against
`PaperLib.ProbabilityTheory.jointModelMeasure π P` over data cylinders `A ×ˢ univ`. -/
theorem setIntegral_bayesOp_eq_joint (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (γ : Lp ℝ 2 π) :
    ∀ A, MeasurableSet A →
      ∫ x in A, (bayesOp π P γ : X → ℝ) x ∂(marginalModelMeasure π P) =
        ∫ p in A ×ˢ univ, (γ : Θ → ℝ) p.2 ∂(jointModelMeasure π P) := fun A hA ↦ by
  rw [setIntegral_eq_inner_indicator (bayesOp π P γ) hA, real_inner_comm,
    inner_bayesOp_eq_inner_lift, real_inner_comm, ← setIntegral_preimage_eq_inner_lift_indicator
      (measurePreserving_fst_jointModelMeasure π P) (dataLiftL2 π P) (coeFn_dataLiftL2 π P)
      (paramLiftL2 π P γ) hA,
    show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Θ) by ext p; simp]
  exact setIntegral_congr_ae (hA.prod MeasurableSet.univ)
    ((coeFn_paramLiftL2 π P γ).mono fun _ hp _ ↦ hp)

/-- Uniqueness characterization of `PaperLib.ProbabilityTheory.bayesOp π P γ` in
`Lp ℝ 2 (marginalModelMeasure π P)` via data cylinder set integrals against
`PaperLib.ProbabilityTheory.jointModelMeasure π P`. -/
theorem eq_bayesOp_iff_forall_setIntegral_eq (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (γ : Lp ℝ 2 π)
    (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    δ = bayesOp π P γ ↔
      ∀ A, MeasurableSet A →
        ∫ x in A, (δ : X → ℝ) x ∂(marginalModelMeasure π P) =
          ∫ p in A ×ˢ univ, (γ : Θ → ℝ) p.2 ∂(jointModelMeasure π P) :=
  ⟨fun h A hA ↦ h ▸ setIntegral_bayesOp_eq_joint π P γ A hA,
    fun h ↦ lp_eq_of_forall_setIntegral_eq fun A hA ↦
      (h A hA).trans (setIntegral_bayesOp_eq_joint π P γ A hA).symm⟩

/-- Any `γ ∈ L²(π)` is integrable against the posterior kernel fiber `(P†π) x` for
`marginalModelMeasure π P`-almost every `x` on nonempty standard Borel parameter spaces. -/
theorem ae_integrable_posterior_of_memLp_prior [StandardBorelSpace Θ] [Nonempty Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P] (γ : Lp ℝ 2 π) :
    ∀ᵐ x ∂(marginalModelMeasure π P), Integrable (γ : Θ → ℝ) ((P†π) x) := by
  refine ae_integrable_of_memLp_marginal ?_
  rw [marginalModelMeasure_def, marginalModelMeasure_def, posterior_comp_self]
  exact Lp.memLp γ

/-- Posterior-kernel integral representation of `bayesOp π P γ` on nonempty standard Borel
parameter spaces. -/
theorem coeFn_bayesOp_ae_eq_integral_posterior [StandardBorelSpace Θ] [Nonempty Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P] (γ : Lp ℝ 2 π) :
    (bayesOp π P γ : X → ℝ) =ᵐ[marginalModelMeasure π P] fun x ↦ ∫ θ, γ θ ∂((P†π) x) := by
  let μX := marginalModelMeasure π P; let Q := P†π
  have hQ_comp : marginalModelMeasure μX Q = π := by
    simp only [μX, Q, marginalModelMeasure_def, posterior_comp_self]
  have hQ_joint : μX ⊗ₘ Q = jointModelMeasure π P := by
    simp only [μX, Q, marginalModelMeasure_def, jointModelMeasure_def,
      compProd_posterior_eq_map_swap]
  have hγ_marg : MemLp (γ : Θ → ℝ) 2 (marginalModelMeasure μX Q) := by
    rw [hQ_comp]; exact Lp.memLp γ
  let g : X → ℝ := fun x ↦ ∫ θ, γ θ ∂(Q x)
  have hg : MemLp g 2 μX := memLp_integral_kernel_of_memLp_marginal hγ_marg
  let δ₀ : Lp ℝ 2 μX := hg.toLp g
  have h_eq : bayesOp π P γ = δ₀ := by
    refine ext_inner_right ℝ fun δ ↦ ?_
    rw [inner_bayesOp_eq_inner_lift π P γ δ, L2.inner_def, L2.inner_def]
    have hprod_ae := inner_lift_ae_prod π P γ δ
    have hint_cp : Integrable (fun p : X × Θ ↦ γ p.2 * δ p.1) (μX ⊗ₘ Q) := hQ_joint.symm ▸
      (L2.integrable_inner (𝕜 := ℝ) (paramLiftL2 π P γ) (dataLiftL2 π P δ)).congr hprod_ae
    have hlhs : ∫ p : X × Θ, γ p.2 * δ p.1 ∂(jointModelMeasure π P) = ∫ x, g x * δ x ∂μX := by
      rw [← hQ_joint, Measure.integral_compProd hint_cp]
      exact integral_congr_ae (ae_of_all _ fun x ↦ integral_mul_const (δ x) (γ : Θ → ℝ))
    have hrhs : ∫ x, inner ℝ (δ₀ x) (δ x) ∂μX = ∫ x, g x * δ x ∂μX := by
      refine integral_congr_ae ?_; filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    rw [integral_congr_ae hprod_ae, hlhs, hrhs]
  exact (Lp.ext_iff.mp h_eq).trans hg.coeFn_toLp

/-! #### Variational optimality characterizations -/

variable (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]

/-- Pythagorean Bayes-risk decomposition around `PaperLib.ProbabilityTheory.unbiasedOp π P δ`. -/
theorem bayesRiskL2_eq_add_norm_sub_unbiasedOp (δ : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P δ γ = bayesRiskL2 π P δ (unbiasedOp π P δ) + ‖unbiasedOp π P δ - γ‖ ^ 2 := by
  let u := dataLiftL2 π P δ - paramLiftL2 π P (unbiasedOp π P δ)
  let v := paramLiftL2 π P (unbiasedOp π P δ - γ)
  have huv_eq : dataLiftL2 π P δ - paramLiftL2 π P γ = u + v := by
    dsimp only [u, v]; rw [map_sub]; abel
  have huv_inner : ⟪u, v⟫_ℝ = 0 := by
    dsimp only [u, v]
    rw [inner_sub_left, inner_lift_eq_inner_unbiasedOp, inner_paramLiftL2, sub_self]
  rw [bayesRiskL2_def, huv_eq, norm_add_sq_real, huv_inner, mul_zero, add_zero, bayesRiskL2_def,
    norm_paramLiftL2]

/-- `unbiasedOp π P δ` minimizes `bayesRiskL2 π P δ γ` over `γ : Lp ℝ 2 π`. -/
theorem bayesRiskL2_ge_bayesRiskL2_unbiasedOp (δ : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) : bayesRiskL2 π P δ (unbiasedOp π P δ) ≤ bayesRiskL2 π P δ γ := by
  linarith [bayesRiskL2_eq_add_norm_sub_unbiasedOp π P δ γ, sq_nonneg ‖unbiasedOp π P δ - γ‖]

/-- Global minimizer characterization of `unbiasedOp π P δ` in `Lp ℝ 2 π`. -/
theorem forall_bayesRiskL2_le_iff_eq_unbiasedOp (δ : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) :
    (∀ γ' : Lp ℝ 2 π, bayesRiskL2 π P δ γ ≤ bayesRiskL2 π P δ γ') ↔ unbiasedOp π P δ = γ := by
  refine ⟨fun hmin ↦ ?_, fun h γ' ↦ h ▸ bayesRiskL2_ge_bayesRiskL2_unbiasedOp π P δ γ'⟩
  have heq := le_antisymm (hmin (unbiasedOp π P δ)) (bayesRiskL2_ge_bayesRiskL2_unbiasedOp π P δ γ)
  rwa [bayesRiskL2_eq_add_norm_sub_unbiasedOp, add_eq_left, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero] at heq

/-- Infimum attainment characterization of `unbiasedOp π P δ` in `Lp ℝ 2 π`. -/
theorem bayesRiskL2_eq_iInf_param_iff (δ : Lp ℝ 2 (marginalModelMeasure π P)) (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P δ γ = (⨅ γ' : Lp ℝ 2 π, bayesRiskL2 π P δ γ') ↔ unbiasedOp π P δ = γ := by
  have hiInf : (⨅ γ' : Lp ℝ 2 π, bayesRiskL2 π P δ γ') = bayesRiskL2 π P δ (unbiasedOp π P δ) :=
    le_antisymm (ciInf_le ⟨0, Set.forall_mem_range.2 fun γ' ↦ bayesRiskL2_nonneg π P δ γ'⟩ _)
      (le_ciInf fun γ' ↦ bayesRiskL2_ge_bayesRiskL2_unbiasedOp π P δ γ')
  rw [hiInf, bayesRiskL2_eq_add_norm_sub_unbiasedOp, add_eq_left, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

/-- Pythagorean Bayes-risk decomposition around `PaperLib.ProbabilityTheory.bayesOp π P γ`. -/
theorem bayesRiskL2_eq_add_norm_sub_bayesOp (δ : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P δ γ = bayesRiskL2 π P (bayesOp π P γ) γ + ‖δ - bayesOp π P γ‖ ^ 2 := by
  let u := dataLiftL2 π P (bayesOp π P γ) - paramLiftL2 π P γ
  let v := dataLiftL2 π P (δ - bayesOp π P γ)
  have huv_eq : dataLiftL2 π P δ - paramLiftL2 π P γ = u + v := by
    dsimp only [u, v]; rw [map_sub]; abel
  have huv_inner : ⟪u, v⟫_ℝ = 0 := by
    dsimp only [u, v]
    rw [inner_sub_left, inner_dataLiftL2, ← inner_bayesOp_eq_inner_lift, sub_self]
  rw [bayesRiskL2_def, huv_eq, norm_add_sq_real, huv_inner, mul_zero, add_zero, bayesRiskL2_def,
    norm_dataLiftL2]

/-- `bayesOp π P γ` minimizes `bayesRiskL2 π P δ γ` over
`δ : Lp ℝ 2 (marginalModelMeasure π P)`. -/
theorem bayesRiskL2_ge_bayesRiskL2_bayesOp (δ : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) : bayesRiskL2 π P (bayesOp π P γ) γ ≤ bayesRiskL2 π P δ γ := by
  linarith [bayesRiskL2_eq_add_norm_sub_bayesOp π P δ γ, sq_nonneg ‖δ - bayesOp π P γ‖]

/-- Global minimizer characterization of `bayesOp π P γ` in
`Lp ℝ 2 (marginalModelMeasure π P)`. -/
theorem forall_bayesRiskL2_le_iff_eq_bayesOp (δ : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) :
    (∀ δ' : Lp ℝ 2 (marginalModelMeasure π P), bayesRiskL2 π P δ γ ≤ bayesRiskL2 π P δ' γ) ↔
      bayesOp π P γ = δ := by
  refine ⟨fun hmin ↦ ?_, fun h δ' ↦ h ▸ bayesRiskL2_ge_bayesRiskL2_bayesOp π P δ' γ⟩
  have heq := le_antisymm (hmin (bayesOp π P γ)) (bayesRiskL2_ge_bayesRiskL2_bayesOp π P δ γ)
  rwa [bayesRiskL2_eq_add_norm_sub_bayesOp, add_eq_left, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm] at heq

/-- Infimum attainment characterization of `bayesOp π P γ` in
`Lp ℝ 2 (marginalModelMeasure π P)`. -/
theorem bayesRiskL2_eq_iInf_data_iff (δ : Lp ℝ 2 (marginalModelMeasure π P)) (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P δ γ = (⨅ δ' : Lp ℝ 2 (marginalModelMeasure π P), bayesRiskL2 π P δ' γ) ↔
      bayesOp π P γ = δ := by
  have hiInf : (⨅ δ' : Lp ℝ 2 (marginalModelMeasure π P), bayesRiskL2 π P δ' γ) =
      bayesRiskL2 π P (bayesOp π P γ) γ :=
    le_antisymm (ciInf_le ⟨0, Set.forall_mem_range.2 fun δ' ↦ bayesRiskL2_nonneg π P δ' γ⟩ _)
      (le_ciInf fun δ' ↦ bayesRiskL2_ge_bayesRiskL2_bayesOp π P δ' γ)
  rw [hiInf, bayesRiskL2_eq_add_norm_sub_bayesOp, add_eq_left, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm]

end Characterizations

/-! ### Orthogonal decompositions, closed-range specializations, and risk reduction -/

section OrthogonalDecomposition

variable {X Θ : Type*} [mX : MeasurableSpace X] [mΘ : MeasurableSpace Θ]

section General

variable (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]

/-- The orthogonal complement of `(unbiasedOp π P).range` equals `(bayesOp π P).ker`. -/
theorem orthogonal_range_unbiasedOp : (unbiasedOp π P).rangeᗮ = (bayesOp π P).ker := by
  simpa only [adjoint_unbiasedOp_eq_bayesOp] using (unbiasedOp π P).orthogonal_range

/-- Orthogonal complement of `(unbiasedOp π P).range.topologicalClosure` is `(bayesOp π P).ker`.
-/
theorem topologicalClosure_range_unbiasedOp_orthogonal :
    (unbiasedOp π P).range.topologicalClosureᗮ = (bayesOp π P).ker := by
  rw [← (unbiasedOp π P).range.orthogonal_orthogonal_eq_closure,
    Submodule.triorthogonal_eq_orthogonal, orthogonal_range_unbiasedOp]

/-- The closure of `(unbiasedOp π P).range` equals `(bayesOp π P).kerᗮ`. -/
theorem topologicalClosure_range_unbiasedOp_eq_orthogonal_ker :
    (unbiasedOp π P).range.topologicalClosure = (bayesOp π P).kerᗮ := by
  simpa only [adjoint_bayesOp_eq_unbiasedOp] using ((bayesOp π P).orthogonal_ker).symm

/-- The orthogonal complement of `(bayesOp π P).range` equals `(unbiasedOp π P).ker`. -/
theorem orthogonal_range_bayesOp : (bayesOp π P).rangeᗮ = (unbiasedOp π P).ker := by
  simpa only [adjoint_bayesOp_eq_unbiasedOp] using (bayesOp π P).orthogonal_range

/-- Orthogonal complement of `(bayesOp π P).range.topologicalClosure` is `(unbiasedOp π P).ker`.
-/
theorem topologicalClosure_range_bayesOp_orthogonal :
    (bayesOp π P).range.topologicalClosureᗮ = (unbiasedOp π P).ker := by
  rw [← (bayesOp π P).range.orthogonal_orthogonal_eq_closure,
    Submodule.triorthogonal_eq_orthogonal, orthogonal_range_bayesOp]

/-- The closure of `(bayesOp π P).range` equals `(unbiasedOp π P).kerᗮ`. -/
theorem topologicalClosure_range_bayesOp_eq_orthogonal_ker :
    (bayesOp π P).range.topologicalClosure = (unbiasedOp π P).kerᗮ := by
  simpa only [adjoint_unbiasedOp_eq_bayesOp] using ((unbiasedOp π P).orthogonal_ker).symm

/-- `(unbiasedOp π P).range` is dense in `Lp ℝ 2 π` iff `(bayesOp π P).ker = ⊥`. -/
theorem topologicalClosure_range_unbiasedOp_eq_top_iff :
    (unbiasedOp π P).range.topologicalClosure = ⊤ ↔ (bayesOp π P).ker = ⊥ := by
  rw [Submodule.topologicalClosure_eq_top_iff, orthogonal_range_unbiasedOp]

/-- `(bayesOp π P).range` is dense in `Lp ℝ 2 (marginalModelMeasure π P)` iff
`(unbiasedOp π P).ker = ⊥`. -/
theorem topologicalClosure_range_bayesOp_eq_top_iff :
    (bayesOp π P).range.topologicalClosure = ⊤ ↔ (unbiasedOp π P).ker = ⊥ := by
  rw [Submodule.topologicalClosure_eq_top_iff, orthogonal_range_bayesOp]

private lemma existsUnique_orthogonal_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Submodule ℝ H) (hK : IsClosed (K : Set H))
    (x : H) :
    ∃! p : H × H, p.1 ∈ K ∧ p.2 ∈ Kᗮ ∧ x = p.1 + p.2 ∧ ⟪p.1, p.2⟫_ℝ = 0 ∧
      ‖x‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have : CompleteSpace K := hK.completeSpace_coe
  let p₁ := K.starProjection x; let p₂ := x - p₁
  have hp₁ : p₁ ∈ K := Submodule.starProjection_apply_mem K x
  have hp₂ : p₂ ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hsum : x = p₁ + p₂ := (add_sub_cancel p₁ x).symm
  have hinner : ⟪p₁, p₂⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hp₁ hp₂
  refine ⟨(p₁, p₂), ⟨hp₁, hp₂, hsum, hinner, by
    conv_lhs => rw [hsum, norm_add_sq_real, hinner, mul_zero, add_zero]⟩, ?_⟩
  rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂, hqsum, -, -⟩
  have hdiff : q₁ - p₁ = p₂ - q₂ := by
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← hqsum, hsum]; abel
  have hq₁_eq : q₁ = p₁ := sub_eq_zero.mp (Submodule.disjoint_def.mp K.orthogonal_disjoint _
    (K.sub_mem hq₁ hp₁) (hdiff ▸ Kᗮ.sub_mem hp₂ hq₂))
  exact Prod.ext hq₁_eq (add_left_cancel ((hq₁_eq ▸ hqsum).symm.trans hsum))

/-- Unique orthogonal decomposition of `γ : Lp ℝ 2 π` along
`(unbiasedOp π P).range.topologicalClosure` and `(bayesOp π P).ker`. -/
theorem existsUnique_decomp_param (γ : Lp ℝ 2 π) :
    ∃! p : Lp ℝ 2 π × Lp ℝ 2 π,
      p.1 ∈ (unbiasedOp π P).range.topologicalClosure ∧ p.2 ∈ (bayesOp π P).ker ∧
      γ = p.1 + p.2 ∧ ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖γ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simpa only [topologicalClosure_range_unbiasedOp_orthogonal] using
    existsUnique_orthogonal_decomp (unbiasedOp π P).range.topologicalClosure
      (unbiasedOp π P).range.isClosed_topologicalClosure γ

/-- Unique orthogonal decomposition of `δ : Lp ℝ 2 (marginalModelMeasure π P)` along
`(bayesOp π P).range.topologicalClosure` and `(unbiasedOp π P).ker`. -/
theorem existsUnique_decomp_data (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    ∃! p : Lp ℝ 2 (marginalModelMeasure π P) × Lp ℝ 2 (marginalModelMeasure π P),
      p.1 ∈ (bayesOp π P).range.topologicalClosure ∧ p.2 ∈ (unbiasedOp π P).ker ∧
      δ = p.1 + p.2 ∧ ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖δ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simpa only [topologicalClosure_range_bayesOp_orthogonal] using
    existsUnique_orthogonal_decomp (bayesOp π P).range.topologicalClosure
      (bayesOp π P).range.isClosed_topologicalClosure δ

end General

/-- `(unbiasedOp π P).range` is closed in `Lp ℝ 2 π` iff `(bayesOp π P).range` is closed in
`Lp ℝ 2 (marginalModelMeasure π P)`. -/
theorem isClosed_range_unbiasedOp_iff (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] :
    IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π)) ↔
      IsClosed ((bayesOp π P).range : Set (Lp ℝ 2 (marginalModelMeasure π P))) := by
  simpa only [adjoint_unbiasedOp_eq_bayesOp] using
    (ContinuousLinearMap.isClosed_range_adjoint_iff (unbiasedOp π P)).symm

/-- Closed-range specialization of `PaperLib.ProbabilityTheory.existsUnique_decomp_param`. -/
theorem existsUnique_decomp_param_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π))) (γ : Lp ℝ 2 π) :
    ∃! p : Lp ℝ 2 π × Lp ℝ 2 π,
      p.1 ∈ (unbiasedOp π P).range ∧ p.2 ∈ (bayesOp π P).ker ∧ γ = p.1 + p.2 ∧
      ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖γ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simpa only [hclosed.submodule_topologicalClosure_eq] using existsUnique_decomp_param π P γ

/-- Closed-range specialization of `PaperLib.ProbabilityTheory.existsUnique_decomp_data`. -/
theorem existsUnique_decomp_data_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((bayesOp π P).range : Set (Lp ℝ 2 (marginalModelMeasure π P))))
    (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    ∃! p : Lp ℝ 2 (marginalModelMeasure π P) × Lp ℝ 2 (marginalModelMeasure π P),
      p.1 ∈ (bayesOp π P).range ∧ p.2 ∈ (unbiasedOp π P).ker ∧ δ = p.1 + p.2 ∧
      ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖δ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simpa only [hclosed.submodule_topologicalClosure_eq] using existsUnique_decomp_data π P δ

/-- Under closedness of `(unbiasedOp π P).range`, surjectivity of `unbiasedOp π P` is equivalent
to injectivity of `bayesOp π P`. -/
theorem unbiasedOp_range_eq_top_iff_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π))) :
    (unbiasedOp π P).range = ⊤ ↔ (bayesOp π P).ker = ⊥ := by
  rw [← hclosed.submodule_topologicalClosure_eq, topologicalClosure_range_unbiasedOp_eq_top_iff]

/-- Under closedness of `(bayesOp π P).range`, surjectivity of `bayesOp π P` is equivalent to
injectivity of `unbiasedOp π P`. -/
theorem bayesOp_range_eq_top_iff_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((bayesOp π P).range : Set (Lp ℝ 2 (marginalModelMeasure π P)))) :
    (bayesOp π P).range = ⊤ ↔ (unbiasedOp π P).ker = ⊥ := by
  rw [← hclosed.submodule_topologicalClosure_eq, topologicalClosure_range_bayesOp_eq_top_iff]

/-- Closed-range orthogonal complementary decomposition of `Lp ℝ 2 π` into
`(unbiasedOp π P).range` and `(bayesOp π P).ker`. -/
theorem isCompl_range_unbiasedOp_ker_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π))) :
    IsCompl (unbiasedOp π P).range (bayesOp π P).ker := by
  have : CompleteSpace ((unbiasedOp π P).range) := hclosed.completeSpace_coe
  rw [← orthogonal_range_unbiasedOp π P]; exact Submodule.isCompl_orthogonal _

/-- Closed-range orthogonal complementary decomposition of `Lp ℝ 2 (marginalModelMeasure π P)`
into `(bayesOp π P).range` and `(unbiasedOp π P).ker`. -/
theorem isCompl_range_bayesOp_ker_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((bayesOp π P).range : Set (Lp ℝ 2 (marginalModelMeasure π P)))) :
    IsCompl (bayesOp π P).range (unbiasedOp π P).ker := by
  have : CompleteSpace ((bayesOp π P).range) := hclosed.completeSpace_coe
  rw [← orthogonal_range_bayesOp π P]; exact Submodule.isCompl_orthogonal _

/-- `(unbiasedOp π P).range` is closed whenever `Lp ℝ 2 π` is finite-dimensional. -/
theorem isClosed_range_unbiasedOp_of_finiteDimensional (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] [FiniteDimensional ℝ (Lp ℝ 2 π)] :
    IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π)) :=
  (unbiasedOp π P).range.isClosed_of_finiteDimensional

/-- `(unbiasedOp π P).range` is closed whenever `Lp ℝ 2 (marginalModelMeasure π P)` is
finite-dimensional. -/
theorem isClosed_range_unbiasedOp_of_finiteDimensional_data (π : Measure Θ)
    [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]
    [FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure π P))] :
    IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π)) :=
  (unbiasedOp π P).range.isClosed_of_finiteDimensional

/-- `(bayesOp π P).range` is closed whenever `Lp ℝ 2 (marginalModelMeasure π P)` is
finite-dimensional. -/
theorem isClosed_range_bayesOp_of_finiteDimensional (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] [FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure π P))] :
    IsClosed ((bayesOp π P).range : Set (Lp ℝ 2 (marginalModelMeasure π P))) :=
  (bayesOp π P).range.isClosed_of_finiteDimensional

/-- `(bayesOp π P).range` is closed whenever `Lp ℝ 2 π` is finite-dimensional. -/
theorem isClosed_range_bayesOp_of_finiteDimensional_param (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] [FiniteDimensional ℝ (Lp ℝ 2 π)] :
    IsClosed ((bayesOp π P).range : Set (Lp ℝ 2 (marginalModelMeasure π P))) :=
  (bayesOp π P).range.isClosed_of_finiteDimensional

/-- Projecting out `α ∈ (bayesOp π P).ker` leaves `bayesOp π P γ` unchanged. -/
theorem bayesOp_eq_of_decomp {π : Measure Θ} {P : Kernel Θ X} [IsProbabilityMeasure π]
    [IsMarkovKernel P] {γ γ_e α : Lp ℝ 2 π} (hdecomp : γ = γ_e + α)
    (hα : α ∈ (bayesOp π P).ker) : bayesOp π P γ = bayesOp π P γ_e := by
  change bayesOp π P α = 0 at hα; rw [hdecomp, map_add, hα, add_zero]

/-- Projecting out `δ_0 ∈ (unbiasedOp π P).ker` leaves `unbiasedOp π P δ` unchanged. -/
theorem unbiasedOp_eq_of_decomp {π : Measure Θ} {P : Kernel Θ X} [IsProbabilityMeasure π]
    [IsMarkovKernel P] {δ δ_π δ_0 : Lp ℝ 2 (marginalModelMeasure π P)}
    (hdecomp : δ = δ_π + δ_0) (hδ₀ : δ_0 ∈ (unbiasedOp π P).ker) :
    unbiasedOp π P δ = unbiasedOp π P δ_π := by
  change unbiasedOp π P δ_0 = 0 at hδ₀; rw [hdecomp, map_add, hδ₀, add_zero]

private lemma norm_sub_eq_iInf_submodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Submodule ℝ H) {x x₁ x₂ : H}
    (hdecomp : x = x₁ + x₂) (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ Kᗮ) :
    ‖x - x₁‖ = ⨅ y : K, ‖x - (y : H)‖ := by
  have hle (y : K) : ‖x - x₁‖ ≤ ‖x - (y : H)‖ := by
    have hsum : x - (y : H) = (x₁ - (y : H)) + x₂ := by rw [hdecomp]; abel
    have horth := Submodule.inner_right_of_mem_orthogonal (K.sub_mem hx₁ y.property) hx₂
    have hsq : ‖x - x₁‖ ^ 2 ≤ ‖x - (y : H)‖ ^ 2 := by
      rw [show x - x₁ = x₂ by rw [hdecomp]; abel, hsum, norm_add_sq_real, horth, mul_zero,
        add_zero]
      linarith [sq_nonneg ‖x₁ - (y : H)‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have : Nonempty K := ⟨⟨x₁, hx₁⟩⟩
  exact le_antisymm (le_ciInf hle) (ciInf_le (f := fun y : K ↦ ‖x - (y : H)‖)
    ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨x₁, hx₁⟩)

/-- Metric-projection optimality in `Lp ℝ 2 π`: for `γ = γ_e + α` with
`γ_e ∈ (unbiasedOp π P).range.topologicalClosure` and `α ∈ (bayesOp π P).ker`, `γ_e` minimizes
`‖γ - γ'‖` over `(unbiasedOp π P).range.topologicalClosure`. -/
theorem norm_sub_eq_iInf_topologicalClosure_range_unbiasedOp {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P] {γ γ_e α : Lp ℝ 2 π} (hdecomp : γ = γ_e + α)
    (hγe : γ_e ∈ (unbiasedOp π P).range.topologicalClosure) (hα : α ∈ (bayesOp π P).ker) :
    ‖γ - γ_e‖ = ⨅ γ' : (unbiasedOp π P).range.topologicalClosure, ‖γ - (γ' : Lp ℝ 2 π)‖ :=
  norm_sub_eq_iInf_submodule _ hdecomp hγe (by rwa [topologicalClosure_range_unbiasedOp_orthogonal])

/-- Metric-projection optimality in `Lp ℝ 2 (marginalModelMeasure π P)`: for `δ = δ_π + δ_0` with
`δ_π ∈ (bayesOp π P).range.topologicalClosure` and `δ_0 ∈ (unbiasedOp π P).ker`, `δ_π` minimizes
`‖δ - δ'‖` over `(bayesOp π P).range.topologicalClosure`. -/
theorem norm_sub_eq_iInf_topologicalClosure_range_bayesOp {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P] {δ δ_π δ_0 : Lp ℝ 2 (marginalModelMeasure π P)}
    (hdecomp : δ = δ_π + δ_0) (hδπ : δ_π ∈ (bayesOp π P).range.topologicalClosure)
    (hδ₀ : δ_0 ∈ (unbiasedOp π P).ker) :
    ‖δ - δ_π‖ =
      ⨅ δ' : (bayesOp π P).range.topologicalClosure,
        ‖δ - (δ' : Lp ℝ 2 (marginalModelMeasure π P))‖ :=
  norm_sub_eq_iInf_submodule _ hdecomp hδπ (by rwa [topologicalClosure_range_bayesOp_orthogonal])

/-- Pythagorean risk decomposition along `γ = γ_e + α` (`γ_e ∈ (bayesOp π P).kerᗮ`,
`α ∈ (bayesOp π P).ker`). -/
theorem bayesRiskL2_bayesOp_add_norm_sq_of_decomp {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P] {γ γ_e α : Lp ℝ 2 π} (hdecomp : γ = γ_e + α)
    (hγe : γ_e ∈ (bayesOp π P).kerᗮ) (hα : α ∈ (bayesOp π P).ker) :
    bayesRiskL2 π P (bayesOp π P γ) γ = bayesRiskL2 π P (bayesOp π P γ) γ_e + ‖α‖ ^ 2 := by
  let u := dataLiftL2 π P (bayesOp π P γ) - paramLiftL2 π P γ_e
  let v := -paramLiftL2 π P α
  have huv_eq : dataLiftL2 π P (bayesOp π P γ) - paramLiftL2 π P γ = u + v := by
    have hpar : paramLiftL2 π P γ = paramLiftL2 π P γ_e + paramLiftL2 π P α := by
      rw [hdecomp, map_add]
    rw [hpar]; dsimp only [u, v]; abel
  have hinner : ⟪u, v⟫_ℝ = 0 := by
    dsimp only [u, v]; have hα0 : bayesOp π P α = 0 := hα
    rw [inner_neg_right, inner_sub_left, inner_lift_eq_inner_bayesOp, hα0, inner_zero_right,
      zero_sub, inner_paramLiftL2, Submodule.inner_left_of_mem_orthogonal hα hγe, neg_zero,
      neg_zero]
  rw [bayesRiskL2_def, huv_eq, norm_add_sq_real, hinner, mul_zero, add_zero]
  dsimp only [u, v]; rw [norm_neg, norm_paramLiftL2, bayesRiskL2_def]

/-- Strict Bayes-risk improvement: replacing `γ = γ_e + α` (`γ_e ∈ (bayesOp π P).kerᗮ`,
`α ∈ (bayesOp π P).ker`, `α ≠ 0`) by `γ_e` strictly lowers Bayes risk under `bayesOp π P γ`. -/
theorem bayesRiskL2_bayesOp_lt_of_decomp {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P] {γ γ_e α : Lp ℝ 2 π} (hdecomp : γ = γ_e + α)
    (hγe : γ_e ∈ (bayesOp π P).kerᗮ) (hα : α ∈ (bayesOp π P).ker) (hα_ne : α ≠ 0) :
    bayesRiskL2 π P (bayesOp π P γ) γ_e < bayesRiskL2 π P (bayesOp π P γ) γ := by
  rw [bayesRiskL2_bayesOp_add_norm_sq_of_decomp hdecomp hγe hα]
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hα_ne)]

/-- Bias–risk inner-product identity for every `γ : Lp ℝ 2 π`:
`bayesRiskL2 π P (bayesOp π P γ) γ = ⟪γ - unbiasedOp π P (bayesOp π P γ), γ⟫_ℝ`. -/
theorem bayesRiskL2_bayesOp_eq_inner_bias (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P (bayesOp π P γ) γ = ⟪γ - unbiasedOp π P (bayesOp π P γ), γ⟫_ℝ := by
  let δ := bayesOp π P γ
  have h_orth : ⟪dataLiftL2 π P δ - paramLiftL2 π P γ, dataLiftL2 π P δ⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_dataLiftL2, ← inner_bayesOp_eq_inner_lift, sub_self]
  rw [bayesRiskL2_def, ← real_inner_self_eq_norm_sq]
  change ⟪dataLiftL2 π P δ - paramLiftL2 π P γ, dataLiftL2 π P δ - paramLiftL2 π P γ⟫_ℝ = _
  rw [inner_sub_right, h_orth, zero_sub, ← inner_neg_left, neg_sub, inner_sub_left,
    inner_paramLiftL2, inner_lift_eq_inner_unbiasedOp, ← inner_sub_left]

/-- Norm-difference Bayes-risk identity for every `γ : Lp ℝ 2 π`:
`bayesRiskL2 π P (bayesOp π P γ) γ = ‖γ‖ ^ 2 - ‖bayesOp π P γ‖ ^ 2`. -/
theorem bayesRiskL2_bayesOp_eq_sub_norm_sq (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P (bayesOp π P γ) γ = ‖γ‖ ^ 2 - ‖bayesOp π P γ‖ ^ 2 := by
  rw [bayesRiskL2_bayesOp_eq_inner_bias, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm, inner_unbiasedOp_eq_inner_bayesOp, real_inner_self_eq_norm_sq]

/-- Zero Bayes risk holds iff `δ(x)` and `γ(θ)` agree `jointModelMeasure π P`-almost everywhere.
-/
theorem bayesRiskL2_eq_zero_iff_ae_eq (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (δ : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P δ γ = 0 ↔
      (fun p : X × Θ ↦ (δ : X → ℝ) p.1) =ᵐ[jointModelMeasure π P]
        fun p : X × Θ ↦ (γ : Θ → ℝ) p.2 := by
  rw [bayesRiskL2_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, Lp.ext_iff]
  refine ⟨fun h ↦ (coeFn_dataLiftL2 π P δ).symm.trans (h.trans (coeFn_paramLiftL2 π P γ)),
    fun h ↦ (coeFn_dataLiftL2 π P δ).trans (h.trans (coeFn_paramLiftL2 π P γ).symm)⟩

/-- The Bayes risk of `bayesOp π P γ` vanishes iff `(bayesOp π P γ) x = γ θ` for
`jointModelMeasure π P`-almost every `(x, θ)`. -/
theorem bayesRiskL2_bayesOp_eq_zero_iff_ae_eq (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P (bayesOp π P γ) γ = 0 ↔
      (fun p : X × Θ ↦ (bayesOp π P γ : X → ℝ) p.1) =ᵐ[jointModelMeasure π P]
        fun p : X × Θ ↦ (γ : Θ → ℝ) p.2 :=
  bayesRiskL2_eq_zero_iff_ae_eq π P (bayesOp π P γ) γ

/-- If `unbiasedOp π P (bayesOp π P γ) = γ`, then `bayesRiskL2 π P (bayesOp π P γ) γ = 0`. -/
theorem bayesRiskL2_eq_zero_of_unbiasedOp_bayesOp_eq {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P] {γ : Lp ℝ 2 π}
    (h : unbiasedOp π P (bayesOp π P γ) = γ) :
    bayesRiskL2 π P (bayesOp π P γ) γ = 0 := by
  rw [bayesRiskL2_bayesOp_eq_inner_bias, h, sub_self, inner_zero_left]

end OrthogonalDecomposition

/-! ### Concrete nontrivial witnesses on `Bool` -/

section Witnesses

private noncomputable def boolMix (a b : ℝ≥0) : Measure Bool :=
  (a : ℝ≥0∞) • Measure.dirac false + (b : ℝ≥0∞) • Measure.dirac true

private noncomputable def uniformBool : Measure Bool := boolMix (1 / 2) (1 / 2)

private lemma uniformBool_def : uniformBool = boolMix (1 / 2) (1 / 2) := rfl

private lemma boolMix_isProb {a b : ℝ≥0} (hab : a + b = 1) : IsProbabilityMeasure (boolMix a b) :=
  ⟨by simp [boolMix, ← ENNReal.coe_add, hab]⟩

private instance instIsProbabilityMeasureUniformBool : IsProbabilityMeasure uniformBool :=
  boolMix_isProb (by ext; norm_num)

private lemma boolMeasure_eq {μ ν : Measure Bool}
    (h0 : μ {false} = ν {false}) (h1 : μ {true} = ν {true}) : μ = ν := by
  ext s _
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · rw [show s = {false} ∪ {true} by ext b; cases b <;> simp [hf, ht],
      measure_union (by simp) (measurableSet_singleton true),
      measure_union (by simp) (measurableSet_singleton true), h0, h1]
  · rw [show s = {false} by ext b; cases b <;> simp [hf, ht], h0]
  · rw [show s = {true} by ext b; cases b <;> simp [hf, ht], h1]
  · rw [show s = ∅ by ext b; cases b <;> simp [hf, ht], measure_empty, measure_empty]

private lemma marginal_boolKernel_uniform {a b : ℝ≥0} (hab : a + b = 1) :
    marginalModelMeasure uniformBool (Kernel.boolKernel (boolMix a b) (boolMix b a)) =
      uniformBool := by
  rw [marginalModelMeasure_def, boolKernel_comp_measure]
  apply boolMeasure_eq
  · simp [uniformBool_def, boolMix, ← mul_add, ← ENNReal.coe_add, add_comm b a, hab]
  · simp [uniformBool_def, boolMix, ← mul_add, ← ENNReal.coe_add, hab]

private lemma integral_boolMix (a b : ℝ≥0) (f : Bool → ℝ) :
    ∫ x, f x ∂(boolMix a b) = (a : ℝ) * f false + (b : ℝ) * f true := by
  have : IsFiniteMeasure ((a : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have : IsFiniteMeasure ((b : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  rw [boolMix, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.coe_toReal, ENNReal.coe_toReal, smul_eq_mul, smul_eq_mul]

private lemma integral_uniformBool (f : Bool → ℝ) :
    ∫ x, f x ∂uniformBool = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  simpa [uniformBool_def] using integral_boolMix (1 / 2) (1 / 2) f

private lemma memLp_bool {μ : Measure Bool} [IsFiniteMeasure μ] (f : Bool → ℝ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr Integrable.of_finite

private lemma eq_of_ae_eq_uniformBool {μ : Measure Bool} (heq : μ = uniformBool)
    {f g : Bool → ℝ} (h : f =ᵐ[μ] g) (x : Bool) : f x = g x := by
  by_contra hne
  have hs := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rw [heq, uniformBool_def] at hs; cases x <;> simp [boolMix] at hs

private def boolAlt : Bool → ℝ := fun b ↦ if b then 1 else -1

private lemma uniformBool_boolAlt_norm_sq :
    ‖(memLp_bool (μ := uniformBool) boolAlt).toLp boolAlt‖ ^ 2 = 1 := by
  have hf := memLp_bool (μ := uniformBool) boolAlt
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun b ↦ inner ℝ ((hf.toLp boolAlt : Bool → ℝ) b) ((hf.toLp boolAlt : Bool → ℝ) b)) =ᵐ[
      uniformBool] fun _ ↦ (1 : ℝ) :=
    hf.coeFn_toLp.mono fun b hb ↦ by dsimp only; rw [hb]; cases b <;> norm_num [boolAlt]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Concrete nontrivial witness on `Bool` with a symmetric Bernoulli prior `π` and an asymmetric
binary symmetric channel `P` (`P false ≠ P true`), exhibiting non-zero `unbiasedOp` and `bayesOp`,
positive adjoint inner product, and positive Bayes risk strictly below zero-estimator risk. -/
private theorem exists_nontrivial_unbiasedOp_bayesOp_witness :
    Nontrivial Bool ∧
      ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π)
        (P : Kernel Bool Bool) (_ : IsMarkovKernel P)
        (γ : Lp ℝ 2 π) (δ : Lp ℝ 2 (marginalModelMeasure π P)),
        P false ≠ P true ∧ unbiasedOp π P δ ≠ 0 ∧ bayesOp π P γ ≠ 0 ∧
        0 < ⟪γ, unbiasedOp π P δ⟫_ℝ ∧ 0 < bayesRiskL2 π P (bayesOp π P γ) γ ∧
        bayesRiskL2 π P (bayesOp π P γ) γ < bayesRiskL2 π P 0 γ := by
  have hπ := instIsProbabilityMeasureUniformBool
  have : IsProbabilityMeasure (boolMix (3 / 4) (1 / 4)) := boolMix_isProb (by ext; norm_num)
  have : IsProbabilityMeasure (boolMix (1 / 4) (3 / 4)) := boolMix_isProb (by ext; norm_num)
  let P : Kernel Bool Bool := Kernel.boolKernel (boolMix (3 / 4) (1 / 4)) (boolMix (1 / 4) (3 / 4))
  have hP : IsMarkovKernel P := inferInstance
  have hP_ne : P false ≠ P true := fun h ↦ by
    have h0 := congrArg (fun m ↦ ENNReal.toReal (m {false})) h
    simp [P, boolMix] at h0; norm_num at h0
  have hmarg_eq : marginalModelMeasure uniformBool P = uniformBool :=
    marginal_boolKernel_uniform (a := 3 / 4) (b := 1 / 4) (by ext; norm_num)
  have hf_lp := memLp_bool (μ := uniformBool) boolAlt
  have hf_marg : MemLp boolAlt 2 (marginalModelMeasure uniformBool P) := hmarg_eq.symm ▸ hf_lp
  let γ := hf_lp.toLp boolAlt; let δ := hf_marg.toLp boolAlt
  have hγ_norm : ‖γ‖ ^ 2 = 1 := uniformBool_boolAlt_norm_sq
  have hunb_apply (w : Lp ℝ 2 (marginalModelMeasure uniformBool P)) :
      (unbiasedOp uniformBool P w : Bool → ℝ) =ᵐ[uniformBool] fun b ↦
        if b then (1 / 4 : ℝ) * w false + (3 / 4 : ℝ) * w true
        else (3 / 4 : ℝ) * w false + (1 / 4 : ℝ) * w true :=
    (coeFn_unbiasedOp_ae_eq_integral uniformBool P w).mono fun b hb ↦ by
      dsimp only; rw [hb]; cases b <;> simp [P, integral_boolMix]
  have hδ_pt := eq_of_ae_eq_uniformBool hmarg_eq hf_marg.coeFn_toLp
  have hunb_eq : unbiasedOp uniformBool P δ = (1 / 2 : ℝ) • γ := by
    rw [Lp.ext_iff]
    filter_upwards [hunb_apply δ, Lp.coeFn_smul (1 / 2 : ℝ) γ, hf_lp.coeFn_toLp] with b h1 h2 h3
    rw [h1, hδ_pt false, hδ_pt true, h2, Pi.smul_apply, smul_eq_mul, h3]
    cases b <;> norm_num [boolAlt]
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hγ_norm; norm_num at hγ_norm
  have hunb_ne : unbiasedOp uniformBool P δ ≠ 0 := hunb_eq ▸ smul_ne_zero (by norm_num) hγ_ne
  have hinner_pos : 0 < ⟪γ, unbiasedOp uniformBool P δ⟫_ℝ := by
    rw [hunb_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hγ_norm]; norm_num
  have hbay_ne : bayesOp uniformBool P γ ≠ 0 := fun h0 ↦ by
    have h1 := inner_unbiasedOp_eq_inner_bayesOp uniformBool P γ δ
    rw [h0, inner_zero_left] at h1; linarith
  have hbay_eq : bayesOp uniformBool P γ = (1 / 2 : ℝ) • δ := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [← inner_unbiasedOp_eq_inner_bayesOp, real_inner_smul_left, L2.inner_def, L2.inner_def]
    have hlhs : (fun b ↦ inner ℝ (γ b) ((unbiasedOp uniformBool P w : Bool → ℝ) b)) =ᵐ[uniformBool]
        fun b ↦ boolAlt b * (if b then (1 / 4 : ℝ) * w false + (3 / 4 : ℝ) * w true
          else (3 / 4 : ℝ) * w false + (1 / 4 : ℝ) * w true) := by
      filter_upwards [hf_lp.coeFn_toLp, hunb_apply w] with b hb1 hb2
      rw [hb1, hb2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    have hrhs_fn : (fun b ↦ inner ℝ (δ b) (w b)) = fun b ↦ boolAlt b * w b := by
      ext b; rw [hδ_pt b, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real, mul_comm]
    rw [integral_congr_ae hlhs, hrhs_fn, congrArg (fun m ↦ ∫ a, boolAlt a * w a ∂m) hmarg_eq,
      integral_uniformBool, integral_uniformBool]
    simp [boolAlt]; ring
  have hbay_pos : 0 < bayesRiskL2 uniformBool P (bayesOp uniformBool P γ) γ := by
    rw [bayesRiskL2_bayesOp_eq_inner_bias, hbay_eq, map_smul, hunb_eq, smul_smul,
      show γ - (1 / 2 * (1 / 2) : ℝ) • γ = (3 / 4 : ℝ) • γ by module,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hγ_norm]; norm_num
  have hbay_lt : bayesRiskL2 uniformBool P (bayesOp uniformBool P γ) γ <
      bayesRiskL2 uniformBool P 0 γ := by
    have hopt := bayesRiskL2_eq_add_norm_sub_bayesOp uniformBool P 0 γ
    rw [zero_sub, norm_neg] at hopt; linarith [sq_pos_of_pos (norm_pos_iff.mpr hbay_ne)]
  exact ⟨inferInstance, uniformBool, hπ, P, hP, γ, δ, hP_ne, hunb_ne, hbay_ne, hinner_pos,
    hbay_pos, hbay_lt⟩

/-- Concrete nontrivial witness on `Bool` showing non-vacuity of the orthogonal decomposition and
strict Bayes-risk reduction: `γ = γ_e + α` with `γ_e ∈ (bayesOp π P).kerᗮ`, `α ∈ (bayesOp π P).ker`,
`α ≠ 0`, and `bayesRiskL2 π P (bayesOp π P γ) γ_e < bayesRiskL2 π P (bayesOp π P γ) γ`. -/
private theorem exists_nontrivial_decomp_risk_drop_witness :
    Nontrivial Bool ∧
      ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π)
        (P : Kernel Bool Bool) (_ : IsMarkovKernel P) (γ γ_e α : Lp ℝ 2 π),
        γ = γ_e + α ∧ γ_e ∈ (bayesOp π P).kerᗮ ∧ α ∈ (bayesOp π P).ker ∧ α ≠ 0 ∧
        bayesRiskL2 π P (bayesOp π P γ) γ_e < bayesRiskL2 π P (bayesOp π P γ) γ := by
  have hπ := instIsProbabilityMeasureUniformBool
  have : IsProbabilityMeasure (boolMix (1 / 2) (1 / 2)) := boolMix_isProb (by ext; norm_num)
  let P : Kernel Bool Bool := Kernel.boolKernel (boolMix (1 / 2) (1 / 2)) (boolMix (1 / 2) (1 / 2))
  have hP : IsMarkovKernel P := inferInstance
  let f : Bool → ℝ := fun b ↦ if b then 2 else 0
  have hf_a := memLp_bool (μ := uniformBool) boolAlt; have hf := memLp_bool (μ := uniformBool) f
  let γ_e := Lp.const 2 uniformBool (1 : ℝ)
  let α := hf_a.toLp boolAlt; let γ := hf.toLp f
  have hdecomp : γ = γ_e + α := by
    rw [Lp.ext_iff]
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_add γ_e α, Lp.coeFn_const 2 uniformBool (1 : ℝ),
      hf_a.coeFn_toLp] with b h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, Function.const_apply, h4]; cases b <;> norm_num [f, boolAlt]
  have hα_ker : α ∈ (bayesOp uniformBool P).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left, ← inner_unbiasedOp_eq_inner_bayesOp, L2.inner_def]
    have hae : (fun b ↦ inner ℝ (α b) ((unbiasedOp uniformBool P w : Bool → ℝ) b)) =ᵐ[uniformBool]
        fun b ↦ boolAlt b * ∫ x, (w : Bool → ℝ) x ∂uniformBool := by
      filter_upwards [hf_a.coeFn_toLp, coeFn_unbiasedOp_ae_eq_integral uniformBool P w] with
        b hb1 hb2
      rw [hb1, hb2]; cases b <;> simp [P, uniformBool_def, RCLike.inner_apply, conj_trivial,
        mul_comm]
    rw [integral_congr_ae hae, integral_uniformBool]; simp [boolAlt]
  have hγe_orth : γ_e ∈ (bayesOp uniformBool P).kerᗮ := by
    rw [← topologicalClosure_range_unbiasedOp_eq_orthogonal_ker]
    exact Submodule.le_topologicalClosure _
      ⟨Lp.const 2 (marginalModelMeasure uniformBool P) (1 : ℝ), unbiasedOp_const_one uniformBool P⟩
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have hfalse := eq_of_ae_eq_uniformBool rfl
      (hf_a.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 uniformBool)) false
    norm_num [boolAlt] at hfalse
  exact ⟨inferInstance, uniformBool, hπ, P, hP, γ, γ_e, α, hdecomp, hγe_orth, hα_ker, hα_ne,
    bayesRiskL2_bayesOp_lt_of_decomp hdecomp hγe_orth hα_ker hα_ne⟩

end Witnesses

end PaperLib.ProbabilityTheory
