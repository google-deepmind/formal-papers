/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.MeasureTheory.Constructions.SuslinRadon
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Strong-Dual Characteristic Functions, Centered Gaussians, and Gaussian Minlos Theorem

This module develops characteristic-function theory, centered Gaussian measures, barrelled
continuity of $L^2$-dual seminorms, and the Gaussian Minlos existence and uniqueness theorem on
strong duals of nuclear locally convex spaces:

1. **Strong-dual evaluation and characteristic functions** (`StrongDual.evalCLM`,
   `MeasureTheory.charFunStrongDual`): characteristic functions of measures on arbitrary real
   topological vector spaces (without norm hypotheses), algebraic and pushforward/convolution laws,
   and uniqueness on Suslin real topological vector spaces and Suslin strong duals
   (`MeasureTheory.Measure.ext_of_charFunStrongDual_of_isSuslinSpace`,
   `MeasureTheory.Measure.ext_of_charFunStrongDual_eval_of_isSuslinSpace`).
2. **Centered Gaussian measures on arbitrary locally convex spaces**
   (`ProbabilityTheory.IsCenteredGaussian`): generalization of finite-$L^p$ integrability,
   characteristic-function formulas, second-moment/variance identities, pushforward closure, and
   characteristic-function criteria to arbitrary topological vector spaces with measurable open
   sets.
3. **Barrelled continuity of the $L^2$-dual seminorm** (`ProbabilityTheory.l2DualSeminorm`,
   `ProbabilityTheory.continuous_l2DualSeminorm`): for every finite inner-regular measure on
   `StrongDual ℝ E` with square-integrable point evaluations over a barrelled space `E` (in
   particular any Gaussian Borel measure on a Suslin dual), the $L^2$-dual seminorm is a
   continuous Hilbert seminorm on `E`.
4. **Gaussian Minlos existence, uniqueness, and correspondence on nuclear duals**
   (`ProbabilityTheory.exists_isCenteredGaussian_strongDual_of_isNuclearSpace`,
   `ProbabilityTheory.existsUnique_isCenteredGaussian_strongDual_of_isNuclearSpace`,
   `ProbabilityTheory.exists_isCenteredGaussian_l2DualSeminorm_eq_iff`): every continuous Hilbert
   seminorm on a separable nuclear space is realized by a centered Gaussian Borel measure on its
   strong dual (constructed via local Hilbert completions, nuclear-to-trace-class operator
   transfer, and Da Prato's `ProbabilityTheory.hilbertGaussian`), uniquely among all finite Borel
   measures when `StrongDual ℝ E` is Suslin, together with non-vacuity and sharpness witnesses on
   `EuclideanSpace ℝ (Fin 2)` and `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`.

## Main declarations

- `StrongDual.evalCLM`, `StrongDual.evalCLM_def`, `StrongDual.evalCLM_apply`,
  `StrongDual.ext_of_evalCLM_eq`: canonical evaluation functionals on `StrongDual 𝕜 E`.
- `MeasureTheory.charFunStrongDual`, `MeasureTheory.charFunStrongDual_def`,
  `MeasureTheory.charFunStrongDual_zero`, `MeasureTheory.charFunStrongDual_zero_measure`,
  `MeasureTheory.charFunStrongDual_neg`, `MeasureTheory.charFunStrongDual_dirac`,
  `MeasureTheory.norm_charFunStrongDual_le`, `MeasureTheory.norm_charFunStrongDual_le_one`,
  `MeasureTheory.charFunStrongDual_eq_charFun_map_one`,
  `MeasureTheory.charFun_map_eq_charFunStrongDual_smul`,
  `MeasureTheory.charFunStrongDual_map`, `MeasureTheory.charFunStrongDual_conv`,
  `MeasureTheory.charFunStrongDual_eq_charFunDual`: characteristic functions on general real
  topological vector spaces.
- `MeasureTheory.Measure.ext_of_charFunStrongDual_separating_of_isSuslinSpace`,
  `MeasureTheory.Measure.ext_of_charFunStrongDual_of_isSuslinSpace`,
  `MeasureTheory.Measure.ext_of_charFunStrongDual_eval_of_isSuslinSpace`: characteristic-function
  uniqueness on Suslin real topological vector spaces and Suslin strong duals.
- `ProbabilityTheory.IsCenteredGaussian`, `ProbabilityTheory.isCenteredGaussian_iff`,
  `ProbabilityTheory.IsGaussian.memLp_dual_of_opensMeasurableSpace`,
  `ProbabilityTheory.IsGaussian.integrable_dual_of_opensMeasurableSpace`,
  `ProbabilityTheory.IsGaussian.charFunStrongDual_eq`,
  `ProbabilityTheory.isGaussian_iff_charFunStrongDual_eq`,
  `ProbabilityTheory.IsCenteredGaussian.integral_sq_dual`,
  `ProbabilityTheory.IsCenteredGaussian.charFunStrongDual_eq`,
  `ProbabilityTheory.IsCenteredGaussian.integral_sq_dual_eq_of_charFunStrongDual_eq`,
  `ProbabilityTheory.IsCenteredGaussian.of_charFunStrongDual_eq`,
  `ProbabilityTheory.isCenteredGaussian_iff_charFunStrongDual_eq`,
  `ProbabilityTheory.IsCenteredGaussian.map_of_measurable`,
  `ProbabilityTheory.IsCenteredGaussian.map`, `ProbabilityTheory.isCenteredGaussian_dirac_zero`,
  `ProbabilityTheory.not_isCenteredGaussian_dirac_of_ne_zero`,
  `ProbabilityTheory.isCenteredGaussian_hilbertGaussian_zero`: centered Gaussian measures on
  arbitrary locally convex spaces.
- `ProbabilityTheory.l2DualToLp`, `ProbabilityTheory.l2DualSeminorm`,
  `ProbabilityTheory.l2DualSeminorm_def`, `ProbabilityTheory.l2DualSeminorm_of_not`,
  `ProbabilityTheory.l2DualSeminorm_apply`, `ProbabilityTheory.l2DualSeminorm_sq`,
  `ProbabilityTheory.l2DualSeminorm_zero`, `ProbabilityTheory.l2DualSeminorm_mono_measure`,
  `ProbabilityTheory.isHilbert_l2DualSeminorm`,
  `ProbabilityTheory.l2DualSeminorm_apply_of_isGaussian`,
  `ProbabilityTheory.l2DualSeminorm_sq_of_isGaussian`,
  `ProbabilityTheory.continuous_l2DualSeminorm`,
  `ProbabilityTheory.continuous_l2DualSeminorm_of_isGaussian`,
  `ProbabilityTheory.continuous_l2DualSeminorm_of_isGaussian_of_isSuslinSpace`: barrelled
  continuity of the $L^2$-dual seminorm.
- `ProbabilityTheory.exists_isCenteredGaussian_strongDual_of_isNuclearSpace`,
  `ProbabilityTheory.isCenteredGaussian_of_charFunStrongDual_eval_eq_of_isNuclearSpace`,
  `ProbabilityTheory.existsUnique_isCenteredGaussian_strongDual_of_isNuclearSpace`,
  `ProbabilityTheory.existsUnique_isFiniteMeasure_strongDual_of_isNuclearSpace`,
  `ProbabilityTheory.exists_isCenteredGaussian_l2DualSeminorm_eq_iff`,
  `ProbabilityTheory.existsUnique_isCenteredGaussian_euclideanSpace_fin_two`,
  `ProbabilityTheory.exists_isGaussian_not_isCenteredGaussian_euclideanSpace_fin_two`,
  `ProbabilityTheory.not_exists_charFunStrongDual_normSeminorm_piLp_one_fin_two`: Gaussian Minlos
  existence, uniqueness, correspondence, and non-vacuity/sharpness witnesses.

## References

* Jobst Ziebell, *$\theta$-splitting Densities and Reflection Positivity*, arXiv:2308.01051
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace MeasureTheory Complex
open scoped ENNReal NNReal ComplexConjugate ProbabilityTheory RealInnerProductSpace

/-! ### Strong-dual evaluation maps -/

namespace StrongDual

section EvalCLM

variable (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousSMul 𝕜 E]

/-- Canonical evaluation linear map `φ ↦ (T ↦ T φ)` sending vectors in `E` into continuous linear
functionals on the strong dual `StrongDual 𝕜 E`. -/
def evalCLM : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)

/-- Definitional unfolding of `StrongDual.evalCLM`. -/
theorem evalCLM_def : evalCLM 𝕜 E = ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) := rfl

@[simp, grind =]
theorem evalCLM_apply (φ : E) (T : StrongDual 𝕜 E) : evalCLM 𝕜 E φ T = T φ := rfl

/-- Evaluation functionals `StrongDual.evalCLM 𝕜 E` separate points of `StrongDual 𝕜 E`. -/
theorem ext_of_evalCLM_eq {T₁ T₂ : StrongDual 𝕜 E}
    (h : ∀ φ : E, evalCLM 𝕜 E φ T₁ = evalCLM 𝕜 E φ T₂) : T₁ = T₂ :=
  DFunLike.ext _ _ h

end EvalCLM

end StrongDual

/-! ### Strong-dual characteristic functions and Suslin uniqueness -/

namespace MeasureTheory

section CharFunStrongDualBasic

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  {mE : MeasurableSpace E}

/-- Characteristic function of a measure `μ` on an arbitrary real topological vector space `E`,
evaluated on a continuous linear functional `L : StrongDual ℝ E`. -/
noncomputable def charFunStrongDual (μ : Measure E) (L : StrongDual ℝ E) : ℂ :=
  ∫ x, Complex.exp ((L x : ℂ) * Complex.I) ∂μ

/-- Definitional unfolding of `MeasureTheory.charFunStrongDual`. -/
theorem charFunStrongDual_def (μ : Measure E) (L : StrongDual ℝ E) :
    charFunStrongDual μ L = ∫ x, Complex.exp ((L x : ℂ) * Complex.I) ∂μ := rfl

@[simp]
theorem charFunStrongDual_zero (μ : Measure E) :
    charFunStrongDual μ (0 : StrongDual ℝ E) = (μ.real Set.univ : ℂ) := by
  simp [charFunStrongDual_def]

@[simp]
theorem charFunStrongDual_zero_measure (L : StrongDual ℝ E) :
    charFunStrongDual (0 : Measure E) L = 0 := by
  simp [charFunStrongDual_def]

@[simp]
theorem charFunStrongDual_dirac [OpensMeasurableSpace E] {x : E} (L : StrongDual ℝ E) :
    charFunStrongDual (Measure.dirac x) L = Complex.exp ((L x : ℂ) * Complex.I) := by
  rw [charFunStrongDual_def, integral_dirac']
  have hcont : Continuous fun y : E ↦ Complex.exp ((L y : ℂ) * Complex.I) := by
    fun_prop
  exact hcont.measurable.stronglyMeasurable

/-- The modulus of `charFunStrongDual μ L` is bounded by the total mass `μ.real Set.univ`. -/
theorem norm_charFunStrongDual_le (μ : Measure E) (L : StrongDual ℝ E) :
    ‖charFunStrongDual μ L‖ ≤ μ.real Set.univ := by
  rw [charFunStrongDual_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Complex.norm_exp_ofReal_mul_I]

/-- For a probability measure `μ`, `‖charFunStrongDual μ L‖ ≤ 1` for every `L : StrongDual ℝ E`. -/
theorem norm_charFunStrongDual_le_one (μ : Measure E) [IsProbabilityMeasure μ]
    (L : StrongDual ℝ E) : ‖charFunStrongDual μ L‖ ≤ 1 :=
  (norm_charFunStrongDual_le μ L).trans_eq (by simp)

/-- Pushforward evaluation identity `charFunStrongDual μ L = charFun (μ.map L) 1`. -/
theorem charFunStrongDual_eq_charFun_map_one [OpensMeasurableSpace E] (μ : Measure E)
    (L : StrongDual ℝ E) : charFunStrongDual μ L = charFun (μ.map L) 1 := by
  rw [charFunStrongDual_def, charFun_apply_real]
  have hcont : Continuous fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) := by fun_prop
  have hmap := integral_map L.continuous.measurable.aemeasurable
    hcont.measurable.aestronglyMeasurable (μ := μ)
  rw [← hmap]
  simp

/-- Scaling identity `charFun (μ.map L) u = charFunStrongDual μ (u • L)`. -/
theorem charFun_map_eq_charFunStrongDual_smul [OpensMeasurableSpace E] (μ : Measure E)
    (L : StrongDual ℝ E) (u : ℝ) :
    charFun (μ.map L) u = charFunStrongDual μ (u • L) := by
  rw [charFunStrongDual_def, charFun_apply_real]
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (((u : ℂ) * (t : ℂ)) * Complex.I) := by
    fun_prop
  rw [integral_map L.continuous.measurable.aemeasurable hcont.measurable.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [smul_eq_mul, Complex.ofReal_mul]

/-- Pushforward law of `charFunStrongDual` under a measurable continuous linear map. -/
theorem charFunStrongDual_map_of_measurable {F : Type*} [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] {mF : MeasurableSpace F} [OpensMeasurableSpace F] (μ : Measure E)
    {f : E →L[ℝ] F} (hf : Measurable f) (L : StrongDual ℝ F) :
    charFunStrongDual (μ.map f) L = charFunStrongDual μ (L.comp f) := by
  rw [charFunStrongDual_def, charFunStrongDual_def]
  have hcont : Continuous fun y : F ↦ Complex.exp ((L y : ℂ) * Complex.I) := by fun_prop
  rw [integral_map hf.aemeasurable hcont.measurable.aestronglyMeasurable]
  rfl

/-- Pushforward law of `charFunStrongDual` under a continuous linear map into a Borel space. -/
theorem charFunStrongDual_map {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {mF : MeasurableSpace F} [OpensMeasurableSpace E] [BorelSpace F] (μ : Measure E)
    (f : E →L[ℝ] F) (L : StrongDual ℝ F) :
    charFunStrongDual (μ.map f) L = charFunStrongDual μ (L.comp f) :=
  charFunStrongDual_map_of_measurable μ f.continuous.measurable L

/-- Convolution law: `charFunStrongDual (μ ∗ ν) L = charFunStrongDual μ L * charFunStrongDual ν L`
for finite measures on a space with measurable open sets and measurable addition. -/
theorem charFunStrongDual_conv [OpensMeasurableSpace E] [MeasurableAdd₂ E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (L : StrongDual ℝ E) :
    charFunStrongDual (μ ∗ ν) L = charFunStrongDual μ L * charFunStrongDual ν L := by
  rw [charFunStrongDual_def, charFunStrongDual_def, charFunStrongDual_def]
  have hcont : Continuous fun x : E ↦ Complex.exp ((L x : ℂ) * Complex.I) := by fun_prop
  have hint : Integrable (fun x : E ↦ Complex.exp ((L x : ℂ) * Complex.I)) (μ ∗ ν) :=
    Integrable.of_bound hcont.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [integral_conv hint]
  simp [map_add, Complex.ofReal_add, add_mul, Complex.exp_add, integral_const_mul,
    integral_mul_const]

end CharFunStrongDualBasic

section CharFunStrongDualGroup

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  {mE : MeasurableSpace E}

@[simp]
theorem charFunStrongDual_neg (μ : Measure E) (L : StrongDual ℝ E) :
    charFunStrongDual μ (-L) = conj (charFunStrongDual μ L) := by
  rw [charFunStrongDual_def, charFunStrongDual_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← Complex.exp_conj]
  simp

end CharFunStrongDualGroup

section CharFunStrongDualNormed

/-- On a real normed space, `charFunStrongDual` coincides with Mathlib's `charFunDual`. -/
theorem charFunStrongDual_eq_charFunDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mE : MeasurableSpace E} (μ : Measure E) (L : StrongDual ℝ E) :
    charFunStrongDual μ L = charFunDual μ L := rfl

end CharFunStrongDualNormed

section SuslinUniqueness

/-- **Characteristic-function uniqueness on Suslin real TVSs** (separating subspace form): two
finite Borel measures on a Suslin real topological vector space agreeing on `charFunStrongDual`
along a point-separating linear subspace of `StrongDual ℝ E` are equal. -/
theorem Measure.ext_of_charFunStrongDual_separating_of_isSuslinSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsSuslinSpace E] [MeasurableSpace E] [BorelSpace E]
    (F : Submodule ℝ (StrongDual ℝ E))
    (hsep : ∀ x y : E, (∀ L ∈ F, L x = L y) → x = y)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ L ∈ F, charFunStrongDual μ L = charFunStrongDual ν L) : μ = ν :=
  Measure.ext_of_integral_exp_dual_separating_of_isSuslinSpace F hsep hchar

/-- **Characteristic-function uniqueness on Suslin real TVSs** (full dual form): two finite Borel
measures on a Suslin real topological vector space with separating dual agreeing on
`charFunStrongDual` for all continuous linear functionals are equal. -/
theorem Measure.ext_of_charFunStrongDual_of_isSuslinSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsSuslinSpace E] [MeasurableSpace E] [BorelSpace E]
    [SeparatingDual ℝ E] {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ L : StrongDual ℝ E, charFunStrongDual μ L = charFunStrongDual ν L) : μ = ν :=
  Measure.ext_of_integral_exp_dual_of_isSuslinSpace hchar

/-- **Characteristic-function uniqueness on Suslin strong duals**: if `StrongDual ℝ E` is a Suslin
Borel space, then two finite Borel measures on `StrongDual ℝ E` whose `charFunStrongDual` agree
on all evaluation functionals `StrongDual.evalCLM ℝ E φ` (`φ : E`) must coincide. -/
theorem Measure.ext_of_charFunStrongDual_eval_of_isSuslinSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] [IsSuslinSpace (StrongDual ℝ E)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {μ ν : Measure (StrongDual ℝ E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ φ : E,
      charFunStrongDual μ (StrongDual.evalCLM ℝ E φ) =
        charFunStrongDual ν (StrongDual.evalCLM ℝ E φ)) : μ = ν := by
  refine Measure.ext_of_charFunStrongDual_separating_of_isSuslinSpace
    (LinearMap.range (StrongDual.evalCLM ℝ E)) ?_ ?_
  · intro T₁ T₂ h
    exact StrongDual.ext_of_evalCLM_eq ℝ E fun φ ↦ h (StrongDual.evalCLM ℝ E φ) ⟨φ, rfl⟩
  · rintro _ ⟨φ, rfl⟩
    exact hchar φ

end SuslinUniqueness

end MeasureTheory

/-! ### Centered Gaussian measures on arbitrary locally convex spaces -/

namespace ProbabilityTheory

section CenteredGaussianDefs

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  {mE : MeasurableSpace E}

/-- A measure `μ` on a real topological vector space `E` is **centered Gaussian** if it is
Gaussian (`ProbabilityTheory.IsGaussian μ`) and every continuous linear functional has mean zero
(`μ[L] = 0`). -/
class IsCenteredGaussian (μ : Measure E) : Prop extends IsGaussian μ where
  /-- Every continuous linear functional on `E` has zero expectation under `μ`. -/
  integral_dual_eq_zero : ∀ L : StrongDual ℝ E, μ[L] = 0

/-- Characterization of `ProbabilityTheory.IsCenteredGaussian`. -/
theorem isCenteredGaussian_iff {μ : Measure E} :
    IsCenteredGaussian μ ↔ IsGaussian μ ∧ ∀ L : StrongDual ℝ E, μ[L] = 0 :=
  ⟨fun h ↦ ⟨h.toIsGaussian, h.integral_dual_eq_zero⟩,
    fun ⟨hG, h0⟩ ↦ @IsCenteredGaussian.mk E _ _ _ _ μ hG h0⟩

end CenteredGaussianDefs

section CenteredGaussianAPI

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  {mE : MeasurableSpace E} [OpensMeasurableSpace E]

/-- Every continuous linear functional belongs to `L^p(μ)` for every finite `p ≠ ∞` under a
Gaussian measure `μ` on any topological vector space with measurable open sets. -/
theorem IsGaussian.memLp_dual_of_opensMeasurableSpace (μ : Measure E) [IsGaussian μ]
    (L : StrongDual ℝ E) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp L p μ := by
  suffices MemLp (id ∘ L) p μ from this
  rw [← memLp_map_measure_iff aestronglyMeasurable_id L.continuous.measurable.aemeasurable,
    IsGaussian.map_eq_gaussianReal L]
  exact memLp_id_gaussianReal' p hp

/-- Every continuous linear functional is integrable under a Gaussian measure on any topological
vector space with measurable open sets. -/
theorem IsGaussian.integrable_dual_of_opensMeasurableSpace (μ : Measure E) [IsGaussian μ]
    (L : StrongDual ℝ E) : Integrable L μ :=
  memLp_one_iff_integrable.1 (IsGaussian.memLp_dual_of_opensMeasurableSpace μ L 1 (by simp))

/-- Characteristic-function formula for a Gaussian measure on an arbitrary real topological vector
space with measurable open sets. -/
theorem IsGaussian.charFunStrongDual_eq {μ : Measure E} [IsGaussian μ] (L : StrongDual ℝ E) :
    charFunStrongDual μ L = Complex.exp ((μ[L] : ℂ) * Complex.I - (Var[L; μ] : ℂ) / 2) := by
  rw [charFunStrongDual_eq_charFun_map_one, IsGaussian.map_eq_gaussianReal L,
    charFun_gaussianReal]
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one, Real.coe_toNNReal',
    max_eq_left (variance_nonneg _ _), integral_complex_ofReal]

/-- A finite measure on a real topological vector space with measurable open sets is Gaussian if
and only if its strong-dual characteristic function equals `exp (μ[L] * I - Var[L; μ] / 2)` for
every `L : StrongDual ℝ E`. -/
theorem isGaussian_iff_charFunStrongDual_eq {μ : Measure E} [IsFiniteMeasure μ] :
    IsGaussian μ ↔
      ∀ L : StrongDual ℝ E,
        charFunStrongDual μ L = Complex.exp ((μ[L] : ℂ) * Complex.I - (Var[L; μ] : ℂ) / 2) := by
  refine ⟨fun h ↦ h.charFunStrongDual_eq, fun h ↦ ⟨fun L ↦ Measure.ext_of_charFun ?_⟩⟩
  ext u
  rw [charFun_map_eq_charFunStrongDual_smul μ L u, h (u • L), charFun_gaussianReal]
  have hLsmul : (⇑(u • L) : E → ℝ) = fun x ↦ u * L x := rfl
  rw [hLsmul, integral_complex_ofReal, integral_const_mul, variance_const_mul]
  simp only [Complex.ofReal_mul, Real.coe_toNNReal', max_eq_left (variance_nonneg _ _)]
  push_cast
  ring_nf

/-- Under a centered Gaussian measure, the second moment of every continuous linear functional
equals its variance. -/
theorem IsCenteredGaussian.integral_sq_dual {μ : Measure E} [IsCenteredGaussian μ]
    (L : StrongDual ℝ E) : ∫ x, (L x) ^ 2 ∂μ = Var[L; μ] := by
  rw [variance_eq_integral L.continuous.measurable.aemeasurable,
    IsCenteredGaussian.integral_dual_eq_zero L]
  simp

/-- Strong-dual characteristic-function formula for a centered Gaussian measure. -/
theorem IsCenteredGaussian.charFunStrongDual_eq {μ : Measure E} [IsCenteredGaussian μ]
    (L : StrongDual ℝ E) :
    charFunStrongDual μ L = Complex.exp (-((∫ x, (L x) ^ 2 ∂μ : ℝ) : ℂ) / 2) := by
  rw [IsGaussian.charFunStrongDual_eq, integral_complex_ofReal,
    IsCenteredGaussian.integral_dual_eq_zero L, ← IsCenteredGaussian.integral_sq_dual L]
  simp [neg_div]

/-- Extracting the second moment of a continuous linear functional from the real Gaussian
exponent of `charFunStrongDual`. -/
theorem IsCenteredGaussian.integral_sq_dual_eq_of_charFunStrongDual_eq {μ : Measure E}
    [IsCenteredGaussian μ] {L : StrongDual ℝ E} {v : ℝ}
    (hchar : charFunStrongDual μ L = Complex.exp (-((v : ℝ) : ℂ) / 2)) :
    ∫ x, (L x) ^ 2 ∂μ = v := by
  rw [IsCenteredGaussian.charFunStrongDual_eq L] at hchar
  have hreal :
      ((Real.exp (-(∫ x, (L x) ^ 2 ∂μ) / 2) : ℝ) : ℂ) = ((Real.exp (-v / 2) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg] using hchar
  have hexp : Real.exp (-(∫ x, (L x) ^ 2 ∂μ) / 2) = Real.exp (-v / 2) :=
    Complex.ofReal_injective hreal
  linarith [Real.exp_injective hexp]

/-- **Characteristic-function criterion for centered Gaussian measures**: if for every
`L : StrongDual ℝ E` there exists `v : ℝ≥0` such that
`charFunStrongDual μ (t • L) = Complex.exp (-((v : ℝ) * t ^ 2 : ℂ) / 2)` for all `t : ℝ`, then
`μ` is a centered Gaussian probability measure. -/
theorem IsCenteredGaussian.of_charFunStrongDual_eq {μ : Measure E}
    (h : ∀ L : StrongDual ℝ E, ∃ v : ℝ≥0, ∀ t : ℝ,
      charFunStrongDual μ (t • L) = Complex.exp (-((v : ℝ) * t ^ 2 : ℂ) / 2)) :
    IsCenteredGaussian μ := by
  have hprob : IsProbabilityMeasure μ := by
    obtain ⟨v₀, hv₀⟩ := h 0
    have h0 := hv₀ 0
    simp only [zero_smul, charFunStrongDual_zero, Complex.ofReal_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, zero_div,
      Complex.exp_zero] at h0
    have hreal : μ.real Set.univ = 1 := Complex.ofReal_injective (by simpa using h0)
    have hne : μ Set.univ ≠ ∞ := by
      intro htop
      rw [Measure.real, htop, ENNReal.toReal_top] at hreal
      norm_num at hreal
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_toReal hne, ← Measure.real, hreal, ENNReal.ofReal_one]
  have hmap (L : StrongDual ℝ E) :
      ∃ v : ℝ≥0, μ.map L = gaussianReal 0 v := by
    obtain ⟨v, hv⟩ := h L
    refine ⟨v, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    rw [charFun_map_eq_charFunStrongDual_smul μ L t, hv t, charFun_gaussianReal]
    simp [neg_div]
  refine isCenteredGaussian_iff.2 ⟨?_, fun L ↦ ?_⟩
  · refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    obtain ⟨v, hv⟩ := hmap L
    exact ⟨0, v, hv⟩
  · obtain ⟨v, hv⟩ := hmap L
    have hint : μ[L] = (μ.map L)[id] := by
      rw [integral_map L.continuous.measurable.aemeasurable aestronglyMeasurable_id]
      rfl
    rw [hint, hv]
    simp

/-- A measure on a real topological vector space with measurable open sets is centered Gaussian
if and only if `charFunStrongDual μ L = Complex.exp (-((∫ x, (L x) ^ 2 ∂μ : ℝ) : ℂ) / 2)` for
every `L : StrongDual ℝ E`. -/
theorem isCenteredGaussian_iff_charFunStrongDual_eq {μ : Measure E} :
    IsCenteredGaussian μ ↔
      ∀ L : StrongDual ℝ E,
        charFunStrongDual μ L = Complex.exp (-((∫ x, (L x) ^ 2 ∂μ : ℝ) : ℂ) / 2) := by
  refine ⟨fun h ↦ h.charFunStrongDual_eq, fun h ↦ IsCenteredGaussian.of_charFunStrongDual_eq ?_⟩
  intro L
  refine ⟨(∫ x, (L x) ^ 2 ∂μ).toNNReal, fun t ↦ ?_⟩
  rw [h (t • L)]
  have hsq : ∫ x, ((t • L) x) ^ 2 ∂μ = t ^ 2 * ∫ x, (L x) ^ 2 ∂μ := by
    simp only [smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  rw [hsq, Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]
  push_cast
  ring_nf

/-- The Dirac measure at `0` on any real topological vector space with measurable open sets is
centered Gaussian. -/
theorem isCenteredGaussian_dirac_zero : IsCenteredGaussian (Measure.dirac (0 : E)) := by
  refine IsCenteredGaussian.of_charFunStrongDual_eq fun L ↦ ⟨0, fun t ↦ ?_⟩
  simp

end CenteredGaussianAPI

section CenteredGaussianGroup

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  {mE : MeasurableSpace E} [OpensMeasurableSpace E]

/-- For any nonzero vector `v` in a topological vector space with separating dual and measurable
open sets, the Dirac measure `Measure.dirac v` is not centered Gaussian. -/
theorem not_isCenteredGaussian_dirac_of_ne_zero [SeparatingDual ℝ E] {v : E} (hv : v ≠ 0) :
    ¬ IsCenteredGaussian (Measure.dirac v) := by
  intro h
  obtain ⟨L, hLv⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
  have h0 := h.integral_dual_eq_zero L
  rw [integral_dirac' _ _ L.continuous.measurable.stronglyMeasurable] at h0
  exact hLv h0

end CenteredGaussianGroup

section CenteredGaussianMap

/-- The pushforward of a centered Gaussian measure by a measurable continuous linear map is
centered Gaussian. -/
theorem IsCenteredGaussian.map_of_measurable {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {mE : MeasurableSpace E} [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {mF : MeasurableSpace F} [OpensMeasurableSpace F] {μ : Measure E} [IsCenteredGaussian μ]
    {f : E →L[ℝ] F} (hf : Measurable f) : IsCenteredGaussian (μ.map f) := by
  refine isCenteredGaussian_iff.2 ⟨isGaussian_map_of_measurable hf, fun L ↦ ?_⟩
  rw [integral_map hf.aemeasurable L.continuous.measurable.aestronglyMeasurable]
  exact IsCenteredGaussian.integral_dual_eq_zero (L.comp f)

/-- The pushforward of a centered Gaussian measure by a continuous linear map into a Borel space
is centered Gaussian. -/
theorem IsCenteredGaussian.map {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {mE : MeasurableSpace E} [OpensMeasurableSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] {mF : MeasurableSpace F} [BorelSpace F] {μ : Measure E} [IsCenteredGaussian μ]
    (f : E →L[ℝ] F) : IsCenteredGaussian (μ.map f) :=
  IsCenteredGaussian.map_of_measurable f.continuous.measurable

/-- Every mean-zero Hilbert-space Gaussian measure `hilbertGaussian 0 C` is centered Gaussian. -/
theorem isCenteredGaussian_hilbertGaussian_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] (C : H →L[ℝ] H) : IsCenteredGaussian (hilbertGaussian (0 : H) C) := by
  refine isCenteredGaussian_iff.2 ⟨inferInstance, fun L ↦ ?_⟩
  have hint : Integrable (fun x : H ↦ x) (hilbertGaussian (0 : H) C) :=
    (IsGaussian.memLp_two_id (μ := hilbertGaussian (0 : H) C)).integrable one_le_two
  rw [L.integral_comp_comm hint, integral_hilbertGaussian, map_zero]

end CenteredGaussianMap

/-! ### Barrelled continuity of the $L^2$-dual seminorm -/

section L2DualSeminorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [MeasurableSpace (StrongDual ℝ E)]

/-- Linear map realizing `φ ↦ (T ↦ T φ)` inside `Lp ℝ 2 ν` whenever all point evaluations are
square-integrable. -/
noncomputable def l2DualToLp (ν : Measure (StrongDual ℝ E))
    (hν : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν) : E →ₗ[ℝ] Lp ℝ 2 ν where
  toFun φ := (hν φ).toLp (fun T : StrongDual ℝ E ↦ T φ)
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [(hν (φ + ψ)).coeFn_toLp, Lp.coeFn_add ((hν φ).toLp _) ((hν ψ).toLp _),
      (hν φ).coeFn_toLp, (hν ψ).coeFn_toLp] with T h1 h2 h3 h4
    change ((hν (φ + ψ)).toLp (fun S : StrongDual ℝ E ↦ S (φ + ψ))) T =
      ((hν φ).toLp _ + (hν ψ).toLp _) T
    rw [h1, h2, Pi.add_apply, h3, h4, map_add]
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [(hν (c • φ)).coeFn_toLp, Lp.coeFn_smul c ((hν φ).toLp _),
      (hν φ).coeFn_toLp] with T h1 h2 h3
    change ((hν (c • φ)).toLp (fun S : StrongDual ℝ E ↦ S (c • φ))) T =
      (c • (hν φ).toLp _) T
    rw [h1, h2, Pi.smul_apply, h3, map_smul]

@[simp, grind =]
theorem l2DualToLp_apply (ν : Measure (StrongDual ℝ E))
    (hν : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν) (φ : E) :
    l2DualToLp ν hν φ = (hν φ).toLp (fun T : StrongDual ℝ E ↦ T φ) := rfl

/-- The **$L^2$-dual seminorm** of a measure `ν` on `StrongDual ℝ E`, sending `φ : E` to
`‖T ↦ T φ‖_{L²(ν)} = √(∫ T, (T φ) ^ 2 ∂ν)` whenever every point evaluation belongs to `L²(ν)`,
and totalized to `0` otherwise. -/
noncomputable def l2DualSeminorm (ν : Measure (StrongDual ℝ E)) : Seminorm ℝ E :=
  @dite _ (∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν) (Classical.propDecidable _)
    (fun h ↦ (normSeminorm ℝ (Lp ℝ 2 ν)).comp (l2DualToLp ν h))
    (fun _ ↦ 0)

/-- Definitional unfolding of `ProbabilityTheory.l2DualSeminorm`. -/
theorem l2DualSeminorm_def (ν : Measure (StrongDual ℝ E)) :
    l2DualSeminorm ν =
      @dite _ (∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν) (Classical.propDecidable _)
        (fun h ↦ (normSeminorm ℝ (Lp ℝ 2 ν)).comp (l2DualToLp ν h))
        (fun _ ↦ 0) := rfl

@[simp]
theorem l2DualSeminorm_of_not {ν : Measure (StrongDual ℝ E)}
    (h : ¬ ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν) : l2DualSeminorm ν = 0 :=
  dite_eq_right h

/-- Squared evaluation formula `(l2DualSeminorm ν φ) ^ 2 = ∫ T, (T φ) ^ 2 ∂ν` when all point
evaluations are square-integrable. -/
theorem l2DualSeminorm_sq {ν : Measure (StrongDual ℝ E)}
    (hν : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν) (φ : E) :
    l2DualSeminorm ν φ ^ 2 = ∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂ν := by
  have heq : l2DualSeminorm ν = (normSeminorm ℝ (Lp ℝ 2 ν)).comp (l2DualToLp ν hν) :=
    dite_eq_left hν
  rw [heq]
  change ‖(hν φ).toLp (fun T : StrongDual ℝ E ↦ T φ)‖ ^ 2 = ∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂ν
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ((hν φ).coeFn_toLp.mono fun T hT ↦ ?_)
  simp [hT]

/-- Pointwise evaluation formula `l2DualSeminorm ν φ = √(∫ T, (T φ) ^ 2 ∂ν)` when all point
evaluations are square-integrable. -/
theorem l2DualSeminorm_apply {ν : Measure (StrongDual ℝ E)}
    (hν : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν) (φ : E) :
    l2DualSeminorm ν φ = √(∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂ν) := by
  rw [← l2DualSeminorm_sq hν φ, Real.sqrt_sq (apply_nonneg _ _)]

@[simp]
theorem l2DualSeminorm_zero : l2DualSeminorm (0 : Measure (StrongDual ℝ E)) = 0 := by
  ext φ
  rw [l2DualSeminorm_apply (fun _ ↦ memLp_measure_zero)]
  simp

/-- Monotonicity of `l2DualSeminorm` with respect to domination of measures. -/
theorem l2DualSeminorm_mono_measure {μ ν : Measure (StrongDual ℝ E)} (hμν : μ ≤ ν)
    (hν : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν) :
    l2DualSeminorm μ ≤ l2DualSeminorm ν := by
  have hμ : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 μ := fun φ ↦
    (hν φ).mono_measure hμν
  intro φ
  rw [l2DualSeminorm_apply hμ, l2DualSeminorm_apply hν]
  refine Real.sqrt_le_sqrt ?_
  have hint : Integrable (fun T : StrongDual ℝ E ↦ (T φ) ^ 2) ν := by
    simpa only [Real.norm_eq_abs, sq_abs] using (hν φ).integrable_norm_pow (by norm_num)
  exact integral_mono_measure hμν (ae_of_all _ fun _ ↦ sq_nonneg _) hint

/-- `l2DualSeminorm ν` is unconditionally a Hilbert seminorm on `E`. -/
theorem isHilbert_l2DualSeminorm (ν : Measure (StrongDual ℝ E)) :
    (l2DualSeminorm ν).IsHilbert := by
  by_cases h : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν
  · have heq : l2DualSeminorm ν = (normSeminorm ℝ (Lp ℝ 2 ν)).comp (l2DualToLp ν h) :=
      dite_eq_left h
    rw [heq]
    intro φ ψ
    change ‖l2DualToLp ν h (φ + ψ)‖ * ‖l2DualToLp ν h (φ + ψ)‖ +
        ‖l2DualToLp ν h (φ - ψ)‖ * ‖l2DualToLp ν h (φ - ψ)‖ =
      2 * (‖l2DualToLp ν h φ‖ * ‖l2DualToLp ν h φ‖ + ‖l2DualToLp ν h ψ‖ * ‖l2DualToLp ν h ψ‖)
    rw [map_add, map_sub]
    exact parallelogram_law_with_norm_mul ℝ (l2DualToLp ν h φ) (l2DualToLp ν h ψ)
  · rw [l2DualSeminorm_of_not h]
    intro _ _
    simp

/-- For a Gaussian measure on `StrongDual ℝ E`, every point evaluation belongs to `L²(ν)`. -/
private theorem memLp_eval_two_of_isGaussian [ContinuousSMul ℝ E]
    [OpensMeasurableSpace (StrongDual ℝ E)] {ν : Measure (StrongDual ℝ E)} [IsGaussian ν]
    (φ : E) : MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν :=
  IsGaussian.memLp_dual_of_opensMeasurableSpace ν (StrongDual.evalCLM ℝ E φ) 2 (by simp)

/-- Squared evaluation formula for `l2DualSeminorm` under a Gaussian measure on `StrongDual ℝ E`.
-/
theorem l2DualSeminorm_sq_of_isGaussian [ContinuousSMul ℝ E]
    [OpensMeasurableSpace (StrongDual ℝ E)] {ν : Measure (StrongDual ℝ E)} [IsGaussian ν]
    (φ : E) : l2DualSeminorm ν φ ^ 2 = ∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂ν :=
  l2DualSeminorm_sq (memLp_eval_two_of_isGaussian (ν := ν)) φ

/-- Pointwise evaluation formula for `l2DualSeminorm` under a Gaussian measure on `StrongDual ℝ E`.
-/
theorem l2DualSeminorm_apply_of_isGaussian [ContinuousSMul ℝ E]
    [OpensMeasurableSpace (StrongDual ℝ E)] {ν : Measure (StrongDual ℝ E)} [IsGaussian ν]
    (φ : E) : l2DualSeminorm ν φ = √(∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂ν) :=
  l2DualSeminorm_apply (memLp_eval_two_of_isGaussian (ν := ν)) φ

/-- Continuity of `l2DualSeminorm (ν.restrict K)` for any compact subset `K ⊆ StrongDual ℝ E` over
a barrelled topological vector space `E`. -/
private theorem continuous_l2DualSeminorm_restrict_of_isCompact [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [BarrelledSpace ℝ E] [OpensMeasurableSpace (StrongDual ℝ E)]
    {ν : Measure (StrongDual ℝ E)} [IsFiniteMeasure ν]
    (hν : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν)
    {K : Set (StrongDual ℝ E)} (hK : IsCompact K) :
    Continuous (l2DualSeminorm (ν.restrict K)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [Measure.restrict_empty, l2DualSeminorm_zero]
    exact continuous_const
  let q : K → Seminorm ℝ E := fun T ↦ (normSeminorm ℝ ℝ).comp T.val.toLinearMap
  have hq_cont : ∀ T : K, Continuous (q T) := fun T ↦ continuous_norm.comp T.val.continuous
  have hq_bdd : BddAbove (Set.range q) := by
    rw [Seminorm.bddAbove_range_iff]
    intro φ
    have hcont_eval : Continuous fun T : StrongDual ℝ E ↦ ‖T φ‖ :=
      continuous_norm.comp (continuous_eval_const φ)
    have hrange : (Set.range fun T : K ↦ q T φ) = (fun T : StrongDual ℝ E ↦ ‖T φ‖) '' K := by
      ext y
      simp [q, Set.mem_range, Set.mem_image]
    rw [hrange]
    exact (hK.image hcont_eval).bddAbove
  let r : Seminorm ℝ E := ⨆ T : K, q T
  have hr_cont : Continuous r := by
    change Continuous (⇑(⨆ T : K, q T))
    rw [Seminorm.coe_iSup_eq hq_bdd]
    exact Seminorm.continuous_iSup q hq_cont hq_bdd
  let c : ℝ≥0 := ⟨√(ν.real K), Real.sqrt_nonneg _⟩
  have hle : l2DualSeminorm (ν.restrict K) ≤ c • r := by
    have hK_lp : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 (ν.restrict K) := fun φ ↦
      (hν φ).mono_measure Measure.restrict_le_self
    intro φ
    have hsq_le : l2DualSeminorm (ν.restrict K) φ ^ 2 ≤ ((c • r) φ) ^ 2 := by
      rw [l2DualSeminorm_sq hK_lp φ]
      have hint_lhs : Integrable (fun T : StrongDual ℝ E ↦ (T φ) ^ 2) (ν.restrict K) := by
        simpa only [Real.norm_eq_abs, sq_abs] using (hK_lp φ).integrable_norm_pow (by norm_num)
      have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
      have hbdd_φ : BddAbove (Set.range fun T : K ↦ q T φ) :=
        (Seminorm.bddAbove_range_iff.1 hq_bdd) φ
      have hae : ∀ᵐ T ∂(ν.restrict K), (T φ) ^ 2 ≤ (r φ) ^ 2 := by
        filter_upwards [ae_restrict_mem hK_meas] with T hTK
        have hT_le : |T φ| ≤ r φ := by
          have h1 : q ⟨T, hTK⟩ φ ≤ (⨆ S : K, q S) φ := by
            rw [Seminorm.coe_iSup_eq hq_bdd, iSup_apply]
            exact le_ciSup hbdd_φ ⟨T, hTK⟩
          simpa [q, r] using h1
        rw [← sq_abs (T φ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hT_le 2
      have hmono := integral_mono_ae hint_lhs (integrable_const ((r φ) ^ 2)) hae
      have hrhs : ∫ _ : StrongDual ℝ E, (r φ) ^ 2 ∂(ν.restrict K) = ((c • r) φ) ^ 2 := by
        rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ]
        change ν.real K * r φ ^ 2 = (√(ν.real K) * r φ) ^ 2
        rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
      exact hmono.trans_eq hrhs
    have hnonneg_rhs : 0 ≤ (c • r) φ := apply_nonneg (c • r) φ
    have hnonneg_lhs : 0 ≤ l2DualSeminorm (ν.restrict K) φ := apply_nonneg _ _
    nlinarith [sq_nonneg (l2DualSeminorm (ν.restrict K) φ - (c • r) φ)]
  exact Seminorm.continuous_of_le (hr_cont.const_smul (c : ℝ)) hle

/-- **Barrelled continuity of the $L^2$-dual seminorm**: if `E` is a barrelled real topological
vector space and `ν` is a finite inner-regular measure on `StrongDual ℝ E` (with measurable open
sets) whose point evaluations are all square-integrable, then `l2DualSeminorm ν` is continuous on
`E`. -/
theorem continuous_l2DualSeminorm [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [BarrelledSpace ℝ E] [OpensMeasurableSpace (StrongDual ℝ E)] {ν : Measure (StrongDual ℝ E)}
    [IsFiniteMeasure ν] [ν.InnerRegular]
    (hν : ∀ φ : E, MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 ν) :
    Continuous (l2DualSeminorm ν) := by
  have hex : ∀ n : ℕ, ∃ C : Set (StrongDual ℝ E),
      IsCompact C ∧ ν Set.univ < ν C + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    have hε : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    obtain ⟨C, -, hC_comp, hC_lt⟩ :=
      Measure.InnerRegular.innerRegular.exists_subset_lt_add isCompact_empty MeasurableSet.univ
        (measure_ne_top ν Set.univ) hε
    exact ⟨C, hC_comp, hC_lt⟩
  choose C hC_comp hC_lt using hex
  let K : ℕ → Set (StrongDual ℝ E) := fun n ↦ ⋃ k ∈ Finset.range (n + 1), C k
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
    (Finset.finite_toSet _).isCompact_biUnion fun k _ ↦ hC_comp k
  have hK_meas : ∀ n, MeasurableSet (K n) := fun n ↦ (hK_comp n).isClosed.measurableSet
  have hK_mono : Monotone K := fun m n hmn ↦
    biUnion_subset_biUnion_left fun k hk ↦
      Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.add_le_add_right hmn 1))
  let U : Set (StrongDual ℝ E) := ⋃ n : ℕ, K n
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hK_meas
  have hU_compl : ν Uᶜ = 0 := by
    have hle : ν Set.univ ≤ ν U := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_ne : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε_ne
      have hCn_sub : C n ⊆ U :=
        (subset_biUnion_of_mem (u := C) (Finset.mem_range.2 (Nat.lt_succ_self n))).trans
          (subset_iUnion K n)
      have h1 : ν Set.univ ≤ ν U + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        (hC_lt n).le.trans (add_le_add_left (measure_mono hCn_sub) _)
      have h2 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (ε : ℝ≥0∞) := by
        refine (ENNReal.inv_le_inv.2 ?_).trans hn.le
        exact_mod_cast Nat.le_succ n
      exact h1.trans (add_le_add_right h2 _)
    have hEq : ν U = ν Set.univ := le_antisymm (measure_mono (subset_univ U)) hle
    rw [measure_compl hU_meas (measure_ne_top ν U), hEq, tsub_self]
  let p : ℕ → Seminorm ℝ E := fun n ↦ l2DualSeminorm (ν.restrict (K n))
  have hp_cont : ∀ n, Continuous (p n) := fun n ↦
    continuous_l2DualSeminorm_restrict_of_isCompact hν (hK_comp n)
  have hp_le : ∀ n, p n ≤ l2DualSeminorm ν := fun n ↦
    l2DualSeminorm_mono_measure Measure.restrict_le_self hν
  have hp_bdd : BddAbove (Set.range p) := ⟨l2DualSeminorm ν, by rintro _ ⟨n, rfl⟩; exact hp_le n⟩
  have hsup_eq : ⨆ n : ℕ, p n = l2DualSeminorm ν := by
    ext φ
    rw [Seminorm.coe_iSup_eq hp_bdd, iSup_apply]
    refine le_antisymm (ciSup_le fun n ↦ hp_le n φ) ?_
    let g : StrongDual ℝ E → ℝ≥0∞ := fun T ↦ ENNReal.ofReal ((T φ) ^ 2)
    have hg_meas : Measurable g :=
      ENNReal.measurable_ofReal.comp ((continuous_eval_const φ).measurable.pow_const 2)
    have hKn_eq (n : ℕ) :
        ENNReal.ofReal (p n φ ^ 2) = ∫⁻ T, (K n).indicator g T ∂ν := by
      have hKn_lp : ∀ ψ, MemLp (fun T : StrongDual ℝ E ↦ T ψ) 2 (ν.restrict (K n)) := fun ψ ↦
        (hν ψ).mono_measure Measure.restrict_le_self
      have hint_Kn : Integrable (fun T : StrongDual ℝ E ↦ (T φ) ^ 2) (ν.restrict (K n)) := by
        simpa only [Real.norm_eq_abs, sq_abs] using (hKn_lp φ).integrable_norm_pow (by norm_num)
      rw [l2DualSeminorm_sq hKn_lp φ,
        ofReal_integral_eq_lintegral_ofReal hint_Kn (ae_of_all _ fun _ ↦ sq_nonneg _),
        lintegral_indicator (hK_meas n)]
    have hmono_ind : Monotone fun n (T : StrongDual ℝ E) ↦ (K n).indicator g T := fun m n hmn T ↦
      Set.indicator_le_indicator_of_subset (hK_mono hmn) (fun _ ↦ bot_le) T
    have hiSup_ind : (fun T ↦ ⨆ n : ℕ, (K n).indicator g T) = U.indicator g := by
      ext T
      by_cases hT : T ∈ U
      · obtain ⟨m, hm⟩ := mem_iUnion.1 hT
        rw [Set.indicator_of_mem hT]
        refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ T) ?_
        exact le_iSup_of_le m (by rw [Set.indicator_of_mem hm])
      · rw [Set.indicator_of_notMem hT]
        refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
        have hTn : T ∉ K n := fun hmem ↦ hT (mem_iUnion.2 ⟨n, hmem⟩)
        rw [Set.indicator_of_notMem hTn]
    have hae_U : U.indicator g =ᵐ[ν] g := by
      filter_upwards [mem_ae_iff.2 hU_compl] with T hTU
      exact Set.indicator_of_mem hTU g
    have hint_full : Integrable (fun T : StrongDual ℝ E ↦ (T φ) ^ 2) ν := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hν φ).integrable_norm_pow (by norm_num)
    have hofReal_eq :
        ENNReal.ofReal (l2DualSeminorm ν φ ^ 2) = ⨆ n : ℕ, ENNReal.ofReal (p n φ ^ 2) := by
      simp_rw [hKn_eq]
      rw [← lintegral_iSup (fun n ↦ hg_meas.indicator (hK_meas n)) hmono_ind, hiSup_ind,
        lintegral_congr_ae hae_U,
        ← ofReal_integral_eq_lintegral_ofReal hint_full (ae_of_all _ fun _ ↦ sq_nonneg _),
        l2DualSeminorm_sq hν φ]
    have hbdd_φ : BddAbove (Set.range fun n : ℕ ↦ p n φ) :=
      ⟨l2DualSeminorm ν φ, by rintro _ ⟨n, rfl⟩; exact hp_le n φ⟩
    have hsup_nn : 0 ≤ ⨆ n : ℕ, p n φ :=
      (apply_nonneg (p 0) φ).trans (le_ciSup hbdd_φ 0)
    have hsq_le : l2DualSeminorm ν φ ^ 2 ≤ (⨆ n : ℕ, p n φ) ^ 2 := by
      refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 ?_
      rw [hofReal_eq]
      refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (apply_nonneg (p n) φ) (le_ciSup hbdd_φ n) 2
    have hlhs_nn : 0 ≤ l2DualSeminorm ν φ := apply_nonneg _ _
    nlinarith [sq_nonneg (l2DualSeminorm ν φ - ⨆ n : ℕ, p n φ)]
  rw [← hsup_eq]
  change Continuous (⇑(⨆ n : ℕ, p n))
  rw [Seminorm.coe_iSup_eq hp_bdd]
  exact Seminorm.continuous_iSup p hp_cont hp_bdd

/-- Specialization of `continuous_l2DualSeminorm` to inner-regular Gaussian measures on
`StrongDual ℝ E`. -/
theorem continuous_l2DualSeminorm_of_isGaussian [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [BarrelledSpace ℝ E] [OpensMeasurableSpace (StrongDual ℝ E)] {ν : Measure (StrongDual ℝ E)}
    [IsGaussian ν] [ν.InnerRegular] : Continuous (l2DualSeminorm ν) :=
  continuous_l2DualSeminorm (memLp_eval_two_of_isGaussian (ν := ν))

/-- Specialization of `continuous_l2DualSeminorm` to any Gaussian Borel measure on a Suslin strong
dual `StrongDual ℝ E` over a barrelled space `E`. -/
theorem continuous_l2DualSeminorm_of_isGaussian_of_isSuslinSpace [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [BarrelledSpace ℝ E] [IsSuslinSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] {ν : Measure (StrongDual ℝ E)} [IsGaussian ν] :
    Continuous (l2DualSeminorm ν) :=
  continuous_l2DualSeminorm_of_isGaussian

end L2DualSeminorm

/-! ### Gaussian Minlos existence, uniqueness, and correspondence on nuclear duals -/

section NuclearGaussianMinlos

/-- **Gaussian Minlos existence theorem on nuclear duals**: on any separable nuclear real
topological vector space `E`, every continuous Hilbert seminorm `q₀` is realized as the covariance
seminorm of a centered Gaussian Borel measure `μ` on `StrongDual ℝ E`, with characteristic
functional `φ ↦ exp (-q₀(φ)² / 2)` and exact second moments `∫ T, (T φ)² ∂μ = q₀(φ)²`. -/
theorem exists_isCenteredGaussian_strongDual_of_isNuclearSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsNuclearSpace ℝ E] [SeparableSpace E] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] {q₀ : Seminorm ℝ E} (hq₀_cont : Continuous q₀)
    (hq₀_hilb : q₀.IsHilbert) :
    ∃ μ : Measure (StrongDual ℝ E),
      IsCenteredGaussian μ ∧
        (∀ φ : E,
          charFunStrongDual μ (StrongDual.evalCLM ℝ E φ) =
            Complex.exp (-((q₀ φ ^ 2 : ℝ) : ℂ) / 2)) ∧
        (∀ φ : E, ∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂μ = q₀ φ ^ 2) := by
  obtain ⟨q', hq'_cont, hq₀_le_q', hnuc⟩ :=
    IsNuclearSpace.exists_le_mem_nuclearOperators (𝕜 := ℝ) q₀ hq₀_cont
  obtain ⟨q₁, hq₁_cont, hq₁_hilb, hq'_le_q₁⟩ :=
    IsNuclearSpace.exists_isHilbert_between (𝕜 := ℝ) hq'_cont
  have hq₀_le_q₁ : q₀ ≤ q₁ := hq₀_le_q'.trans hq'_le_q₁
  let : InnerProductSpace ℝ q₀.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hq₀_hilb
  let : InnerProductSpace ℝ q₁.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hq₁_hilb
  let T : q₁.LocalCompletion →L[ℝ] q₀.LocalCompletion := Seminorm.localLinkingOfLe hq₀_le_q₁
  have hT_nuc : T ∈ TauCeti.nuclearOperators ℝ q₁.LocalCompletion q₀.LocalCompletion := by
    have hfac : T = (Seminorm.localLinkingOfLe hq₀_le_q').comp
        (Seminorm.localLinkingOfLe hq'_le_q₁) :=
      (Seminorm.localLinkingOfLe_comp hq₀_le_q' hq'_le_q₁).symm
    rw [hfac]
    exact TauCeti.comp_right_mem_nuclearOperators hnuc _
  let C : q₁.LocalCompletion →L[ℝ] q₁.LocalCompletion :=
    (ContinuousLinearMap.adjoint T).comp T
  have hC_pos : C.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪(ContinuousLinearMap.adjoint T) (T x), y⟫ =
        ⟪x, (ContinuousLinearMap.adjoint T) (T y)⟫
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    · change 0 ≤ ⟪(ContinuousLinearMap.adjoint T) (T x), x⟫
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
  have hC_tc :
      C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        q₁.LocalCompletion q₁.LocalCompletion).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.1
      (TauCeti.comp_left_mem_nuclearOperators (ContinuousLinearMap.adjoint T) hT_nuc)
  have hsep : TopologicalSpace.SeparableSpace q₁.LocalCompletion :=
    q₁.denseRange_toLocalCompletion.separableSpace (q₁.continuous_toLocalCompletion hq₁_cont)
  have hsc : SecondCountableTopology q₁.LocalCompletion :=
    UniformSpace.secondCountable_of_separable q₁.LocalCompletion
  let : MeasurableSpace q₁.LocalCompletion := borel q₁.LocalCompletion
  have : BorelSpace q₁.LocalCompletion := ⟨rfl⟩
  let γ : Measure q₁.LocalCompletion := hilbertGaussian (0 : q₁.LocalCompletion) C
  have hγ_cg : IsCenteredGaussian γ := isCenteredGaussian_hilbertGaussian_zero C
  let π₁ : E →L[ℝ] q₁.LocalCompletion :=
    ⟨q₁.toLocalCompletion, q₁.continuous_toLocalCompletion hq₁_cont⟩
  let ι : q₁.LocalCompletion →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.precomp ℝ π₁).comp
      (InnerProductSpace.toDualMap ℝ q₁.LocalCompletion).toContinuousLinearMap
  let μ : Measure (StrongDual ℝ E) := γ.map ι
  have hμ_cg : IsCenteredGaussian μ := IsCenteredGaussian.map ι
  have hchar : ∀ φ : E,
      charFunStrongDual μ (StrongDual.evalCLM ℝ E φ) =
        Complex.exp (-((q₀ φ ^ 2 : ℝ) : ℂ) / 2) := fun φ ↦ by
    rw [charFunStrongDual_map γ ι (StrongDual.evalCLM ℝ E φ)]
    have hcomp_eq : charFunStrongDual γ ((StrongDual.evalCLM ℝ E φ).comp ι) =
        charFun γ (π₁ φ) := by
      rw [charFunStrongDual_def, charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [ι, ContinuousLinearMap.precomp_apply]
    rw [hcomp_eq, charFun_hilbertGaussian (0 : q₁.LocalCompletion) hC_pos hC_tc (π₁ φ)]
    have hC_inner : ⟪C (π₁ φ), π₁ φ⟫ = q₀ φ ^ 2 := by
      change ⟪(ContinuousLinearMap.adjoint T) (T (q₁.toLocalCompletion φ)),
        q₁.toLocalCompletion φ⟫ = q₀ φ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      simp [T]
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hC_inner, neg_div]
  refine ⟨μ, hμ_cg, hchar, fun φ ↦ ?_⟩
  exact IsCenteredGaussian.integral_sq_dual_eq_of_charFunStrongDual_eq (μ := μ)
    (L := StrongDual.evalCLM ℝ E φ) (hchar φ)

/-- On a separable nuclear space whose strong dual is Suslin, any finite Borel measure on
`StrongDual ℝ E` with characteristic functional `φ ↦ exp (-q₀(φ)² / 2)` for a continuous Hilbert
seminorm `q₀` is automatically centered Gaussian with second moments `q₀(φ)²` and
`l2DualSeminorm μ = q₀`. -/
theorem isCenteredGaussian_of_charFunStrongDual_eval_eq_of_isNuclearSpace {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [IsNuclearSpace ℝ E] [SeparableSpace E]
    [IsSuslinSpace (StrongDual ℝ E)] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] {q₀ : Seminorm ℝ E} (hq₀_cont : Continuous q₀)
    (hq₀_hilb : q₀.IsHilbert) {μ : Measure (StrongDual ℝ E)} [IsFiniteMeasure μ]
    (hchar : ∀ φ : E,
      charFunStrongDual μ (StrongDual.evalCLM ℝ E φ) =
        Complex.exp (-((q₀ φ ^ 2 : ℝ) : ℂ) / 2)) :
    IsCenteredGaussian μ ∧
      (∀ φ : E, ∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂μ = q₀ φ ^ 2) ∧
      l2DualSeminorm μ = q₀ := by
  obtain ⟨μ₀, hμ₀_cg, hμ₀_char, hμ₀_sq⟩ :=
    exists_isCenteredGaussian_strongDual_of_isNuclearSpace hq₀_cont hq₀_hilb
  have hμ_eq : μ = μ₀ :=
    Measure.ext_of_charFunStrongDual_eval_of_isSuslinSpace fun φ ↦
      (hchar φ).trans (hμ₀_char φ).symm
  subst hμ_eq
  refine ⟨hμ₀_cg, hμ₀_sq, ?_⟩
  ext φ
  rw [l2DualSeminorm_apply_of_isGaussian, hμ₀_sq φ, Real.sqrt_sq (apply_nonneg q₀ φ)]

/-- **Gaussian Minlos uniqueness theorem on Suslin nuclear duals** (finite-measure form): on a
separable nuclear space whose strong dual is Suslin, every continuous Hilbert seminorm `q₀`
determines a unique finite Borel measure on `StrongDual ℝ E` with characteristic functional
`φ ↦ exp (-q₀(φ)² / 2)`. -/
theorem existsUnique_isFiniteMeasure_strongDual_of_isNuclearSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsNuclearSpace ℝ E] [SeparableSpace E] [IsSuslinSpace (StrongDual ℝ E)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {q₀ : Seminorm ℝ E} (hq₀_cont : Continuous q₀) (hq₀_hilb : q₀.IsHilbert) :
    ∃! μ : Measure (StrongDual ℝ E),
      IsFiniteMeasure μ ∧
        ∀ φ : E,
          charFunStrongDual μ (StrongDual.evalCLM ℝ E φ) =
            Complex.exp (-((q₀ φ ^ 2 : ℝ) : ℂ) / 2) := by
  obtain ⟨μ, hμ_cg, hμ_char, -⟩ :=
    exists_isCenteredGaussian_strongDual_of_isNuclearSpace hq₀_cont hq₀_hilb
  refine ⟨μ, ⟨inferInstance, hμ_char⟩, ?_⟩
  rintro ν ⟨hν_fin, hν_char⟩
  exact Measure.ext_of_charFunStrongDual_eval_of_isSuslinSpace fun φ ↦
    (hν_char φ).trans (hμ_char φ).symm

/-- **Gaussian Minlos existence and uniqueness theorem on Suslin nuclear duals** (centered Gaussian
form): on a separable nuclear space whose strong dual is Suslin, every continuous Hilbert seminorm
`q₀` is realized by a unique centered Gaussian Borel measure `μ` on `StrongDual ℝ E` with
characteristic functional `φ ↦ exp (-q₀(φ)² / 2)` and second moments `∫ T, (T φ)² ∂μ = q₀(φ)²`.
-/
theorem existsUnique_isCenteredGaussian_strongDual_of_isNuclearSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsNuclearSpace ℝ E] [SeparableSpace E] [IsSuslinSpace (StrongDual ℝ E)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {q₀ : Seminorm ℝ E} (hq₀_cont : Continuous q₀) (hq₀_hilb : q₀.IsHilbert) :
    ∃! μ : Measure (StrongDual ℝ E),
      IsCenteredGaussian μ ∧
        (∀ φ : E,
          charFunStrongDual μ (StrongDual.evalCLM ℝ E φ) =
            Complex.exp (-((q₀ φ ^ 2 : ℝ) : ℂ) / 2)) ∧
        (∀ φ : E, ∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂μ = q₀ φ ^ 2) := by
  obtain ⟨μ, hμ_cg, hμ_char, hμ_sq⟩ :=
    exists_isCenteredGaussian_strongDual_of_isNuclearSpace hq₀_cont hq₀_hilb
  refine ⟨μ, ⟨hμ_cg, hμ_char, hμ_sq⟩, ?_⟩
  rintro ν ⟨hν_cg, hν_char, -⟩
  exact Measure.ext_of_charFunStrongDual_eval_of_isSuslinSpace fun φ ↦
    (hν_char φ).trans (hμ_char φ).symm

/-- **Gaussian Minlos correspondence on barrelled separable nuclear spaces with Suslin dual**: a
seminorm `q₀ : Seminorm ℝ E` equals `l2DualSeminorm μ` for some centered Gaussian Borel measure `μ`
on `StrongDual ℝ E` if and only if `q₀` is a continuous Hilbert seminorm on `E`. -/
theorem exists_isCenteredGaussian_l2DualSeminorm_eq_iff {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [BarrelledSpace ℝ E] [IsNuclearSpace ℝ E] [SeparableSpace E]
    [IsSuslinSpace (StrongDual ℝ E)] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] (q₀ : Seminorm ℝ E) :
    (Continuous q₀ ∧ q₀.IsHilbert) ↔
      ∃ μ : Measure (StrongDual ℝ E), IsCenteredGaussian μ ∧ l2DualSeminorm μ = q₀ := by
  constructor
  · rintro ⟨hq₀_cont, hq₀_hilb⟩
    obtain ⟨μ, hμ_cg, -, hμ_sq⟩ :=
      exists_isCenteredGaussian_strongDual_of_isNuclearSpace hq₀_cont hq₀_hilb
    refine ⟨μ, hμ_cg, ?_⟩
    ext φ
    rw [l2DualSeminorm_apply_of_isGaussian, hμ_sq φ, Real.sqrt_sq (apply_nonneg q₀ φ)]
  · rintro ⟨μ, hμ_cg, rfl⟩
    exact ⟨continuous_l2DualSeminorm_of_isGaussian_of_isSuslinSpace, isHilbert_l2DualSeminorm μ⟩

end NuclearGaussianMinlos

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the Euclidean norm seminorm
induces a unique finite Borel measure on `StrongDual ℝ (EuclideanSpace ℝ (Fin 2))` with Gaussian
characteristic functional `φ ↦ exp (-‖φ‖² / 2)`, which is centered Gaussian, has exact second
moments `‖φ‖²`, and is non-degenerate (`μ ≠ Measure.dirac 0`). -/
theorem existsUnique_isCenteredGaussian_euclideanSpace_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ μ : Measure (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
        IsCenteredGaussian μ ∧
          μ ≠ Measure.dirac 0 ∧
          (∀ φ : EuclideanSpace ℝ (Fin 2),
            charFunStrongDual μ (StrongDual.evalCLM ℝ (EuclideanSpace ℝ (Fin 2)) φ) =
              Complex.exp (-((‖φ‖ ^ 2 : ℝ) : ℂ) / 2)) ∧
          (∀ φ : EuclideanSpace ℝ (Fin 2),
            ∫ T : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), (T φ) ^ 2 ∂μ = ‖φ‖ ^ 2) ∧
          (∀ ν : Measure (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
            IsFiniteMeasure ν →
              (∀ φ : EuclideanSpace ℝ (Fin 2),
                charFunStrongDual ν (StrongDual.evalCLM ℝ (EuclideanSpace ℝ (Fin 2)) φ) =
                  Complex.exp (-((‖φ‖ ^ 2 : ℝ) : ℂ) / 2)) →
              ν = μ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have : IsNuclearSpace ℝ E := (isNuclearSpace_euclideanSpace_fin_two ℝ).2
  have : IsSuslinSpace (StrongDual ℝ E) := IsSuslinSpace.of_polishSpace (StrongDual ℝ E)
  obtain ⟨μ, hμ_cg, hμ_char, hμ_sq⟩ :=
    exists_isCenteredGaussian_strongDual_of_isNuclearSpace (E := E)
      (q₀ := normSeminorm ℝ E) continuous_norm isHilbert_normSeminorm_euclideanSpace_fin_two.2
  have hne : μ ≠ Measure.dirac 0 := by
    intro hdirac
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    have h1 := hμ_sq e₀
    rw [hdirac, integral_dirac' _ _ (by fun_prop)] at h1
    have he₀ : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [e₀]
    simp [he₀] at h1
  refine ⟨inferInstance, μ, hμ_cg, hne, hμ_char, hμ_sq, fun ν hν_fin hν_char ↦ ?_⟩
  exact Measure.ext_of_charFunStrongDual_eval_of_isSuslinSpace fun φ ↦
    (hν_char φ).trans (hμ_char φ).symm

/-- Negative sharpness witness: on `EuclideanSpace ℝ (Fin 2)`, a Dirac measure at a nonzero vector
is Gaussian (`IsGaussian`) yet fails `IsCenteredGaussian`. -/
theorem exists_isGaussian_not_isCenteredGaussian_euclideanSpace_fin_two :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      v ≠ 0 ∧ IsGaussian (Measure.dirac v) ∧ ¬ IsCenteredGaussian (Measure.dirac v) := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv : v ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    simp [v] at hnorm
  exact ⟨v, hv, inferInstance, not_isCenteredGaussian_dirac_of_ne_zero hv⟩

/-- Negative sharpness witness: on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, the `ℓ¹` norm seminorm is not
Hilbert, and no finite Borel measure on its strong dual has characteristic functional
`φ ↦ exp (-‖φ‖₁² / 2)`. -/
theorem not_exists_charFunStrongDual_normSeminorm_piLp_one_fin_two :
    Nontrivial (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) ∧
      ¬ (normSeminorm ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ))).IsHilbert ∧
      ¬ ∃ μ : Measure (StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ))),
          IsFiniteMeasure μ ∧
            ∀ φ : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
              charFunStrongDual μ (StrongDual.evalCLM ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) φ) =
                Complex.exp (-((‖φ‖ ^ 2 : ℝ) : ℂ) / 2) := by
  let E := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
  refine ⟨inferInstance, not_isHilbert_normSeminorm_piLp_one_fin_two.2, ?_⟩
  rintro ⟨μ, hμ_fin, hchar⟩
  have hmap (φ : E) :
      μ.map (StrongDual.evalCLM ℝ E φ) = gaussianReal 0 (‖φ‖ ^ 2).toNNReal := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_map_eq_charFunStrongDual_smul μ (StrongDual.evalCLM ℝ E φ) t]
    have hsmul : t • StrongDual.evalCLM ℝ E φ = StrongDual.evalCLM ℝ E (t • φ) :=
      (map_smul (StrongDual.evalCLM ℝ E) t φ).symm
    rw [hsmul, hchar (t • φ), charFun_gaussianReal]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.coe_toNNReal _ (sq_nonneg ‖φ‖)]
    push_cast
    ring_nf
  have hmem (φ : E) : MemLp (fun T : StrongDual ℝ E ↦ T φ) 2 μ := by
    suffices MemLp (id ∘ StrongDual.evalCLM ℝ E φ) 2 μ from this
    rw [← memLp_map_measure_iff aestronglyMeasurable_id
      (StrongDual.evalCLM ℝ E φ).continuous.measurable.aemeasurable, hmap φ]
    exact memLp_id_gaussianReal' 2 (by simp)
  have hsq (φ : E) : ∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂μ = ‖φ‖ ^ 2 := by
    have h1 : ∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂μ =
        ∫ x : ℝ, x ^ 2 ∂(μ.map (StrongDual.evalCLM ℝ E φ)) := by
      rw [integral_map (StrongDual.evalCLM ℝ E φ).continuous.measurable.aemeasurable
        (by fun_prop)]
      rfl
    rw [h1, hmap φ]
    have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (‖φ‖ ^ 2).toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simpa [Real.coe_toNNReal _ (sq_nonneg ‖φ‖)] using hvar
  have heq : l2DualSeminorm μ = normSeminorm ℝ E := by
    ext φ
    rw [l2DualSeminorm_apply hmem φ, hsq φ, Real.sqrt_sq (norm_nonneg φ)]
    rfl
  exact not_isHilbert_normSeminorm_piLp_one_fin_two.2 (heq ▸ isHilbert_l2DualSeminorm μ)

end Witnesses

end ProbabilityTheory
