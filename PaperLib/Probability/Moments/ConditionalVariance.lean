module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique

/-!
# Conditional Variance, $L^2$ Projection Monotonicity, and Event Conditioning

This module develops the $L^2$ orthogonality theory of conditional expectation, integral and
monotonicity properties of conditional variance (`ProbabilityTheory.condVar`), invariance under
measurable reflections and shifts, and the trace-conditioned probability space
`ProbabilityTheory.condSubtypeMeasure` on a positive-mass measurable event $B \subseteq \Omega$.

## Main declarations

- `ProbabilityTheory.integral_mul_condExp_eq_integral_condExp_mul`,
  `ProbabilityTheory.integral_mul_condExp`,
  `ProbabilityTheory.integral_sub_condExp_mul_of_stronglyMeasurable`,
  `ProbabilityTheory.integral_sq_sub_eq_add_of_stronglyMeasurable`: self-adjointness of
  conditional expectation in $L^2(\mu)$ and Pythagorean optimality of $\mu[X \mid m]$ among
  $m$-measurable square-integrable random variables.
- `ProbabilityTheory.condVar_def`, `ProbabilityTheory.condVar_ae_nonneg`,
  `ProbabilityTheory.integral_condVar_eq_integral_sq_sub`,
  `ProbabilityTheory.integral_condVar_nonneg`, `ProbabilityTheory.integral_condVar_le_variance`:
  expectation of conditional variance as mean squared prediction error, nonnegativity, and
  dominance by total variance $\mathrm{Var}[X; \mu]$.
- `ProbabilityTheory.integral_condExp_mul_condExp_of_le`,
  `ProbabilityTheory.integral_condVar_add_integral_sub_condExp_sq`,
  `ProbabilityTheory.integral_condVar_mono`: tower inner-product and Pythagorean decomposition and
  monotonicity
  $\mathbb{E}[\mathrm{Var}[X; \mu \mid m_2]] \le \mathbb{E}[\mathrm{Var}[X; \mu \mid m_1]]$ for
  nested sub-$\sigma$-algebras $m_1 \le m_2 \le m_0$.
- `ProbabilityTheory.condVar_eq_condVar_of_add_stronglyMeasurable`,
  `ProbabilityTheory.condVar_add_stronglyMeasurable_right`,
  `ProbabilityTheory.condVar_add_stronglyMeasurable_left`: invariance of conditional variance
  under $m$-measurable reflections $Y + Z \in m$ and $m$-measurable shifts.
- `ProbabilityTheory.condSubtypeMeasure`, `ProbabilityTheory.condSubtypeMeasure_def`,
  `ProbabilityTheory.condSubtypeMeasure_apply`, `ProbabilityTheory.condSubtypeMeasure_real_apply`,
  `ProbabilityTheory.condSubtypeMeasure_univ`,
  `ProbabilityTheory.isProbabilityMeasure_condSubtypeMeasure`,
  `ProbabilityTheory.integral_condSubtypeMeasure`,
  `ProbabilityTheory.memLp_comp_coe_condSubtypeMeasure`,
  `ProbabilityTheory.condExp_condSubtypeMeasure_ae_eq`,
  `ProbabilityTheory.integral_condVar_condSubtypeMeasure`: trace-conditioned probability space
  on a positive-mass event $B$, identification of its conditional expectation given the trace
  $\sigma$-algebra $m|_B$ with $\mu[X \mid m \vee \sigma(B)]$ on $B$, and the corresponding
  conditional variance integral formula.
- `ProbabilityTheory.finThreeBenchMeasure`, `ProbabilityTheory.finThreeBenchVar`,
  `ProbabilityTheory.finThreeBenchEvent`, `ProbabilityTheory.finThreeBench_exact_values`,
  `ProbabilityTheory.finThreeBench_witness`: concrete three-point benchmark distribution
  verifying `integral_condVar_mono`, `condVar_eq_condVar_of_add_stronglyMeasurable`, and
  `condExp_condSubtypeMeasure_ae_eq`, together with exact conditional variance values.

## References

* Christina Pawlowitsch, Stefan Schrott, Daniel Toneian, *Delta-Epsilon-Common Knowledge and
  Quantitative Agreement Theorems*, arXiv:2606.11902 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### $L^2$ Self-Adjointness and Orthogonal Projection of Conditional Expectation -/

section L2Orthogonality

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private lemma integrable_mul_of_memLp_two {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  memLp_one_iff_integrable.1 (hf.mul hg)

/-- Inner product with a conditional expectation projects both factors onto `m`-measurable
conditional expectations: `∫ Y * μ[Z | m] ∂μ = ∫ μ[Y | m] * μ[Z | m] ∂μ`. -/
theorem integral_mul_condExp_eq_integral_condExp_mul (hm : m ≤ m₀) {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, Y ω * (μ[Z | m]) ω ∂μ = ∫ ω, (μ[Y | m]) ω * (μ[Z | m]) ω ∂μ := by
  have hZm : MemLp (μ[Z | m]) 2 μ := hZ.condExp one_le_two
  have hprod : Integrable (fun ω ↦ Y ω * (μ[Z | m]) ω) μ := integrable_mul_of_memLp_two hY hZm
  calc
    ∫ ω, Y ω * (μ[Z | m]) ω ∂μ
      = ∫ ω, (μ[fun ω ↦ Y ω * (μ[Z | m]) ω | m]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, (μ[Y | m]) ω * (μ[Z | m]) ω ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
          stronglyMeasurable_condExp hprod (hY.integrable one_le_two))

/-- Self-adjointness of conditional expectation on `L²(μ)`:
`∫ Y * μ[Z | m] ∂μ = ∫ μ[Y | m] * Z ∂μ`. -/
theorem integral_mul_condExp (hm : m ≤ m₀) {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, Y ω * (μ[Z | m]) ω ∂μ = ∫ ω, (μ[Y | m]) ω * Z ω ∂μ := by
  have hsymm := integral_mul_condExp_eq_integral_condExp_mul hm hZ hY
  calc
    ∫ ω, Y ω * (μ[Z | m]) ω ∂μ
      = ∫ ω, (μ[Y | m]) ω * (μ[Z | m]) ω ∂μ :=
        integral_mul_condExp_eq_integral_condExp_mul hm hY hZ
    _ = ∫ ω, (μ[Z | m]) ω * (μ[Y | m]) ω ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
    _ = ∫ ω, Z ω * (μ[Y | m]) ω ∂μ := hsymm.symm
    _ = ∫ ω, (μ[Y | m]) ω * Z ω ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)

/-- Orthogonality of the conditional expectation residual `X - μ[X | m]` to any
`m`-strongly measurable square-integrable random variable `W`. -/
theorem integral_sub_condExp_mul_of_stronglyMeasurable (hm : m ≤ m₀) {X W : Ω → ℝ}
    (hX : MemLp X 2 μ) (hW : MemLp W 2 μ) (hWm : StronglyMeasurable[m] W) :
    ∫ ω, (X ω - (μ[X | m]) ω) * W ω ∂μ = 0 := by
  have hXm : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have hXW : Integrable (fun ω ↦ X ω * W ω) μ := integrable_mul_of_memLp_two hX hW
  have hXmW : Integrable (fun ω ↦ (μ[X | m]) ω * W ω) μ := integrable_mul_of_memLp_two hXm hW
  have hWce : μ[W | m] = W := condExp_of_stronglyMeasurable hm hWm (hW.integrable one_le_two)
  have hadj : ∫ ω, X ω * W ω ∂μ = ∫ ω, (μ[X | m]) ω * W ω ∂μ := by
    calc
      ∫ ω, X ω * W ω ∂μ
        = ∫ ω, X ω * (μ[W | m]) ω ∂μ := by rw [hWce]
      _ = ∫ ω, (μ[X | m]) ω * W ω ∂μ := integral_mul_condExp hm hX hW
  simp_rw [sub_mul]
  rw [integral_sub hXW hXmW, hadj, sub_self]

/-- $L^2$ projection optimality of conditional expectation: for any `m`-strongly measurable
square-integrable random variable `W`,
`∫ (X - W)^2 ∂μ = ∫ (X - μ[X | m])^2 ∂μ + ∫ (μ[X | m] - W)^2 ∂μ`. -/
theorem integral_sq_sub_eq_add_of_stronglyMeasurable (hm : m ≤ m₀) {X W : Ω → ℝ}
    (hX : MemLp X 2 μ) (hW : MemLp W 2 μ) (hWm : StronglyMeasurable[m] W) :
    ∫ ω, (X ω - W ω) ^ 2 ∂μ =
      ∫ ω, (X ω - (μ[X | m]) ω) ^ 2 ∂μ + ∫ ω, ((μ[X | m]) ω - W ω) ^ 2 ∂μ := by
  have hXm : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have h1 : Integrable (fun ω ↦ (X ω - (μ[X | m]) ω) ^ 2) μ := (hX.sub hXm).integrable_sq
  have h2 : Integrable (fun ω ↦ ((μ[X | m]) ω - W ω) ^ 2) μ := (hXm.sub hW).integrable_sq
  have h12 : Integrable
      (fun ω ↦ (X ω - (μ[X | m]) ω) ^ 2 + ((μ[X | m]) ω - W ω) ^ 2) μ := h1.add h2
  have hcross : Integrable (fun ω ↦ 2 * ((X ω - (μ[X | m]) ω) * ((μ[X | m]) ω - W ω))) μ :=
    (integrable_mul_of_memLp_two (hX.sub hXm) (hXm.sub hW)).const_mul 2
  have hexp : ∀ ω, (X ω - W ω) ^ 2 =
      ((X ω - (μ[X | m]) ω) ^ 2 + ((μ[X | m]) ω - W ω) ^ 2) +
        2 * ((X ω - (μ[X | m]) ω) * ((μ[X | m]) ω - W ω)) := fun ω ↦ by ring
  simp_rw [hexp]
  rw [integral_add h12 hcross, integral_add h1 h2, integral_const_mul]
  have horth : ∫ ω, (X ω - (μ[X | m]) ω) * ((μ[X | m]) ω - W ω) ∂μ = 0 :=
    integral_sub_condExp_mul_of_stronglyMeasurable hm hX (hXm.sub hW)
      (stronglyMeasurable_condExp.sub hWm)
  rw [horth, mul_zero, add_zero]

end L2Orthogonality

/-! ### Conditional Variance Integrals, Nonnegativity, and Monotonicity -/

section CondVarProperties

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- Unfolding identity for conditional variance `Var[X; μ | m] = μ[(X - μ[X | m]) ^ 2 | m]`. -/
theorem condVar_def (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    Var[X; μ | m] = μ[(X - μ[X | m]) ^ 2 | m] :=
  rfl

/-- Conditional variance is almost everywhere nonnegative. -/
theorem condVar_ae_nonneg (X : Ω → ℝ) : 0 ≤ᵐ[μ] Var[X; μ | m] :=
  condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (X ω - (μ[X | m]) ω))

section FiniteMeasure

variable [IsFiniteMeasure μ]

/-- The expectation of the conditional variance `Var[X; μ | m]` equals the expected squared
conditional residual `∫ (X - μ[X | m])^2 ∂μ`. -/
theorem integral_condVar_eq_integral_sq_sub (hm : m ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, (Var[X; μ | m]) ω ∂μ = ∫ ω, (X ω - (μ[X | m]) ω) ^ 2 ∂μ := by
  have hint : Integrable ((X - μ[X | m]) ^ 2) μ := (hX.sub (hX.condExp one_le_two)).integrable_sq
  simpa only [setIntegral_univ] using setIntegral_condVar (hm := hm) hint MeasurableSet.univ

/-- The expectation of the conditional variance `Var[X; μ | m]` is nonnegative. -/
theorem integral_condVar_nonneg (hm : m ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    0 ≤ ∫ ω, (Var[X; μ | m]) ω ∂μ := by
  rw [integral_condVar_eq_integral_sq_sub hm hX]
  exact integral_nonneg fun ω ↦ sq_nonneg (X ω - (μ[X | m]) ω)

/-- Tower inner-product identity: for nested sub-$\sigma$-algebras `m₁ ≤ m₂ ≤ m₀`,
`∫ μ[Y | m₂] * μ[Z | m₁] ∂μ = ∫ μ[Y | m₁] * μ[Z | m₁] ∂μ`. -/
theorem integral_condExp_mul_condExp_of_le {m₁ m₂ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, (μ[Y | m₂]) ω * (μ[Z | m₁]) ω ∂μ = ∫ ω, (μ[Y | m₁]) ω * (μ[Z | m₁]) ω ∂μ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hY₂ : MemLp (μ[Y | m₂]) 2 μ := hY.condExp one_le_two
  have hZ₁ : MemLp (μ[Z | m₁]) 2 μ := hZ.condExp one_le_two
  have hself : μ[μ[Z | m₁] | m₁] = μ[Z | m₁] :=
    condExp_of_stronglyMeasurable hm₁ (stronglyMeasurable_condExp (E := ℝ))
      (integrable_condExp (E := ℝ))
  calc
    ∫ ω, (μ[Y | m₂]) ω * (μ[Z | m₁]) ω ∂μ
      = ∫ ω, (μ[Y | m₂]) ω * (μ[μ[Z | m₁] | m₁]) ω ∂μ := by rw [hself]
    _ = ∫ ω, (μ[μ[Y | m₂] | m₁]) ω * (μ[Z | m₁]) ω ∂μ :=
        integral_mul_condExp hm₁ hY₂ hZ₁
    _ = ∫ ω, (μ[Y | m₁]) ω * (μ[Z | m₁]) ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [condExp_condExp_of_le (f := Y) hm₁₂ hm₂] with ω hω
        rw [hω]

/-- Tower Pythagorean identity for conditional variance: for nested sub-$\sigma$-algebras
`m₁ ≤ m₂ ≤ m₀`,
`∫ Var[X; μ | m₂] ∂μ + ∫ (μ[X | m₂] - μ[X | m₁])^2 ∂μ = ∫ Var[X; μ | m₁] ∂μ`. -/
theorem integral_condVar_add_integral_sub_condExp_sq {m₁ m₂ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, (Var[X; μ | m₂]) ω ∂μ + ∫ ω, ((μ[X | m₂]) ω - (μ[X | m₁]) ω) ^ 2 ∂μ =
      ∫ ω, (Var[X; μ | m₁]) ω ∂μ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hX₁ : MemLp (μ[X | m₁]) 2 μ := hX.condExp one_le_two
  have hpyth := integral_sq_sub_eq_add_of_stronglyMeasurable hm₂ hX hX₁
    (stronglyMeasurable_condExp.mono hm₁₂)
  rw [integral_condVar_eq_integral_sq_sub hm₂ hX, integral_condVar_eq_integral_sq_sub hm₁ hX,
    ← hpyth]

/-- Monotonicity of expected conditional variance in the conditioning $\sigma$-algebra:
if `m₁ ≤ m₂ ≤ m₀`, then `∫ Var[X; μ | m₂] ∂μ ≤ ∫ Var[X; μ | m₁] ∂μ`. -/
theorem integral_condVar_mono {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, (Var[X; μ | m₂]) ω ∂μ ≤ ∫ ω, (Var[X; μ | m₁]) ω ∂μ := by
  have hpyth := integral_condVar_add_integral_sub_condExp_sq hm₁₂ hm₂ hX
  have hnonneg : 0 ≤ ∫ ω, ((μ[X | m₂]) ω - (μ[X | m₁]) ω) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg ((μ[X | m₂]) ω - (μ[X | m₁]) ω)
  linarith

end FiniteMeasure

section ProbabilityMeasure

variable [IsProbabilityMeasure μ]

/-- Expected conditional variance is bounded above by the unconditional variance:
`∫ Var[X; μ | m] ∂μ ≤ Var[X; μ]`. -/
theorem integral_condVar_le_variance (hm : m ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, (Var[X; μ | m]) ω ∂μ ≤ Var[X; μ] := by
  have htot := integral_condVar_add_variance_condExp hm hX
  have hvar : 0 ≤ Var[μ[X | m]; μ] := variance_nonneg (μ[X | m]) μ
  linarith

end ProbabilityMeasure

end CondVarProperties

/-! ### Reflection and Shift Invariance of Conditional Variance -/

section CondVarInvariance

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]

/-- If `Y + Z` is `m`-strongly measurable, then `Y` and `Z` have almost-everywhere equal
conditional variances given `m`: `Var[Y; μ | m] =ᵐ[μ] Var[Z; μ | m]`. -/
theorem condVar_eq_condVar_of_add_stronglyMeasurable (hm : m ≤ m₀) {Y Z : Ω → ℝ}
    (hY : Integrable Y μ) (hZ : Integrable Z μ) (hYZ : StronglyMeasurable[m] (Y + Z)) :
    Var[Y; μ | m] =ᵐ[μ] Var[Z; μ | m] := by
  have hsum_ce : μ[Y + Z | m] = Y + Z :=
    condExp_of_stronglyMeasurable hm hYZ (hY.add hZ)
  have hadd_ce : μ[Y | m] + μ[Z | m] =ᵐ[μ] Y + Z := by
    refine (condExp_add hY hZ m).symm.trans ?_
    rw [hsum_ce]
  refine condExp_congr_ae ?_
  filter_upwards [hadd_ce] with ω hω
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply] at hω ⊢
  have hdiff : Z ω - (μ[Z | m]) ω = -(Y ω - (μ[Y | m]) ω) := by linarith
  rw [hdiff, neg_sq]

/-- Adding an `m`-strongly measurable integrable random variable on the right preserves
conditional variance almost everywhere. -/
theorem condVar_add_stronglyMeasurable_right (hm : m ≤ m₀) {Y W : Ω → ℝ}
    (hY : Integrable Y μ) (hW : Integrable W μ) (hWm : StronglyMeasurable[m] W) :
    Var[Y + W; μ | m] =ᵐ[μ] Var[Y; μ | m] := by
  have hsum : StronglyMeasurable[m] ((Y + W) + (-Y)) := by
    have heq : (Y + W) + (-Y) = W := by
      ext ω
      simp
    rwa [heq]
  exact (condVar_eq_condVar_of_add_stronglyMeasurable hm (hY.add hW) hY.neg hsum).trans
    (condVar_neg Y)

/-- Adding an `m`-strongly measurable integrable random variable on the left preserves
conditional variance almost everywhere. -/
theorem condVar_add_stronglyMeasurable_left (hm : m ≤ m₀) {W Y : Ω → ℝ}
    (hW : Integrable W μ) (hY : Integrable Y μ) (hWm : StronglyMeasurable[m] W) :
    Var[W + Y; μ | m] =ᵐ[μ] Var[Y; μ | m] := by
  rw [add_comm]
  exact condVar_add_stronglyMeasurable_right hm hY hW hWm

end CondVarInvariance

/-! ### Trace-Conditioned Probability Space on an Event -/

section CondSubtypeMeasure

/-- The trace-conditioned measure on a subset `B : Set Ω`, obtained by pulling back the
conditional measure `μ[|B]` along `Subtype.val : B → Ω`. -/
noncomputable def condSubtypeMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Set Ω) : Measure B :=
  (μ[|B]).comap Subtype.val

/-- Unfolding lemma for `condSubtypeMeasure`. -/
theorem condSubtypeMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : Set Ω) :
    condSubtypeMeasure μ B = (μ[|B]).comap Subtype.val :=
  rfl

/-- Evaluation of `condSubtypeMeasure μ B` on a subset of `B`. -/
@[simp]
theorem condSubtypeMeasure_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Set Ω} (hB : MeasurableSet B) (s : Set B) :
    condSubtypeMeasure μ B s = (μ B)⁻¹ * μ (Subtype.val '' s) := by
  rw [condSubtypeMeasure_def, comap_subtypeVal_apply hB, cond_apply hB μ (Subtype.val '' s),
    inter_eq_self_of_subset_right (Subtype.coe_image_subset B s)]

/-- Evaluation of `(condSubtypeMeasure μ B).real` on a subset of `B`. -/
theorem condSubtypeMeasure_real_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Set Ω} (hB : MeasurableSet B) (s : Set B) :
    (condSubtypeMeasure μ B).real s = (μ.real B)⁻¹ * μ.real (Subtype.val '' s) := by
  rw [measureReal_def, condSubtypeMeasure_apply hB s, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def]

/-- Total mass of `condSubtypeMeasure μ B` when `B` is measurable with positive finite real
measure. -/
theorem condSubtypeMeasure_univ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B) :
    condSubtypeMeasure μ B Set.univ = 1 := by
  rw [condSubtypeMeasure_apply hB Set.univ, Subtype.coe_image_univ]
  have hne0 : μ B ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hBpos
  have hnetop : μ B ≠ ⊤ := fun h ↦ by simp [measureReal_def, h] at hBpos
  exact ENNReal.inv_mul_cancel hne0 hnetop

/-- When `B` is measurable with `0 < μ.real B`, `condSubtypeMeasure μ B` is a probability
measure. -/
theorem isProbabilityMeasure_condSubtypeMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B) :
    IsProbabilityMeasure (condSubtypeMeasure μ B) :=
  ⟨condSubtypeMeasure_univ hB hBpos⟩

/-- Bochner integral against `condSubtypeMeasure μ B` equals `(μ.real B)⁻¹` times the set
integral over `B` with respect to `μ`. -/
theorem integral_condSubtypeMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Set Ω} (hB : MeasurableSet B) {f : Ω → ℝ} (_hf : IntegrableOn f B μ) :
    ∫ x : B, f x ∂(condSubtypeMeasure μ B) = (μ.real B)⁻¹ * ∫ ω in B, f ω ∂μ := by
  rw [condSubtypeMeasure_def, integral_subtype_comap hB f]
  have hres : (μ[|B]).restrict B = (μ B)⁻¹ • μ.restrict B := by
    rw [cond, Measure.restrict_smul, Measure.restrict_restrict hB, inter_self]
  rw [hres, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]

/-- Restriction to the subtype `B` preserves `MemLp` with respect to `condSubtypeMeasure μ B`. -/
theorem memLp_comp_coe_condSubtypeMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {p : ℝ≥0∞} {X : Ω → ℝ} (hX : MemLp X p μ) :
    MemLp (fun x : B ↦ X x) p (condSubtypeMeasure μ B) := by
  change MemLp (X ∘ Subtype.val) p (condSubtypeMeasure μ B)
  rw [← (MeasurableEmbedding.subtypeVal hB).memLp_map_measure_iff, condSubtypeMeasure_def,
    map_comap_subtypeVal hB]
  have hres : (μ[|B]).restrict B = (μ B)⁻¹ • μ.restrict B := by
    rw [cond, Measure.restrict_smul, Measure.restrict_restrict hB, inter_self]
  rw [hres]
  have hne0 : μ B ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hBpos
  exact (hX.restrict B).smul_measure (ENNReal.inv_ne_top.mpr hne0)

private lemma comap_subtype_sup_generateFrom_singleton {Ω : Type*} (m : MeasurableSpace Ω)
    (B : Set Ω) :
    (m ⊔ MeasurableSpace.generateFrom {B}).comap (Subtype.val : B → Ω) =
      m.comap (Subtype.val : B → Ω) := by
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_generateFrom, image_singleton]
  have hpre : (Subtype.val : B → Ω) ⁻¹' B = Set.univ := Subtype.coe_preimage_self B
  rw [hpre, MeasurableSpace.generateFrom_singleton_univ, sup_bot_eq]

/-- Conditional expectation of `X ∘ Subtype.val` under `condSubtypeMeasure μ B` given the trace
$\sigma$-algebra `m.comap Subtype.val` agrees almost everywhere on `B` with the restriction of
`μ[X | m ⊔ MeasurableSpace.generateFrom {B}]`. -/
theorem condExp_condSubtypeMeasure_ae_eq {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {B : Set Ω} (hB : MeasurableSet[m₀] B) (hBpos : 0 < μ.real B) {X : Ω → ℝ}
    (hX : Integrable X μ) :
    ∀ᵐ x : B ∂(@condSubtypeMeasure Ω m₀ μ B),
      ((@condSubtypeMeasure Ω m₀ μ B)[fun x : B ↦ X x | m.comap Subtype.val]) x =
        (μ[X | m ⊔ MeasurableSpace.generateFrom {B}]) x := by
  have hprob : IsProbabilityMeasure (@condSubtypeMeasure Ω m₀ μ B) :=
    @isProbabilityMeasure_condSubtypeMeasure Ω m₀ μ B hB hBpos
  have hm' : m.comap (Subtype.val : B → Ω) ≤ m₀.comap Subtype.val :=
    MeasurableSpace.comap_mono hm
  have hmSup : m ⊔ MeasurableSpace.generateFrom {B} ≤ m₀ := by
    refine sup_le hm (MeasurableSpace.generateFrom_le ?_)
    rintro t rfl
    exact hB
  have hXB_int : Integrable (fun x : B ↦ X x) (@condSubtypeMeasure Ω m₀ μ B) :=
    memLp_one_iff_integrable.1
      (@memLp_comp_coe_condSubtypeMeasure Ω m₀ μ B hB hBpos 1 X (memLp_one_iff_integrable.2 hX))
  have hY_int : Integrable
      (fun x : B ↦ (μ[X | m ⊔ MeasurableSpace.generateFrom {B}]) x)
      (@condSubtypeMeasure Ω m₀ μ B) :=
    memLp_one_iff_integrable.1
      (@memLp_comp_coe_condSubtypeMeasure Ω m₀ μ B hB hBpos 1
        (μ[X | m ⊔ MeasurableSpace.generateFrom {B}])
        (memLp_one_iff_integrable.2 (integrable_condExp (E := ℝ))))
  have hY_sm : StronglyMeasurable[m.comap Subtype.val]
      (fun x : B ↦ (μ[X | m ⊔ MeasurableSpace.generateFrom {B}]) x) := by
    have hsm_sup : StronglyMeasurable[m ⊔ MeasurableSpace.generateFrom {B}]
        (μ[X | m ⊔ MeasurableSpace.generateFrom {B}]) :=
      stronglyMeasurable_condExp (E := ℝ)
    have hcoe_meas : @Measurable B Ω (m.comap Subtype.val)
        (m ⊔ MeasurableSpace.generateFrom {B}) Subtype.val := by
      rw [← comap_subtype_sup_generateFrom_singleton m B]
      exact measurable_iff_comap_le.mpr le_rfl
    exact hsm_sup.comp_measurable hcoe_meas
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hXB_int
    (fun s _ _ ↦ hY_int.integrableOn) (fun s hs _ ↦ ?_) hY_sm.aestronglyMeasurable).symm
  obtain ⟨A, hA, rfl⟩ := hs
  have hset_int : ∀ (g : Ω → ℝ), Integrable g μ →
      ∫ x in (Subtype.val : B → Ω) ⁻¹' A, g x ∂(@condSubtypeMeasure Ω m₀ μ B) =
        (μ.real B)⁻¹ * ∫ ω in A ∩ B, g ω ∂μ := by
    intro g hg
    have hs_meas : @MeasurableSet B (m₀.comap Subtype.val) ((Subtype.val : B → Ω) ⁻¹' A) :=
      (@measurable_subtypeVal Ω m₀ (fun x ↦ x ∈ B)) (hm A hA)
    have hind_eq : ((Subtype.val : B → Ω) ⁻¹' A).indicator (fun x : B ↦ g x) =
        fun x : B ↦ (A.indicator g) x :=
      rfl
    rw [← integral_indicator hs_meas, hind_eq,
      @integral_condSubtypeMeasure Ω m₀ μ B hB (A.indicator g)
        (hg.indicator (hm A hA)).integrableOn,
      setIntegral_indicator (hm A hA), inter_comm B A]
  rw [hset_int (μ[X | m ⊔ MeasurableSpace.generateFrom {B}]) (integrable_condExp (E := ℝ)),
    hset_int X hX]
  have hAB_sup : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {B}] (A ∩ B) :=
    (le_sup_left (a := m) (b := MeasurableSpace.generateFrom {B}) A hA).inter
      (le_sup_right (a := m) (b := MeasurableSpace.generateFrom {B}) B
        (MeasurableSpace.measurableSet_generateFrom rfl))
  rw [setIntegral_condExp hmSup hX hAB_sup]

/-- Expected conditional variance on the trace-conditioned probability space
`condSubtypeMeasure μ B` equals `(μ.real B)⁻¹` times the set integral over `B` of the
squared residual with respect to `m ⊔ MeasurableSpace.generateFrom {B}`. -/
theorem integral_condVar_condSubtypeMeasure {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {B : Set Ω} (hB : MeasurableSet[m₀] B) (hBpos : 0 < μ.real B) {X : Ω → ℝ}
    (hX : MemLp X 2 μ) :
    ∫ x : B, (Var[fun x : B ↦ X x; @condSubtypeMeasure Ω m₀ μ B | m.comap Subtype.val]) x
        ∂(@condSubtypeMeasure Ω m₀ μ B) =
      (μ.real B)⁻¹ *
        ∫ ω in B, (X ω - (μ[X | m ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ := by
  have hprob : IsProbabilityMeasure (@condSubtypeMeasure Ω m₀ μ B) :=
    @isProbabilityMeasure_condSubtypeMeasure Ω m₀ μ B hB hBpos
  have hm' : m.comap (Subtype.val : B → Ω) ≤ m₀.comap Subtype.val :=
    MeasurableSpace.comap_mono hm
  have hXB : MemLp (fun x : B ↦ X x) 2 (@condSubtypeMeasure Ω m₀ μ B) :=
    @memLp_comp_coe_condSubtypeMeasure Ω m₀ μ B hB hBpos 2 X hX
  rw [integral_condVar_eq_integral_sq_sub hm' hXB]
  have hae : (fun x : B ↦
      (X x - ((@condSubtypeMeasure Ω m₀ μ B)[fun y : B ↦ X y | m.comap Subtype.val]) x) ^ 2)
        =ᵐ[@condSubtypeMeasure Ω m₀ μ B]
      fun x : B ↦ (X x - (μ[X | m ⊔ MeasurableSpace.generateFrom {B}]) x) ^ 2 := by
    filter_upwards [condExp_condSubtypeMeasure_ae_eq hm hB hBpos (hX.integrable one_le_two)]
      with x hx
    rw [hx]
  rw [integral_congr_ae hae]
  have hsq_int : Integrable
      (fun ω ↦ (X ω - (μ[X | m ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2) μ :=
    (hX.sub (hX.condExp (m := m ⊔ MeasurableSpace.generateFrom {B}) one_le_two)).integrable_sq
  exact @integral_condSubtypeMeasure Ω m₀ μ B hB _ hsq_int.integrableOn

end CondSubtypeMeasure

/-! ### Concrete Three-Point Benchmark Witness -/

section FinThreeBenchmark

/-- Non-uniform probability measure on `Fin 3` with weights `(1/2, 1/4, 1/4)`. -/
noncomputable def finThreeBenchMeasure : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
    (1 / 4 : ℝ≥0∞) • Measure.dirac 2

/-- Test random variable `X(i) = i` on `Fin 3`. -/
def finThreeBenchVar : Fin 3 → ℝ := fun i ↦ (i : ℝ)

/-- Conditioning event `B = {1, 2}` on `Fin 3`. -/
def finThreeBenchEvent : Set (Fin 3) := {1, 2}

private lemma ennreal_inv_four_add_inv_four : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (by norm_num) (by norm_num), ← div_eq_mul_inv, ENNReal.add_halves]

private lemma isProbabilityMeasure_finThreeBenchMeasure :
    IsProbabilityMeasure finThreeBenchMeasure := by
  refine ⟨?_⟩
  simp only [finThreeBenchMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
  rw [add_assoc, ennreal_inv_four_add_inv_four, ENNReal.inv_two_add_inv_two]

private lemma memLp_finThreeBench (f : Fin 3 → ℝ) : MemLp f 2 finThreeBenchMeasure := by
  have hprob := isProbabilityMeasure_finThreeBenchMeasure
  refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable)
    (|f 0| + |f 1| + |f 2|) (Eventually.of_forall fun i ↦ ?_)
  fin_cases i
  · change |f 0| ≤ |f 0| + |f 1| + |f 2|
    linarith [abs_nonneg (f 1), abs_nonneg (f 2)]
  · change |f 1| ≤ |f 0| + |f 1| + |f 2|
    linarith [abs_nonneg (f 0), abs_nonneg (f 2)]
  · change |f 2| ≤ |f 0| + |f 1| + |f 2|
    linarith [abs_nonneg (f 0), abs_nonneg (f 1)]

private lemma integral_finThreeBench (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂finThreeBenchMeasure =
      (1 / 2 : ℝ) * f 0 + (1 / 4 : ℝ) * f 1 + (1 / 4 : ℝ) * f 2 := by
  have hf0 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 3)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hf1 : Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac (1 : Fin 3)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hf2 : Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac (2 : Fin 3)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  rw [finThreeBenchMeasure, integral_add_measure (hf0.add_measure hf1) hf2,
    integral_add_measure hf0 hf1, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  norm_num

private lemma finThreeBench_condExp_event_ae_eq :
    finThreeBenchMeasure[finThreeBenchVar |
        MeasurableSpace.generateFrom {finThreeBenchEvent}]
      =ᵐ[finThreeBenchMeasure]
    finThreeBenchEvent.indicator (fun _ ↦ (3 / 2 : ℝ)) := by
  have hprob := isProbabilityMeasure_finThreeBenchMeasure
  set g : Fin 3 → ℝ := finThreeBenchEvent.indicator (fun _ ↦ (3 / 2 : ℝ))
  have hm : MeasurableSpace.generateFrom {finThreeBenchEvent} ≤ (⊤ : MeasurableSpace (Fin 3)) :=
    le_top
  have hXint : Integrable finThreeBenchVar finThreeBenchMeasure :=
    (memLp_finThreeBench finThreeBenchVar).integrable one_le_two
  have hgint : Integrable g finThreeBenchMeasure :=
    (memLp_finThreeBench g).integrable one_le_two
  have hgsm : StronglyMeasurable[MeasurableSpace.generateFrom {finThreeBenchEvent}] g :=
    stronglyMeasurable_const.indicator (MeasurableSpace.measurableSet_generateFrom rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hXint
    (fun s _ _ ↦ hgint.integrableOn) (fun s hs _ ↦ ?_) hgsm.aestronglyMeasurable).symm
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ ∫ ω in s, g ω ∂finThreeBenchMeasure =
      ∫ ω in s, finThreeBenchVar ω ∂finThreeBenchMeasure)
    rfl (IsPiSystem.singleton finThreeBenchEvent) ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro t ht
    rw [mem_singleton_iff] at ht
    subst ht
    have hBm : MeasurableSet finThreeBenchEvent :=
      (Set.toFinite finThreeBenchEvent).measurableSet
    dsimp only [g, finThreeBenchVar]
    rw [← integral_indicator hBm, ← integral_indicator hBm]
    simp only [integral_finThreeBench, finThreeBenchEvent]
    norm_num
  · rintro t htm ht_ind
    have ht0 : MeasurableSet t := hm t htm
    have hadd_g := integral_add_compl₀ ht0.nullMeasurableSet hgint
    have hadd_X := integral_add_compl₀ ht0.nullMeasurableSet hXint
    have htot : ∫ ω, g ω ∂finThreeBenchMeasure =
        ∫ ω, finThreeBenchVar ω ∂finThreeBenchMeasure := by
      simp only [integral_finThreeBench, finThreeBenchEvent, finThreeBenchVar, g]
      norm_num
    linarith
  · rintro f hdisj hfm hf_ind
    have h1 := hasSum_integral_iUnion (fun i ↦ hm _ (hfm i)) hdisj hgint.integrableOn
    have h2 := hasSum_integral_iUnion (fun i ↦ hm _ (hfm i)) hdisj hXint.integrableOn
    exact h1.unique ((funext hf_ind : (fun i ↦ ∫ ω in f i, g ω ∂finThreeBenchMeasure) =
      fun i ↦ ∫ ω in f i, finThreeBenchVar ω ∂finThreeBenchMeasure) ▸ h2)

/-- Exact conditional variance evaluations on the `Fin 3` benchmark distribution `(1/2, 1/4, 1/4)`:
`11/16` given `⊥`, `1/8` given `σ({1, 2})`, and `1/4` on the trace-conditioned space `{1, 2}`. -/
theorem finThreeBench_exact_values :
    (∫ ω, (Var[finThreeBenchVar; finThreeBenchMeasure | ⊥]) ω ∂finThreeBenchMeasure = 11 / 16) ∧
    (∫ ω, (Var[finThreeBenchVar; finThreeBenchMeasure |
        MeasurableSpace.generateFrom {finThreeBenchEvent}]) ω ∂finThreeBenchMeasure = 1 / 8) ∧
    (∫ x : finThreeBenchEvent,
        (Var[fun x : finThreeBenchEvent ↦ finThreeBenchVar x;
          condSubtypeMeasure finThreeBenchMeasure finThreeBenchEvent |
          (⊥ : MeasurableSpace (Fin 3)).comap Subtype.val]) x
        ∂(condSubtypeMeasure finThreeBenchMeasure finThreeBenchEvent) = 1 / 4) := by
  have hprob := isProbabilityMeasure_finThreeBenchMeasure
  have hX2 : MemLp finThreeBenchVar 2 finThreeBenchMeasure := memLp_finThreeBench finThreeBenchVar
  have hbot :
      ∫ ω, (Var[finThreeBenchVar; finThreeBenchMeasure | ⊥]) ω ∂finThreeBenchMeasure =
        11 / 16 := by
    rw [integral_condVar_eq_integral_sq_sub bot_le hX2, condExp_bot]
    simp only [integral_finThreeBench, finThreeBenchVar]
    norm_num
  have hevent :
      ∫ ω, (Var[finThreeBenchVar; finThreeBenchMeasure |
          MeasurableSpace.generateFrom {finThreeBenchEvent}]) ω ∂finThreeBenchMeasure = 1 / 8 := by
    rw [integral_condVar_eq_integral_sq_sub le_top hX2]
    have hae : (fun ω ↦ (finThreeBenchVar ω -
        (finThreeBenchMeasure[finThreeBenchVar |
          MeasurableSpace.generateFrom {finThreeBenchEvent}]) ω) ^ 2)
          =ᵐ[finThreeBenchMeasure]
        fun ω ↦ (finThreeBenchVar ω -
          finThreeBenchEvent.indicator (fun _ ↦ (3 / 2 : ℝ)) ω) ^ 2 := by
      filter_upwards [finThreeBench_condExp_event_ae_eq] with ω hω
      rw [hω]
    rw [integral_congr_ae hae]
    simp only [integral_finThreeBench, finThreeBenchEvent, finThreeBenchVar]
    norm_num
  have hBmeas : MeasurableSet finThreeBenchEvent :=
    (Set.toFinite finThreeBenchEvent).measurableSet
  have hBreal : finThreeBenchMeasure.real finThreeBenchEvent = 1 / 2 := by
    rw [measureReal_def]
    have hval : finThreeBenchMeasure finThreeBenchEvent = 1 / 2 := by
      simp only [finThreeBenchMeasure, finThreeBenchEvent, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply, one_div]
      norm_num
      exact ennreal_inv_four_add_inv_four
    rw [hval]
    norm_num
  have hBpos : 0 < finThreeBenchMeasure.real finThreeBenchEvent := by
    rw [hBreal]
    norm_num
  have hsub :
      ∫ x : finThreeBenchEvent,
          (Var[fun x : finThreeBenchEvent ↦ finThreeBenchVar x;
            condSubtypeMeasure finThreeBenchMeasure finThreeBenchEvent |
            (⊥ : MeasurableSpace (Fin 3)).comap Subtype.val]) x
          ∂(condSubtypeMeasure finThreeBenchMeasure finThreeBenchEvent) = 1 / 4 := by
    rw [integral_condVar_condSubtypeMeasure (m := (⊥ : MeasurableSpace (Fin 3)))
      bot_le hBmeas hBpos hX2, bot_sup_eq, hBreal, ← integral_indicator hBmeas]
    have hae : (fun ω ↦ finThreeBenchEvent.indicator (fun ω ↦ (finThreeBenchVar ω -
        (finThreeBenchMeasure[finThreeBenchVar |
          MeasurableSpace.generateFrom {finThreeBenchEvent}]) ω) ^ 2) ω)
          =ᵐ[finThreeBenchMeasure]
        fun ω ↦ finThreeBenchEvent.indicator (fun ω ↦ (finThreeBenchVar ω -
          finThreeBenchEvent.indicator (fun _ ↦ (3 / 2 : ℝ)) ω) ^ 2) ω := by
      filter_upwards [finThreeBench_condExp_event_ae_eq] with ω hω
      by_cases hmem : ω ∈ finThreeBenchEvent
      · simp only [Set.indicator_of_mem hmem, hω]
      · simp only [Set.indicator_of_notMem hmem]
    rw [integral_congr_ae hae]
    simp only [integral_finThreeBench, finThreeBenchEvent, finThreeBenchVar]
    norm_num
  exact ⟨hbot, hevent, hsub⟩

/-- Concrete `Fin 3` benchmark verifying `integral_condVar_mono`,
`condVar_eq_condVar_of_add_stronglyMeasurable`, and `condExp_condSubtypeMeasure_ae_eq`
on the non-uniform distribution `(1/2, 1/4, 1/4)`. -/
theorem finThreeBench_witness :
    let Z : Fin 3 → ℝ := ![5, 1, 0]
    (∫ ω, (Var[finThreeBenchVar; finThreeBenchMeasure |
        MeasurableSpace.generateFrom {finThreeBenchEvent}]) ω ∂finThreeBenchMeasure ≤
      ∫ ω, (Var[finThreeBenchVar; finThreeBenchMeasure | ⊥]) ω ∂finThreeBenchMeasure) ∧
    (Var[finThreeBenchVar; finThreeBenchMeasure |
        MeasurableSpace.generateFrom {finThreeBenchEvent}] =ᵐ[finThreeBenchMeasure]
      Var[Z; finThreeBenchMeasure |
        MeasurableSpace.generateFrom {finThreeBenchEvent}]) ∧
    (∀ᵐ x : finThreeBenchEvent ∂(condSubtypeMeasure finThreeBenchMeasure finThreeBenchEvent),
      ((condSubtypeMeasure finThreeBenchMeasure finThreeBenchEvent)[
        fun x : finThreeBenchEvent ↦ finThreeBenchVar x |
        (⊥ : MeasurableSpace (Fin 3)).comap Subtype.val]) x =
      (finThreeBenchMeasure[finThreeBenchVar |
        (⊥ : MeasurableSpace (Fin 3)) ⊔
          MeasurableSpace.generateFrom {finThreeBenchEvent}]) x) := by
  have hprob := isProbabilityMeasure_finThreeBenchMeasure
  let Z : Fin 3 → ℝ := ![5, 1, 0]
  have hm : MeasurableSpace.generateFrom {finThreeBenchEvent} ≤ (⊤ : MeasurableSpace (Fin 3)) :=
    le_top
  have hX2 : MemLp finThreeBenchVar 2 finThreeBenchMeasure := memLp_finThreeBench finThreeBenchVar
  have hZ2 : MemLp Z 2 finThreeBenchMeasure := memLp_finThreeBench Z
  have hmono :
      ∫ ω, (Var[finThreeBenchVar; finThreeBenchMeasure |
          MeasurableSpace.generateFrom {finThreeBenchEvent}]) ω ∂finThreeBenchMeasure ≤
        ∫ ω, (Var[finThreeBenchVar; finThreeBenchMeasure | ⊥]) ω ∂finThreeBenchMeasure :=
    integral_condVar_mono (m₁ := ⊥) (m₂ := MeasurableSpace.generateFrom {finThreeBenchEvent})
      bot_le hm hX2
  have hYZ_sm : StronglyMeasurable[MeasurableSpace.generateFrom {finThreeBenchEvent}]
      (finThreeBenchVar + Z) := by
    have heq : finThreeBenchVar + Z =
        finThreeBenchEvent.indicator (fun _ ↦ (2 : ℝ)) +
          ({0} : Set (Fin 3)).indicator (fun _ ↦ (5 : ℝ)) := by
      ext i
      fin_cases i <;> simp [finThreeBenchVar, Z, finThreeBenchEvent]; norm_num
    rw [heq]
    have hBm : MeasurableSet[MeasurableSpace.generateFrom {finThreeBenchEvent}]
        finThreeBenchEvent :=
      MeasurableSpace.measurableSet_generateFrom rfl
    have h0m : MeasurableSet[MeasurableSpace.generateFrom {finThreeBenchEvent}]
        ({0} : Set (Fin 3)) := by
      have hcompl : ({0} : Set (Fin 3)) = finThreeBenchEventᶜ := by
        ext i
        fin_cases i <;> simp [finThreeBenchEvent]
      rw [hcompl]
      exact hBm.compl
    exact (stronglyMeasurable_const.indicator hBm).add (stronglyMeasurable_const.indicator h0m)
  have hrefl :
      Var[finThreeBenchVar; finThreeBenchMeasure |
          MeasurableSpace.generateFrom {finThreeBenchEvent}]
        =ᵐ[finThreeBenchMeasure]
      Var[Z; finThreeBenchMeasure | MeasurableSpace.generateFrom {finThreeBenchEvent}] :=
    condVar_eq_condVar_of_add_stronglyMeasurable hm
      (hX2.integrable one_le_two) (hZ2.integrable one_le_two) hYZ_sm
  have hBmeas : MeasurableSet finThreeBenchEvent :=
    (Set.toFinite finThreeBenchEvent).measurableSet
  have hBpos : 0 < finThreeBenchMeasure.real finThreeBenchEvent := by
    rw [measureReal_def]
    have hval : finThreeBenchMeasure finThreeBenchEvent = 1 / 2 := by
      simp only [finThreeBenchMeasure, finThreeBenchEvent, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply, one_div]
      norm_num
      exact ennreal_inv_four_add_inv_four
    rw [hval]
    norm_num
  have hsub := condExp_condSubtypeMeasure_ae_eq (m := (⊥ : MeasurableSpace (Fin 3)))
    bot_le hBmeas hBpos (hX2.integrable one_le_two)
  exact ⟨hmono, hrefl, hsub⟩

end FinThreeBenchmark

end ProbabilityTheory
