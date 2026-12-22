/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Exponential-Quadratic-Linear Tilts and Moment Integrability

This module develops multivariate exponential-quadratic-linear tilts of Borel measures on real
inner product spaces $E$, governed by potentials $\psi_{v, s}(x) = \langle v, x \rangle -
\frac{s}{2}\|x\|^2$ for $v \in E$ and $s \in \mathbb{R}$. It proves uniform moment control and
integrability when $s > 0$, Lebesgue density formulas under `withDensity`, composition closure
`(P_{v₁, s₁})_{v₂, s₂} = P_{v₁ + v₂, s₁ + s₂}`, and normalization/expectation identities.

## Main declarations

- `PaperLib.ProbabilityTheory.expQuadLinearWeight`: potential $x \mapsto \langle v, x \rangle -
  \frac{s}{2}\|x\|^2$.
- `PaperLib.ProbabilityTheory.expQuadPartition`: normalizing integral
  $\int_E \exp(\langle v, x \rangle - \frac{s}{2}\|x\|^2)\,\mathrm{d}P(x)$.
- `PaperLib.ProbabilityTheory.expQuadLinearTilt`: normalized measure `P.tilted (expQuadLinearWeight
  v s)`.
- `PaperLib.ProbabilityTheory.integrable_norm_pow_mul_expQuadLinearWeight`: for any finite Borel
  measure $P$ and $s > 0$, $x \mapsto \|x\|^k \exp(\psi_{v, s}(x))$ is uniformly bounded and
  $P$-integrable for every $k \in \mathbb{N}$.
- `PaperLib.ProbabilityTheory.isProbabilityMeasure_expQuadLinearTilt`,
  `PaperLib.ProbabilityTheory.integrable_norm_pow_expQuadLinearTilt`,
`PaperLib.ProbabilityTheory.integrable_id_expQuadLinearTilt`: probability normalization and
all-order norm and identity integrability under $P_{v, s}$ for $s > 0$.
- `PaperLib.ProbabilityTheory.expQuadLinearTilt_withDensity_ofReal`,
  `PaperLib.ProbabilityTheory.integral_expQuadLinearTilt_withDensity_ofReal`: Lebesgue density
  representation for $P = \mu.\mathrm{withDensity}(\mathrm{ENNReal.ofReal} \circ p)$.
- `PaperLib.ProbabilityTheory.expQuadLinearTilt_tilted_eq`,
  `PaperLib.ProbabilityTheory.expQuadLinearTilt_tilted_eq_of_pos`: tilt semigroup closure.

## References

* Curtis McDonald, *Technical Note on Relating Scores of Tilted Distributions*, arXiv:2604.27196
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section WeightDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Potential function $x \mapsto \langle v, x \rangle - \frac{s}{2}\|x\|^2$ for an
exponential-quadratic-linear tilt on a real inner product space `E`. -/
def expQuadLinearWeight (v : E) (s : ℝ) (x : E) : ℝ :=
  ⟪v, x⟫ - (s / 2) * ‖x‖ ^ 2

/-- Defining formula for `PaperLib.ProbabilityTheory.expQuadLinearWeight`. -/
theorem expQuadLinearWeight_def (v : E) (s : ℝ) (x : E) :
    expQuadLinearWeight v s x = ⟪v, x⟫ - (s / 2) * ‖x‖ ^ 2 := by rfl

/-- Evaluating `PaperLib.ProbabilityTheory.expQuadLinearWeight` at zero parameters vanishes
identically. -/
@[simp]
theorem expQuadLinearWeight_zero_zero (x : E) :
    expQuadLinearWeight (0 : E) 0 x = 0 := by
  simp [expQuadLinearWeight]

/-- Pointwise additivity of `PaperLib.ProbabilityTheory.expQuadLinearWeight` in `(v, s)`. -/
@[simp]
theorem expQuadLinearWeight_add (v₁ v₂ : E) (s₁ s₂ : ℝ) (x : E) :
    expQuadLinearWeight v₁ s₁ x + expQuadLinearWeight v₂ s₂ x =
      expQuadLinearWeight (v₁ + v₂) (s₁ + s₂) x := by
  simp only [expQuadLinearWeight, inner_add_left]
  ring

/-- Continuity of `PaperLib.ProbabilityTheory.expQuadLinearWeight v s` in the spatial argument. -/
@[fun_prop]
theorem continuous_expQuadLinearWeight (v : E) (s : ℝ) : Continuous (expQuadLinearWeight v s) := by
  unfold expQuadLinearWeight
  fun_prop

private lemma expQuadLinearWeight_le_quad (v : E) {s : ℝ} (hs : 0 < s) (x : E) :
    expQuadLinearWeight v s x ≤ ‖v‖ ^ 2 / s - (s / 4) * ‖x‖ ^ 2 := by
  rw [expQuadLinearWeight_def]
  have hcs : ⟪v, x⟫ ≤ ‖v‖ * ‖x‖ := real_inner_le_norm v x
  have hsq : 0 ≤ (s * ‖x‖ - 2 * ‖v‖) ^ 2 := sq_nonneg _
  have hquad : ‖v‖ * ‖x‖ ≤ (s / 4) * ‖x‖ ^ 2 + ‖v‖ ^ 2 / s := by
    rw [← sub_nonneg]
    have hid : (s / 4) * ‖x‖ ^ 2 + ‖v‖ ^ 2 / s - ‖v‖ * ‖x‖ =
        (s * ‖x‖ - 2 * ‖v‖) ^ 2 / (4 * s) := by
      field_simp [hs.ne']
      ring
    rw [hid]
    exact div_nonneg hsq (by positivity)
  linarith

/-- Uniform pointwise polynomial-Gaussian upper bound for $s > 0$: for every $k \in \mathbb{N}$
and $x \in E$,
$\|x\|^k \exp(\langle v, x \rangle - \frac{s}{2}\|x\|^2) \le
\exp(\|v\|^2 / s)(1 + k! / (s / 4)^k)$. -/
theorem norm_pow_mul_expQuadLinearWeight_le (v : E) {s : ℝ} (hs : 0 < s) (k : ℕ) (x : E) :
    ‖x‖ ^ k * exp (expQuadLinearWeight v s x) ≤
      exp (‖v‖ ^ 2 / s) * (1 + (k.factorial : ℝ) / (s / 4) ^ k) := by
  have hpow1 : ‖x‖ ^ k ≤ 1 + (‖x‖ ^ 2) ^ k := by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · linarith [pow_le_one₀ (n := k) (norm_nonneg x) hx, pow_nonneg (sq_nonneg ‖x‖) k]
    · have hx2 : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
      linarith [pow_le_pow_left₀ (norm_nonneg x) hx2 k]
  have hpow2 : (‖x‖ ^ 2) ^ k ≤ (k.factorial : ℝ) / (s / 4) ^ k * exp ((s / 4) * ‖x‖ ^ 2) := by
    have hfac := Real.pow_div_factorial_le_exp ((s / 4) * ‖x‖ ^ 2) (by positivity) k
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at hfac
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hexp1 : (1 : ℝ) ≤ exp ((s / 4) * ‖x‖ ^ 2) := Real.one_le_exp (by positivity)
  have hcomb : ‖x‖ ^ k ≤
      (1 + (k.factorial : ℝ) / (s / 4) ^ k) * exp ((s / 4) * ‖x‖ ^ 2) := by
    calc ‖x‖ ^ k ≤ 1 + (‖x‖ ^ 2) ^ k := hpow1
      _ ≤ exp ((s / 4) * ‖x‖ ^ 2) +
            (k.factorial : ℝ) / (s / 4) ^ k * exp ((s / 4) * ‖x‖ ^ 2) := add_le_add hexp1 hpow2
      _ = (1 + (k.factorial : ℝ) / (s / 4) ^ k) * exp ((s / 4) * ‖x‖ ^ 2) := by ring
  have hw := exp_le_exp.mpr (expQuadLinearWeight_le_quad v hs x)
  calc ‖x‖ ^ k * exp (expQuadLinearWeight v s x)
      ≤ ((1 + (k.factorial : ℝ) / (s / 4) ^ k) * exp ((s / 4) * ‖x‖ ^ 2)) *
          exp (‖v‖ ^ 2 / s - (s / 4) * ‖x‖ ^ 2) :=
        mul_le_mul hcomb hw (exp_pos _).le (by positivity)
    _ = exp (‖v‖ ^ 2 / s) * (1 + (k.factorial : ℝ) / (s / 4) ^ k) := by
        rw [mul_assoc, ← exp_add, add_sub_cancel, mul_comm]

end WeightDefs

section TiltDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Normalizing partition integral
$\int_E \exp(\langle v, x \rangle - \frac{s}{2}\|x\|^2)\,\mathrm{d}P(x)$ of `P` under `(v, s)`. -/
def expQuadPartition (P : Measure E) (v : E) (s : ℝ) : ℝ :=
  ∫ x, exp (expQuadLinearWeight v s x) ∂P

/-- Defining formula for `PaperLib.ProbabilityTheory.expQuadPartition`. -/
theorem expQuadPartition_def (P : Measure E) (v : E) (s : ℝ) :
    expQuadPartition P v s = ∫ x, exp (expQuadLinearWeight v s x) ∂P := by rfl

/-- The partition function vanishes under the zero measure. -/
@[simp]
theorem expQuadPartition_zero_measure (v : E) (s : ℝ) :
    expQuadPartition (0 : Measure E) v s = 0 := by
  simp [expQuadPartition]

/-- For a probability measure, the partition integral at zero parameters equals `1`. -/
@[simp]
theorem expQuadPartition_zero_zero (P : Measure E) [IsProbabilityMeasure P] :
    expQuadPartition P 0 0 = 1 := by
  simp [expQuadPartition]

/-- Normalized exponential-quadratic-linear tilt
$P_{v, s} \coloneqq P.\mathrm{tilted}(x \mapsto \langle v, x \rangle - \frac{s}{2}\|x\|^2)$. -/
def expQuadLinearTilt (P : Measure E) (v : E) (s : ℝ) : Measure E :=
  P.tilted (expQuadLinearWeight v s)

/-- Defining formula for `PaperLib.ProbabilityTheory.expQuadLinearTilt`. -/
theorem expQuadLinearTilt_def (P : Measure E) (v : E) (s : ℝ) :
    expQuadLinearTilt P v s = P.tilted (expQuadLinearWeight v s) := by rfl

/-- Tilting the zero measure gives the zero measure. -/
@[simp]
theorem expQuadLinearTilt_zero_measure (v : E) (s : ℝ) :
    expQuadLinearTilt (0 : Measure E) v s = 0 := by
  simp [expQuadLinearTilt]

/-- Tilting a probability measure by zero parameters leaves it unchanged. -/
@[simp]
theorem expQuadLinearTilt_zero_zero (P : Measure E) [IsProbabilityMeasure P] :
    expQuadLinearTilt P 0 0 = P := by
  rw [expQuadLinearTilt_def, tilted_congr (ae_of_all P expQuadLinearWeight_zero_zero)]
  simp

/-- Whenever `exp ∘ expQuadLinearWeight v s` is `P`-integrable and `P ≠ 0`,
`expQuadPartition P v s` is strictly positive. -/
theorem expQuadPartition_pos_of_integrable (P : Measure E) [NeZero P] {v : E} {s : ℝ}
    (hint : Integrable (fun x ↦ exp (expQuadLinearWeight v s x)) P) :
    0 < expQuadPartition P v s :=
  MeasureTheory.integral_exp_pos hint

/-- Whenever `exp ∘ expQuadLinearWeight v s` is `P`-integrable and `P ≠ 0`,
`expQuadLinearTilt P v s` is a probability measure. -/
theorem isProbabilityMeasure_expQuadLinearTilt_of_integrable (P : Measure E) [NeZero P]
    {v : E} {s : ℝ} (hint : Integrable (fun x ↦ exp (expQuadLinearWeight v s x)) P) :
    IsProbabilityMeasure (expQuadLinearTilt P v s) :=
  isProbabilityMeasure_tilted hint

/-- Integration against `expQuadLinearTilt P v s` expressed as a normalized ratio against `P`. -/
theorem integral_expQuadLinearTilt_eq_div {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Measure E) (v : E) (s : ℝ) (g : E → F) :
    ∫ x, g x ∂(expQuadLinearTilt P v s) =
      (expQuadPartition P v s)⁻¹ • ∫ x, exp (expQuadLinearWeight v s x) • g x ∂P := by
  rw [expQuadLinearTilt_def, integral_tilted, expQuadPartition_def]
  have hfun : (fun x ↦ (exp (expQuadLinearWeight v s x) /
      ∫ y, exp (expQuadLinearWeight v s y) ∂P) • g x) =
      fun x ↦ (∫ y, exp (expQuadLinearWeight v s y) ∂P)⁻¹ •
        (exp (expQuadLinearWeight v s x) • g x) := by
    ext x
    rw [div_eq_inv_mul, smul_smul]
  rw [hfun, integral_smul]

/-- Tilt semigroup closure for `expQuadLinearTilt`: tilting twice adds parameters `(v, s)`. -/
theorem expQuadLinearTilt_tilted_eq (P : Measure E) {v₁ v₂ : E} {s₁ s₂ : ℝ}
    (hint : Integrable (fun x ↦ exp (expQuadLinearWeight v₁ s₁ x)) P) :
    (expQuadLinearTilt P v₁ s₁).tilted (expQuadLinearWeight v₂ s₂) =
      expQuadLinearTilt P (v₁ + v₂) (s₁ + s₂) := by
  rw [expQuadLinearTilt_def, expQuadLinearTilt_def, tilted_tilted hint]
  refine tilted_congr (ae_of_all P fun x ↦ ?_)
  exact expQuadLinearWeight_add v₁ v₂ s₁ s₂ x

end TiltDefs

section PositiveQuadraticTilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Measurability of `PaperLib.ProbabilityTheory.expQuadLinearWeight v s` on any Borel-open space.
-/
@[fun_prop]
theorem measurable_expQuadLinearWeight (v : E) (s : ℝ) : Measurable (expQuadLinearWeight v s) :=
  (continuous_expQuadLinearWeight v s).measurable

/-- For every finite measure `P` on `E` and `s > 0`, `x ↦ ‖x‖ ^ k * exp (expQuadLinearWeight v s x)`
is `P`-integrable for all `k : ℕ`. -/
theorem integrable_norm_pow_mul_expQuadLinearWeight (P : Measure E) [IsFiniteMeasure P]
    (v : E) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k * exp (expQuadLinearWeight v s x)) P := by
  let C : ℝ := exp (‖v‖ ^ 2 / s) * (1 + (k.factorial : ℝ) / (s / 4) ^ k)
  have hm : Continuous (fun x : E ↦ ‖x‖ ^ k * exp (expQuadLinearWeight v s x)) :=
    (continuous_norm.pow k).mul (continuous_exp.comp (continuous_expQuadLinearWeight v s))
  refine (integrable_const C).mono' hm.measurable.aestronglyMeasurable (ae_of_all P fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (exp_pos _).le)]
  exact norm_pow_mul_expQuadLinearWeight_le v hs k x

/-- For every finite measure `P` on `E` and `s > 0`, `x ↦ exp (expQuadLinearWeight v s x)` is
`P`-integrable. -/
theorem integrable_expQuadLinearWeight (P : Measure E) [IsFiniteMeasure P]
    (v : E) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x ↦ exp (expQuadLinearWeight v s x)) P := by
  simpa only [pow_zero, one_mul] using integrable_norm_pow_mul_expQuadLinearWeight P v hs 0

/-- For every `NeZero` finite measure `P` on `E` and `s > 0`, `expQuadPartition P v s > 0`. -/
theorem expQuadPartition_pos (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    (v : E) {s : ℝ} (hs : 0 < s) :
    0 < expQuadPartition P v s :=
  expQuadPartition_pos_of_integrable P (integrable_expQuadLinearWeight P v hs)

/-- For any `NeZero` finite measure `P` and `s > 0`, `expQuadLinearTilt P v s` is a probability
measure. -/
theorem isProbabilityMeasure_expQuadLinearTilt (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    (v : E) {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (expQuadLinearTilt P v s) :=
  isProbabilityMeasure_tilted (integrable_expQuadLinearWeight P v hs)

/-- Under a negative-quadratic tilt ($s > 0$) of a finite measure `P`, `x ↦ ‖x‖ ^ k` is integrable
for every $k \in \mathbb{N}$. -/
theorem integrable_norm_pow_expQuadLinearTilt (P : Measure E) [IsFiniteMeasure P]
    (v : E) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k) (expQuadLinearTilt P v s) := by
  rw [expQuadLinearTilt_def, integrable_tilted_iff (integrable_expQuadLinearWeight P v hs)]
  exact (integrable_norm_pow_mul_expQuadLinearWeight P v hs k).congr
    (ae_of_all P fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- Under a negative-quadratic tilt ($s > 0$) of a finite measure `P` on a second-countable space
`E`, the identity map `id` is Bochner integrable. -/
theorem integrable_id_expQuadLinearTilt [SecondCountableTopology E] (P : Measure E)
    [IsFiniteMeasure P] (v : E) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : E ↦ x) (expQuadLinearTilt P v s) := by
  refine (integrable_norm_pow_expQuadLinearTilt P v hs 1).mono'
    measurable_id.aestronglyMeasurable ?_
  filter_upwards with x
  simp

/-- For a measure `P = μ.withDensity (ENNReal.ofReal ∘ p)` with nonnegative measurable density `p`,
the tilted measure `expQuadLinearTilt P v s` has density proportional to `p(x) exp (ψ_{v,s}(x))`.
-/
theorem expQuadLinearTilt_withDensity_ofReal {μ : Measure E} {p : E → ℝ}
    (hp_meas : AEMeasurable p μ) (hp_nn : 0 ≤ᵐ[μ] p) (v : E) (s : ℝ) :
    expQuadLinearTilt (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) v s =
      μ.withDensity fun x ↦
        ENNReal.ofReal (p x * exp (expQuadLinearWeight v s x) /
          ∫ y, p y * exp (expQuadLinearWeight v s y) ∂μ) := by
  rw [expQuadLinearTilt_def,
    TauCeti.tilted_withDensity hp_meas.ennreal_ofReal
      (measurable_expQuadLinearWeight v s).aemeasurable,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hp_meas hp_nn]
  refine withDensity_congr_ae ?_
  filter_upwards [hp_nn] with x hx
  simp only [smul_eq_mul]
  rw [← ENNReal.ofReal_mul hx, mul_div_assoc']

/-- Expectation under `expQuadLinearTilt (μ.withDensity (ENNReal.ofReal ∘ p)) v s` written directly
as the `μ`-integral against the explicit normalized density. -/
theorem integral_expQuadLinearTilt_withDensity_ofReal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} {p : E → ℝ} (hp_meas : AEMeasurable p μ)
    (hp_nn : 0 ≤ᵐ[μ] p) (v : E) (s : ℝ) (g : E → F) :
    ∫ x, g x ∂(expQuadLinearTilt (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) v s) =
      ∫ x, (p x * exp (expQuadLinearWeight v s x) /
          ∫ y, p y * exp (expQuadLinearWeight v s y) ∂μ) • g x ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ p x * exp (expQuadLinearWeight v s x) /
      ∫ y, p y * exp (expQuadLinearWeight v s y) ∂μ := by
    have hden : 0 ≤ ∫ y, p y * exp (expQuadLinearWeight v s y) ∂μ :=
      integral_nonneg_of_ae (hp_nn.mono fun y hy ↦ mul_nonneg hy (exp_pos _).le)
    exact hp_nn.mono fun x hx ↦ div_nonneg (mul_nonneg hx (exp_pos _).le) hden
  have hmeas : AEMeasurable (fun x ↦ p x * exp (expQuadLinearWeight v s x) /
      ∫ y, p y * exp (expQuadLinearWeight v s y) ∂μ) μ :=
    (hp_meas.mul (continuous_exp.comp
      (continuous_expQuadLinearWeight v s)).measurable.aemeasurable).div_const _
  rw [expQuadLinearTilt_withDensity_ofReal hp_meas hp_nn v s,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hmeas hnn]

/-- Tilt semigroup closure specialized to any finite measure `P` with strictly positive first
quadratic tilt parameter `0 < s₁`. -/
theorem expQuadLinearTilt_tilted_eq_of_pos (P : Measure E) [IsFiniteMeasure P]
    (v₁ v₂ : E) {s₁ : ℝ} (hs₁ : 0 < s₁) (s₂ : ℝ) :
    (expQuadLinearTilt P v₁ s₁).tilted (expQuadLinearWeight v₂ s₂) =
      expQuadLinearTilt P (v₁ + v₂) (s₁ + s₂) :=
  expQuadLinearTilt_tilted_eq P (integrable_expQuadLinearWeight P v₁ hs₁)

end PositiveQuadraticTilt

end PaperLib.ProbabilityTheory
