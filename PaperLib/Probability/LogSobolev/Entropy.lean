module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Duality
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Comparison
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Perturbation
public import TauCeti.MeasureTheory.Integral.Entropy.Han
public import TauCeti.MeasureTheory.Integral.Entropy.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Product
public import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy

import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Functional Entropy Calculus, Variational Duality, and Product Chain Rule

This module develops additional functional entropy results on top of
`TauCeti.MeasureTheory.Integral.Entropy`:

1. **Algebraic and pushforward calculus**: `MeasureTheory.Measure.entropy_function_const` and
   `MeasureTheory.Measure.entropy_map_of_aestronglyMeasurable`.
2. **Pointwise Bregman defect and Rothaus–Holley–Stroock variational formula**: the scalar entropy
   defect `MeasureTheory.entropyDefect t x = x * log x - x * log t - x + t`, its exact rescaled
   `InformationTheory.klFun` identity, strict convexity, and the infimum characterization
   `μ.entropy g = ⨅ t : Set.Ioi (0 : ℝ), ∫ x, entropyDefect t.1 (g x) ∂μ`.
3. **Kullback–Leibler bridge and Donsker–Varadhan duality**: `ENNReal.ofReal`-valued
   identifications of `μ.entropy g` with `InformationTheory.klDiv` of the tilted density measure
   `μ.withDensity (ofReal ∘ g)`, the unit-partition exponential moment inequality, and the exact
   supremum representation over bounded measurable test functions.
4. **Binary chain rule**: `MeasureTheory.Measure.entropy_prod_eq_add` without explicit marginal
   integrability hypotheses.
5. **Nontrivial probability-space witnesses**: explicit probability measures and observables on
   `Bool` witnessing both `0 < μ.entropy g` (`log 2`) and `μ.entropy g = 0` on a `[Nontrivial]`
   carrier.

## Main declarations

* `MeasureTheory.Measure.entropy_function_const`,
  `MeasureTheory.Measure.entropy_map_of_aestronglyMeasurable`.
* `MeasureTheory.entropyDefect`, `MeasureTheory.entropyDefect_def`,
  `MeasureTheory.entropyDefect_apply`, `MeasureTheory.entropyDefect_self`,
  `MeasureTheory.entropyDefect_zero_right`, `MeasureTheory.entropyDefect_eq_mul_klFun`,
  `MeasureTheory.entropyDefect_nonneg`, `MeasureTheory.entropyDefect_eq_zero_iff`,
  `MeasureTheory.continuous_entropyDefect`, `MeasureTheory.strictConvexOn_entropyDefect`,
  `MeasureTheory.convexOn_entropyDefect`.
* `MeasureTheory.Measure.integrable_entropyDefect`,
  `MeasureTheory.Measure.integral_entropyDefect_eq`,
  `MeasureTheory.Measure.entropy_le_integral_entropyDefect`,
  `MeasureTheory.Measure.entropy_eq_integral_entropyDefect`,
  `MeasureTheory.Measure.entropy_eq_integral_mul_klFun_of_pos`,
  `MeasureTheory.Measure.entropy_eq_integral_entropyDefect_of_pos`,
  `MeasureTheory.Measure.entropy_eq_iInf_integral_entropyDefect`.
* `MeasureTheory.Measure.klDiv_withDensity_eq_ofReal_entropy`,
  `MeasureTheory.Measure.ofReal_entropy_eq_mul_klDiv_withDensity`,
  `MeasureTheory.Measure.integral_mul_le_entropy_of_integral_exp_le_one`,
  `MeasureTheory.Measure.ofReal_entropy_eq_iSup_bounded_measurable`.
* `MeasureTheory.Measure.entropy_prod_eq_add`.
* `MeasureTheory.Measure.fairCoinBool`, `MeasureTheory.Measure.fairCoinBool_def`,
  `MeasureTheory.Measure.fairCoinBool_apply`, `MeasureTheory.Measure.entropy_fairCoinBool_two_ite`,
  `MeasureTheory.Measure.entropy_fairCoinBool_pos`,
  `MeasureTheory.Measure.exists_entropy_pos_and_eq_zero`.
-/

public section

open MeasureTheory Real InformationTheory Set
open scoped ENNReal NNReal

/-! ### Algebraic and pushforward calculus -/

namespace MeasureTheory

section Calculus

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α}

/-- Under a probability measure, the functional entropy of `Function.const α c` vanishes. -/
@[simp, grind =]
theorem Measure.entropy_function_const [IsProbabilityMeasure μ] (c : ℝ) :
    μ.entropy (Function.const α c) = 0 :=
  Measure.entropy_const_of_isProbabilityMeasure μ c

/-- Pushforward identity for functional entropy along an `AEMeasurable` map `φ : α → β` whenever
`g` and `y ↦ g y * log (g y)` are almost everywhere strongly measurable for `μ.map φ`. -/
theorem Measure.entropy_map_of_aestronglyMeasurable {φ : α → β} (hφ : AEMeasurable φ μ)
    {g : β → ℝ} (hg : AEStronglyMeasurable g (μ.map φ))
    (hglog : AEStronglyMeasurable (fun y ↦ g y * log (g y)) (μ.map φ)) :
    (μ.map φ).entropy g = μ.entropy (g ∘ φ) := by
  rw [Measure.entropy_def, Measure.entropy_def, integral_map hφ hglog, integral_map hφ hg]
  rfl

end Calculus

/-! ### Pointwise Bregman defect and Rothaus–Holley–Stroock variational formula -/

section EntropyDefect

/-- The scalar Bregman defect `entropyDefect t x = x * log x - x * log t - x + t` associated with
the convex generator `x ↦ x * log x` at reference slope `log t + 1` (with Mathlib's `0 * log 0 = 0`
convention). -/
noncomputable def entropyDefect (t x : ℝ) : ℝ :=
  x * log x - x * log t - x + t

/-- Function-level unfolding of `MeasureTheory.entropyDefect`. -/
theorem entropyDefect_def :
    entropyDefect = fun t x ↦ x * log x - x * log t - x + t := (rfl)

/-- Pointwise evaluation of `MeasureTheory.entropyDefect`. -/
@[grind =]
theorem entropyDefect_apply (t x : ℝ) :
    entropyDefect t x = x * log x - x * log t - x + t := (rfl)

/-- The scalar Bregman defect vanishes on the diagonal `x = t`. -/
@[simp, grind =]
theorem entropyDefect_self (t : ℝ) :
    entropyDefect t t = 0 := by
  simp [entropyDefect_apply]

/-- Evaluating the scalar Bregman defect at `x = 0` yields `t`. -/
@[simp, grind =]
theorem entropyDefect_zero_right (t : ℝ) :
    entropyDefect t 0 = t := by
  simp [entropyDefect_apply]

/-- For `0 < t`, the Bregman defect `entropyDefect t x` equals the perspective rescaling
`t * InformationTheory.klFun (x / t)` of the relative-entropy generator `klFun`. -/
theorem entropyDefect_eq_mul_klFun {t : ℝ} (ht : 0 < t) (x : ℝ) :
    entropyDefect t x = t * klFun (x / t) := by
  rw [entropyDefect_apply, klFun_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx ht.ne', mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ ht.ne']
    ring

/-- The scalar entropy defect `entropyDefect t x` is nonnegative for `0 < t` and `0 ≤ x`. -/
theorem entropyDefect_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ entropyDefect t x := by
  rw [entropyDefect_eq_mul_klFun ht]
  exact mul_nonneg ht.le (klFun_nonneg (div_nonneg hx ht.le))

/-- For `0 < t` and `0 ≤ x`, the scalar entropy defect `entropyDefect t x` vanishes if and only if
`x = t`. -/
theorem entropyDefect_eq_zero_iff {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    entropyDefect t x = 0 ↔ x = t := by
  rw [entropyDefect_eq_mul_klFun ht, mul_eq_zero, or_iff_right ht.ne',
    klFun_eq_zero_iff (div_nonneg hx ht.le), div_eq_one_iff_eq ht.ne']

/-- For every parameter `t : ℝ`, `x ↦ entropyDefect t x` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_entropyDefect (t : ℝ) : Continuous (entropyDefect t) := by
  have heq : entropyDefect t = fun x ↦ x * log x - x * log t - x + t := by rfl
  rw [heq]
  fun_prop

/-- For every parameter `t : ℝ`, `entropyDefect t` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_entropyDefect (t : ℝ) :
    StrictConvexOn ℝ (Ici 0) (entropyDefect t) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [entropyDefect_apply, smul_eq_mul]
  have h := strictConvexOn_mul_log.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h
  have haff : (a * x + b * y) * log t + (a * x + b * y) - t =
      a * (x * log t + x - t) + b * (y * log t + y - t) := by
    calc (a * x + b * y) * log t + (a * x + b * y) - t
        = (a * x + b * y) * log t + (a * x + b * y) - (a + b) * t := by rw [hab, one_mul]
      _ = a * (x * log t + x - t) + b * (y * log t + y - t) := by ring
  linarith

/-- For every parameter `t : ℝ` (in particular for `0 < t`), `entropyDefect t` is convex on
`[0, ∞)`. -/
theorem convexOn_entropyDefect (t : ℝ) :
    ConvexOn ℝ (Ici 0) (entropyDefect t) :=
  (strictConvexOn_entropyDefect t).convexOn

end EntropyDefect

namespace Measure

section RothausHolleyStroock

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}

/-- On a probability space, if `g` and `x ↦ g x * log (g x)` are integrable, then
`x ↦ entropyDefect t (g x)` is integrable for every `t : ℝ`. -/
theorem integrable_entropyDefect (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (t : ℝ) :
    Integrable (fun x ↦ entropyDefect t (g x)) μ := by
  simp_rw [entropyDefect_apply]
  exact ((hglog.sub (hg.mul_const (log t))).sub hg).add (integrable_const t)

/-- Closed-form expectation of `x ↦ entropyDefect t (g x)` under a probability measure `μ`. -/
theorem integral_entropyDefect_eq (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (t : ℝ) :
    ∫ x, entropyDefect t (g x) ∂μ =
      ∫ x, g x * log (g x) ∂μ - (∫ x, g x ∂μ) * log t - ∫ x, g x ∂μ + t := by
  simp_rw [entropyDefect_apply]
  have h1 := integral_add ((hglog.sub (hg.mul_const (log t))).sub hg) (integrable_const t)
  have h2 := integral_sub (hglog.sub (hg.mul_const (log t))) hg
  have h3 := integral_sub hglog (hg.mul_const (log t))
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
  rw [h1, h2, h3, integral_mul_const, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- For every `0 < t` and every `μ`-almost-everywhere nonnegative integrable `g` with `g * log g`
integrable, the functional entropy `μ.entropy g` is bounded above by the integrated defect
`∫ x, entropyDefect t (g x) ∂μ`. -/
theorem entropy_le_integral_entropyDefect (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) {t : ℝ} (ht : 0 < t) :
    μ.entropy g ≤ ∫ x, entropyDefect t (g x) ∂μ := by
  rw [Measure.entropy_def, integral_entropyDefect_eq hg hglog t]
  have hm0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm]
    linarith
  · have hlog := log_le_sub_one_of_pos (div_pos ht hm)
    rw [log_div ht.ne' hm.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hm.le
    have hdiv : (∫ x, g x ∂μ) * (t / ∫ x, g x ∂μ - 1) = t - ∫ x, g x ∂μ := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hm.ne']
    linarith

/-- Under a probability measure `μ`, the functional entropy `μ.entropy g` equals the integrated
Bregman defect evaluated at `t = ∫ y, g y ∂μ`. -/
theorem entropy_eq_integral_entropyDefect (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    μ.entropy g = ∫ x, entropyDefect (∫ y, g y ∂μ) (g x) ∂μ := by
  rw [Measure.entropy_def, integral_entropyDefect_eq hg hglog]
  ring

/-- When `0 < ∫ x, g x ∂μ`, the functional entropy `μ.entropy g` equals the integrated rescaled
relative-entropy generator `∫ x, (∫ y, g y ∂μ) * klFun (g x / ∫ y, g y ∂μ) ∂μ` (attaining
`MeasureTheory.Measure.entropy_le_integral_entropyDefect` at `t = ∫ y, g y ∂μ > 0`). -/
theorem entropy_eq_integral_mul_klFun_of_pos (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (hpos : 0 < ∫ x, g x ∂μ) :
    μ.entropy g = ∫ x, (∫ y, g y ∂μ) * klFun (g x / ∫ y, g y ∂μ) ∂μ := by
  rw [entropy_eq_integral_entropyDefect hg hglog]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ entropyDefect_eq_mul_klFun hpos (g x))

/-- When `0 < ∫ x, g x ∂μ`, the positive parameter `t = ∫ y, g y ∂μ` attains equality in
`MeasureTheory.Measure.entropy_le_integral_entropyDefect`. -/
theorem entropy_eq_integral_entropyDefect_of_pos (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (hpos : 0 < ∫ x, g x ∂μ) :
    μ.entropy g = ∫ x, entropyDefect (∫ y, g y ∂μ) (g x) ∂μ := by
  rw [entropy_eq_integral_mul_klFun_of_pos hg hglog hpos]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ (entropyDefect_eq_mul_klFun hpos (g x)).symm)

/-- **Rothaus–Holley–Stroock variational formula**: for a `μ`-almost-everywhere nonnegative
integrable function `g` with `g * log g` integrable on a probability space, `μ.entropy g` is the
infimum over `t ∈ (0, ∞)` of `∫ x, entropyDefect t (g x) ∂μ`. -/
theorem entropy_eq_iInf_integral_entropyDefect (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    μ.entropy g = ⨅ t : Ioi (0 : ℝ), ∫ x, entropyDefect t.val (g x) ∂μ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  have hbdd : BddBelow (range fun t : Ioi (0 : ℝ) ↦ ∫ x, entropyDefect t.val (g x) ∂μ) :=
    ⟨μ.entropy g, by
      rintro _ ⟨t, rfl⟩
      exact entropy_le_integral_entropyDefect hg0 hg hglog t.property⟩
  refine le_antisymm (le_ciInf fun t ↦ entropy_le_integral_entropyDefect hg0 hg hglog t.property) ?_
  have hm0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  rcases hm0.eq_or_lt with hm | hm
  · have hg_ae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hm.symm
    have hglog0 : ∫ x, g x * log (g x) ∂μ = 0 :=
      integral_eq_zero_of_ae (hg_ae0.mono fun x hx ↦ by simp [hx])
    have hent0 : μ.entropy g = 0 := by
      rw [Measure.entropy_def, hglog0, ← hm]
      simp
    rw [hent0]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine (ciInf_le hbdd ⟨ε, hε⟩).trans ?_
    rw [integral_entropyDefect_eq hg hglog ε, hglog0, ← hm]
    linarith
  · exact (ciInf_le hbdd ⟨∫ x, g x ∂μ, hm⟩).trans_eq
      (entropy_eq_integral_entropyDefect hg hglog).symm

end RothausHolleyStroock

/-! ### Kullback–Leibler bridge and Donsker–Varadhan variational duality -/

section VariationalDuality

private lemma integrable_div_mul_log_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {m : ℝ} (hm : m ≠ 0) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    Integrable (fun x ↦ (g x / m) * log (g x / m)) μ := by
  have heq : (fun x ↦ (g x / m) * log (g x / m)) =
      fun x ↦ (g x * log (g x)) / m - (log m / m) * g x := by
    ext x
    rcases eq_or_ne (g x) 0 with hgx | hgx
    · simp [hgx]
    · rw [log_div hgx hm]
      ring
  rw [heq]
  exact (hglog.div_const m).sub (hg.const_mul _)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {g u : α → ℝ}

/-- For a unit-mean `μ`-almost-everywhere nonnegative density `g` on a probability space with
`g * log g` integrable, the Kullback–Leibler divergence of `μ.withDensity (ofReal ∘ g)` with
respect to `μ` equals `ENNReal.ofReal (μ.entropy g)`. -/
theorem klDiv_withDensity_eq_ofReal_entropy (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (h1 : ∫ x, g x ∂μ = 1) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) μ = ENNReal.ofReal (μ.entropy g) := by
  let ν : Measure α := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg hg0, h1, ENNReal.ofReal_one]⟩
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous μ _
  have hrn : (fun x ↦ (ν.rnDeriv μ x).toReal) =ᵐ[μ] g := by
    filter_upwards [Measure.rnDeriv_withDensity₀ μ hg.aemeasurable.ennreal_ofReal, hg0]
      with x hx hgx
    rw [hx, ENNReal.toReal_ofReal hgx]
  have hkl_rn : (fun x ↦ klFun (ν.rnDeriv μ x).toReal) =ᵐ[μ] fun x ↦ klFun (g x) :=
    hrn.mono fun _ hx ↦ congrArg klFun hx
  have hklf_int : Integrable (fun x ↦ klFun (g x)) μ :=
    (hglog.add (integrable_const 1)).sub hg
  have hllr_int : Integrable (llr ν μ) ν :=
    (integrable_klFun_rnDeriv_iff hνμ).mp (hklf_int.congr hkl_rn.symm)
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hνμ, hllr_int⟩, integral_congr_ae hkl_rn]
  congr 1
  simp_rw [klFun_apply]
  have hsub := integral_sub (hglog.add (integrable_const (1 : ℝ))) hg
  have hadd := integral_add hglog (integrable_const (1 : ℝ))
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  rw [hsub, hadd, integral_const, probReal_univ, smul_eq_mul, one_mul, h1,
    add_sub_cancel_right, Measure.entropy_def, h1, log_one, mul_zero, sub_zero]

/-- Normalized Kullback–Leibler bridge: when `0 < ∫ x, g x ∂μ`, `ENNReal.ofReal (μ.entropy g)` is
`(∫ g dμ)` times the relative entropy of the normalized probability measure
`μ.withDensity (fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂μ))` with respect to `μ`. -/
theorem ofReal_entropy_eq_mul_klDiv_withDensity (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (hpos : 0 < ∫ x, g x ∂μ) :
    ENNReal.ofReal (μ.entropy g) =
      ENNReal.ofReal (∫ x, g x ∂μ) *
        klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂μ)) μ := by
  set m := ∫ x, g x ∂μ
  have hgn0 : 0 ≤ᵐ[μ] fun x ↦ g x / m := hg0.mono fun x hx ↦ div_nonneg hx hpos.le
  have hgn : Integrable (fun x ↦ g x / m) μ := hg.div_const m
  have hgn_int : ∫ x, g x / m ∂μ = 1 := by rw [integral_div, div_self hpos.ne']
  have hgnlog : Integrable (fun x ↦ (g x / m) * log (g x / m)) μ :=
    integrable_div_mul_log_div hpos.ne' hg hglog
  have hscale : g = fun x ↦ m * (g x / m) := by
    ext x
    exact (mul_div_cancel₀ (g x) hpos.ne').symm
  have hent_eq : μ.entropy g = m * μ.entropy (fun x ↦ g x / m) := by
    conv_lhs => rw [hscale]
    exact entropy_const_mul μ m (fun x ↦ g x / m) hgn hgnlog
  rw [hent_eq, ENNReal.ofReal_mul hpos.le,
    klDiv_withDensity_eq_ofReal_entropy hgn0 hgn hgnlog hgn_int]

/-- **Entropy inequality under sub-unit exponential moment**: if `∫ x, exp (u x) ∂μ ≤ 1`, then
`∫ x, g x * u x ∂μ ≤ μ.entropy g` for every `μ`-almost-everywhere nonnegative integrable `g` with
`g * log g` and `g * u` integrable. -/
theorem integral_mul_le_entropy_of_integral_exp_le_one (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ)
    (hgu : Integrable (fun x ↦ g x * u x) μ)
    (huexp : Integrable (fun x ↦ exp (u x)) μ)
    (hle : ∫ x, exp (u x) ∂μ ≤ 1) :
    ∫ x, g x * u x ∂μ ≤ μ.entropy g := by
  have hug : Integrable (fun x ↦ u x * g x) μ := by simpa only [mul_comm] using hgu
  have hdv := μ.integral_mul_le_entropy_add_mul_log_integral_exp hg0 hg hglog huexp hug
  have hlog_nonpos : log (∫ x, exp (u x) ∂μ) ≤ 0 :=
    log_nonpos (integral_exp_pos huexp).le hle
  have hm_nonneg : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  have hterm_nonpos : (∫ x, g x ∂μ) * log (∫ x, exp (u x) ∂μ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm_nonneg hlog_nonpos
  have heq : (∫ x, g x * u x ∂μ) = ∫ x, u x * g x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  linarith

/-- **Donsker–Varadhan variational formula for functional entropy**: on an arbitrary probability
space, `ENNReal.ofReal (μ.entropy g)` is the supremum of
`ENNReal.ofReal (∫ g u dμ - (∫ g dμ) log (∫ exp u dμ))` over all bounded measurable functions
`u : α → ℝ`. -/
theorem ofReal_entropy_eq_iSup_bounded_measurable (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    ENNReal.ofReal (μ.entropy g) =
      ⨆ (u : α → ℝ) (_ : Measurable u) (_ : ∃ C, ∀ x, |u x| ≤ C),
        ENNReal.ofReal (∫ x, g x * u x ∂μ - (∫ x, g x ∂μ) * log (∫ x, exp (u x) ∂μ)) := by
  have hm0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  rcases hm0.eq_or_lt with hm | hm
  · have hg_ae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hm.symm
    have hglog0 : ∫ x, g x * log (g x) ∂μ = 0 :=
      integral_eq_zero_of_ae (hg_ae0.mono fun x hx ↦ by simp [hx])
    have hent0 : μ.entropy g = 0 := by
      rw [Measure.entropy_def, hglog0, ← hm]
      simp
    rw [hent0, ENNReal.ofReal_zero]
    refine le_antisymm bot_le (iSup₂_le fun u _ ↦ iSup_le fun _ ↦ ?_)
    have hgu0 : ∫ x, g x * u x ∂μ = 0 :=
      integral_eq_zero_of_ae (hg_ae0.mono fun x hx ↦ by simp [hx])
    rw [hgu0, ← hm, zero_mul, sub_zero, ENNReal.ofReal_zero]
  · set m := ∫ x, g x ∂μ
    have hgn0 : 0 ≤ᵐ[μ] fun x ↦ g x / m := hg0.mono fun x hx ↦ div_nonneg hx hm.le
    have hgn : Integrable (fun x ↦ g x / m) μ := hg.div_const m
    have hgn_int : ∫ x, g x / m ∂μ = 1 := by rw [integral_div, div_self hm.ne']
    let ν : Measure α := μ.withDensity fun x ↦ ENNReal.ofReal (g x / m)
    have : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hgn hgn0, hgn_int, ENNReal.ofReal_one]⟩
    rw [ofReal_entropy_eq_mul_klDiv_withDensity hg0 hg hglog hm,
      TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp (μ := ν) (ν := μ),
      ENNReal.mul_iSup]
    refine iSup_congr fun u ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul hm.le]
    congr 1
    have hint_wd : ∫ x, u x ∂ν = (∫ x, g x * u x ∂μ) / m := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hgn.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hae : (fun x ↦ (ENNReal.ofReal (g x / m)).toReal • u x) =ᵐ[μ]
          fun x ↦ (g x * u x) / m := by
        filter_upwards [hgn0] with x hx
        rw [ENNReal.toReal_ofReal hx, smul_eq_mul, div_mul_eq_mul_div]
      rw [integral_congr_ae hae, integral_div]
    rw [hint_wd]
    field_simp

end VariationalDuality

/-! ### Binary chain rule -/

section ProductSubadditivity

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {g : α × β → ℝ}

/-- **Conditional chain rule for functional entropy on a binary product**: the entropy of `g` under
`μ.prod ν` decomposes as the `μ`-expectation of the conditional `ν`-slice entropies plus the
`μ`-entropy of the `ν`-marginal expectation `x ↦ ∫ y, g (x, y) ∂ν`. -/
theorem entropy_prod_eq_add (_hg_nonneg : ∀ p, 0 ≤ g p)
    (hg : Integrable g (μ.prod ν))
    (hglog : Integrable (fun p ↦ g p * log (g p)) (μ.prod ν)) :
    (μ.prod ν).entropy g =
      (∫ x, ν.entropy (fun y ↦ g (x, y)) ∂μ) + μ.entropy (fun x ↦ ∫ y, g (x, y) ∂ν) :=
  entropy_prod_eq μ ν g hg hglog (integrable_marginal_mul_log_left μ ν hg hglog)

end ProductSubadditivity

/-! ### Domain-authentic `[Nontrivial]` probability-space witnesses -/

section Witnesses

/-- The symmetric fair-coin probability measure `(1 / 2) • δ_true + (1 / 2) • δ_false` on `Bool`. -/
noncomputable def fairCoinBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `MeasureTheory.Measure.fairCoinBool`. -/
theorem fairCoinBool_def :
    fairCoinBool =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := (rfl)

/-- Evaluation of `fairCoinBool` on a set `s : Set Bool`. -/
@[simp, grind =]
theorem fairCoinBool_apply (s : Set Bool) :
    fairCoinBool s =
      (2⁻¹ : ℝ≥0∞) * Measure.dirac true s + (2⁻¹ : ℝ≥0∞) * Measure.dirac false s := by
  simp [fairCoinBool_def]

/-- `MeasureTheory.Measure.fairCoinBool` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinBool : IsProbabilityMeasure fairCoinBool := ⟨by
  simp only [Bool.univ_eq, fairCoinBool_apply, MeasurableSpace.measurableSet_top,
    Measure.dirac_apply', mem_insert_iff, Bool.true_eq_false, mem_singleton_iff, or_true,
    indicator_of_mem, Pi.one_apply, mul_one, Bool.false_eq_true, or_false]
  exact ENNReal.inv_two_add_inv_two⟩

/-- Under `fairCoinBool`, the two-point density `b ↦ if b then 2 else 0` has exact functional
entropy `Real.log 2`. -/
@[simp, grind =]
theorem entropy_fairCoinBool_two_ite :
    fairCoinBool.entropy (fun b ↦ if b then (2 : ℝ) else 0) = log 2 := by
  have hint1 : Integrable (fun b : Bool ↦ if b then (2 : ℝ) else 0) fairCoinBool :=
    Integrable.of_finite
  have hint2 : Integrable (fun b : Bool ↦ (if b then (2 : ℝ) else 0) *
      log (if b then (2 : ℝ) else 0)) fairCoinBool := Integrable.of_finite
  rw [Measure.entropy_def, integral_fintype hint2, integral_fintype hint1]
  simp [fairCoinBool_def, measureReal_def]

/-- Under `fairCoinBool`, the two-point density `b ↦ if b then 2 else 0` has strictly positive
functional entropy. -/
theorem entropy_fairCoinBool_pos :
    0 < fairCoinBool.entropy (fun b ↦ if b then (2 : ℝ) else 0) := by
  rw [entropy_fairCoinBool_two_ite]
  exact log_pos one_lt_two

/-- Explicit nontrivial probability-space witness on `Bool` exhibiting nonnegative integrable
functions `gPos` and `gZero` on the same `[Nontrivial]` probability space `(Bool, fairCoinBool)`
with `0 < fairCoinBool.entropy gPos` and `fairCoinBool.entropy gZero = 0` (with positive mean). -/
theorem exists_entropy_pos_and_eq_zero :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (gPos gZero : Ω → ℝ),
      (∀ ω, 0 ≤ gPos ω) ∧ (∀ ω, 0 < gZero ω) ∧
        0 < μ.entropy gPos ∧ μ.entropy gZero = 0 :=
  ⟨Bool, inferInstance, inferInstance, fairCoinBool, inferInstance,
    fun b ↦ if b then 2 else 0, fun _ ↦ 1,
    fun b ↦ by cases b <;> norm_num,
    fun _ ↦ zero_lt_one,
    entropy_fairCoinBool_pos,
    entropy_const_of_isProbabilityMeasure fairCoinBool 1⟩

end Witnesses

end Measure

end MeasureTheory
