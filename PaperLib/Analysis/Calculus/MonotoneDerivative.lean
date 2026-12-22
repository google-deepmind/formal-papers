module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Monotone Functions and Saks's Derivative Inequality

This module formalizes Saks's Theorem IV.7.4 on almost-everywhere differentiability and integral
derivative bounds for monotone functions on compact intervals `[a, b] ⊆ ℝ`, its logarithmic
corollary for positive monotone functions, and explicit sharpness witnesses.

1. **Saks's Theorem IV.7.4**: for any `f: ℝ → ℝ` monotone on
   `Set.Icc a b` with `a ≤ b`, clamping `f` outside `[a, b]` yields a globally monotone extension
   whose Lebesgue–Stieltjes measure controls the Radon–Nikodym density of `deriv f` on
   `Set.Ioo a b`. Consequently `f` is differentiable almost everywhere on `Set.Ioo a b` with
   nonnegative derivative, `∫⁻ x in Set.Ioo a b, ‖deriv f x‖ₑ ∂volume ≤ ENNReal.ofReal (f b - f a)`,
   `deriv f` is integrable on `Set.Ioo a b` and interval integrable on `a..b`, and
   `0 ≤ ∫ t in a..b, deriv f t ≤ f b - f a`.
2. **Logarithmic monotone derivative bound**: if `S: ℝ → ℝ` is
   monotone on `Set.Icc a b` with `a ≤ b` and `0 < S a`, then `t ↦ Real.log (S t)` is monotone on
   `Set.Icc a b`, has derivative `deriv S x / S x` almost everywhere on `Set.Ioo a b`, satisfies
   `∫⁻ t in Set.Ioo a b, ENNReal.ofReal (deriv S t / S t) ∂volume ≤`
   `ENNReal.ofReal (Real.log (S b / S a))`, has interval integrable logarithmic derivative
   `deriv S / S` on `a..b`, and obeys
   `0 ≤ ∫ t in a..b, deriv S t / S t ≤ Real.log (S b / S a)`.
3. **Sharpness and counterexamples**: equality holds for linear
   functions `x ↦ c * x + d` (`0 ≤ c`) and exponential functions `t ↦ c * Real.exp (k * t)`
   (`0 < c`, `0 ≤ k`); strict inequality holds for monotone jump step functions on `[0, 1]`
   (both directly and in logarithmic form); and dropping monotonicity allows a bounded decreasing
   step function to violate `∫ t in (0: ℝ)..1, deriv g t ≤ g 1 - g 0`.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.MonotoneOn.deriv_nonneg_of_mem_Ioo`, `PaperLib.MonotoneOn.ae_hasDerivAt_Ioo`,
  `PaperLib.MonotoneOn.ae_differentiableAt_Ioo`, `PaperLib.MonotoneOn.ae_deriv_nonneg_Ioo`:
  almost-everywhere differentiability and nonnegativity of `deriv f` on `Set.Ioo a b`.
- `PaperLib.MonotoneOn.setLIntegral_enorm_deriv_le_ofReal_sub`,
  `PaperLib.MonotoneOn.integrableOn_deriv_Ioo`,
  `PaperLib.MonotoneOn.intervalIntegrable_deriv_Icc`,
  `PaperLib.MonotoneOn.intervalIntegral_deriv_nonneg`,
  `PaperLib.MonotoneOn.intervalIntegral_deriv_le_sub`:
  Saks's extended-real and interval-integral bounds.
- `PaperLib.MonotoneOn.monotoneOn_log`, `PaperLib.MonotoneOn.ae_hasDerivAt_log_Ioo`,
  `PaperLib.MonotoneOn.setLIntegral_deriv_div_le_ofReal_log`,
  `PaperLib.MonotoneOn.intervalIntegrable_deriv_div`,
  `PaperLib.MonotoneOn.intervalIntegral_deriv_div_nonneg`,
  `PaperLib.MonotoneOn.intervalIntegral_deriv_div_le_log`:
  logarithmic monotone derivative regularity and integral inequalities.
- `PaperLib.MeasureTheory.intervalIntegral_deriv_linear_eq`,
  `PaperLib.MeasureTheory.intervalIntegral_deriv_div_exp_eq`,
  `PaperLib.MeasureTheory.stepJump_monotoneOn_and_intervalIntegral_deriv_lt`,
  `PaperLib.MeasureTheory.stepJump_log_monotoneOn_and_intervalIntegral_deriv_div_lt`,
  `PaperLib.MeasureTheory.stepDrop_not_monotoneOn_and_not_intervalIntegral_deriv_le`:
  equality, strict-inequality, and non-monotone sharpness witnesses.

## References

- S. Saks, *Theory of the Integral*, 2nd revised edition, Monografie Matematyczne, Vol. 7,
  Warszawa–Lwów, 1937 (Theorem IV.7.4).
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  Revised Edition, CRC Press, 2015, doi:10.1201/b18333.
- G. Leoni, *A First Course in Sobolev Spaces*, 2nd edition, Graduate Studies in Mathematics,
  Vol. 181, American Mathematical Society, 2017, doi:10.1090/gsm/181.
- Y. Katznelson and K. Stromberg, "Everywhere differentiable, nowhere monotone, functions",
  *Amer. Math. Monthly* 81 (1974), no. 4, 349–354, doi:10.1080/00029890.1974.11993558.
- M. Marcus and V. J. Mizel, "Absolute continuity on tracks and mappings of Sobolev spaces",
  *Arch. Rational Mech. Anal.* 45 (1972), no. 4, 294–320, doi:10.1007/bf00251378.
* Igor Petkov, Ruslan Salimov, Mariia Stefanchuk, *Asymptotic behavior of solutions of the
  nonlinear Beltrami equation with the Jacobian*, arXiv:2404.13012 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

/-! ### Saks's Theorem IV.7.4 for Monotone Functions on Compact Intervals -/

namespace PaperLib.MonotoneOn

section SaksMonotone

private lemma clamped_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    max a (min x b) ∈ Icc a b :=
  ⟨le_max_left a (min x b), max_le hab (min_le_right x b)⟩

private lemma monotone_clamped {f : ℝ → ℝ} {a b : ℝ} (hf : _root_.MonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    Monotone (fun x ↦ f (max a (min x b))) :=
  fun x y hxy ↦ hf (clamped_mem_Icc hab x) (clamped_mem_Icc hab y)
    (max_le_max_left a (min_le_min_right b hxy))

private lemma eventuallyEq_clamped_nhds (f : ℝ → ℝ) {a b x : ℝ} (hx : x ∈ Ioo a b) :
    (fun y ↦ f (max a (min y b))) =ᶠ[𝓝 x] f := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp [min_eq_left hy.2.le, max_eq_right hy.1.le]

/-- At any interior point `x ∈ Set.Ioo a b`, the derivative `deriv f x` of a function monotone on
`Set.Icc a b` is nonnegative (including at non-differentiable points where `deriv` defaults to
`0`). -/
theorem deriv_nonneg_of_mem_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : _root_.MonotoneOn f (Icc a b))
    {x : ℝ} (hx : x ∈ Ioo a b) :
    0 ≤ deriv f x := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hf.derivWithin_nonneg

/-- **Saks's Theorem IV.7.4 (almost-everywhere differentiability)**: a function `f : ℝ → ℝ` monotone
on `Set.Icc a b` with `a ≤ b` is differentiable with derivative `deriv f x ≥ 0` at almost every
point of `Set.Ioo a b` with respect to Lebesgue measure. -/
theorem ae_hasDerivAt_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : _root_.MonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b), HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x := by
  have hg := monotone_clamped hf hab
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hg.ae_hasDerivAt] with x hx_deriv hx_mem
  have h_eq : (fun y ↦ f (max a (min y b))) =ᶠ[𝓝 x] f := eventuallyEq_clamped_nhds f hx_mem
  have hx_f : HasDerivAt f (hg.stieltjesFunction.measure.rnDeriv volume x).toReal x :=
    hx_deriv.congr_of_eventuallyEq h_eq.symm
  refine ⟨?_, deriv_nonneg_of_mem_Ioo hf hx_mem⟩
  rw [hx_f.deriv]
  exact hx_f

/-- A function `f : ℝ → ℝ` monotone on `Set.Icc a b` with `a ≤ b` is differentiable almost
everywhere on `Set.Ioo a b`. -/
theorem ae_differentiableAt_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : _root_.MonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b), DifferentiableAt ℝ f x :=
  (ae_hasDerivAt_Ioo hf hab).mono fun _ hx ↦ hx.1.differentiableAt

/-- The derivative `deriv f` of a function `f : ℝ → ℝ` monotone on `Set.Icc a b` is nonnegative
almost everywhere on `Set.Ioo a b`. -/
theorem ae_deriv_nonneg_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : _root_.MonotoneOn f (Icc a b)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b), 0 ≤ deriv f x :=
  (ae_restrict_iff' measurableSet_Ioo).mpr
    (Eventually.of_forall fun _ hx ↦ deriv_nonneg_of_mem_Ioo hf hx)

/-- **Saks's Theorem IV.7.4 (extended-real integral bound)**: for `f : ℝ → ℝ` monotone on
`Set.Icc a b` with `a ≤ b`,
`∫⁻ x in Set.Ioo a b, ‖deriv f x‖ₑ ∂volume ≤ ENNReal.ofReal (f b - f a)`. -/
theorem setLIntegral_enorm_deriv_le_ofReal_sub {f : ℝ → ℝ} {a b : ℝ}
    (hf : _root_.MonotoneOn f (Icc a b)) (hab : a ≤ b) :
    ∫⁻ x in Ioo a b, ‖deriv f x‖ₑ ∂volume ≤ ENNReal.ofReal (f b - f a) := by
  let g : ℝ → ℝ := fun x ↦ f (max a (min x b))
  have hg : Monotone g := monotone_clamped hf hab
  have hae : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ‖deriv f x‖ₑ = ENNReal.ofReal (hg.stieltjesFunction.measure.rnDeriv volume x).toReal := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hg.ae_hasDerivAt] with x hx_deriv hx_mem
    have h_eq : g =ᶠ[𝓝 x] f := eventuallyEq_clamped_nhds f hx_mem
    have h_eq_deriv : deriv f x = deriv g x := h_eq.symm.deriv_eq
    rw [h_eq_deriv, hx_deriv.deriv, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
  have hga : f a ≤ hg.stieltjesFunction a := by
    have h_eq_a : g a = f a := by
      dsimp [g]
      rw [min_eq_left hab, max_self]
    rw [← h_eq_a, hg.stieltjesFunction_eq]
    exact hg.le_rightLim le_rfl
  have hgb : Function.leftLim hg.stieltjesFunction b ≤ f b := by
    refine (hg.stieltjesFunction.mono.leftLim_le le_rfl).trans ?_
    rw [hg.stieltjesFunction_eq]
    refine le_of_tendsto (hg.tendsto_rightLim b) (Eventually.of_forall fun y ↦ ?_)
    exact hf (clamped_mem_Icc hab y) ⟨hab, le_rfl⟩ (max_le hab (min_le_right y b))
  calc
    ∫⁻ x in Ioo a b, ‖deriv f x‖ₑ ∂volume
      = ∫⁻ x in Ioo a b,
          ENNReal.ofReal (hg.stieltjesFunction.measure.rnDeriv volume x).toReal ∂volume :=
        lintegral_congr_ae hae
    _ ≤ ∫⁻ x in Ioo a b, hg.stieltjesFunction.measure.rnDeriv volume x ∂volume :=
        lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
    _ ≤ hg.stieltjesFunction.measure (Ioo a b) :=
        Measure.setLIntegral_rnDeriv_le (Ioo a b)
    _ = ENNReal.ofReal (Function.leftLim hg.stieltjesFunction b - hg.stieltjesFunction a) :=
        hg.stieltjesFunction.measure_Ioo
    _ ≤ ENNReal.ofReal (f b - f a) :=
        ENNReal.ofReal_le_ofReal (sub_le_sub hgb hga)

/-- A function `f : ℝ → ℝ` monotone on `Set.Icc a b` with `a ≤ b` has integrable derivative on
`Set.Ioo a b`. -/
theorem integrableOn_deriv_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : _root_.MonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    IntegrableOn (deriv f) (Ioo a b) volume :=
  ⟨(measurable_deriv f).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr
      ((setLIntegral_enorm_deriv_le_ofReal_sub hf hab).trans_lt ENNReal.ofReal_lt_top)⟩

/-- A function `f : ℝ → ℝ` monotone on `Set.Icc a b` with `a ≤ b` has interval integrable
derivative on `a..b`. -/
theorem intervalIntegrable_deriv_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : _root_.MonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    IntervalIntegrable (deriv f) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (integrableOn_deriv_Ioo hf hab)

/-- The interval integral of `deriv f` on `a..b` for `f` monotone on `Set.Icc a b` (`a ≤ b`) is
nonnegative. -/
theorem intervalIntegral_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ} (hf : _root_.MonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, deriv f t := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
  rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact (ae_deriv_nonneg_Ioo hf).mono fun _ h ↦ h

/-- **Saks's Theorem IV.7.4 (interval integral bound)**: for any `f : ℝ → ℝ` monotone on
`Set.Icc a b` with `a ≤ b`, `∫ t in a..b, deriv f t ≤ f b - f a`. -/
theorem intervalIntegral_deriv_le_sub {f : ℝ → ℝ} {a b : ℝ} (hf : _root_.MonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    ∫ t in a..b, deriv f t ≤ f b - f a := by
  have hint : IntegrableOn (deriv f) (Ioo a b) volume := integrableOn_deriv_Ioo hf hab
  have hnorm_eq : ∫ t in Ioo a b, deriv f t = ∫ t in Ioo a b, ‖deriv f t‖ :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      (Real.norm_of_nonneg (deriv_nonneg_of_mem_Ioo hf hx)).symm
  have hbound : ENNReal.ofReal (∫ t in Ioo a b, ‖deriv f t‖) ≤ ENNReal.ofReal (f b - f a) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hint]
    exact setLIntegral_enorm_deriv_le_ofReal_sub hf hab
  have hle : ∫ t in Ioo a b, ‖deriv f t‖ ≤ f b - f a :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hf ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab))).mp hbound
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, hnorm_eq]
  exact hle

end SaksMonotone

/-! ### Logarithmic Monotone Derivative Inequality -/

section LogMonotone

private lemma pos_of_mem_Icc {S : ℝ → ℝ} {a b : ℝ} (hS : _root_.MonotoneOn S (Icc a b))
    (hab : a ≤ b) (hSa : 0 < S a) {t : ℝ} (ht : t ∈ Icc a b) :
    0 < S t :=
  hSa.trans_le (hS ⟨le_rfl, hab⟩ ht ht.1)

/-- If `S : ℝ → ℝ` is monotone on `Set.Icc a b` with `a ≤ b` and `0 < S a`, then
`t ↦ Real.log (S t)` is monotone on `Set.Icc a b`. -/
theorem monotoneOn_log {S : ℝ → ℝ} {a b : ℝ} (hS : _root_.MonotoneOn S (Icc a b)) (hab : a ≤ b)
    (hSa : 0 < S a) :
    _root_.MonotoneOn (fun t ↦ Real.log (S t)) (Icc a b) :=
  fun _ hx _ hy hxy ↦ Real.log_le_log (pos_of_mem_Icc hS hab hSa hx) (hS hx hy hxy)

/-- If `S : ℝ → ℝ` is monotone on `Set.Icc a b` with `a ≤ b` and `0 < S a`, then
`t ↦ Real.log (S t)` has derivative `deriv S x / S x` almost everywhere on `Set.Ioo a b`. -/
theorem ae_hasDerivAt_log_Ioo {S : ℝ → ℝ} {a b : ℝ} (hS : _root_.MonotoneOn S (Icc a b))
    (hab : a ≤ b) (hSa : 0 < S a) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      HasDerivAt (fun t ↦ Real.log (S t)) (deriv S x / S x) x := by
  have hmem : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b), x ∈ Ioo a b :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_hasDerivAt_Ioo hS hab, hmem] with x hx hx_mem
  have hSx_pos : 0 < S x := pos_of_mem_Icc hS hab hSa (Ioo_subset_Icc_self hx_mem)
  exact hx.1.log hSx_pos.ne'

private lemma ae_deriv_log_eq_div_Ioo {S : ℝ → ℝ} {a b : ℝ} (hS : _root_.MonotoneOn S (Icc a b))
    (hab : a ≤ b) (hSa : 0 < S a) :
    (fun t ↦ deriv (fun u ↦ Real.log (S u)) t) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ deriv S t / S t :=
  (ae_hasDerivAt_log_Ioo hS hab hSa).mono fun _ hx ↦ hx.deriv

/-- **Logarithmic Saks inequality (extended-real form)**: for `S : ℝ → ℝ` monotone on
`Set.Icc a b` with `a ≤ b` and `0 < S a`, `∫⁻ t in Set.Ioo a b, ENNReal.ofReal (deriv S t / S t)`
is bounded by `ENNReal.ofReal (Real.log (S b / S a))`. -/
theorem setLIntegral_deriv_div_le_ofReal_log {S : ℝ → ℝ} {a b : ℝ}
    (hS : _root_.MonotoneOn S (Icc a b)) (hab : a ≤ b) (hSa : 0 < S a) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (deriv S t / S t) ∂volume ≤
      ENNReal.ofReal (Real.log (S b / S a)) := by
  have hSb : 0 < S b := pos_of_mem_Icc hS hab hSa ⟨hab, le_rfl⟩
  have hL := monotoneOn_log hS hab hSa
  have h_ae : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ENNReal.ofReal (deriv S t / S t) = ‖deriv (fun u ↦ Real.log (S u)) t‖ₑ := by
    filter_upwards [ae_deriv_log_eq_div_Ioo hS hab hSa, ae_deriv_nonneg_Ioo hS,
      ae_restrict_mem measurableSet_Ioo] with t ht_eq ht_nn ht_mem
    have hSt_pos : 0 < S t := pos_of_mem_Icc hS hab hSa (Ioo_subset_Icc_self ht_mem)
    rw [ht_eq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg ht_nn hSt_pos.le)]
  calc
    ∫⁻ t in Ioo a b, ENNReal.ofReal (deriv S t / S t) ∂volume
      = ∫⁻ t in Ioo a b, ‖deriv (fun u ↦ Real.log (S u)) t‖ₑ ∂volume :=
        lintegral_congr_ae h_ae
    _ ≤ ENNReal.ofReal (Real.log (S b) - Real.log (S a)) :=
        setLIntegral_enorm_deriv_le_ofReal_sub hL hab
    _ = ENNReal.ofReal (Real.log (S b / S a)) := by
        rw [Real.log_div hSb.ne' hSa.ne']

/-- If `S : ℝ → ℝ` is monotone on `Set.Icc a b` with `a ≤ b` and `0 < S a`, then `deriv S / S`
is interval integrable on `a..b`. -/
theorem intervalIntegrable_deriv_div {S : ℝ → ℝ} {a b : ℝ} (hS : _root_.MonotoneOn S (Icc a b))
    (hab : a ≤ b) (hSa : 0 < S a) :
    IntervalIntegrable (fun t ↦ deriv S t / S t) volume a b := by
  have hL_int : IntervalIntegrable (deriv (fun u ↦ Real.log (S u))) volume a b :=
    intervalIntegrable_deriv_Icc (monotoneOn_log hS hab hSa) hab
  refine hL_int.congr_ae ?_
  change deriv (fun u ↦ Real.log (S u)) =ᵐ[volume.restrict (Ι a b)] fun t ↦ deriv S t / S t
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_deriv_log_eq_div_Ioo hS hab hSa

/-- The interval integral of `deriv S / S` on `a..b` for `S` monotone on `Set.Icc a b` with
`a ≤ b` and `0 < S a` is nonnegative. -/
theorem intervalIntegral_deriv_div_nonneg {S : ℝ → ℝ} {a b : ℝ}
    (hS : _root_.MonotoneOn S (Icc a b)) (hab : a ≤ b) (hSa : 0 < S a) :
    0 ≤ ∫ t in a..b, deriv S t / S t := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
  rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_deriv_nonneg_Ioo hS, ae_restrict_mem measurableSet_Ioo]
    with t ht_nn ht_mem
  exact div_nonneg ht_nn (pos_of_mem_Icc hS hab hSa (Ioo_subset_Icc_self ht_mem)).le

/-- **Logarithmic Saks inequality (interval integral form)**: for any `S : ℝ → ℝ` monotone on
`Set.Icc a b` with `a ≤ b` and `0 < S a`,
`∫ t in a..b, deriv S t / S t ≤ Real.log (S b / S a)`. -/
theorem intervalIntegral_deriv_div_le_log {S : ℝ → ℝ} {a b : ℝ}
    (hS : _root_.MonotoneOn S (Icc a b)) (hab : a ≤ b) (hSa : 0 < S a) :
    ∫ t in a..b, deriv S t / S t ≤ Real.log (S b / S a) := by
  have hSb : 0 < S b := pos_of_mem_Icc hS hab hSa ⟨hab, le_rfl⟩
  have hL_le := intervalIntegral_deriv_le_sub (monotoneOn_log hS hab hSa) hab
  have h_congr :
      ∫ t in a..b, deriv (fun u ↦ Real.log (S u)) t = ∫ t in a..b, deriv S t / S t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact integral_congr_ae (ae_deriv_log_eq_div_Ioo hS hab hSa)
  rw [← h_congr, Real.log_div hSb.ne' hSa.ne']
  exact hL_le

end LogMonotone

end PaperLib.MonotoneOn

/-! ### Sharpness Witnesses and Non-Monotone Counterexample -/

namespace PaperLib.MeasureTheory

section Witnesses

private lemma hasDerivAt_linear (c d t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * x + d) c t := by
  simpa using ((hasDerivAt_id t).const_mul c).add_const d

private lemma step_deriv_eq_zero_ae (v₀ v₁ : ℝ) :
    ∀ᵐ x : ℝ, deriv (fun y : ℝ ↦ if y < (1 / 2 : ℝ) then v₀ else v₁) x = 0 := by
  have hne : ∀ᵐ x : ℝ, x ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hx_lt | hx_gt
  · have h_ev : (fun y : ℝ ↦ if y < (1 / 2 : ℝ) then v₀ else v₁) =ᶠ[𝓝 x] fun _ ↦ v₀ := by
      filter_upwards [Iio_mem_nhds hx_lt] with y hy
      exact ite_eq_left hy
    rw [h_ev.deriv_eq, deriv_const]
  · have h_ev : (fun y : ℝ ↦ if y < (1 / 2 : ℝ) then v₀ else v₁) =ᶠ[𝓝 x] fun _ ↦ v₁ := by
      filter_upwards [Ioi_mem_nhds hx_gt] with y hy
      exact ite_eq_right (not_lt.mpr hy.le)
    rw [h_ev.deriv_eq, deriv_const]

/-- **Equality witness (linear)**: for `0 ≤ c` and arbitrary `a, b : ℝ`, the affine function
`x ↦ c * x + d` is monotone on `Set.Icc a b` and attains equality in Saks's derivative
inequality. -/
theorem intervalIntegral_deriv_linear_eq {a b c d : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fun x : ℝ ↦ c * x + d) (Icc a b) ∧
      ∫ t in a..b, deriv (fun x : ℝ ↦ c * x + d) t = (c * b + d) - (c * a + d) := by
  refine ⟨fun x _ y _ hxy ↦ add_le_add (mul_le_mul_of_nonneg_left hxy hc) le_rfl, ?_⟩
  have hderiv : deriv (fun x : ℝ ↦ c * x + d) = fun _ ↦ c := by
    ext t
    exact (hasDerivAt_linear c d t).deriv
  rw [hderiv, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Equality witness (exponential)**: for `0 < c`, `0 ≤ k`, and arbitrary `a, b : ℝ`, the
exponential function `t ↦ c * Real.exp (k * t)` is positive and monotone on `Set.Icc a b` and
attains equality in the logarithmic Saks inequality. -/
theorem intervalIntegral_deriv_div_exp_eq {a b c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    MonotoneOn (fun t : ℝ ↦ c * Real.exp (k * t)) (Icc a b) ∧
      0 < c * Real.exp (k * a) ∧
      ∫ t in a..b, deriv (fun t : ℝ ↦ c * Real.exp (k * t)) t / (c * Real.exp (k * t)) =
        Real.log ((c * Real.exp (k * b)) / (c * Real.exp (k * a))) := by
  have hmono : MonotoneOn (fun t : ℝ ↦ c * Real.exp (k * t)) (Icc a b) := by
    intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hk)) hc.le
  have hpos : 0 < c * Real.exp (k * a) := mul_pos hc (Real.exp_pos _)
  have hquot :
      (fun t : ℝ ↦ deriv (fun u : ℝ ↦ c * Real.exp (k * u)) t / (c * Real.exp (k * t))) =
        fun _ ↦ k := by
    ext t
    have hmul : HasDerivAt (fun u : ℝ ↦ k * u) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    have hexp : HasDerivAt (fun u : ℝ ↦ c * Real.exp (k * u)) (c * (Real.exp (k * t) * k)) t :=
      (Real.hasDerivAt_exp (k * t)).comp t hmul |>.const_mul c
    rw [hexp.deriv]
    have hne : c * Real.exp (k * t) ≠ 0 := (mul_pos hc (Real.exp_pos _)).ne'
    field_simp [hne]
  refine ⟨hmono, hpos, ?_⟩
  rw [hquot, intervalIntegral.integral_const, smul_eq_mul]
  have hne_a : c * Real.exp (k * a) ≠ 0 := hpos.ne'
  have hne_b : c * Real.exp (k * b) ≠ 0 := (mul_pos hc (Real.exp_pos _)).ne'
  rw [Real.log_div hne_b hne_a, Real.log_mul hc.ne' (Real.exp_pos _).ne',
    Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

/-- **Strict-inequality witness (monotone jump)**: the indicator step function
`f x = if x < 1 / 2 then 0 else 1` is monotone on `Set.Icc (0 : ℝ) 1`, yet its derivative
integrates to `0 < 1 = f 1 - f 0`. -/
theorem stepJump_monotoneOn_and_intervalIntegral_deriv_lt :
    let f : ℝ → ℝ := fun x ↦ if x < (1 / 2 : ℝ) then 0 else 1
    MonotoneOn f (Icc 0 1) ∧
      ∫ t in (0 : ℝ)..1, deriv f t = 0 ∧
      f 1 - f 0 = 1 ∧
      ∫ t in (0 : ℝ)..1, deriv f t < f 1 - f 0 := by
  intro f
  have hmono : MonotoneOn f (Icc 0 1) := by
    intro x _ y _ hxy
    dsimp [f]
    split_ifs with hx hy hy <;> linarith
  have hint : ∫ t in (0 : ℝ)..1, deriv f t = 0 := by
    rw [intervalIntegral.integral_congr_ae ((step_deriv_eq_zero_ae 0 1).mono fun _ h _ ↦ h)]
    simp
  have hdiff : f 1 - f 0 = 1 := by
    dsimp [f]
    norm_num
  exact ⟨hmono, hint, hdiff, by linarith⟩

/-- **Strict-inequality witness (logarithmic jump)**: the positive monotone step function
`S x = if x < 1 / 2 then 1 else Real.exp 1` satisfies `∫ t in (0 : ℝ)..1, deriv S t / S t = 0`,
strictly less than `Real.log (S 1 / S 0) = 1`. -/
theorem stepJump_log_monotoneOn_and_intervalIntegral_deriv_div_lt :
    let S : ℝ → ℝ := fun x ↦ if x < (1 / 2 : ℝ) then 1 else Real.exp 1
    MonotoneOn S (Icc 0 1) ∧
      0 < S 0 ∧
      ∫ t in (0 : ℝ)..1, deriv S t / S t = 0 ∧
      Real.log (S 1 / S 0) = 1 ∧
      ∫ t in (0 : ℝ)..1, deriv S t / S t < Real.log (S 1 / S 0) := by
  intro S
  have hmono : MonotoneOn S (Icc 0 1) := by
    intro x _ y _ hxy
    dsimp [S]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Real.one_le_exp zero_le_one
    · linarith
    · exact le_rfl
  have hpos0 : 0 < S 0 := by
    dsimp [S]
    norm_num
  have hquot : ∀ t : ℝ, deriv S t = 0 → deriv S t / S t = 0 := fun t ht ↦ by
    rw [ht, zero_div]
  have hint : ∫ t in (0 : ℝ)..1, deriv S t / S t = 0 := by
    rw [intervalIntegral.integral_congr_ae
      ((step_deriv_eq_zero_ae 1 (Real.exp 1)).mono fun t ht _ ↦ hquot t ht)]
    simp
  have hlog : Real.log (S 1 / S 0) = 1 := by
    dsimp [S]
    norm_num
  exact ⟨hmono, hpos0, hint, hlog, by linarith⟩

/-- **Non-monotone counterexample**: for the decreasing step function
`g x = if x < 1 / 2 then 1 else 0` on `[0, 1]`, `g` is not monotone on `Set.Icc 0 1` and
Saks's inequality fails (`∫ t in (0 : ℝ)..1, deriv g t = 0 > -1 = g 1 - g 0`). -/
theorem stepDrop_not_monotoneOn_and_not_intervalIntegral_deriv_le :
    let g : ℝ → ℝ := fun x ↦ if x < (1 / 2 : ℝ) then 1 else 0
    ¬ MonotoneOn g (Icc 0 1) ∧
      ∫ t in (0 : ℝ)..1, deriv g t = 0 ∧
      g 1 - g 0 = -1 ∧
      ¬ (∫ t in (0 : ℝ)..1, deriv g t ≤ g 1 - g 0) := by
  intro g
  have hnot_mono : ¬ MonotoneOn g (Icc 0 1) := by
    intro hm
    have hle := hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [g] at hle
    norm_num at hle
  have hint : ∫ t in (0 : ℝ)..1, deriv g t = 0 := by
    rw [intervalIntegral.integral_congr_ae ((step_deriv_eq_zero_ae 1 0).mono fun _ h _ ↦ h)]
    simp
  have hdiff : g 1 - g 0 = -1 := by
    dsimp [g]
    norm_num
  exact ⟨hnot_mono, hint, hdiff, by linarith⟩

end Witnesses

end PaperLib.MeasureTheory
