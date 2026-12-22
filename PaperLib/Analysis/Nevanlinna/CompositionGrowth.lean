module

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction

import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.PolynomialComposition
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import PaperLib.Analysis.Nevanlinna.TwoValueConcentration
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Nevanlinna Growth of Meromorphic Compositions

This module establishes the foundational Nevanlinna value-distribution growth estimates for
compositions `z ↦ y (g z)` of a meromorphic function `y : ℂ → ℂ` with an entire function
`g : ℂ → ℂ`, completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Composition basics, base cases, and sharpness counterexamples**:
   - `meromorphic_comp_differentiable` and `meromorphic_comp_polynomial`: compositions of
     meromorphic functions with entire functions and polynomials are meromorphic.
   - `characteristic_comp_linear_mul` and `characteristic_comp_linear_mul_of_analyticAt`: exact
     radial rescaling identity for `z ↦ y (γ * z)` (`γ ≠ 0`), together with
     `isTranscendental_comp_linear_mul`.
   - `clunie_unintegratedCounting_comp_band_exp`: explicit verification of Clunie's annulus
     counting bound for `g = Complex.exp` via explicit logarithmic preimages.
   - `not_jankVolkmann_lower_of_leadingCoeff_lt`, `not_jankVolkmann_upper_of_lt_leadingCoeff`,
     `not_isTranscendental_comp_const_polynomial`, and
     `not_clunie_unintegratedCounting_comp_band_id`:
     sharpness counterexamples showing that none of the leading-coefficient, degree, or
     transcendence hypotheses can be weakened.
2. **Jank–Volkmann polynomial composition theorem (`jankVolkmann_characteristic_comp_polynomial`)**:
   for meromorphic `y : ℂ → ℂ` and a nonconstant polynomial `P : Polynomial ℂ`,
   `T(d₁ r ^ deg P, y) - K₁ ≤ T(r, y ∘ P) ≤ T(d₂ r ^ deg P, y) + K₂` for
   `0 < d₁ < ‖P.leadingCoeff‖ < d₂` (proved in `PolynomialComposition`), together with its
   consequences `characteristic_comp_polynomial_lower_bound`,
   `characteristic_comp_polynomial_upper_bound`, and `isTranscendental_comp_polynomial`.
3. **Clunie's composition counting theorem (`clunie_unintegratedCounting_comp_band`)**:
   for transcendental entire `g : ℂ → ℂ` and any `K : ℝ`, uniform lower bounds on
   `n(r, 1 / (g - ω))` across bands `r ∈ [R n, (R n)²]` and `R₀ ≤ ‖ω‖ ≤ r` (proved in
   `TwoValueConcentration`), yielding the growth-ratio results
   `clunie_characteristic_comp_div_shift_unbounded` and
   `clunie_characteristic_comp_frequently_ge`.

## Main declarations

* `ValueDistribution.meromorphic_comp_differentiable`
* `ValueDistribution.meromorphic_comp_polynomial`
* `ValueDistribution.characteristic_comp_linear_mul`
* `ValueDistribution.characteristic_comp_linear_mul_of_analyticAt`
* `ValueDistribution.isTranscendental_comp_linear_mul`
* `ValueDistribution.clunie_unintegratedCounting_comp_band_exp`
* `ValueDistribution.not_jankVolkmann_lower_of_leadingCoeff_lt`
* `ValueDistribution.not_jankVolkmann_upper_of_lt_leadingCoeff`
* `ValueDistribution.not_isTranscendental_comp_const_polynomial`
* `ValueDistribution.not_clunie_unintegratedCounting_comp_band_id`
* `ValueDistribution.jankVolkmann_characteristic_comp_polynomial`
* `ValueDistribution.characteristic_comp_polynomial_lower_bound`
* `ValueDistribution.characteristic_comp_polynomial_upper_bound`
* `ValueDistribution.isTranscendental_comp_polynomial`
* `ValueDistribution.clunie_unintegratedCounting_comp_band`
* `ValueDistribution.clunie_characteristic_comp_div_shift_unbounded`
* `ValueDistribution.clunie_characteristic_comp_frequently_ge`
-/

@[expose] public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Finset

open PaperLib.ValueDistribution

namespace ValueDistribution

/-! ### Section 1: Composition Basics, Base Cases, and Sharpness Counterexamples -/

section StandardAxioms

/-- Composition of a meromorphic function `y : ℂ → ℂ` with an entire function `g : ℂ → ℂ` is
meromorphic on `ℂ`. -/
theorem meromorphic_comp_differentiable {y g : ℂ → ℂ} (hy : Meromorphic y)
    (hg : Differentiable ℂ g) : Meromorphic (fun z ↦ y (g z)) := fun z ↦
  (hy (g z)).comp_analyticAt ((hg.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z))

/-- Composition of a meromorphic function `y : ℂ → ℂ` with a complex polynomial `P` is
meromorphic on `ℂ`. -/
theorem meromorphic_comp_polynomial {y : ℂ → ℂ} (hy : Meromorphic y) (P : Polynomial ℂ) :
    Meromorphic (fun z ↦ y (P.eval z)) :=
  meromorphic_comp_differentiable hy P.differentiable

private lemma meromorphicOrderAt_comp_const_mul {y : ℂ → ℂ} {γ : ℂ} (hγ : γ ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ y (γ * w)) z = meromorphicOrderAt y (γ * z) := by
  have hg : AnalyticAt ℂ (fun w : ℂ ↦ γ * w) z := by fun_prop
  have hderiv : deriv (fun w : ℂ ↦ γ * w) z ≠ 0 := by
    have hd : HasDerivAt (fun w : ℂ ↦ γ * w) γ z := by
      simpa using (hasDerivAt_id z).const_mul γ
    rw [hd.deriv]
    exact hγ
  exact meromorphicOrderAt_comp_of_deriv_ne_zero hg hderiv

private lemma divisor_comp_const_mul {y : ℂ → ℂ} {γ : ℂ} (hγ : γ ≠ 0) (z : ℂ) :
    divisor (fun w ↦ y (γ * w)) univ z = divisor y univ (γ * z) := by
  by_cases hy : Meromorphic y
  · have hy_comp : Meromorphic (fun w ↦ y (γ * w)) :=
      meromorphic_comp_differentiable hy (differentiable_id.const_mul γ)
    rw [divisor_apply hy_comp.meromorphicOn (mem_univ z),
      divisor_apply hy.meromorphicOn (mem_univ (γ * z)),
      meromorphicOrderAt_comp_const_mul hγ z]
  · have hy_comp : ¬ MeromorphicOn (fun w ↦ y (γ * w)) univ := by
      intro hcomp
      apply hy
      intro w
      have h1 : MeromorphicAt (fun u ↦ y (γ * u)) (γ⁻¹ * w) := hcomp (γ⁻¹ * w) (mem_univ _)
      have h2 := h1.comp_analyticAt (g := fun u : ℂ ↦ γ⁻¹ * u) (by fun_prop)
      simpa [Function.comp_def, mul_inv_cancel_left₀ hγ] using h2
    rw [divisor_eq_zero_of_not_meromorphicOn hy_comp,
      divisor_eq_zero_of_not_meromorphicOn (by simpa [Meromorphic] using hy)]

private lemma circleAverage_posLog_comp_const_mul {y : ℂ → ℂ} (γ : ℂ) (r : ℝ) :
    circleAverage (fun z ↦ posLog ‖y (γ * z)‖) 0 r =
      circleAverage (fun w ↦ posLog ‖y w‖) 0 (‖γ‖ * r) := by
  rw [circleAverage_def, circleAverage_eq_integral_add (Complex.arg γ)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmap : γ * circleMap 0 r θ = circleMap 0 (‖γ‖ * r) (θ + Complex.arg γ) := by
    have hγ_eq : (‖γ‖ : ℂ) * Complex.exp (Complex.arg γ * Complex.I) = γ :=
      Complex.norm_mul_exp_arg_mul_I γ
    simp only [circleMap, zero_add, Complex.ofReal_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    calc
      γ * (↑r * Complex.exp (↑θ * Complex.I))
          = ((↑‖γ‖ * Complex.exp (↑(Complex.arg γ) * Complex.I)) *
              (↑r * Complex.exp (↑θ * Complex.I))) := by rw [hγ_eq]
      _ = ↑‖γ‖ * ↑r *
          (Complex.exp (↑θ * Complex.I) * Complex.exp (↑(Complex.arg γ) * Complex.I)) := by
            ring
  rw [hmap]

private lemma logCounting_top_comp_const_mul {y : ℂ → ℂ} (hy : Meromorphic y) {γ : ℂ} (hγ : γ ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    logCounting (fun z ↦ y (γ * z)) ⊤ r =
      logCounting y ⊤ (‖γ‖ * r) - (poleMultiplicity y 0 : ℝ) * Real.log ‖γ‖ := by
  classical
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hγr_pos : 0 < ‖γ‖ * r := mul_pos hγ_pos hr
  have hneg_eq : ∀ z : ℂ, (divisor (fun w ↦ y (γ * w)) univ)⁻ z = (divisor y univ)⁻ (γ * z) := by
    intro z
    simp [Function.locallyFinsuppWithin.negPart_apply, divisor_comp_const_mul hγ z]
  have hy_comp : Meromorphic (fun w ↦ y (γ * w)) :=
    meromorphic_comp_differentiable hy (differentiable_id.const_mul γ)
  have hfin_y : ((divisor y univ)⁻.toClosedBall (‖γ‖ * r)).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall 0 |‖γ‖ * r|)
  let s : Finset ℂ := hfin_y.toFinset.image (fun w ↦ γ⁻¹ * w)
  have hsupp_comp : Function.support (fun z : ℂ ↦
      (((divisor (fun w ↦ y (γ * w)) univ)⁻.toClosedBall r z : ℤ) : ℝ) *
        Real.log (r * ‖z‖⁻¹)) ⊆ s := by
    intro z hz
    rw [Function.mem_support] at hz
    have hmem_cb : z ∈ closedBall (0 : ℂ) |r| := by
      by_contra hnot
      simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot] at hz
    have hmem_cb' : γ * z ∈ closedBall (0 : ℂ) |‖γ‖ * r| := by
      rw [mem_closedBall_zero_iff, abs_of_pos hr] at hmem_cb
      rw [mem_closedBall_zero_iff, abs_of_pos hγr_pos, norm_mul]
      exact mul_le_mul_of_nonneg_left hmem_cb hγ_pos.le
    have hsupp_y : γ * z ∈ ((divisor y univ)⁻.toClosedBall (‖γ‖ * r)).support := by
      rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem_cb']
      rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem_cb, hneg_eq] at hz
      intro h0
      exact hz (by simp [h0])
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨γ * z, hfin_y.mem_toFinset.mpr hsupp_y, by simp [hγ]⟩)
  have hsupp_y : Function.support (fun w : ℂ ↦
      (((divisor y univ)⁻.toClosedBall (‖γ‖ * r) w : ℤ) : ℝ) *
        Real.log (‖γ‖ * r * ‖w‖⁻¹)) ⊆ hfin_y.toFinset := by
    intro w hw
    rw [Function.mem_support] at hw
    refine hfin_y.mem_toFinset.mpr ?_
    rw [Function.mem_support]
    intro h0
    exact hw (by simp [h0])
  simp_rw [logCounting_top, Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]
  rw [finsum_eq_sum_of_support_subset _ hsupp_comp, finsum_eq_sum_of_support_subset _ hsupp_y,
    Finset.sum_image (fun x _ y' _ hxy ↦ by simpa [hγ] using congrArg (γ * ·) hxy)]
  have hsum_eq :
      ∑ w ∈ hfin_y.toFinset,
          (((divisor (fun u ↦ y (γ * u)) univ)⁻.toClosedBall r (γ⁻¹ * w) : ℤ) : ℝ) *
            Real.log (r * ‖γ⁻¹ * w‖⁻¹) =
        ∑ w ∈ hfin_y.toFinset,
          (((divisor y univ)⁻.toClosedBall (‖γ‖ * r) w : ℤ) : ℝ) *
            Real.log (‖γ‖ * r * ‖w‖⁻¹) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hmem_iff : γ⁻¹ * w ∈ closedBall (0 : ℂ) |r| ↔ w ∈ closedBall (0 : ℂ) |‖γ‖ * r| := by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, abs_of_pos hr, abs_of_pos hγr_pos,
        norm_mul, norm_inv]
      constructor
      · intro hle
        calc ‖w‖ = ‖γ‖ * (‖γ‖⁻¹ * ‖w‖) := by field_simp [hγ_pos.ne']
          _ ≤ ‖γ‖ * r := mul_le_mul_of_nonneg_left hle hγ_pos.le
      · intro hle
        calc ‖γ‖⁻¹ * ‖w‖ ≤ ‖γ‖⁻¹ * (‖γ‖ * r) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hγ_pos.le)
          _ = r := by field_simp [hγ_pos.ne']
    by_cases hw_mem : w ∈ closedBall (0 : ℂ) |‖γ‖ * r|
    · have hw_mem' : γ⁻¹ * w ∈ closedBall (0 : ℂ) |r| := hmem_iff.mpr hw_mem
      rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hw_mem',
        Function.locallyFinsuppWithin.toClosedBall_eval_within _ hw_mem,
        hneg_eq, mul_inv_cancel_left₀ hγ]
      congr 2
      rw [norm_mul, norm_inv, mul_inv, inv_inv]
      ring
    · have hw_mem' : γ⁻¹ * w ∉ closedBall (0 : ℂ) |r| := fun h ↦ hw_mem (hmem_iff.mp h)
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw_mem',
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw_mem]
      simp
  rw [hsum_eq]
  have h0_eq : ((divisor (fun u ↦ y (γ * u)) univ)⁻ 0 : ℝ) = (poleMultiplicity y 0 : ℝ) := by
    have h1 : (poleMultiplicity y 0 : ℤ) = (divisor y univ)⁻ 0 := by
      rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega
    have h2 : (divisor (fun u ↦ y (γ * u)) univ)⁻ 0 = (divisor y univ)⁻ 0 := by
      simpa using hneg_eq 0
    rw [h2, ← h1]
    simp
  have h0_eq' : ((divisor y univ)⁻ 0 : ℝ) = (poleMultiplicity y 0 : ℝ) := by
    have h1 : (poleMultiplicity y 0 : ℤ) = (divisor y univ)⁻ 0 := by
      rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega
    exact_mod_cast h1.symm
  rw [h0_eq, h0_eq', Real.log_mul hγ_pos.ne' hr.ne']
  ring

/-- Exact radial rescaling identity for the Nevanlinna characteristic of `z ↦ y (γ * z)`:
for `y : ℂ → ℂ` meromorphic, `γ ≠ 0`, and `0 < r`,
`T(r, y (γ * ·)) = T(‖γ‖ * r, y) - poleMultiplicity y 0 * log ‖γ‖`. -/
theorem characteristic_comp_linear_mul {y : ℂ → ℂ} (hy : Meromorphic y) {γ : ℂ} (hγ : γ ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    characteristic (fun z ↦ y (γ * z)) ⊤ r =
      characteristic y ⊤ (‖γ‖ * r) - (poleMultiplicity y 0 : ℝ) * Real.log ‖γ‖ := by
  simp only [characteristic, Pi.add_apply, proximity_top]
  rw [circleAverage_posLog_comp_const_mul γ r, logCounting_top_comp_const_mul hy hγ hr]
  ring

/-- Radial rescaling identity when `y` is analytic at `0`:
`T(r, y (γ * ·)) = T(‖γ‖ * r, y)`. -/
theorem characteristic_comp_linear_mul_of_analyticAt {y : ℂ → ℂ} (hy : Meromorphic y)
    (hy0 : AnalyticAt ℂ y 0) {γ : ℂ} (hγ : γ ≠ 0) {r : ℝ} (hr : 0 < r) :
    characteristic (fun z ↦ y (γ * z)) ⊤ r = characteristic y ⊤ (‖γ‖ * r) := by
  rw [characteristic_comp_linear_mul hy hγ hr, poleMultiplicity_eq_zero_of_analyticAt hy0]
  simp

/-- Rescaling the argument of a transcendental meromorphic function by `γ ≠ 0` preserves
transcendence. -/
theorem isTranscendental_comp_linear_mul {y : ℂ → ℂ} (hy : IsTranscendental y) {γ : ℂ}
    (hγ : γ ≠ 0) : IsTranscendental (fun z ↦ y (γ * z)) := by
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hm : Meromorphic (fun z ↦ y (γ * z)) :=
    meromorphic_comp_differentiable hy.meromorphic (differentiable_id.const_mul γ)
  set c : ℝ := (poleMultiplicity y 0 : ℝ) * Real.log ‖γ‖
  have hev_T : ∀ᶠ r : ℝ in atTop,
      characteristic (fun z ↦ y (γ * z)) ⊤ r = characteristic y ⊤ (‖γ‖ * r) - c :=
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
      characteristic_comp_linear_mul hy.meromorphic hγ hr
  have hcomp_atTop : Tendsto (fun r : ℝ ↦ ‖γ‖ * r) atTop atTop :=
    tendsto_id.const_mul_atTop hγ_pos
  have htend : Tendsto (fun r : ℝ ↦ characteristic (fun z ↦ y (γ * z)) ⊤ r) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hev_T
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
      ((hy.tendsto_characteristic_top_atTop.comp hcomp_atTop).eventually_ge_atTop (M + c))
    refine ⟨max R₁ R₂, fun r hr ↦ ?_⟩
    have h1 := hR₁ r ((le_max_left _ _).trans hr)
    have h2 := hR₂ r ((le_max_right _ _).trans hr)
    dsimp only [Function.comp_apply] at h2
    linarith
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < characteristic (fun z ↦ y (γ * z)) ⊤ r :=
    htend.eventually_gt_atTop 0
  have hratio : Tendsto (fun r : ℝ ↦ Real.log r / characteristic (fun z ↦ y (γ * z)) ⊤ r)
      atTop (𝓝 0) := by
    have hlog_sub : Tendsto (fun r : ℝ ↦ Real.log (‖γ‖ * r) / characteristic y ⊤ (‖γ‖ * r))
        atTop (𝓝 0) := hy.2.2.comp hcomp_atTop
    have h_inv_T : Tendsto (fun r : ℝ ↦ 1 / characteristic y ⊤ (‖γ‖ * r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hy.tendsto_characteristic_top_atTop.comp hcomp_atTop)
    have hnum : Tendsto (fun r : ℝ ↦ Real.log r / characteristic y ⊤ (‖γ‖ * r)) atTop (𝓝 0) := by
      have heq : (fun r : ℝ ↦ Real.log r / characteristic y ⊤ (‖γ‖ * r)) =ᶠ[atTop]
          fun r : ℝ ↦ Real.log (‖γ‖ * r) / characteristic y ⊤ (‖γ‖ * r) -
            Real.log ‖γ‖ * (1 / characteristic y ⊤ (‖γ‖ * r)) :=
        (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
          dsimp only
          rw [Real.log_mul hγ_pos.ne' hr.ne']; ring
      simpa using (hlog_sub.sub (h_inv_T.const_mul (Real.log ‖γ‖))).congr' heq.symm
    have hden : Tendsto (fun r : ℝ ↦
        characteristic y ⊤ (‖γ‖ * r) / characteristic (fun z ↦ y (γ * z)) ⊤ r) atTop (𝓝 1) := by
      have heq : (fun r : ℝ ↦
          characteristic y ⊤ (‖γ‖ * r) / characteristic (fun z ↦ y (γ * z)) ⊤ r) =ᶠ[atTop]
          fun r : ℝ ↦ 1 / (1 - c * (1 / characteristic y ⊤ (‖γ‖ * r))) := by
        filter_upwards [hev_T,
          (hy.tendsto_characteristic_top_atTop.comp hcomp_atTop).eventually_gt_atTop (max |c| 1)]
          with r hrT hT_big
        dsimp only [Function.comp_apply] at hT_big
        have hT_pos : 0 < characteristic y ⊤ (‖γ‖ * r) := by linarith [le_max_right |c| 1]
        have hsub_ne : characteristic y ⊤ (‖γ‖ * r) - c ≠ 0 := by
          have hle : c ≤ |c| := le_abs_self c
          have hle2 : |c| ≤ max |c| 1 := le_max_left _ _
          linarith
        rw [hrT]
        field_simp [hT_pos.ne', hsub_ne]
      have hlim1 : Tendsto (fun r : ℝ ↦ 1 / (1 - c * (1 / characteristic y ⊤ (‖γ‖ * r))))
          atTop (𝓝 (1 / (1 - c * 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub (h_inv_T.const_mul c)) (by norm_num)
      simpa using hlim1.congr' heq.symm
    have hmul : Tendsto (fun r : ℝ ↦
        (Real.log r / characteristic y ⊤ (‖γ‖ * r)) *
          (characteristic y ⊤ (‖γ‖ * r) / characteristic (fun z ↦ y (γ * z)) ⊤ r))
        atTop (𝓝 (0 * 1)) := hnum.mul hden
    have heq2 : (fun r : ℝ ↦
        (Real.log r / characteristic y ⊤ (‖γ‖ * r)) *
          (characteristic y ⊤ (‖γ‖ * r) / characteristic (fun z ↦ y (γ * z)) ⊤ r)) =ᶠ[atTop]
        fun r : ℝ ↦ Real.log r / characteristic (fun z ↦ y (γ * z)) ⊤ r := by
      filter_upwards [hpos,
        (hy.tendsto_characteristic_top_atTop.comp hcomp_atTop).eventually_gt_atTop 0]
        with r hr_comp hT_pos
      dsimp only [Function.comp_apply] at hT_pos
      field_simp [hT_pos.ne', hr_comp.ne']
    simpa using hmul.congr' heq2
  exact ⟨hm, hpos, hratio⟩

private lemma real_log_lt_half_of_pos {x : ℝ} (hx : 0 < x) : Real.log x < x / 2 := by
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hx)
  have h2 : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [← Real.log_mul (half_pos hx).ne' two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    have hexp := Real.sum_le_exp_of_nonneg zero_le_one 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hexp
    linarith
  linarith

private lemma characteristic_cexp_top_local {r : ℝ} (hr : 0 ≤ r) :
    characteristic Complex.exp ⊤ r = r / Real.pi := by
  rw [characteristic_top_eq_proximity_of_differentiable Complex.differentiable_exp r,
    proximity_top, circleAverage_def, smul_eq_mul]
  have hfn : (fun θ : ℝ ↦ posLog ‖Complex.exp (circleMap 0 r θ)‖) =
      fun θ : ℝ ↦ max (r * cos θ) 0 := by
    ext θ
    have hre : (circleMap (0 : ℂ) r θ).re = r * cos θ := by
      rw [circleMap, zero_add, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp [Complex.norm_exp, hre, Real.posLog_def, max_comm]
  rw [hfn]
  have hcont : Continuous fun θ : ℝ ↦ max (r * cos θ) 0 :=
    (continuous_const.mul continuous_cos).max continuous_const
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ max (r * cos θ) 0) MeasureTheory.volume 0 (π / 2) :=
    hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ max (r * cos θ) 0)
      MeasureTheory.volume (π / 2) (3 * π / 2) := hcont.intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ : ℝ ↦ max (r * cos θ) 0)
      MeasureTheory.volume (3 * π / 2) (2 * π) := hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hi1 : ∫ θ in (0 : ℝ)..(π / 2), max (r * cos θ) 0 = r := by
    have hcongr : ∫ θ in (0 : ℝ)..(π / 2), max (r * cos θ) 0 =
        ∫ θ in (0 : ℝ)..(π / 2), r * cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
      exact max_eq_left (mul_nonneg hr (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩))
    rw [hcongr, intervalIntegral.integral_const_mul, integral_cos, sin_pi_div_two, sin_zero,
      sub_zero, mul_one]
  have hi2 : ∫ θ in (π / 2)..(3 * π / 2), max (r * cos θ) 0 = 0 := by
    have hcongr : ∫ θ in (π / 2)..(3 * π / 2), max (r * cos θ) 0 =
        ∫ θ in (π / 2)..(3 * π / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by linarith [pi_pos] : π / 2 ≤ 3 * π / 2)] at hθ
      have hcos : cos θ ≤ 0 := by
        have hsin := sin_nonneg_of_mem_Icc (x := θ - π / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rwa [sin_sub_pi_div_two, neg_nonneg] at hsin
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr hcos)
    rw [hcongr, intervalIntegral.integral_zero]
  have hi3 : ∫ θ in (3 * π / 2)..(2 * π), max (r * cos θ) 0 = r := by
    have hcongr : ∫ θ in (3 * π / 2)..(2 * π), max (r * cos θ) 0 =
        ∫ θ in (3 * π / 2)..(2 * π), r * cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by linarith [pi_pos] : 3 * π / 2 ≤ 2 * π)] at hθ
      have hcos : 0 ≤ cos θ := by
        rw [← cos_sub_two_pi]
        exact cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [pi_pos, hθ.2]⟩
      exact max_eq_left (mul_nonneg hr hcos)
    rw [hcongr, intervalIntegral.integral_const_mul, integral_cos, sin_two_pi,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    ring
  rw [hi1, hi2, hi3]
  field_simp [pi_pos.ne']
  ring

private lemma finite_poles_in_closedBall_local (f : ℂ → ℂ) (r : ℝ) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}.Finite := by
  refine (Function.locallyFinsuppWithin.finiteSupport ((divisor f univ).toClosedBall r)
    (isCompact_closedBall (0 : ℂ) |r|)).subset fun z hz ↦ ?_
  have hzr : z ∈ closedBall (0 : ℂ) |r| := closedBall_subset_closedBall (le_abs_self r) hz.1
  rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
  intro h0
  have hpm : poleMultiplicity f z = 0 := by
    rw [poleMultiplicity_def, h0]
    simp
  linarith [hz.2]

private lemma unintegratedCounting_eq_sum_of_subset_local (f : ℂ → ℂ) (r : ℝ) {s : Finset ℂ}
    (hs : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z} ⊆ s) :
    unintegratedCounting f r =
      ∑ z ∈ s, (closedBall (0 : ℂ) r).indicator (fun w ↦ (poleMultiplicity f w : ℝ)) z := by
  classical
  rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset _
    (t := s.filter (· ∈ closedBall (0 : ℂ) r))
    (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hs ⟨hz.1, Nat.pos_of_ne_zero fun h0 ↦ hz.2 (by simp [h0])⟩, hz.1⟩))
    (fun z hz ↦ (Finset.mem_filter.mp hz).2), Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ ↦ by
    by_cases hmem : z ∈ closedBall (0 : ℂ) r <;> simp [Set.indicator, hmem]

/-- Unmarked base-case witness under standard Lean axioms (`g = Complex.exp`): for any `K : ℝ`,
Clunie's radial-band counting estimate holds explicitly via logarithmic preimages. -/
theorem clunie_unintegratedCounting_comp_band_exp (K : ℝ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ R : ℕ → ℝ, StrictMono R ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, R₀ ≤ R n) ∧
      ∀ n : ℕ, ∀ r ∈ Set.Icc (R n) ((R n) ^ 2), ∀ ω : ℂ,
        R₀ ≤ ‖ω‖ → ‖ω‖ ≤ r →
        K < unintegratedCounting (fun z ↦ (Complex.exp z - ω)⁻¹) r := by
  let N : ℕ := Nat.ceil (max K 0) + 1
  have hK_lt_N : K < (N : ℝ) := by
    have h1 : K ≤ (Nat.ceil (max K 0) : ℝ) := (le_max_left K 0).trans (Nat.le_ceil _)
    push_cast [N]
    linarith
  let R₀ : ℝ := 2 * (Real.pi + 2 * Real.pi * (N : ℝ) + 2)
  have hR₀_ge2 : 2 ≤ R₀ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hR₀_pos : 0 < R₀ := by linarith
  let R : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ)
  have hR_mono : StrictMono R := fun a b hab ↦ by
    dsimp only [R]
    have hcast : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith
  have hR_tend : Tendsto R atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  refine ⟨R₀, hR₀_pos, R, hR_mono, hR_tend,
    fun n ↦ by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
  intro n r hr ω hω_lo hω_hi
  have hr_ge_R₀ : R₀ ≤ r :=
    (show R₀ ≤ R n by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]).trans hr.1
  have hr_ge2 : 2 ≤ r := hR₀_ge2.trans hr_ge_R₀
  have hω_ge2 : 2 ≤ ‖ω‖ := hR₀_ge2.trans hω_lo
  have hω_ne : ω ≠ 0 := norm_pos_iff.mp (by linarith)
  let z : ℕ → ℂ := fun k ↦ Complex.log ω + (2 * Real.pi * (k : ℝ) : ℝ) * Complex.I
  have hz_inj : Function.Injective z := by
    intro a b hab
    have him := congrArg Complex.im hab
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
    have hpi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have heq : (a : ℝ) = (b : ℝ) := by
      have : 2 * Real.pi * (a : ℝ) = 2 * Real.pi * (b : ℝ) := by linarith
      exact mul_left_cancel₀ hpi_ne this
    exact Nat.cast_injective heq
  have hz_mem : ∀ k ∈ Finset.range N, z k ∈ closedBall (0 : ℂ) r := fun k hk ↦ by
    have hk_lt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
    rw [mem_closedBall_zero_iff]
    have hlog_norm : ‖Complex.log ω‖ ≤ Real.log ‖ω‖ + Real.pi := by
      have hre : |(Complex.log ω).re| = Real.log ‖ω‖ := by
        rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg (by linarith))]
      have him : |(Complex.log ω).im| ≤ Real.pi := by
        rw [Complex.log_im]; exact Complex.abs_arg_le_pi ω
      calc ‖Complex.log ω‖
          ≤ |(Complex.log ω).re| + |(Complex.log ω).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ Real.log ‖ω‖ + Real.pi := by linarith
    have hlog_le : Real.log ‖ω‖ ≤ Real.log r := Real.log_le_log (by linarith) hω_hi
    have hlog_half : Real.log r < r / 2 := real_log_lt_half_of_pos (by linarith)
    have hterm : ‖((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I‖ = 2 * Real.pi * (k : ℝ) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hlt_r : ‖z k‖ < r := by
      calc ‖z k‖
          ≤ ‖Complex.log ω‖ + ‖((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ ≤ (Real.log r + Real.pi) + 2 * Real.pi * (k : ℝ) := by linarith
        _ < r / 2 + Real.pi + 2 * Real.pi * (N : ℝ) := by nlinarith [Real.pi_pos]
        _ ≤ r / 2 + R₀ / 2 := by dsimp only [R₀]; linarith
        _ ≤ r := by linarith
    exact hlt_r.le
  have hz_pm : ∀ k ∈ Finset.range N,
      1 ≤ poleMultiplicity (fun w ↦ (Complex.exp w - ω)⁻¹) (z k) := fun k _ ↦ by
    change 1 ≤ poleMultiplicity (fun w ↦ Complex.exp w - ω)⁻¹ (z k)
    rw [poleMultiplicity_inv_eq_zeroMultiplicity, zeroMultiplicity_def]
    let g : ℂ → ℂ := fun w ↦ Complex.exp w - ω
    have han : AnalyticOnNhd ℂ g univ :=
      (Complex.differentiable_exp.sub (differentiable_const ω)).differentiableOn.analyticOnNhd
        isOpen_univ
    have hgz : g (z k) = 0 := by
      dsimp only [g, z]
      rw [Complex.exp_add, Complex.exp_log hω_ne,
        show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul_two_pi_mul_I, mul_one, sub_self]
    have hderiv : deriv g (z k) ≠ 0 := by
      have h1 : deriv g (z k) = Complex.exp (z k) := by
        change deriv (fun w ↦ Complex.exp w - ω) (z k) = Complex.exp (z k)
        rw [deriv_sub_const, Complex.deriv_exp]
      rw [h1]
      exact Complex.exp_ne_zero _
    have hord := (han (z k) (mem_univ _)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hgz hderiv
    rw [han.divisor_apply (mem_univ (z k)), hord]
    simp
  let S : Finset ℂ := (Finset.range N).image z
  have hS_sub : ∀ w ∈ S, w ∈ closedBall (0 : ℂ) r := fun w hw ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    exact hz_mem k hk
  have hle_sum : (S.card : ℝ) ≤ unintegratedCounting (fun u ↦ (Complex.exp u - ω)⁻¹) r := by
    classical
    have hfin := finite_poles_in_closedBall_local (fun u ↦ (Complex.exp u - ω)⁻¹) r
    let A : Finset ℂ := S ∪ hfin.toFinset
    rw [unintegratedCounting_eq_sum_of_subset_local _ r
      (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hw)))]
    calc (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ w ∈ S, (closedBall (0 : ℂ) r).indicator
          (fun u ↦ (poleMultiplicity (fun v ↦ (Complex.exp v - ω)⁻¹) u : ℝ)) w := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
        rw [Set.indicator_of_mem (hS_sub (z k) hw)]
        exact_mod_cast hz_pm k hk
      _ ≤ ∑ w ∈ A, (closedBall (0 : ℂ) r).indicator
          (fun u ↦ (poleMultiplicity (fun v ↦ (Complex.exp v - ω)⁻¹) u : ℝ)) w :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _)
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_range]
  rw [hScard] at hle_sum
  linarith

/-- Sharpness counterexample for `jankVolkmann_characteristic_comp_polynomial`: dropping
`d₁ < ‖P.leadingCoeff‖` fails on `y = Complex.exp`, `P = Polynomial.X`, and any `1 < d₁`. -/
theorem not_jankVolkmann_lower_of_leadingCoeff_lt {d₁ : ℝ} (hd₁ : 1 < d₁) :
    ¬ ∃ K₁ : ℝ, ∀ᶠ r : ℝ in Filter.atTop,
      characteristic Complex.exp ⊤ (d₁ * r ^ (Polynomial.X : Polynomial ℂ).natDegree) - K₁ ≤
        characteristic (fun z ↦ Complex.exp ((Polynomial.X : Polynomial ℂ).eval z)) ⊤ r := by
  rintro ⟨K₁, hK₁⟩
  have hdeg : (Polynomial.X : Polynomial ℂ).natDegree = 1 := Polynomial.natDegree_X
  have hev : ∀ᶠ r : ℝ in atTop, (d₁ - 1) / Real.pi * r ≤ K₁ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hK₁] with r hr1 hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hd1r0 : 0 ≤ d₁ * r ^ (Polynomial.X : Polynomial ℂ).natDegree := by
      rw [hdeg, pow_one]; exact mul_nonneg (zero_le_one.trans hd₁.le) hr0
    have heval : (fun z ↦ Complex.exp ((Polynomial.X : Polynomial ℂ).eval z)) = Complex.exp := by
      ext z; simp
    rw [heval, characteristic_cexp_top_local hd1r0, characteristic_cexp_top_local hr0,
      hdeg, pow_one] at hr
    rw [show (d₁ - 1) / Real.pi * r = d₁ * r / Real.pi - r / Real.pi by ring]
    linarith
  have hc_pos : 0 < (d₁ - 1) / Real.pi := div_pos (sub_pos.mpr hd₁) Real.pi_pos
  obtain ⟨r, hr1, hr2⟩ :=
    ((tendsto_id.const_mul_atTop hc_pos).eventually_gt_atTop K₁ |>.and hev).exists
  dsimp only [id] at hr1
  linarith

/-- Sharpness counterexample for `jankVolkmann_characteristic_comp_polynomial`: dropping
`‖P.leadingCoeff‖ < d₂` fails on `y = Complex.exp`, `P = Polynomial.X`, and any `0 < d₂ < 1`. -/
theorem not_jankVolkmann_upper_of_lt_leadingCoeff {d₂ : ℝ} (hd₂0 : 0 < d₂) (hd₂ : d₂ < 1) :
    ¬ ∃ K₂ : ℝ, ∀ᶠ r : ℝ in Filter.atTop,
      characteristic (fun z ↦ Complex.exp ((Polynomial.X : Polynomial ℂ).eval z)) ⊤ r ≤
        characteristic Complex.exp ⊤ (d₂ * r ^ (Polynomial.X : Polynomial ℂ).natDegree) + K₂ := by
  rintro ⟨K₂, hK₂⟩
  have hdeg : (Polynomial.X : Polynomial ℂ).natDegree = 1 := Polynomial.natDegree_X
  have hev : ∀ᶠ r : ℝ in atTop, (1 - d₂) / Real.pi * r ≤ K₂ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hK₂] with r hr1 hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hd2r0 : 0 ≤ d₂ * r ^ (Polynomial.X : Polynomial ℂ).natDegree := by
      rw [hdeg, pow_one]; exact mul_nonneg hd₂0.le hr0
    have heval : (fun z ↦ Complex.exp ((Polynomial.X : Polynomial ℂ).eval z)) = Complex.exp := by
      ext z; simp
    rw [heval, characteristic_cexp_top_local hd2r0, characteristic_cexp_top_local hr0,
      hdeg, pow_one] at hr
    rw [show (1 - d₂) / Real.pi * r = r / Real.pi - d₂ * r / Real.pi by ring]
    linarith
  have hc_pos : 0 < (1 - d₂) / Real.pi := div_pos (sub_pos.mpr hd₂) Real.pi_pos
  obtain ⟨r, hr1, hr2⟩ :=
    ((tendsto_id.const_mul_atTop hc_pos).eventually_gt_atTop K₂ |>.and hev).exists
  dsimp only [id] at hr1
  linarith

/-- Sharpness counterexample for polynomial-composition transcendence preservation: dropping
`1 ≤ P.natDegree` fails for any constant polynomial `Polynomial.C c`. -/
theorem not_isTranscendental_comp_const_polynomial (c : ℂ) :
    ¬ IsTranscendental (fun z ↦ Complex.exp ((Polynomial.C c).eval z)) := by
  simpa using not_isTranscendental_const (Complex.exp c)

/-- Sharpness counterexample for `clunie_unintegratedCounting_comp_band`: replacing
transcendental entire `g` by the nonconstant polynomial `id` fails for `K = 1`. -/
theorem not_clunie_unintegratedCounting_comp_band_id :
    ¬ ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ R : ℕ → ℝ, StrictMono R ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, R₀ ≤ R n) ∧
      ∀ n : ℕ, ∀ r ∈ Set.Icc (R n) ((R n) ^ 2), ∀ ω : ℂ,
        R₀ ≤ ‖ω‖ → ‖ω‖ ≤ r →
        (1 : ℝ) < unintegratedCounting (fun z ↦ (id z - ω)⁻¹) r := by
  rintro ⟨R₀, hR₀, R, _, hR_tend, hR_ge, hbound⟩
  obtain ⟨n, hn⟩ := (hR_tend.eventually_ge_atTop 1).exists
  have hRn_ge1 : 1 ≤ R n := hn
  have hRn_sq : R n ≤ (R n) ^ 2 := by nlinarith
  have hlt := hbound n (R n) ⟨le_rfl, hRn_sq⟩ (R₀ : ℂ)
    (by simp [Complex.norm_real, Real.norm_of_nonneg hR₀.le])
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hR₀.le] using hR_ge n)
  have hle_one : unintegratedCounting (fun z ↦ (id z - (R₀ : ℂ))⁻¹) (R n) ≤ 1 := by
    classical
    have hpm : ∀ z : ℂ, poleMultiplicity (fun w ↦ (id w - (R₀ : ℂ))⁻¹) z ≤
        if z = (R₀ : ℂ) then 1 else 0 := fun z ↦ by
      change poleMultiplicity (fun w ↦ id w - (R₀ : ℂ))⁻¹ z ≤ _
      rw [poleMultiplicity_inv_eq_zeroMultiplicity, zeroMultiplicity_def]
      by_cases hz : z = (R₀ : ℂ)
      · subst hz
        have h1 : divisor (fun w : ℂ ↦ id w - (R₀ : ℂ)) univ (R₀ : ℂ) = 1 := by
          simpa [id] using divisor_sub_const_self (𝕜 := ℂ) (z₀ := (R₀ : ℂ)) (U := univ)
            (mem_univ _)
        rw [h1]; simp
      · have h0 : divisor (fun w : ℂ ↦ id w - (R₀ : ℂ)) univ z = 0 := by
          simpa [id, hz] using divisor_sub_const_of_ne (𝕜 := ℂ) (U := univ) (z₀ := (R₀ : ℂ)) hz
        rw [h0]; simp [hz]
    have hsupp : {z : ℂ | z ∈ closedBall (0 : ℂ) (R n) ∧
        0 < poleMultiplicity (fun w ↦ (id w - (R₀ : ℂ))⁻¹) z} ⊆
        (({(R₀ : ℂ)} : Finset ℂ) : Set ℂ) := by
      intro z ⟨_, hz⟩
      have hle := hpm z
      by_cases hzr : z = (R₀ : ℂ)
      · exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr hzr)
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hzr] at hle
        exact False.elim (hz.not_ge hle)
    rw [unintegratedCounting_eq_sum_of_subset_local _ (R n) hsupp, Finset.sum_singleton]
    by_cases hmem : (R₀ : ℂ) ∈ closedBall (0 : ℂ) (R n)
    · rw [Set.indicator_of_mem hmem]
      exact_mod_cast (by simpa using hpm (R₀ : ℂ))
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le_one
  linarith

end StandardAxioms

/-! ### Section 2: Jank–Volkmann Characteristic Bound for Polynomial Compositions -/

/-- **Jank–Volkmann Characteristic Bound for Polynomial Compositions** (G. Jank and L. Volkmann,
*Einführung in die Theorie der ganzen und meromorphen Funktionen mit Anwendungen auf
Differentialgleichungen*, Birkhäuser, 1985, §14, Satz 14.1 & Satz 14.4).

For any meromorphic function `y : ℂ → ℂ`, any nonconstant polynomial `P : Polynomial ℂ`
(`1 ≤ P.natDegree`), and any `0 < d₁ < ‖P.leadingCoeff‖ < d₂`, the Nevanlinna characteristic of
`z ↦ y (P.eval z)` satisfies
`T(d₁ * r ^ P.natDegree, y) - K₁ ≤ T(r, y ∘ P) ≤ T(d₂ * r ^ P.natDegree, y) + K₂`
for constants `K₁, K₂ : ℝ` and all sufficiently large `r`. -/
theorem jankVolkmann_characteristic_comp_polynomial
    {y : ℂ → ℂ} (hy : Meromorphic y) {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree)
    {d₁ d₂ : ℝ} (hd₁0 : 0 < d₁) (hd₁ : d₁ < ‖P.leadingCoeff‖)
    (hd₂ : ‖P.leadingCoeff‖ < d₂) :
    ∃ K₁ K₂ : ℝ, ∀ᶠ r : ℝ in Filter.atTop,
      characteristic y ⊤ (d₁ * r ^ P.natDegree) - K₁ ≤
        characteristic (fun z ↦ y (P.eval z)) ⊤ r ∧
      characteristic (fun z ↦ y (P.eval z)) ⊤ r ≤
        characteristic y ⊤ (d₂ * r ^ P.natDegree) + K₂ :=
  characteristic_comp_polynomial_bounds hy hdeg hd₁0 hd₁ hd₂

/-- Lower Nevanlinna characteristic bound for composition with a nonconstant polynomial `P` at
radius scale `‖P.leadingCoeff‖ / 2 * r ^ P.natDegree`. -/
theorem characteristic_comp_polynomial_lower_bound
    {y : ℂ → ℂ} (hy : Meromorphic y) {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree) :
    ∃ K₁ : ℝ, ∀ᶠ r : ℝ in Filter.atTop,
      characteristic y ⊤ (‖P.leadingCoeff‖ / 2 * r ^ P.natDegree) - K₁ ≤
        characteristic (fun z ↦ y (P.eval z)) ⊤ r := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hlead : 0 < ‖P.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  obtain ⟨K₁, _, hK⟩ := jankVolkmann_characteristic_comp_polynomial hy hdeg
    (d₁ := ‖P.leadingCoeff‖ / 2) (d₂ := 2 * ‖P.leadingCoeff‖)
    (by linarith) (by linarith) (by linarith)
  exact ⟨K₁, hK.mono fun _ h ↦ h.1⟩

/-- Upper Nevanlinna characteristic bound for composition with a nonconstant polynomial `P` at
radius scale `2 * ‖P.leadingCoeff‖ * r ^ P.natDegree`. -/
theorem characteristic_comp_polynomial_upper_bound
    {y : ℂ → ℂ} (hy : Meromorphic y) {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree) :
    ∃ K₂ : ℝ, ∀ᶠ r : ℝ in Filter.atTop,
      characteristic (fun z ↦ y (P.eval z)) ⊤ r ≤
        characteristic y ⊤ (2 * ‖P.leadingCoeff‖ * r ^ P.natDegree) + K₂ := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hlead : 0 < ‖P.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  obtain ⟨_, K₂, hK⟩ := jankVolkmann_characteristic_comp_polynomial hy hdeg
    (d₁ := ‖P.leadingCoeff‖ / 2) (d₂ := 2 * ‖P.leadingCoeff‖)
    (by linarith) (by linarith) (by linarith)
  exact ⟨K₂, hK.mono fun _ h ↦ h.2⟩

/-- Precomposing a transcendental meromorphic function `y : ℂ → ℂ` with a nonconstant polynomial
`P` yields a transcendental meromorphic function `z ↦ y (P.eval z)`. -/
theorem isTranscendental_comp_polynomial
    {y : ℂ → ℂ} (hy : IsTranscendental y) {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree) :
    IsTranscendental (fun z ↦ y (P.eval z)) := by
  have hm : Meromorphic (fun z ↦ y (P.eval z)) := meromorphic_comp_polynomial hy.meromorphic P
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  let d₁ : ℝ := ‖P.leadingCoeff‖ / 2
  have hd₁ : 0 < d₁ := by
    dsimp only [d₁]
    exact half_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0))
  obtain ⟨K₁, hK₁⟩ := characteristic_comp_polynomial_lower_bound hy.meromorphic hdeg
  let φ : ℝ → ℝ := fun r ↦ d₁ * r ^ P.natDegree
  have hφ_atTop : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max 1 (M / d₁), fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hrM : M / d₁ ≤ r := (le_max_right _ _).trans hr
    have hpow : r ≤ r ^ P.natDegree := le_self_pow₀ hr1 (by omega)
    calc M = d₁ * (M / d₁) := by field_simp [hd₁.ne']
      _ ≤ d₁ * r := mul_le_mul_of_nonneg_left hrM hd₁.le
      _ ≤ d₁ * r ^ P.natDegree := mul_le_mul_of_nonneg_left hpow hd₁.le
  have hTφ_atTop : Tendsto (fun r : ℝ ↦ characteristic y ⊤ (φ r)) atTop atTop :=
    hy.tendsto_characteristic_top_atTop.comp hφ_atTop
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < characteristic (fun z ↦ y (P.eval z)) ⊤ r := by
    filter_upwards [hK₁, hTφ_atTop.eventually_gt_atTop K₁] with r hr1 hr2
    linarith
  have hratio : Tendsto (fun r : ℝ ↦ Real.log r / characteristic (fun z ↦ y (P.eval z)) ⊤ r)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦
        2 * (Real.log (φ r) / characteristic y ⊤ (φ r) +
          |Real.log d₁| / characteristic y ⊤ (φ r))) atTop (𝓝 0) := by
      have ha : Tendsto (fun r : ℝ ↦ Real.log (φ r) / characteristic y ⊤ (φ r)) atTop (𝓝 0) :=
        hy.2.2.comp hφ_atTop
      have hb : Tendsto (fun r : ℝ ↦ |Real.log d₁| / characteristic y ⊤ (φ r)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hTφ_atTop
      simpa using (ha.add hb).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hpos] with r hr1 hr_pos
      exact div_nonneg (Real.log_nonneg hr1) hr_pos.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hK₁, hpos,
        hTφ_atTop.eventually_gt_atTop (max (2 * K₁) 1), hφ_atTop.eventually_gt_atTop 1]
        with r hr1 hrK hr_pos hTφ_big hφ_gt1
      have hTφ_pos : 0 < characteristic y ⊤ (φ r) := by linarith [le_max_right (2 * K₁) 1]
      have hhalf : characteristic y ⊤ (φ r) / 2 ≤ characteristic (fun z ↦ y (P.eval z)) ⊤ r := by
        linarith [le_max_left (2 * K₁) 1]
      have hlog_r : Real.log r ≤ Real.log (φ r) + |Real.log d₁| := by
        have hr_pos' : 0 < r := zero_lt_one.trans_le hr1
        have hpow_le : r ≤ r ^ P.natDegree := le_self_pow₀ hr1 (by omega)
        have hlog_pow : Real.log r ≤ Real.log (r ^ P.natDegree) := Real.log_le_log hr_pos' hpow_le
        have hlog_φ : Real.log (φ r) = Real.log d₁ + Real.log (r ^ P.natDegree) :=
          Real.log_mul hd₁.ne' (pow_ne_zero _ hr_pos'.ne')
        linarith [neg_abs_le (Real.log d₁)]
      calc Real.log r / characteristic (fun z ↦ y (P.eval z)) ⊤ r
          ≤ (Real.log (φ r) + |Real.log d₁|) / (characteristic y ⊤ (φ r) / 2) :=
            div_le_div₀ (by positivity [Real.log_nonneg hφ_gt1.le]) hlog_r (by linarith) hhalf
        _ = 2 * (Real.log (φ r) / characteristic y ⊤ (φ r) +
              |Real.log d₁| / characteristic y ⊤ (φ r)) := by ring
  exact ⟨hm, hpos, hratio⟩

/-! ### Section 3: Clunie's Composition Counting Estimate and Growth Ratio Corollaries -/

/-- **Clunie's Uniform Composition Counting Estimate on Radial Bands** (J. Clunie, *The composition
of entire and meromorphic functions*, Mathematical Essays Dedicated to A. J. Macintyre, Ohio Univ.
Press, 1970, Lemma 1, pp. 82–85).

For any transcendental entire function `g : ℂ → ℂ` and any `K : ℝ`, there exist `R₀ > 0` and a
strictly increasing sequence `R : ℕ → ℝ` tending to `+∞` with `R₀ ≤ R n` such that
`K < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r` for all `n : ℕ`, `r ∈ [R n, (R n) ^ 2]`, and
`ω : ℂ` with `R₀ ≤ ‖ω‖ ≤ r`. -/
theorem clunie_unintegratedCounting_comp_band
    {g : ℂ → ℂ} (hg : Complex.IsTranscendentalEntire g) (K : ℝ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ R : ℕ → ℝ, StrictMono R ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, R₀ ≤ R n) ∧
      ∀ n : ℕ, ∀ r ∈ Set.Icc (R n) ((R n) ^ 2), ∀ ω : ℂ,
        R₀ ≤ ‖ω‖ → ‖ω‖ ≤ r →
        K < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r :=
  exists_clunie_band_of_isTranscendentalEntire hg K

private lemma not_eventuallyConst_of_isTranscendentalEntire {g : ℂ → ℂ}
    (hg : Complex.IsTranscendentalEntire g) (z : ℂ) : ¬ EventuallyConst g (𝓝 z) := by
  intro hconst
  obtain ⟨hg_diff, hg_ne_poly⟩ := (Complex.isTranscendentalEntire_def g).mp hg
  obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
  have heq := (hg_diff.differentiableOn.analyticOnNhd isOpen_univ
    ).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ z) hc
  exact hg_ne_poly (Polynomial.C c) (funext fun w ↦ by simpa using heq (mem_univ w))

private lemma meromorphicOrderAt_sub_ne_top_of_isTranscendental {y : ℂ → ℂ}
    (hy : IsTranscendental y) (a ω : ℂ) : meromorphicOrderAt (fun w ↦ y w - a) ω ≠ ⊤ := by
  intro htop
  have hm : Meromorphic (fun w ↦ y w - a) :=
    fun w ↦ (hy.meromorphic w).sub (MeromorphicAt.const a w)
  have hcod := (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hm).mp ⟨ω, htop⟩
  have hev : y =ᶠ[codiscrete ℂ] fun _ ↦ a := by
    filter_upwards [hcod] with w hw
    exact sub_eq_zero.mp hw
  exact hy.not_eventuallyEq_codiscrete_const ⟨a, hev⟩

private lemma zeroMultiplicity_comp_eq_mul {y g : ℂ → ℂ} (hy : IsTranscendental y)
    (hg : Complex.IsTranscendentalEntire g) {a ω z : ℂ} (hz : g z = ω)
    (hω_pos : 0 < zeroMultiplicity (fun w ↦ y w - a) ω) :
    zeroMultiplicity (fun u ↦ y (g u) - a) z =
      zeroMultiplicity (fun w ↦ y w - a) ω * zeroMultiplicity (fun u ↦ g u - ω) z := by
  have hg_diff : Differentiable ℂ g := ((Complex.isTranscendentalEntire_def g).mp hg).1
  have hg_an : AnalyticAt ℂ g z :=
    (hg_diff.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have hg_nc : ¬ EventuallyConst g (𝓝 z) := not_eventuallyConst_of_isTranscendentalEntire hg z
  have hf_mero : MeromorphicAt (fun w ↦ y w - a) ω :=
    (hy.meromorphic ω).sub (MeromorphicAt.const a ω)
  have hf_ne_top : meromorphicOrderAt (fun w ↦ y w - a) ω ≠ ⊤ :=
    meromorphicOrderAt_sub_ne_top_of_isTranscendental hy a ω
  have hf_pos : 0 < meromorphicOrderAt (fun w ↦ y w - a) ω := by
    rw [zeroMultiplicity_def] at hω_pos
    have hdiv_pos : 0 < divisor (fun w ↦ y w - a) univ ω := by omega
    have hm_sub : Meromorphic (fun w ↦ y w - a) := fun w ↦
      (hy.meromorphic w).sub (MeromorphicAt.const a w)
    rw [divisor_apply hm_sub.meromorphicOn (mem_univ ω)] at hdiv_pos
    rcases eq_or_ne (meromorphicOrderAt (fun w ↦ y w - a) ω) ⊤ with htop | hne
    · exact absurd htop hf_ne_top
    · rw [← WithTop.coe_untop₀_of_ne_top hne]
      rw [← WithTop.coe_untop₀_of_ne_top hne] at hdiv_pos
      simpa using hdiv_pos
  have hg_sub_ne_top : analyticOrderAt (fun u ↦ g u - g z) z ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    apply hg_nc
    rw [eventuallyConst_iff_exists_eventuallyEq]
    exact ⟨g z, htop.mono fun u hu ↦ sub_eq_zero.mp hu⟩
  set m := (meromorphicOrderAt (fun w ↦ y w - a) ω).untop₀
  set k := (analyticOrderAt (fun u ↦ g u - g z) z).untop₀
  have hm_eq : meromorphicOrderAt (fun w ↦ y w - a) ω = (m : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hf_ne_top).symm
  have hk_eq : analyticOrderAt (fun u ↦ g u - g z) z = (k : ENat) :=
    (WithTop.coe_untop₀_of_ne_top hg_sub_ne_top).symm
  have hk_eq' : analyticOrderAt (fun u ↦ g u - ω) z = (k : ENat) := by
    simpa [hz] using hk_eq
  have hcomp_ord :
      meromorphicOrderAt (fun u ↦ y (g u) - a) z = ((m * (k : ℤ) : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt ((fun w ↦ y w - a) ∘ g) z = _
    rw [MeromorphicAt.meromorphicOrderAt_comp (by simpa [hz] using hf_mero) hg_an hg_nc,
      hz, hm_eq, hk_eq']
    simp
  have hm_sub : Meromorphic (fun w ↦ y w - a) := fun w ↦
    (hy.meromorphic w).sub (MeromorphicAt.const a w)
  have hm_comp : Meromorphic (fun u ↦ y (g u) - a) :=
    meromorphic_comp_differentiable hm_sub hg_diff
  have hg_sub_an : AnalyticOnNhd ℂ (fun u ↦ g u - ω) univ :=
    (hg_diff.sub (differentiable_const ω)).differentiableOn.analyticOnNhd isOpen_univ
  rw [zeroMultiplicity_def, zeroMultiplicity_def, zeroMultiplicity_def,
    divisor_apply hm_comp.meromorphicOn (mem_univ z),
    divisor_apply hm_sub.meromorphicOn (mem_univ ω),
    hg_sub_an.divisor_apply (mem_univ z), hcomp_ord, hm_eq, hk_eq']
  simp only [WithTop.untop₀_coe]
  have hm_nonneg : 0 ≤ m := by
    have : (0 : WithTop ℤ) < (m : WithTop ℤ) := hm_eq ▸ hf_pos
    exact_mod_cast (WithTop.coe_lt_coe.mp this).le
  have : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm_nonneg).symm
  rw [this]
  norm_cast

private lemma unintegratedCounting_comp_band_lower {y g : ℂ → ℂ} (hy : IsTranscendental y)
    (hg : Complex.IsTranscendentalEntire g) {K' R₀ r : ℝ} (hR₀r : R₀ ≤ r)
    (hband : ∀ ω : ℂ, R₀ ≤ ‖ω‖ → ‖ω‖ ≤ r → K' < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r)
    (a : ℂ) :
    K' * (unintegratedCounting (fun w ↦ (y w - a)⁻¹) r -
        unintegratedCounting (fun w ↦ (y w - a)⁻¹) R₀) ≤
      unintegratedCounting (fun z ↦ (y (g z) - a)⁻¹) r := by
  classical
  have hg_diff : Differentiable ℂ g := ((Complex.isTranscendentalEntire_def g).mp hg).1
  let f_a : ℂ → ℂ := fun w ↦ y w - a
  let f_c : ℂ → ℂ := fun z ↦ y (g z) - a
  have hfin_y := finite_poles_in_closedBall_local (fun w ↦ (f_a w)⁻¹) r
  let F : Finset ℂ := hfin_y.toFinset
  let W : Finset ℂ := F.filter (fun ω ↦ R₀ < ‖ω‖)
  have hdiff_zero : ∀ ω ∈ F, ω ∉ W →
      (closedBall (0 : ℂ) r).indicator
          (fun w ↦ (poleMultiplicity (fun u ↦ (f_a u)⁻¹) w : ℝ)) ω -
        (closedBall (0 : ℂ) R₀).indicator
          (fun w ↦ (poleMultiplicity (fun u ↦ (f_a u)⁻¹) w : ℝ)) ω = 0 := by
    intro ω hωF hωW
    have hω_le : ‖ω‖ ≤ R₀ := by
      by_contra hlt
      exact hωW (Finset.mem_filter.mpr ⟨hωF, not_le.mp hlt⟩)
    have hω_r : ω ∈ closedBall (0 : ℂ) r := (hfin_y.mem_toFinset.mp hωF).1
    have hω_R₀ : ω ∈ closedBall (0 : ℂ) R₀ := mem_closedBall_zero_iff.mpr hω_le
    rw [Set.indicator_of_mem hω_r, Set.indicator_of_mem hω_R₀, sub_self]
  have hsub_diff : unintegratedCounting (fun w ↦ (f_a w)⁻¹) r -
      unintegratedCounting (fun w ↦ (f_a w)⁻¹) R₀ = ∑ ω ∈ W, (zeroMultiplicity f_a ω : ℝ) := by
    have hsub_R₀ : {ω : ℂ | ω ∈ closedBall (0 : ℂ) R₀ ∧
        0 < poleMultiplicity (fun w ↦ (f_a w)⁻¹) ω} ⊆ (F : Set ℂ) := fun ω ⟨h1, h2⟩ ↦
      Finset.mem_coe.mpr (hfin_y.mem_toFinset.mpr ⟨closedBall_subset_closedBall hR₀r h1, h2⟩)
    rw [unintegratedCounting_eq_sum_of_subset_local _ r
        (fun ω hω ↦ Finset.mem_coe.mpr (hfin_y.mem_toFinset.mpr hω)),
      unintegratedCounting_eq_sum_of_subset_local _ R₀ hsub_R₀, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_of_ne (p := fun ω ↦ R₀ < ‖ω‖)
        (fun ω hωF hne ↦ by
          by_contra hnot
          exact hne (hdiff_zero ω hωF (fun hw ↦ hnot (Finset.mem_filter.mp hw).2)))]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hωF : ω ∈ F := (Finset.mem_filter.mp hω).1
    have hω_gt : R₀ < ‖ω‖ := (Finset.mem_filter.mp hω).2
    have hω_r : ω ∈ closedBall (0 : ℂ) r := (hfin_y.mem_toFinset.mp hωF).1
    have hω_not : ω ∉ closedBall (0 : ℂ) R₀ := by rw [mem_closedBall_zero_iff]; linarith
    rw [Set.indicator_of_mem hω_r, Set.indicator_of_notMem hω_not, sub_zero]
    change (poleMultiplicity (fun w ↦ f_a w)⁻¹ ω : ℝ) = _
    rw [poleMultiplicity_inv_eq_zeroMultiplicity]
  let S : ℂ → Finset ℂ := fun ω ↦
    (finite_poles_in_closedBall_local (fun z ↦ (g z - ω)⁻¹) r).toFinset
  have hS_mem : ∀ ω : ℂ, ∀ z ∈ S ω, z ∈ closedBall (0 : ℂ) r ∧ g z = ω := fun ω z hz ↦ by
    have hz' := (finite_poles_in_closedBall_local (fun z ↦ (g z - ω)⁻¹) r).mem_toFinset.mp hz
    have hz_pm : 0 < zeroMultiplicity (fun u ↦ g u - ω) z := by
      have h0 : 0 < poleMultiplicity (fun z ↦ g z - ω)⁻¹ z := hz'.2
      rwa [poleMultiplicity_inv_eq_zeroMultiplicity] at h0
    have hgz_eq : g z = ω := by
      by_contra hne
      have han : AnalyticOnNhd ℂ (fun u ↦ g u - ω) univ :=
        (hg_diff.sub (differentiable_const ω)).differentiableOn.analyticOnNhd isOpen_univ
      have hord0 : analyticOrderAt (fun u ↦ g u - ω) z = 0 :=
        (han z (mem_univ z)).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne)
      rw [zeroMultiplicity_def, han.divisor_apply (mem_univ z), hord0] at hz_pm
      simp at hz_pm
    exact ⟨hz'.1, hgz_eq⟩
  have hS_disj : (W : Set ℂ).PairwiseDisjoint S := fun ω₁ _ ω₂ _ hne ↦
    Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne ((hS_mem ω₁ z hz₁).2.symm.trans (hS_mem ω₂ z hz₂).2)
  have hS_count : ∀ ω : ℂ, unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r =
      ∑ z ∈ S ω, (zeroMultiplicity (fun u ↦ g u - ω) z : ℝ) := fun ω ↦ by
    rw [unintegratedCounting_eq_sum_of_subset_local _ r (fun z hz ↦ Finset.mem_coe.mpr
      ((finite_poles_in_closedBall_local (fun z ↦ (g z - ω)⁻¹) r).mem_toFinset.mpr hz))]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Set.indicator_of_mem (hS_mem ω z hz).1]
    change (poleMultiplicity (fun z ↦ g z - ω)⁻¹ z : ℝ) = _
    rw [poleMultiplicity_inv_eq_zeroMultiplicity]
  have hfin_c := finite_poles_in_closedBall_local (fun z ↦ (f_c z)⁻¹) r
  let A : Finset ℂ := W.biUnion S ∪ hfin_c.toFinset
  have hc_sum : unintegratedCounting (fun z ↦ (f_c z)⁻¹) r =
      ∑ z ∈ A, (closedBall (0 : ℂ) r).indicator (fun z ↦ (zeroMultiplicity f_c z : ℝ)) z := by
    rw [unintegratedCounting_eq_sum_of_subset_local _ r (fun z hz ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_c.mem_toFinset.mpr hz)))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hmem : z ∈ closedBall (0 : ℂ) r
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      change (poleMultiplicity (fun z ↦ f_c z)⁻¹ z : ℝ) = _
      rw [poleMultiplicity_inv_eq_zeroMultiplicity]
    · simp [Set.indicator, hmem]
  rw [hsub_diff, Finset.mul_sum]
  calc ∑ ω ∈ W, K' * (zeroMultiplicity f_a ω : ℝ)
      ≤ ∑ ω ∈ W, unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r * (zeroMultiplicity f_a ω : ℝ) := by
        refine Finset.sum_le_sum fun ω hω ↦ ?_
        have hωF : ω ∈ F := (Finset.mem_filter.mp hω).1
        have hω_gt : R₀ < ‖ω‖ := (Finset.mem_filter.mp hω).2
        have hω_le : ‖ω‖ ≤ r := by
          have := (hfin_y.mem_toFinset.mp hωF).1
          rwa [mem_closedBall_zero_iff] at this
        exact mul_le_mul_of_nonneg_right (hband ω hω_gt.le hω_le).le (Nat.cast_nonneg _)
    _ = ∑ ω ∈ W, ∑ z ∈ S ω, (zeroMultiplicity f_c z : ℝ) := by
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hωF : ω ∈ F := (Finset.mem_filter.mp hω).1
        have hω_pos : 0 < zeroMultiplicity f_a ω := by
          have hpm := (hfin_y.mem_toFinset.mp hωF).2
          change 0 < poleMultiplicity (fun w ↦ f_a w)⁻¹ ω at hpm
          rwa [poleMultiplicity_inv_eq_zeroMultiplicity] at hpm
        rw [hS_count ω, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have heq := zeroMultiplicity_comp_eq_mul hy hg (hS_mem ω z hz).2 hω_pos
        dsimp only [f_a, f_c] at heq ⊢
        rw [heq]
        push_cast
        ring
    _ = ∑ z ∈ W.biUnion S,
          (closedBall (0 : ℂ) r).indicator (fun z ↦ (zeroMultiplicity f_c z : ℝ)) z := by
        rw [← Finset.sum_biUnion hS_disj]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        obtain ⟨ω, _, hzS⟩ := Finset.mem_biUnion.mp hz
        rw [Set.indicator_of_mem (hS_mem ω z hzS).1]
    _ ≤ unintegratedCounting (fun z ↦ (f_c z)⁻¹) r := by
        rw [hc_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _)

private lemma logCounting_sub_eq_top_inv (f : ℂ → ℂ) (a : ℂ) (r : ℝ) :
    logCounting f (a : WithTop ℂ) r = logCounting (fun w ↦ (f w - a)⁻¹) ⊤ r := by
  rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]
  rfl

private lemma logCounting_sub_div_log_mono (f : ℂ → ℂ) {t₁ t₂ : ℝ} (ht₁ : 1 < t₁)
    (ht₂ : t₁ ≤ t₂) (a : ℂ) :
    Real.log t₂ * (logCounting f (a : WithTop ℂ) t₁ - logCounting f (a : WithTop ℂ) 1) ≤
      Real.log t₁ * (logCounting f (a : WithTop ℂ) t₂ - logCounting f (a : WithTop ℂ) 1) := by
  simp_rw [logCounting_sub_eq_top_inv f a]
  let g : ℂ → ℂ := fun w ↦ (f w - a)⁻¹
  have h1_pos : (0 : ℝ) < 1 := one_pos
  have ht₁_pos : 0 < t₁ := h1_pos.trans ht₁
  have hlog1 : 0 < Real.log t₁ := Real.log_pos ht₁
  have hlog21 : 0 ≤ Real.log (t₂ / t₁) := Real.log_nonneg ((one_le_div ht₁_pos).mpr ht₂)
  have hint_upper : logCounting g ⊤ t₁ - logCounting g ⊤ 1 ≤
      unintegratedCounting g t₁ * Real.log t₁ := by
    rw [← integral_unintegratedCounting_div_eq_logCounting_sub g h1_pos ht₁.le]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting g t / t) volume 1 t₁ := by
      simp_rw [div_eq_mul_inv]
      refine ((unintegratedCounting_mono g).monotoneOn
        (uIcc 1 t₁)).intervalIntegrable.mul_continuousOn ?_
      intro x hx
      rw [uIcc_of_le ht₁.le] at hx
      exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting g t₁ / t) volume 1 t₁ := by
      simp_rw [div_eq_mul_inv]
      refine ContinuousOn.intervalIntegrable (fun x hx ↦ ?_) |>.const_mul _
      rw [uIcc_of_le ht₁.le] at hx
      exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
    calc ∫ t in (1 : ℝ)..t₁, unintegratedCounting g t / t
        ≤ ∫ t in (1 : ℝ)..t₁, unintegratedCounting g t₁ / t :=
          intervalIntegral.integral_mono_on ht₁.le hint1 hint2 fun t ht ↦
            div_le_div_of_nonneg_right (unintegratedCounting_mono g ht.2) (by linarith [ht.1])
      _ = unintegratedCounting g t₁ * Real.log t₁ := by
          rw [show (fun t : ℝ ↦ unintegratedCounting g t₁ / t) =
            fun t : ℝ ↦ unintegratedCounting g t₁ * t⁻¹ from funext fun t ↦ div_eq_mul_inv _ _,
            intervalIntegral.integral_const_mul, integral_inv_of_pos h1_pos ht₁_pos, div_one]
  have hint_lower : unintegratedCounting g t₁ * Real.log (t₂ / t₁) ≤
      logCounting g ⊤ t₂ - logCounting g ⊤ t₁ :=
    unintegratedCounting_mul_log_div_le_logCounting_sub g ht₁_pos ht₂
  have hdiff : Real.log (t₂ / t₁) * (logCounting g ⊤ t₁ - logCounting g ⊤ 1) ≤
      Real.log t₁ * (logCounting g ⊤ t₂ - logCounting g ⊤ t₁) := by
    calc Real.log (t₂ / t₁) * (logCounting g ⊤ t₁ - logCounting g ⊤ 1)
        ≤ Real.log (t₂ / t₁) * (unintegratedCounting g t₁ * Real.log t₁) :=
          mul_le_mul_of_nonneg_left hint_upper hlog21
      _ = Real.log t₁ * (unintegratedCounting g t₁ * Real.log (t₂ / t₁)) := by ring
      _ ≤ Real.log t₁ * (logCounting g ⊤ t₂ - logCounting g ⊤ t₁) :=
          mul_le_mul_of_nonneg_left hint_lower hlog1.le
  rw [Real.log_div (ht₁_pos.trans_le ht₂).ne' ht₁_pos.ne'] at hdiff
  linarith

private lemma characteristic_sub_div_log_mono {y : ℂ → ℂ} (hy : Meromorphic y) {t₁ t₂ : ℝ}
    (ht₁ : 1 < t₁) (ht₂ : t₁ ≤ t₂) :
    Real.log t₂ * (characteristic y ⊤ t₁ - characteristic y ⊤ 1) ≤
      Real.log t₁ * (characteristic y ⊤ t₂ - characteristic y ⊤ 1) := by
  obtain ⟨C, hC⟩ := characteristic_top_eq_circleAverage_add_const hy
  have h1 : characteristic y ⊤ t₁ - characteristic y ⊤ 1 =
      circleAverage (fun a : ℂ ↦ logCounting y a t₁ - logCounting y a 1) 0 1 := by
    rw [hC t₁ (by linarith), hC 1 one_ne_zero, add_sub_add_right_eq_sub,
      ← circleAverage_fun_sub (circleIntegrable_logCounting hy) (circleIntegrable_logCounting hy)]
  have h2 : characteristic y ⊤ t₂ - characteristic y ⊤ 1 =
      circleAverage (fun a : ℂ ↦ logCounting y a t₂ - logCounting y a 1) 0 1 := by
    rw [hC t₂ (by linarith), hC 1 one_ne_zero, add_sub_add_right_eq_sub,
      ← circleAverage_fun_sub (circleIntegrable_logCounting hy) (circleIntegrable_logCounting hy)]
  rw [h1, h2]
  simp_rw [← smul_eq_mul, ← circleAverage_fun_smul, smul_eq_mul]
  refine circleAverage_mono ?_ ?_ fun a _ ↦ logCounting_sub_div_log_mono y ht₁ ht₂ a
  · exact ((circleIntegrable_logCounting hy).sub (circleIntegrable_logCounting hy)).const_mul _
  · exact ((circleIntegrable_logCounting hy).sub (circleIntegrable_logCounting hy)).const_mul _

private lemma characteristic_sub_double_nonneg {y : ℂ → ℂ} (hy : Meromorphic y) {R₀ : ℝ}
    (hR₀ : 0 < R₀) : 0 ≤ characteristic y ⊤ (2 * R₀) - characteristic y ⊤ R₀ :=
  sub_nonneg.mpr (characteristic_monotoneOn hy (a := R₀) (b := 2 * R₀)
    (Set.mem_Ioi.mpr hR₀) (Set.mem_Ioi.mpr (by linarith)) (by linarith))

private lemma characteristic_comp_band_lower {y g : ℂ → ℂ} (hy : IsTranscendental y)
    (hg : Complex.IsTranscendentalEntire g) {K' R₀ : ℝ} (hK' : 0 ≤ K') (hR₀_pos : 0 < R₀)
    {R : ℕ → ℝ} (hR_ge : ∀ n : ℕ, R₀ ≤ R n)
    (hband : ∀ n : ℕ, ∀ r ∈ Set.Icc (R n) ((R n) ^ 2), ∀ ω : ℂ,
      R₀ ≤ ‖ω‖ → ‖ω‖ ≤ r → K' < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r)
    {n : ℕ} (hRn1 : 1 ≤ R n) {r : ℝ} (hr : r ∈ Set.Icc (R n) ((R n) ^ 2)) :
    K' * (characteristic y ⊤ r - characteristic y ⊤ (R n)) -
        2 * K' * (characteristic y ⊤ (2 * R₀) - characteristic y ⊤ R₀) * Real.log r ≤
      characteristic (fun z ↦ y (g z)) ⊤ r := by
  have hg_diff : Differentiable ℂ g := ((Complex.isTranscendentalEntire_def g).mp hg).1
  have hy_comp : Meromorphic (fun z ↦ y (g z)) :=
    meromorphic_comp_differentiable hy.meromorphic hg_diff
  let C₀ : ℝ := characteristic y ⊤ (2 * R₀) - characteristic y ⊤ R₀
  have hC₀_nonneg : 0 ≤ C₀ := characteristic_sub_double_nonneg hy.meromorphic hR₀_pos
  obtain ⟨Cy, hCy⟩ := characteristic_top_eq_circleAverage_add_const hy.meromorphic
  obtain ⟨Cyg, hCyg⟩ := characteristic_top_eq_circleAverage_add_const hy_comp
  have hRn_pos : 0 < R n := by linarith
  have hr_pos : 0 < r := hRn_pos.trans_le hr.1
  have hR₀_le_Rn : R₀ ≤ R n := hR_ge n
  have hlog_le : Real.log (r / R n) ≤ Real.log r := by
    rw [Real.log_div hr_pos.ne' hRn_pos.ne']
    linarith [Real.log_nonneg hRn1]
  have hpt : ∀ a : ℂ,
      K' * (logCounting y a r - logCounting y a (R n)) -
        2 * K' * Real.log (r / R n) * (logCounting y a (2 * R₀) - logCounting y a R₀) ≤
        logCounting (fun z ↦ y (g z)) a r - logCounting (fun z ↦ y (g z)) a (R n) := by
    intro a
    simp_rw [logCounting_sub_eq_top_inv]
    let fc : ℝ → ℝ := fun t ↦ unintegratedCounting (fun w ↦ (y w - a)⁻¹) t
    have hint_fc : IntervalIntegrable (fun t : ℝ ↦ fc t / t) volume (R n) r := by
      simp_rw [div_eq_mul_inv]
      refine ((unintegratedCounting_mono _).monotoneOn
        (uIcc (R n) r)).intervalIntegrable.mul_continuousOn ?_
      intro x hx; rw [uIcc_of_le hr.1] at hx
      exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (R n) r := by
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      rw [uIcc_of_le hr.1] at hx
      exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
    have hintL : IntervalIntegrable (fun t : ℝ ↦ K' * (fc t - fc R₀) / t) volume (R n) r := by
      have hrew : (fun t : ℝ ↦ K' * (fc t - fc R₀) / t) =
          fun t : ℝ ↦ K' * (fc t / t) - (K' * fc R₀) * t⁻¹ := by ext t; ring
      rw [hrew]
      exact (hint_fc.const_mul K').sub (hint_inv.const_mul _)
    have hintR : IntervalIntegrable
        (fun t : ℝ ↦ unintegratedCounting (fun z ↦ (y (g z) - a)⁻¹) t / t) volume (R n) r := by
      simp_rw [div_eq_mul_inv]
      refine ((unintegratedCounting_mono _).monotoneOn
        (uIcc (R n) r)).intervalIntegrable.mul_continuousOn ?_
      intro x hx; rw [uIcc_of_le hr.1] at hx
      exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
    have h_int_lhs : ∫ t in R n..r, K' * (fc t - fc R₀) / t =
        K' * (logCounting (fun w ↦ (y w - a)⁻¹) ⊤ r - logCounting (fun w ↦ (y w - a)⁻¹) ⊤ (R n)) -
          K' * fc R₀ * Real.log (r / R n) := by
      have hrew : (fun t : ℝ ↦ K' * (fc t - fc R₀) / t) =
          fun t : ℝ ↦ K' * (fc t / t) - (K' * fc R₀) * t⁻¹ := by ext t; ring
      rw [hrew, intervalIntegral.integral_sub (hint_fc.const_mul K') (hint_inv.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_unintegratedCounting_div_eq_logCounting_sub _ hRn_pos hr.1,
        integral_inv_of_pos hRn_pos hr_pos, Real.log_div hr_pos.ne' hRn_pos.ne']
    have h_int_rhs : ∫ t in R n..r, unintegratedCounting (fun z ↦ (y (g z) - a)⁻¹) t / t =
        logCounting (fun z ↦ (y (g z) - a)⁻¹) ⊤ r -
          logCounting (fun z ↦ (y (g z) - a)⁻¹) ⊤ (R n) :=
      integral_unintegratedCounting_div_eq_logCounting_sub _ hRn_pos hr.1
    have h_int_le := intervalIntegral.integral_mono_on hr.1 hintL hintR fun t ht ↦ by
      have ht_band : t ∈ Set.Icc (R n) ((R n) ^ 2) := ⟨ht.1, ht.2.trans hr.2⟩
      exact div_le_div_of_nonneg_right
        (unintegratedCounting_comp_band_lower hy hg (hR₀_le_Rn.trans ht.1)
          (fun ω h1 h2 ↦ hband n t ht_band ω h1 h2) a) (hRn_pos.trans_le ht.1).le
    rw [h_int_lhs, h_int_rhs] at h_int_le
    have hnR₀ := unintegratedCounting_le_mul_logCounting_sub (fun w ↦ (y w - a)⁻¹) hR₀_pos
      (show R₀ < 2 * R₀ by linarith)
    have hmul2 : (2 * R₀ / (2 * R₀ - R₀)) = 2 := by
      rw [show 2 * R₀ - R₀ = R₀ by ring]; field_simp [hR₀_pos.ne']
    rw [hmul2] at hnR₀
    have hlog_nn : 0 ≤ Real.log (r / R n) := Real.log_nonneg ((one_le_div hRn_pos).mpr hr.1)
    have hmul_err : K' * fc R₀ * Real.log (r / R n) ≤
        2 * K' * Real.log (r / R n) * (logCounting (fun w ↦ (y w - a)⁻¹) ⊤ (2 * R₀) -
          logCounting (fun w ↦ (y w - a)⁻¹) ⊤ R₀) := by
      have h1 : fc R₀ * (K' * Real.log (r / R n)) ≤
          (2 * (logCounting (fun w ↦ (y w - a)⁻¹) ⊤ (2 * R₀) -
            logCounting (fun w ↦ (y w - a)⁻¹) ⊤ R₀)) * (K' * Real.log (r / R n)) :=
        mul_le_mul_of_nonneg_right hnR₀ (mul_nonneg hK' hlog_nn)
      linarith
    linarith
  have hint_lhs1 : CircleIntegrable
      (fun a : ℂ ↦ K' * (logCounting y a r - logCounting y a (R n))) 0 1 :=
    ((circleIntegrable_logCounting hy.meromorphic).sub
      (circleIntegrable_logCounting hy.meromorphic)).const_mul _
  have hint_lhs2 : CircleIntegrable (fun a : ℂ ↦
      2 * K' * Real.log (r / R n) * (logCounting y a (2 * R₀) - logCounting y a R₀)) 0 1 :=
    ((circleIntegrable_logCounting hy.meromorphic).sub
      (circleIntegrable_logCounting hy.meromorphic)).const_mul _
  have hint_rhs : CircleIntegrable
      (fun a : ℂ ↦ logCounting (fun z ↦ y (g z)) a r - logCounting (fun z ↦ y (g z)) a (R n)) 0 1 :=
    (circleIntegrable_logCounting hy_comp).sub (circleIntegrable_logCounting hy_comp)
  have havg := circleAverage_mono (hint_lhs1.sub hint_lhs2) hint_rhs fun a _ ↦ hpt a
  rw [circleAverage_sub hint_lhs1 hint_lhs2] at havg
  simp_rw [← smul_eq_mul, circleAverage_fun_smul, smul_eq_mul] at havg
  simp_rw [circleAverage_fun_sub (circleIntegrable_logCounting hy.meromorphic)
      (circleIntegrable_logCounting hy.meromorphic),
    circleAverage_fun_sub (circleIntegrable_logCounting hy_comp)
      (circleIntegrable_logCounting hy_comp)] at havg
  have havg_y1 : circleAverage (fun a ↦ logCounting y a r) 0 1 -
      circleAverage (fun a ↦ logCounting y a (R n)) 0 1 =
      characteristic y ⊤ r - characteristic y ⊤ (R n) := by
    rw [hCy r hr_pos.ne', hCy (R n) hRn_pos.ne']; ring
  have havg_y2 : circleAverage (fun a ↦ logCounting y a (2 * R₀)) 0 1 -
      circleAverage (fun a ↦ logCounting y a R₀) 0 1 = C₀ := by
    dsimp only [C₀]; rw [hCy (2 * R₀) (by linarith), hCy R₀ hR₀_pos.ne']; ring
  have havg_yg : circleAverage (fun a ↦ logCounting (fun z ↦ y (g z)) a r) 0 1 -
      circleAverage (fun a ↦ logCounting (fun z ↦ y (g z)) a (R n)) 0 1 =
      characteristic (fun z ↦ y (g z)) ⊤ r - characteristic (fun z ↦ y (g z)) ⊤ (R n) := by
    rw [hCyg r hr_pos.ne', hCyg (R n) hRn_pos.ne']; ring
  rw [havg_y1, havg_y2, havg_yg] at havg
  have hT_Rn_nn : 0 ≤ characteristic (fun z ↦ y (g z)) ⊤ (R n) :=
    characteristic_nonneg hRn1
  have hC₀_err : 2 * K' * C₀ * Real.log (r / R n) ≤ 2 * K' * C₀ * Real.log r :=
    mul_le_mul_of_nonneg_left hlog_le (by positivity)
  linarith

private lemma tendsto_characteristic_comp_atTop_of_band {y g : ℂ → ℂ} (hy : IsTranscendental y)
    (hg : Complex.IsTranscendentalEntire g) {K' R₀ : ℝ} (hK' : 0 < K') (hR₀_pos : 0 < R₀)
    {R : ℕ → ℝ} (hR_tend : Tendsto R atTop atTop) (hR_ge : ∀ n : ℕ, R₀ ≤ R n)
    (hband : ∀ n : ℕ, ∀ r ∈ Set.Icc (R n) ((R n) ^ 2), ∀ ω : ℂ,
      R₀ ≤ ‖ω‖ → ‖ω‖ ≤ r → K' < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r) :
    Tendsto (fun r : ℝ ↦ characteristic (fun z ↦ y (g z)) ⊤ r) atTop atTop := by
  have hg_diff : Differentiable ℂ g := ((Complex.isTranscendentalEntire_def g).mp hg).1
  have hy_comp : Meromorphic (fun z ↦ y (g z)) :=
    meromorphic_comp_differentiable hy.meromorphic hg_diff
  let C₀ : ℝ := characteristic y ⊤ (2 * R₀) - characteristic y ⊤ R₀
  have hC₀_nonneg : 0 ≤ C₀ := characteristic_sub_double_nonneg hy.meromorphic hR₀_pos
  have hR_sq_tend : Tendsto (fun n : ℕ ↦ (R n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hR_tend
  have hTy_atTop : Tendsto (fun n : ℕ ↦ characteristic y ⊤ ((R n) ^ 2)) atTop atTop :=
    hy.tendsto_characteristic_top_atTop.comp hR_sq_tend
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log ((R n) ^ 2) / characteristic y ⊤ ((R n) ^ 2))
      atTop (𝓝 0) := hy.2.2.comp hR_sq_tend
  have hev_n : ∀ᶠ n : ℕ in atTop,
      (K' / 8) * characteristic y ⊤ ((R n) ^ 2) ≤
        characteristic (fun z ↦ y (g z)) ⊤ ((R n) ^ 2) := by
    filter_upwards [hR_tend.eventually_ge_atTop 2,
      hTy_atTop.eventually_gt_atTop (max (4 * |characteristic y ⊤ 1|) 1),
      hlog_ratio.eventually_lt_const (show (0 : ℝ) < 1 / (8 * (C₀ + 1)) by positivity)] with
      n hRn2 hTy_big hlog_small
    have hRn1 : 1 ≤ R n := by linarith
    have hRn_sq_ge : R n ≤ (R n) ^ 2 := by nlinarith
    have hband_n := characteristic_comp_band_lower hy hg hK'.le hR₀_pos hR_ge hband hRn1
      ⟨hRn_sq_ge, le_rfl⟩
    have hconv := characteristic_sub_div_log_mono hy.meromorphic (by linarith : 1 < R n) hRn_sq_ge
    have hlog_sq : Real.log ((R n) ^ 2) = 2 * Real.log (R n) := by rw [Real.log_pow]; norm_num
    have hlog_pos : 0 < Real.log (R n) := Real.log_pos (by linarith)
    rw [hlog_sq] at hconv
    have hconv2 : 2 * (characteristic y ⊤ (R n) - characteristic y ⊤ 1) ≤
        characteristic y ⊤ ((R n) ^ 2) - characteristic y ⊤ 1 :=
      le_of_mul_le_mul_right (by linarith) hlog_pos
    have hTy_pos : 0 < characteristic y ⊤ ((R n) ^ 2) := by
      linarith [le_max_right (4 * |characteristic y ⊤ 1|) 1]
    have hT1_le : characteristic y ⊤ 1 ≤ characteristic y ⊤ ((R n) ^ 2) / 4 := by
      linarith [le_max_left (4 * |characteristic y ⊤ 1|) 1, le_abs_self (characteristic y ⊤ 1)]
    have hdiff_lb : (3 / 8 : ℝ) * characteristic y ⊤ ((R n) ^ 2) ≤
        characteristic y ⊤ ((R n) ^ 2) - characteristic y ⊤ (R n) := by linarith
    have hmul_lb : (3 / 8 : ℝ) * K' * characteristic y ⊤ ((R n) ^ 2) ≤
        K' * (characteristic y ⊤ ((R n) ^ 2) - characteristic y ⊤ (R n)) := by
      rw [mul_comm (3 / 8 : ℝ) K', mul_assoc]
      exact mul_le_mul_of_nonneg_left hdiff_lb hK'.le
    have hlog_err : 2 * K' * C₀ * Real.log ((R n) ^ 2) ≤
        (K' / 4) * characteristic y ⊤ ((R n) ^ 2) := by
      have h1 : Real.log ((R n) ^ 2) < (1 / (8 * (C₀ + 1))) * characteristic y ⊤ ((R n) ^ 2) :=
        (div_lt_iff₀ hTy_pos).mp hlog_small
      have h2 : 2 * K' * C₀ * Real.log ((R n) ^ 2) ≤
          (K' / 4) * (C₀ / (C₀ + 1)) * characteristic y ⊤ ((R n) ^ 2) := by
        calc 2 * K' * C₀ * Real.log ((R n) ^ 2)
            ≤ 2 * K' * C₀ * ((1 / (8 * (C₀ + 1))) * characteristic y ⊤ ((R n) ^ 2)) :=
              mul_le_mul_of_nonneg_left h1.le (by positivity)
          _ = (K' / 4) * (C₀ / (C₀ + 1)) * characteristic y ⊤ ((R n) ^ 2) := by
              field_simp; ring
      have hfrac : (K' / 4) * (C₀ / (C₀ + 1)) ≤ K' / 4 :=
        mul_le_of_le_one_right (by linarith) ((div_le_one (by linarith)).mpr (by linarith))
      exact h2.trans (mul_le_mul_of_nonneg_right hfrac hTy_pos.le)
    linarith
  have hseq : Tendsto (fun n : ℕ ↦ characteristic (fun z ↦ y (g z)) ⊤ ((R n) ^ 2)) atTop atTop :=
    tendsto_atTop_mono' atTop hev_n (hTy_atTop.const_mul_atTop (by positivity))
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hseq.eventually_ge_atTop B)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hR_tend.eventually_ge_atTop 1)
  let n0 := max N N1
  have hRn0_ge1 : 1 ≤ R n0 := hN1 n0 (le_max_right N N1)
  have hT_ge_B : B ≤ characteristic (fun z ↦ y (g z)) ⊤ ((R n0) ^ 2) := hN n0 (le_max_left N N1)
  refine ⟨(R n0) ^ 2, fun r hr ↦ ?_⟩
  exact hT_ge_B.trans (characteristic_monotoneOn hy_comp
    (Set.mem_Ioi.mpr (by nlinarith)) (Set.mem_Ioi.mpr (by nlinarith)) hr)

/-- **Clunie Growth Ratio along Borel-Regular Radii**: for any transcendental meromorphic function
`y : ℂ → ℂ`, any transcendental entire function `g : ℂ → ℂ`, and any `K : ℝ`, there exist
arbitrarily large radii `r > 0` with `0 < T(r, y ∘ g)` and
`K * T(r + 1 / T(r, y ∘ g), y) ≤ T(r, y ∘ g)`. -/
theorem clunie_characteristic_comp_div_shift_unbounded
    {y g : ℂ → ℂ} (hy : IsTranscendental y) (hg : Complex.IsTranscendentalEntire g) (K : ℝ) :
    ∃ᶠ r : ℝ in Filter.atTop,
      0 < characteristic (fun z ↦ y (g z)) ⊤ r ∧
      K * characteristic y ⊤ (r + 1 / characteristic (fun z ↦ y (g z)) ⊤ r) ≤
        characteristic (fun z ↦ y (g z)) ⊤ r := by
  have hg_diff : Differentiable ℂ g := ((Complex.isTranscendentalEntire_def g).mp hg).1
  have hy_comp : Meromorphic (fun z ↦ y (g z)) :=
    meromorphic_comp_differentiable hy.meromorphic hg_diff
  let M : ℝ := max K 1
  have hM1 : 1 ≤ M := le_max_right K 1
  have hKM : K ≤ M := le_max_left K 1
  let K' : ℝ := 16 * M
  have hK'0 : 0 < K' := by dsimp only [K']; linarith
  obtain ⟨R₀, hR₀_pos, R, _, hR_tend, hR_ge, hband⟩ :=
    clunie_unintegratedCounting_comp_band hg K'
  let C₀ : ℝ := characteristic y ⊤ (2 * R₀) - characteristic y ⊤ R₀
  have hC₀_nonneg : 0 ≤ C₀ := characteristic_sub_double_nonneg hy.meromorphic hR₀_pos
  have hT_comp_atTop :=
    tendsto_characteristic_comp_atTop_of_band hy hg hK'0 hR₀_pos hR_tend hR_ge hband
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hT_comp_atTop.eventually_ge_atTop 1))
  have hr₀_ge1 : ∀ r : ℝ, r₀ ≤ r → 1 ≤ r := fun r hr ↦ (hr₀ r hr).1
  have hr₀_T : ∀ r : ℝ, r₀ ≤ r → 1 ≤ characteristic (fun z ↦ y (g z)) ⊤ r := fun r hr ↦ (hr₀ r hr).2
  have hT_mono : MonotoneOn (characteristic (fun z ↦ y (g z)) ⊤) (Set.Ici r₀) :=
    (characteristic_monotoneOn hy_comp).mono fun r hr ↦ by
      simp only [Set.mem_Ici, Set.mem_Ioi] at hr ⊢
      linarith [hr₀_ge1 r₀ le_rfl]
  have hvol_E : volume {r : ℝ | r₀ ≤ r ∧
      2 * characteristic (fun z ↦ y (g z)) ⊤ r <
        characteristic (fun z ↦ y (g z)) ⊤ (r + 1 / characteristic (fun z ↦ y (g z)) ⊤ r)} ≤
      ENNReal.ofReal 2 :=
    volume_borel_growth_le hT_mono hr₀_T
  rw [Filter.frequently_atTop]
  intro B
  have hR_huge : ∀ᶠ n : ℕ in atTop, max (max r₀ 4) (Real.sqrt (2 * |B| + 4)) ≤ R n :=
    hR_tend.eventually_ge_atTop _
  have hR2 : Tendsto (fun n : ℕ ↦ (R n) ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hR_tend).atTop_div_const
      (by norm_num : (0 : ℝ) < 2)
  have hTy_atTop_rn : Tendsto (fun n : ℕ ↦ characteristic y ⊤ ((R n) ^ 2 / 2)) atTop atTop :=
    hy.tendsto_characteristic_top_atTop.comp hR2
  have hlog_atTop_rn : Tendsto (fun n : ℕ ↦
      Real.log ((R n) ^ 2) / characteristic y ⊤ ((R n) ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 := hy.2.2.comp hR2
    have h2 : Tendsto (fun n : ℕ ↦ Real.log 2 / characteristic y ⊤ ((R n) ^ 2 / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hTy_atTop_rn
    have heq : (fun n : ℕ ↦ Real.log ((R n) ^ 2) / characteristic y ⊤ ((R n) ^ 2 / 2)) =ᶠ[atTop]
        fun n : ℕ ↦ Real.log ((R n) ^ 2 / 2) / characteristic y ⊤ ((R n) ^ 2 / 2) +
          Real.log 2 / characteristic y ⊤ ((R n) ^ 2 / 2) := by
      filter_upwards [hR_tend.eventually_gt_atTop 2] with n hRn
      have hpos_div : 0 < (R n) ^ 2 / 2 := by nlinarith
      rw [← add_div, ← Real.log_mul hpos_div.ne' two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
    simpa using (h1.add h2).congr' heq.symm
  obtain ⟨n, hRn_big, hTy_big, hlog_small⟩ := (hR_huge.and
    ((hTy_atTop_rn.eventually_gt_atTop (max (4 * |characteristic y ⊤ 1|) 1)).and
      (hlog_atTop_rn.eventually_lt_const
        (show (0 : ℝ) < 1 / (16 * (C₀ + 1)) by positivity)))).exists
  have hRn4 : 4 ≤ R n := (le_max_right r₀ 4).trans ((le_max_left _ _).trans hRn_big)
  have hRn_r₀ : r₀ ≤ R n := (le_max_left r₀ 4).trans ((le_max_left _ _).trans hRn_big)
  have hRn_B : Real.sqrt (2 * |B| + 4) ≤ R n := (le_max_right _ _).trans hRn_big
  let a_n : ℝ := (R n) ^ 2 / 2 + 1
  let b_n : ℝ := 9 * (R n) ^ 2 / 10
  have hvol_I : ENNReal.ofReal 2 < volume (Set.Icc a_n b_n) := by
    rw [Real.volume_Icc]
    refine (ENNReal.ofReal_lt_ofReal_iff
      (show 0 < b_n - a_n by dsimp only [a_n, b_n]; nlinarith)).mpr ?_
    dsimp only [a_n, b_n]; nlinarith
  have hex_r : ∃ r ∈ Set.Icc a_n b_n, r ∉ {r : ℝ | r₀ ≤ r ∧
      2 * characteristic (fun z ↦ y (g z)) ⊤ r <
        characteristic (fun z ↦ y (g z)) ⊤ (r + 1 / characteristic (fun z ↦ y (g z)) ⊤ r)} := by
    by_contra hsub
    push Not at hsub
    exact hvol_I.not_ge ((measure_mono hsub).trans hvol_E)
  obtain ⟨r, hr_mem, hr_notE⟩ := hex_r
  have hr_ge_B : B ≤ r := by
    have hsq : 2 * |B| + 4 ≤ (R n) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hRn_B 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have : B ≤ a_n := by dsimp only [a_n]; linarith [le_abs_self B]
    exact this.trans hr_mem.1
  have hr_ge_r₀ : r₀ ≤ r := by
    have : r₀ ≤ a_n := by dsimp only [a_n]; nlinarith
    exact this.trans hr_mem.1
  have hr_T1 : 1 ≤ characteristic (fun z ↦ y (g z)) ⊤ r := hr₀_T r hr_ge_r₀
  have hr_Tpos : 0 < characteristic (fun z ↦ y (g z)) ⊤ r := by linarith
  have hborel : characteristic (fun z ↦ y (g z)) ⊤
      (r + 1 / characteristic (fun z ↦ y (g z)) ⊤ r) ≤
      2 * characteristic (fun z ↦ y (g z)) ⊤ r := by
    by_contra hlt
    exact hr_notE ⟨hr_ge_r₀, not_le.mp hlt⟩
  let r' : ℝ := r + 1 / characteristic (fun z ↦ y (g z)) ⊤ r
  have hr'_ge_half : (R n) ^ 2 / 2 ≤ r' := by
    have h1 : 0 ≤ 1 / characteristic (fun z ↦ y (g z)) ⊤ r := by positivity
    dsimp only [r', a_n] at *; linarith [hr_mem.1]
  have hr'_mem : r' ∈ Set.Icc (R n) ((R n) ^ 2) := by
    have hinv_le : 1 / characteristic (fun z ↦ y (g z)) ⊤ r ≤ 1 := (div_le_one hr_Tpos).mpr hr_T1
    refine ⟨?_, ?_⟩
    · have : R n ≤ (R n) ^ 2 / 2 := by nlinarith
      exact this.trans hr'_ge_half
    · dsimp only [r', b_n] at *; nlinarith [hr_mem.2]
  have hband_r' := characteristic_comp_band_lower hy hg hK'0.le hR₀_pos hR_ge hband
    (by linarith) hr'_mem
  have hconv := characteristic_sub_div_log_mono hy.meromorphic (by linarith : 1 < R n) hr'_mem.1
  have hlog_Rn_pos : 0 < Real.log (R n) := Real.log_pos (by linarith)
  have hlog_r'_ge : (3 / 2 : ℝ) * Real.log (R n) ≤ Real.log r' := by
    have h1 : Real.log ((R n) ^ 2 / 2) ≤ Real.log r' := Real.log_le_log (by nlinarith) hr'_ge_half
    have h2 : Real.log ((R n) ^ 2 / 2) = 2 * Real.log (R n) - Real.log 2 := by
      rw [Real.log_div (by nlinarith) two_ne_zero, Real.log_pow]; norm_num
    have h3 : Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (R n) := by
      have hlog4 : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (R n) :=
        Real.log_le_log (by norm_num) (by linarith)
      rw [Real.log_pow, Nat.cast_ofNat] at hlog4
      linarith
    linarith
  have hTy_r'_ge : characteristic y ⊤ ((R n) ^ 2 / 2) ≤ characteristic y ⊤ r' :=
    characteristic_monotoneOn hy.meromorphic (Set.mem_Ioi.mpr (by nlinarith))
      (Set.mem_Ioi.mpr (by nlinarith)) hr'_ge_half
  have hTy_r'_pos : 0 < characteristic y ⊤ r' := by
    linarith [le_max_right (4 * |characteristic y ⊤ 1|) 1]
  have hconv2 : (3 / 2 : ℝ) * (characteristic y ⊤ (R n) - characteristic y ⊤ 1) ≤
      characteristic y ⊤ r' - characteristic y ⊤ 1 := by
    have hmono1 : characteristic y ⊤ 1 ≤ characteristic y ⊤ (R n) :=
      characteristic_monotoneOn hy.meromorphic (a := 1) (b := R n)
        (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
    have hstep1 : (3 / 2 : ℝ) * Real.log (R n) * (characteristic y ⊤ (R n) - characteristic y ⊤ 1) ≤
        Real.log r' * (characteristic y ⊤ (R n) - characteristic y ⊤ 1) :=
      mul_le_mul_of_nonneg_right hlog_r'_ge (sub_nonneg.mpr hmono1)
    have hstep2 := hstep1.trans hconv
    exact le_of_mul_le_mul_right (by linarith) hlog_Rn_pos
  have hT1_le : characteristic y ⊤ 1 ≤ characteristic y ⊤ r' / 4 := by
    linarith [le_max_left (4 * |characteristic y ⊤ 1|) 1, le_abs_self (characteristic y ⊤ 1)]
  have hdiff_lb : (1 / 4 : ℝ) * characteristic y ⊤ r' ≤
      characteristic y ⊤ r' - characteristic y ⊤ (R n) := by linarith
  have hlog_err : 2 * K' * C₀ * Real.log r' ≤ (K' / 8) * characteristic y ⊤ r' := by
    have hTy_half_pos : 0 < characteristic y ⊤ ((R n) ^ 2 / 2) := by
      linarith [le_max_right (4 * |characteristic y ⊤ 1|) 1]
    have hlog_lt : Real.log ((R n) ^ 2) <
        (1 / (16 * (C₀ + 1))) * characteristic y ⊤ ((R n) ^ 2 / 2) :=
      (div_lt_iff₀ hTy_half_pos).mp hlog_small
    have h1 : Real.log r' ≤ (1 / (16 * (C₀ + 1))) * characteristic y ⊤ r' := by
      calc Real.log r' ≤ Real.log ((R n) ^ 2) := Real.log_le_log (by nlinarith) hr'_mem.2
        _ ≤ (1 / (16 * (C₀ + 1))) * characteristic y ⊤ ((R n) ^ 2 / 2) := hlog_lt.le
        _ ≤ (1 / (16 * (C₀ + 1))) * characteristic y ⊤ r' :=
          mul_le_mul_of_nonneg_left hTy_r'_ge (by positivity)
    have h2 : 2 * K' * C₀ * Real.log r' ≤
        (K' / 8) * (C₀ / (C₀ + 1)) * characteristic y ⊤ r' := by
      calc 2 * K' * C₀ * Real.log r'
          ≤ 2 * K' * C₀ * ((1 / (16 * (C₀ + 1))) * characteristic y ⊤ r') :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (K' / 8) * (C₀ / (C₀ + 1)) * characteristic y ⊤ r' := by
            field_simp; ring
    have hfrac : (K' / 8) * (C₀ / (C₀ + 1)) ≤ K' / 8 :=
      mul_le_of_le_one_right (by linarith) ((div_le_one (by linarith)).mpr (by linarith))
    exact h2.trans (mul_le_mul_of_nonneg_right hfrac hTy_r'_pos.le)
  have hmul_lb : (K' / 4) * characteristic y ⊤ r' ≤
      K' * (characteristic y ⊤ r' - characteristic y ⊤ (R n)) := by
    rw [show K' / 4 = K' * (1 / 4 : ℝ) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiff_lb hK'0.le
  have hfinal_r' : (K' / 8) * characteristic y ⊤ r' ≤ characteristic (fun z ↦ y (g z)) ⊤ r' := by
    dsimp only [C₀] at hlog_err; linarith
  have hfinal : K * characteristic y ⊤ r' ≤ characteristic (fun z ↦ y (g z)) ⊤ r := by
    have hM_le : M * characteristic y ⊤ r' ≤ characteristic (fun z ↦ y (g z)) ⊤ r := by
      dsimp only [K'] at hfinal_r'; linarith
    exact (mul_le_mul_of_nonneg_right hKM hTy_r'_pos.le).trans hM_le
  exact ⟨r, hr_ge_B, hr_Tpos, hfinal⟩

/-- Unshifted Clunie growth-ratio corollary: for transcendental meromorphic `y`, transcendental
entire `g`, and any `K : ℝ`, `K * T(r, y) ≤ T(r, y ∘ g)` holds for arbitrarily large `r`. -/
theorem clunie_characteristic_comp_frequently_ge
    {y g : ℂ → ℂ} (hy : IsTranscendental y) (hg : Complex.IsTranscendentalEntire g) (K : ℝ) :
    ∃ᶠ r : ℝ in Filter.atTop,
      0 < characteristic (fun z ↦ y (g z)) ⊤ r ∧
      K * characteristic y ⊤ r ≤ characteristic (fun z ↦ y (g z)) ⊤ r := by
  have hfreq := clunie_characteristic_comp_div_shift_unbounded hy hg (max K 0)
  rw [Filter.frequently_atTop] at hfreq ⊢
  intro B
  obtain ⟨r, hrB, hr_pos, hr_ineq⟩ := hfreq (max B 1)
  have hr1 : 1 ≤ r := (le_max_right B 1).trans hrB
  have hr_le : r ≤ r + 1 / characteristic (fun z ↦ y (g z)) ⊤ r := by
    have : 0 ≤ 1 / characteristic (fun z ↦ y (g z)) ⊤ r := by positivity
    linarith
  have hTy_mono := characteristic_monotoneOn hy.meromorphic
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hr_le
  have hK_le : K * characteristic y ⊤ r ≤ max K 0 * characteristic y ⊤ r := by
    have hTy_nn : 0 ≤ characteristic y ⊤ r := characteristic_nonneg hr1
    exact mul_le_mul_of_nonneg_right (le_max_left K 0) hTy_nn
  have hmax_le : max K 0 * characteristic y ⊤ r ≤
      max K 0 * characteristic y ⊤ (r + 1 / characteristic (fun z ↦ y (g z)) ⊤ r) :=
    mul_le_mul_of_nonneg_left hTy_mono (le_max_right K 0)
  exact ⟨r, (le_max_left B 1).trans hrB, hr_pos, hK_le.trans (hmax_le.trans hr_ineq)⟩

end ValueDistribution
