module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# One-Dimensional Dirichlet and Zero-Mean Wirtinger--Poincaré Inequalities

Sharp one-dimensional $L^2$ Wirtinger--Poincaré inequalities on bounded intervals $(a, b)$
($a < b$) for Sobolev functions `TauCeti.W1p` and classical functions, together with
almost-everywhere classical-to-weak derivative bridges for `TauCeti.W1p` and `TauCeti.Wkp`
and sharpness / boundary-condition counterexamples:

1. **Classical-to-Sobolev a.e. bridges**: identifying `W1p.intervalRepresentativeL`, `deriv h`
   with `W1p.gradient`, and `iteratedDeriv 2 h` with `Wkp.iteratedGradient 1` when a continuous
   function on `[a, b]` represents a `W^{1,p}(a, b)` or `W^{2,p}(a, b)` class, plus a canonical
   constructor from `ContDiffOn ℝ 1 h (Icc a b)`.
2. **Sharp 1D Dirichlet Wirtinger inequality**: for `u ∈ H¹(a, b)` with zero endpoint traces
   `W1p.intervalTraceL hab u = (0, 0)` (and classical `HasDerivAt`, `ContDiffOn`, or continuous
   `H¹` functions vanishing at `a` and `b`),
   $$\int_a^b u(x)^2\,dx \le \left(\frac{b - a}{\pi}\right)^2 \int_a^b (u'(x))^2\,dx,$$
   proved by odd reflection onto `[2a - b, b]` and application of
   `TauCeti.integral_norm_sub_average_sq_le`.
3. **1D Zero-mean Poincaré and Neumann Wirtinger inequalities**: for `u ∈ H¹(a, b)` with mean
   $\bar{u} = \fint_a^b u$, both the elementary bound with constant $(b - a)^2$ and the sharp
   Neumann Wirtinger bound with constant $((b - a)/\pi)^2$ via even reflection onto `[2a - b, b]`,
   together with prescribed-integral specializations for classical `H¹` and `C¹` functions.
4. **Sharpness and boundary-necessity witnesses**: equality at `x ↦ sin (π (x - a) / (b - a))`,
   impossibility of any smaller constant `C < ((b - a) / π)^2`, and counterexamples showing that
   Dirichlet Wirtinger fails without endpoint vanishing (both with zero and one vanished endpoint).

## Main declarations

* `TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn`,
  `TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn`,
  `TauCeti.W1p.intervalIntegrable_deriv_sq_of_continuousOn`,
  `TauCeti.W1p.exists_of_contDiffOn_Icc`,
  `TauCeti.Wkp.iteratedDeriv_two_ae_eq_iteratedGradient_of_continuousOn`
* `TauCeti.W1p.integral_intervalRepresentativeL_sq_le_wirtinger`,
  `TauCeti.W1p.integral_value_sq_le_wirtinger`,
  `TauCeti.integral_sq_le_wirtinger_of_hasDerivAt`,
  `TauCeti.integral_sq_le_wirtinger_of_contDiffOn`,
  `TauCeti.integral_sq_le_wirtinger_of_continuousOn_w1p`
* `TauCeti.W1p.integral_sub_average_sq_le_length_sq`,
  `TauCeti.W1p.integral_sub_average_sq_le_wirtinger`,
  `TauCeti.W1p.integral_sub_const_sq_le_length_sq_of_integral_eq`,
  `TauCeti.W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq`,
  `TauCeti.integral_sub_average_sq_le_wirtinger_of_contDiffOn`,
  `TauCeti.integral_sub_const_sq_le_length_sq_of_integral_eq`,
  `TauCeti.integral_sub_const_sq_le_wirtinger_of_integral_eq`
* `TauCeti.integral_sq_sin_mode_eq_wirtinger`,
  `TauCeti.not_exists_wirtinger_lt_const`,
  `TauCeti.not_wirtinger_without_boundary_zero`,
  `TauCeti.not_wirtinger_of_single_boundary_zero`

## References

* Iasson Karafyllis, Filippos Vokos, Miroslav Krstic, *Feedback Stabilization of Tank-Liquid
  System with Robustness to Surface Tension*, arXiv:2301.01688 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Real Topology

namespace TauCeti

private local instance instIsFiniteMeasureIooIntervalWirtinger {a b : ℝ} :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

private theorem W1p.integrable_norm_gradient_sq {a b : ℝ}
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.gradient u)).aestronglyMeasurable).1
    (Lp.memLp (W1p.gradient u))

/-! ### 1. Classical-to-Sobolev Representatives and Almost-Everywhere Derivative Bridges -/

section Bridges

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If a function `h : ℝ → ℝ` is continuous on `[a, b]` (`a < b`) and agrees almost everywhere
on `(a, b)` with `u ∈ W^{1,p}(a, b)`, then `W1p.intervalRepresentativeL hab u` evaluates to `h x`
at every point `x ∈ [a, b]`, including the endpoints. -/
theorem W1p.intervalRepresentativeL_apply_eq_of_continuousOn (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc a b))
    (hae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] h) {x : ℝ}
    (hx : x ∈ Icc a b) :
    W1p.intervalRepresentativeL hab u ⟨x, hx⟩ = h x := by
  let w : C(Icc a b, ℝ) :=
    ⟨fun t ↦ h t.val, hc.comp_continuous continuous_subtypeVal fun t ↦ t.property⟩
  have hrep : W1p.intervalRepresentativeL hab u = w := by
    refine (W1p.intervalRepresentativeL_eq_iff hab u w).2 ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
    rfl
  exact congrArg (fun g : C(Icc a b, ℝ) ↦ g ⟨x, hx⟩) hrep

/-- If `h : ℝ → ℝ` is continuous on `[a, b]` (`a < b`) and represents `u ∈ W^{1,p}(a, b)`,
then its classical derivative `deriv h` agrees almost everywhere on `(a, b)` with
`W1p.gradient u`. -/
theorem W1p.deriv_ae_eq_gradient_of_continuousOn (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc a b))
    (hae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] h) :
    deriv h =ᵐ[volume.restrict (Ioo a b)] W1p.gradient u := by
  have hae_der := W1p.ae_hasDerivAt_intervalRepresentativeL hab u
  filter_upwards [ae_restrict_of_ae hae_der, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  have hd : HasDerivAt
      (fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)) (W1p.gradient u x) x :=
    hx (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hxI)
  have heq :
      (fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)) =ᶠ[𝓝 x] h := by
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with t ht
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    simpa only [projIcc_of_mem hab.le htIcc] using
      W1p.intervalRepresentativeL_apply_eq_of_continuousOn hab u hc hae htIcc
  exact (hd.congr_of_eventuallyEq heq.symm).deriv

/-- For `h : ℝ → ℝ` continuous on `[a, b]` (`a < b`) representing `u ∈ H¹(a, b)`,
`(deriv h)^2` is interval integrable on `[a, b]` and its integral equals
`∫ x in a..b, (W1p.gradient u x)^2`. -/
theorem W1p.intervalIntegrable_deriv_sq_of_continuousOn (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc a b))
    (hae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] h) :
    IntervalIntegrable (fun x ↦ deriv h x ^ 2) volume a b ∧
      ∫ x in a..b, deriv h x ^ 2 = ∫ x in a..b, W1p.gradient u x ^ 2 := by
  have hg_sq : IntegrableOn (fun x ↦ W1p.gradient u x ^ 2) (Ioo a b) volume := by
    change Integrable (fun x ↦ W1p.gradient u x ^ 2) (volume.restrict (Ioo a b))
    simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using W1p.integrable_norm_gradient_sq u
  have hd_ae := W1p.deriv_ae_eq_gradient_of_continuousOn hab u hc hae
  have hsq_ae : (fun x ↦ deriv h x ^ 2) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.gradient u x ^ 2 := hd_ae.mono fun x hx ↦ congrArg (· ^ 2) hx
  have hd_sq : IntegrableOn (fun x ↦ deriv h x ^ 2) (Ioo a b) volume := hg_sq.congr hsq_ae.symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hd_sq, ?_⟩
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hsq_ae

/-- Any `C¹([a, b])` function (`a < b`) represents an element of `H¹(a, b)` whose weak gradient
agrees almost everywhere on `(a, b)` with `deriv h`. -/
theorem W1p.exists_of_contDiffOn_Icc (hab : a < b) {h : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 h (Icc a b)) :
    ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] h ∧
      (W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv h := by
  have hAC : AbsolutelyContinuousOnInterval h a b := by
    rw [← uIcc_of_le hab.le] at hc
    exact hc.absolutelyContinuousOnInterval
  let g : ℝ → ℝ := derivWithin h (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hg_ae : deriv h =ᵐ[volume.restrict (Ioo a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hg_sq : Integrable (fun x ↦ g x ^ 2) (volume.restrict (Ioo a b)) :=
    (hg_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a b)) :=
    (hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq hg_meas).2 hg_sq
  have hd_memLp : MemLp (deriv h) 2 (volume.restrict (Ioo a b)) := hg_memLp.ae_eq hg_ae.symm
  exact hAC.exists_w1p_value_gradient_ae_eq hd_memLp

/-- If `h : ℝ → ℝ` is continuous on `[a, b]` (`a < b`) and represents `w ∈ W^{2,p}(a, b)`,
then its classical second derivative `iteratedDeriv 2 h` agrees almost everywhere on `(a, b)`
with `x ↦ Wkp.iteratedGradient 1 w x 1`. -/
theorem Wkp.iteratedDeriv_two_ae_eq_iteratedGradient_of_continuousOn (hab : a < b)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc a b))
    (hae : (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] h) :
    iteratedDeriv 2 h =ᵐ[volume.restrict (Ioo a b)] fun x ↦ Wkp.iteratedGradient 1 w x 1 := by
  have hae1 : (W1p.value (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] h := by
    rwa [← Wkp.value_lowerOrder_one] at hae
  let G : ℝ → ℝ := fun t ↦ Wkp.derivIntervalRepresentativeL hab w (projIcc a b hab.le t)
  have hderiv_eq : EqOn (deriv h) G (Ioo a b) := fun x hx ↦ by
    have hnhds : h =ᶠ[𝓝 x]
        fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 w) (projIcc a b hab.le t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
      simpa only [projIcc_of_mem hab.le htIcc] using
        (W1p.intervalRepresentativeL_apply_eq_of_continuousOn hab (Wkp.lowerOrder 1 w)
          hc hae1 htIcc).symm
    have hd := (Wkp.hasDerivAt_intervalRepresentativeL hab w hx).congr_of_eventuallyEq hnhds
    simpa only [G, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)] using hd.deriv
  have hdG_ae : deriv G =ᵐ[volume.restrict (Ioo a b)] fun x ↦ Wkp.iteratedGradient 1 w x 1 := by
    have hG_cont : ContinuousOn G (Icc a b) :=
      ((Wkp.derivIntervalRepresentativeL hab w).continuous.comp continuous_projIcc).continuousOn
    have hG_val :
        (W1p.value (Wkp.derivW1pL a b p w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G := by
      simpa only [Wkp.value_derivW1pL w] using
        Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab w
    exact (W1p.deriv_ae_eq_gradient_of_continuousOn hab (Wkp.derivW1pL a b p w)
      hG_cont hG_val).trans (Wkp.gradient_derivW1pL_ae w)
  filter_upwards [hdG_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  have hnhds : deriv h =ᶠ[𝓝 x] G :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxI.1 hxI.2) fun t ht ↦ hderiv_eq ht
  rw [iteratedDeriv_succ, iteratedDeriv_one, hnhds.deriv_eq, hx]

end Bridges

/-! ### 2. Odd and Even Reflections on `[2a - b, b]` and Sharp 1D Wirtinger Inequalities -/

section Wirtinger

variable {a b : ℝ}

private lemma integral_reflect_left {a b : ℝ} {g : ℝ → ℝ} :
    ∫ t in (2 * a - b)..a, g (2 * a - t) = ∫ s in a..b, g s := by
  have hsub := intervalIntegral.integral_comp_sub_left g (2 * a) (a := 2 * a - b) (b := a)
  rw [show 2 * a - (2 * a - b) = b by ring, show 2 * a - a = a by ring] at hsub
  exact hsub

private lemma intervalIntegrable_reflect_left {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ g (2 * a - t)) volume (2 * a - b) a := by
  have h1 := hg.symm.comp_sub_left (2 * a)
  rw [show 2 * a - a = a by ring, show 2 * a - b = 2 * a - b by ring] at h1
  simpa only [sub_sub_cancel] using h1

private lemma two_mul_a_sub_lt_b {a b : ℝ} (hab : a < b) : 2 * a - b < b := by linarith

private lemma a_mem_uIcc_reflect {a b : ℝ} (hab : a ≤ b) :
    a ∈ uIcc (2 * a - b) b := by
  rw [uIcc_of_le (by linarith)]
  exact ⟨by linarith, hab⟩

private lemma integral_sq_even_or_odd_reflect {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc (2 * a - b) b))
    (hF_R : ∀ t ∈ Icc a b, F t = f t)
    (hF_L : ∀ t ∈ Icc (2 * a - b) a, F t ^ 2 = f (2 * a - t) ^ 2) :
    ∫ t in (2 * a - b)..b, F t ^ 2 = 2 * ∫ x in a..b, f x ^ 2 := by
  have hF2_cont : ContinuousOn (fun t ↦ F t ^ 2) (Icc (2 * a - b) b) := hF_cont.pow 2
  have hF2_L : IntervalIntegrable (fun t ↦ F t ^ 2) volume (2 * a - b) a :=
    (hF2_cont.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc (by linarith)
  have hF2_R : IntervalIntegrable (fun t ↦ F t ^ 2) volume a b :=
    (hF2_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals hF2_L hF2_R]
  have hL : ∫ t in (2 * a - b)..a, F t ^ 2 = ∫ x in a..b, f x ^ 2 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ hF_L t ((uIcc_of_le (show 2 * a - b ≤ a by
      linarith)) ▸ ht)]
    exact integral_reflect_left (g := fun x ↦ f x ^ 2)
  have hR : ∫ t in a..b, F t ^ 2 = ∫ x in a..b, f x ^ 2 :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hF_R t (uIcc_of_le hab ▸ ht)]
  rw [hL, hR, two_mul]

private lemma memLp_reflect_grad {a b : ℝ} (hab : a ≤ b) {f' F' : ℝ → ℝ}
    (hf'2 : IntervalIntegrable (fun x ↦ f' x ^ 2) volume a b)
    (hF'_L : ∀ t < a, F' t ^ 2 = f' (2 * a - t) ^ 2)
    (hF'_R : ∀ t, a ≤ t → F' t = f' t)
    (hF'_ii : IntervalIntegrable F' volume (2 * a - b) b) :
    MemLp F' 2 (volume.restrict (Ioc (2 * a - b) b)) ∧
      ∫ t in (2 * a - b)..b, F' t ^ 2 = 2 * ∫ x in a..b, f' x ^ 2 := by
  have hL2 : IntervalIntegrable (fun t ↦ F' t ^ 2) volume (2 * a - b) a := by
    refine (intervalIntegrable_reflect_left hf'2).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume a),
      ae_restrict_mem measurableSet_uIoc] with t hne ht
    rw [uIoc_of_le (by linarith)] at ht
    exact (hF'_L t (lt_of_le_of_ne ht.2 hne)).symm
  have hR2 : IntervalIntegrable (fun t ↦ F' t ^ 2) volume a b := by
    refine hf'2.congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
    rw [uIoc_of_le hab] at ht
    exact congrArg (· ^ 2) (hF'_R t ht.1.le).symm
  have hF'2_ii : IntervalIntegrable (fun t ↦ F' t ^ 2) volume (2 * a - b) b := hL2.trans hR2
  have hF'_memLp : MemLp F' 2 (volume.restrict (Ioc (2 * a - b) b)) := by
    have hmeas : AEStronglyMeasurable F' (volume.restrict (Ioc (2 * a - b) b)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : 2 * a - b ≤ b)).1
        hF'_ii).aestronglyMeasurable
    have h2 : Integrable (fun t ↦ F' t ^ 2) (volume.restrict (Ioc (2 * a - b) b)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : 2 * a - b ≤ b)).1 hF'2_ii
    exact (memLp_two_iff_integrable_sq hmeas).2 h2
  refine ⟨hF'_memLp, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hL2 hR2]
  have hL_eq : ∫ t in (2 * a - b)..a, F' t ^ 2 = ∫ x in a..b, f' x ^ 2 := by
    have hc : ∫ t in (2 * a - b)..a, F' t ^ 2 = ∫ t in (2 * a - b)..a, f' (2 * a - t) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume a] with t hne ht
      rw [uIoc_of_le (by linarith)] at ht
      exact hF'_L t (lt_of_le_of_ne ht.2 hne)
    rw [hc]
    exact integral_reflect_left (g := fun x ↦ f' x ^ 2)
  have hR_eq : ∫ t in a..b, F' t ^ 2 = ∫ x in a..b, f' x ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le hab] at ht
    exact congrArg (· ^ 2) (hF'_R t ht.1.le)
  rw [hL_eq, hR_eq, two_mul]

/-- **Sharp one-dimensional Dirichlet Wirtinger inequality** for `u ∈ H¹(a, b)` (`a < b`) with
vanishing endpoint traces `W1p.intervalTraceL hab u = (0, 0)`. Proved by odd reflection onto
`[2a - b, b]` and application of `TauCeti.integral_norm_sub_average_sq_le`. -/
theorem W1p.integral_intervalRepresentativeL_sq_le_wirtinger (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (h0 : W1p.intervalTraceL hab u = (0, 0)) :
    ∫ x in a..b, W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  let f' : ℝ → ℝ := W1p.gradient u
  have hfa : f a = 0 := by
    have h1 := congrArg Prod.fst h0
    simpa [f, W1p.intervalTraceL_apply, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)] using h1
  have hfb : f b = 0 := by
    have h2 := congrArg Prod.snd h0
    simpa [f, W1p.intervalTraceL_apply, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)] using h2
  have hf'_memLp : MemLp f' 2 (volume.restrict (Ioo a b)) := Lp.memLp _
  have hf'_ii : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (hf'_memLp.integrable one_le_two)
  have hf'2_ii : IntervalIntegrable (fun x ↦ f' x ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (by
      change Integrable (fun x ↦ f' x ^ 2) (volume.restrict (Ioo a b))
      simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using W1p.integrable_norm_gradient_sq u)
  let F' : ℝ → ℝ := fun t ↦ if t < a then f' (2 * a - t) else f' t
  let F : ℝ → ℝ := fun t ↦ ∫ s in a..t, F' s
  have hF'_L : IntervalIntegrable F' volume (2 * a - b) a := by
    refine (intervalIntegrable_reflect_left hf'_ii).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume a),
      ae_restrict_mem measurableSet_uIoc] with t hne ht
    rw [uIoc_of_le (by linarith)] at ht
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne ht.2 hne) h).symm
  have hF'_R : IntervalIntegrable F' volume a b := by
    refine hf'_ii.congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
    rw [uIoc_of_le hab.le] at ht
    exact (ite_eq_right_iff.mpr fun h ↦ absurd ht.1.le (not_le.mpr h)).symm
  have hF'_ii : IntervalIntegrable F' volume (2 * a - b) b := hF'_L.trans hF'_R
  have hF_AC : AbsolutelyContinuousOnInterval F (2 * a - b) b :=
    hF'_ii.absolutelyContinuousOnInterval_intervalIntegral (a_mem_uIcc_reflect hab.le)
  have hF_deriv : ∀ᵐ t, t ∈ uIoc (2 * a - b) b → HasDerivAt F (F' t) t :=
    hF'_ii.ae_hasDerivAt_integral.mono fun t ht hmem ↦
      ht (uIoc_subset_uIcc hmem) a (a_mem_uIcc_reflect hab.le)
  have hF_eq_right : ∀ t ∈ Icc a b, F t = f t := fun t ht ↦ by
    have hsplit : ∫ s in a..t, F' s = ∫ s in a..t, f' s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le ht.1] at hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd hs.1.le (not_le.mpr h)
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
    change (∫ s in a..t, F' s) = f t
    rw [hsplit]
    dsimp only [f, f']
    rw [projIcc_of_mem hab.le ht, hftc]
    have hfa' : W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
      simpa [f, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)] using hfa
    rw [hfa', sub_zero]
  have hF_eq_left : ∀ t ∈ Icc (2 * a - b) a, F t = -f (2 * a - t) := fun t ht ↦ by
    have h2at : 2 * a - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsplit : ∫ s in a..t, F' s = ∫ s in a..t, f' (2 * a - s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume a] with s hne hs
      rw [uIoc_of_ge ht.2] at hs
      exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hs.2 hne) h
    have hcomp := intervalIntegral.integral_comp_sub_left f' (2 * a) (a := a) (b := t)
    simp only [show 2 * a - a = a by ring] at hcomp
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨2 * a - t, h2at⟩
    change (∫ s in a..t, F' s) = -f (2 * a - t)
    rw [hsplit]
    have hsub : ∫ s in a..t, f' (2 * a - s) = -(∫ s in a..(2 * a - t), f' s) := by
      rw [hcomp, intervalIntegral.integral_symm]
    rw [hsub]
    dsimp only [f, f']
    rw [projIcc_of_mem hab.le h2at, hftc]
    have hfa' : W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
      simpa [f, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)] using hfa
    rw [hfa', sub_zero]
  have hFab : F (2 * a - b) = F b := by
    rw [hF_eq_left (2 * a - b) ⟨le_rfl, by linarith⟩, hF_eq_right b (right_mem_Icc.2 hab.le)]
    simp [show 2 * a - (2 * a - b) = b by ring, hfb]
  obtain ⟨hF'_memLp, hRHS⟩ := memLp_reflect_grad hab.le hf'2_ii
    (fun t ht ↦ by simp [F', ht]) (fun t ht ↦ by simp [F', not_lt.mpr ht]) hF'_ii
  have hF_cont : ContinuousOn F (Icc (2 * a - b) b) := by
    simpa only [uIcc_of_le (by linarith : 2 * a - b ≤ b)] using hF_AC.continuousOn
  have hF_int_L : IntervalIntegrable F volume (2 * a - b) a :=
    (hF_cont.mono (Icc_subset_Icc_right hab.le)).intervalIntegrable_of_Icc (by linarith)
  have hF_int_R : IntervalIntegrable F volume a b :=
    (hF_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hab.le
  have hmean : (⨍ y in (2 * a - b)..b, F y) = 0 := by
    rw [interval_average_eq, ← intervalIntegral.integral_add_adjacent_intervals hF_int_L hF_int_R]
    have hL : ∫ t in (2 * a - b)..a, F t = -∫ s in a..b, f s := by
      rw [intervalIntegral.integral_congr fun t ht ↦
          hF_eq_left t ((uIcc_of_le (show 2 * a - b ≤ a by linarith)) ▸ ht),
        intervalIntegral.integral_neg, integral_reflect_left]
    have hR : ∫ t in a..b, F t = ∫ t in a..b, f t :=
      intervalIntegral.integral_congr fun t ht ↦ hF_eq_right t (uIcc_of_le hab.le ▸ ht)
    rw [hL, hR, neg_add_cancel, smul_zero]
  have hwirt := TauCeti.integral_norm_sub_average_sq_le (two_mul_a_sub_lt_b hab) hF_AC
    hF_deriv hFab hF'_memLp
  rw [hmean] at hwirt
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at hwirt
  have hLHS := integral_sq_even_or_odd_reflect hab.le hF_cont hF_eq_right
    fun t ht ↦ by rw [hF_eq_left t ht, neg_sq]
  have hper : ((b - (2 * a - b)) / (2 * Real.pi)) ^ 2 = ((b - a) / Real.pi) ^ 2 := by
    congr 1; field_simp [Real.pi_ne_zero]; ring
  rw [hLHS, hRHS, hper] at hwirt
  linarith

/-- **Sharp one-dimensional Dirichlet Wirtinger inequality** in `W1p.value` form on `(a, b)`
(`a < b`). -/
theorem W1p.integral_value_sq_le_wirtinger (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (h0 : W1p.intervalTraceL hab u = (0, 0)) :
    ∫ x in a..b, W1p.value u x ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2 := by
  have heq : ∫ x in a..b, W1p.value u x ^ 2 =
      ∫ x in a..b, W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with x hx
    exact congrArg (· ^ 2) hx
  rw [heq]
  exact W1p.integral_intervalRepresentativeL_sq_le_wirtinger hab u h0

private lemma integral_sq_le_wirtinger_of_repr (hab : a < b) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b)) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hu_val : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v)
    (hva : v a = 0) (hvb : v b = 0) :
    ∫ x in a..b, v x ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2 := by
  have htrace : W1p.intervalTraceL hab u = (0, 0) := by
    rw [W1p.intervalTraceL_apply,
      W1p.intervalRepresentativeL_apply_eq_of_continuousOn hab u hv hu_val (left_mem_Icc.2 hab.le),
      W1p.intervalRepresentativeL_apply_eq_of_continuousOn hab u hv hu_val (right_mem_Icc.2 hab.le),
      hva, hvb]
  have hwirt := W1p.integral_intervalRepresentativeL_sq_le_wirtinger hab u htrace
  have hL : ∫ x in a..b, W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) ^ 2 =
      ∫ x in a..b, v x ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      have hxIcc : x ∈ Icc a b := uIcc_of_le hab.le ▸ hx
      rw [projIcc_of_mem hab.le hxIcc,
        W1p.intervalRepresentativeL_apply_eq_of_continuousOn hab u hv hu_val hxIcc]
  rwa [hL] at hwirt

/-- **Sharp one-dimensional Dirichlet Wirtinger inequality (`HasDerivAt` form)** on `[a, b]`
(`a < b`): if `v` has continuous derivative `v'` on `[a, b]` and `v a = 0`, `v b = 0`, then
`∫ x in a..b, v x ^ 2 ≤ ((b - a) / π) ^ 2 * ∫ x in a..b, v' x ^ 2`. -/
theorem integral_sq_le_wirtinger_of_hasDerivAt (hab : a < b) {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x) (hv' : ContinuousOn v' (Icc a b))
    (hva : v a = 0) (hvb : v b = 0) :
    ∫ x in a..b, v x ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, v' x ^ 2 := by
  have hv_cont : ContinuousOn v (Icc a b) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hv_AC : AbsolutelyContinuousOnInterval v a b := by
    refine
      (uIcc_of_le hab.le ▸ hv_cont).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        countable_empty (fun x hx ↦ hv x (Ioo_subset_Icc_self (by
          simpa only [uIoo, min_eq_left hab.le, max_eq_right hab.le] using hx.1)))
        (hv'.intervalIntegrable_of_Icc hab.le)
  have hv'_sq : Integrable (fun x ↦ v' x ^ 2) (volume.restrict (Ioo a b)) :=
    (hv'.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hv'_meas : AEStronglyMeasurable v' (volume.restrict (Ioo a b)) :=
    (hv'.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hv'_memLp : MemLp v' 2 (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq hv'_meas).2 hv'_sq
  have hv'_ae : deriv v =ᵐ[volume.restrict (Ioo a b)] v' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hv x (Ioo_subset_Icc_self hx)).deriv
  have hdv_memLp : MemLp (deriv v) 2 (volume.restrict (Ioo a b)) := hv'_memLp.ae_eq hv'_ae.symm
  obtain ⟨u, hu_val, hu_grad⟩ := hv_AC.exists_w1p_value_gradient_ae_eq hdv_memLp
  have hwirt := integral_sq_le_wirtinger_of_repr hab hv_cont u hu_val hva hvb
  have hR : ∫ x in a..b, W1p.gradient u x ^ 2 = ∫ x in a..b, v' x ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hu_grad, hv'_ae] with x hx1 hx2
    exact congrArg (· ^ 2) (hx1.trans hx2)
  rwa [hR] at hwirt

/-- **Sharp one-dimensional Dirichlet Wirtinger inequality (`C¹([a, b])` form)** (`a < b`):
if `v ∈ C¹([a, b])` and `v a = 0`, `v b = 0`, then
`∫ x in a..b, v x ^ 2 ≤ ((b - a) / π) ^ 2 * ∫ x in a..b, deriv v x ^ 2`. -/
theorem integral_sq_le_wirtinger_of_contDiffOn (hab : a < b) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc a b)) (hva : v a = 0) (hvb : v b = 0) :
    ∫ x in a..b, v x ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, deriv v x ^ 2 := by
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_of_contDiffOn_Icc hab hv
  have hwirt := integral_sq_le_wirtinger_of_repr hab hv.continuousOn u hu_val hva hvb
  have hR : ∫ x in a..b, W1p.gradient u x ^ 2 = ∫ x in a..b, deriv v x ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hu_grad.mono fun x hx ↦ congrArg (· ^ 2) hx)
  rwa [hR] at hwirt

/-- **Sharp one-dimensional Dirichlet Wirtinger inequality for continuous `H¹(a, b)` functions**:
if `v` is continuous on `[a, b]` (`a < b`), represents `u ∈ H¹(a, b)`, and `v a = 0`, `v b = 0`,
then `∫ x in a..b, v x ^ 2 ≤ ((b - a) / π) ^ 2 * ∫ x in a..b, deriv v x ^ 2`. -/
theorem integral_sq_le_wirtinger_of_continuousOn_w1p (hab : a < b) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b))
    (hu : ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v)
    (hva : v a = 0) (hvb : v b = 0) :
    ∫ x in a..b, v x ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, deriv v x ^ 2 := by
  obtain ⟨u, hu_val⟩ := hu
  have hwirt := integral_sq_le_wirtinger_of_repr hab hv u hu_val hva hvb
  have hR := (W1p.intervalIntegrable_deriv_sq_of_continuousOn hab u hv hu_val).2
  rwa [← hR] at hwirt

end Wirtinger

/-! ### 3. Zero-Mean Poincaré and Sharp Neumann Wirtinger Inequalities on `(a, b)` -/

section ZeroMeanPoincare

variable {a b : ℝ}

/-- **Elementary one-dimensional zero-mean Poincaré inequality on `(a, b)`** (`a < b`):
for every `u ∈ H¹(a, b)` with mean `m = ⨍ y in a..b, W1p.value u y`,
`∫ x in a..b, (W1p.value u x - m) ^ 2 ≤ (b - a) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2`. -/
theorem W1p.integral_sub_average_sq_le_length_sq (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in a..b, (W1p.value u x - ⨍ y in a..b, (W1p.value u : ℝ → ℝ) y) ^ 2 ≤
      (b - a) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2 := by
  set m := ⨍ y in a..b, (W1p.value u : ℝ → ℝ) y
  let f : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  have hf_cont : Continuous f :=
    (W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hf_ae := W1p.value_ae_eq_intervalRepresentativeL hab u
  have hm_eq : m = ⨍ y in a..b, f y := by
    simp only [m, interval_average_eq]
    congr 1
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hf_ae
  have havg_zero : ∫ y in a..b, (f y - m) = 0 := by
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable a b) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hm_eq, interval_average_eq, smul_eq_mul]
    have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
    field_simp [hL]
    ring
  obtain ⟨xStar, hxStar, hxStar_eq⟩ : ∃ xStar ∈ Icc a b, f xStar = m := by
    by_contra hnone
    push Not at hnone
    have hpos_or_neg : (∀ x ∈ Icc a b, 0 < f x - m) ∨ (∀ x ∈ Icc a b, f x - m < 0) := by
      by_cases h1 : 0 < f a - m
      · left
        intro x hx
        by_contra hle
        have hxle : f x - m ≤ 0 := not_lt.1 hle
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1
          ((hf_cont.sub continuous_const).continuousOn.mono (Icc_subset_Icc_right hx.2))
          ⟨hxle, h1.le⟩
        exact hnone c ⟨(left_mem_Icc.2 hab.le).1.trans hc.1, hc.2.trans hx.2⟩
          (sub_eq_zero.1 hc0)
      · have h1' : f a - m < 0 :=
          lt_of_le_of_ne (not_lt.1 h1) (sub_ne_zero.2 (hnone a (left_mem_Icc.2 hab.le)))
        right
        intro x hx
        by_contra hge
        have hxge : 0 ≤ f x - m := not_lt.1 hge
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx.1
          ((hf_cont.sub continuous_const).continuousOn.mono (Icc_subset_Icc_right hx.2))
          ⟨h1'.le, hxge⟩
        exact hnone c ⟨(left_mem_Icc.2 hab.le).1.trans hc.1, hc.2.trans hx.2⟩
          (sub_eq_zero.1 hc0)
    rcases hpos_or_neg with hpos | hneg
    · have hlt := intervalIntegral.integral_pos (f := fun x ↦ f x - m) hab
        (by fun_prop)
        (fun x hx ↦ (hpos x (Ioc_subset_Icc_self hx)).le)
        ⟨a, left_mem_Icc.2 hab.le, hpos a (left_mem_Icc.2 hab.le)⟩
      linarith
    · have hlt := intervalIntegral.integral_pos (f := fun x ↦ m - f x) hab
        (by fun_prop)
        (fun x hx ↦ by linarith [hneg x (Ioc_subset_Icc_self hx)])
        ⟨a, left_mem_Icc.2 hab.le, by linarith [hneg a (left_mem_Icc.2 hab.le)]⟩
      have hneg_eq : ∫ x in a..b, (m - f x) = -∫ x in a..b, (f x - m) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      linarith
  have hgrad1 : IntegrableOn (fun x ↦ |W1p.gradient u x|) (Ioo a b) volume :=
    ((Lp.memLp (W1p.gradient u)).integrable one_le_two).norm
  have hgrad_ii : IntervalIntegrable (fun x ↦ |W1p.gradient u x|) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hgrad1
  have hg2_ii : IntervalIntegrable (fun x ↦ W1p.gradient u x ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (by
      change Integrable (fun x ↦ W1p.gradient u x ^ 2) (volume.restrict (Ioo a b))
      simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using W1p.integrable_norm_gradient_sq u)
  have hcs_sqrt : ∫ t in a..b, |W1p.gradient u t| ≤
      √(b - a) * √(∫ t in a..b, W1p.gradient u t ^ 2) := by
    have hcs0 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (g := fun t ↦ |W1p.gradient u t|)
      hab.le (by simpa only [sq_abs] using hg2_ii)
    simpa only [sq_abs] using hcs0
  have hcs : (∫ t in a..b, |W1p.gradient u t|) ^ 2 ≤
      (b - a) * ∫ t in a..b, W1p.gradient u t ^ 2 := by
    have hL_nn : 0 ≤ ∫ t in a..b, |W1p.gradient u t| :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _
    have hg2_nn : 0 ≤ ∫ t in a..b, W1p.gradient u t ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    calc (∫ t in a..b, |W1p.gradient u t|) ^ 2
        ≤ (√(b - a) * √(∫ t in a..b, W1p.gradient u t ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hL_nn hcs_sqrt 2
      _ = (b - a) * ∫ t in a..b, W1p.gradient u t ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hab.le), Real.sq_sqrt hg2_nn]
  have hpt :
      ∀ x ∈ Icc a b, (f x - m) ^ 2 ≤ (b - a) * ∫ t in a..b, W1p.gradient u t ^ 2 := by
    intro x hx
    have hftc :=
      W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u ⟨xStar, hxStar⟩ ⟨x, hx⟩
    have hfx : f x - m = ∫ t in xStar..x, W1p.gradient u t := by
      dsimp only [f]
      rw [projIcc_of_mem hab.le hx, ← hxStar_eq]
      dsimp only [f]
      rw [projIcc_of_mem hab.le hxStar]
      exact hftc.symm
    have habs_le : |f x - m| ≤ ∫ t in a..b, |W1p.gradient u t| := by
      rw [hfx, ← Real.norm_eq_abs]
      have hsub : uIoc xStar x ⊆ Ioc a b :=
        Ioc_subset_Ioc (le_min hxStar.1 hx.1) (max_le hxStar.2 hx.2)
      calc ‖∫ t in xStar..x, W1p.gradient u t‖
          ≤ ∫ t in Ι xStar x, ‖W1p.gradient u t‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ t in Ioc a b, ‖W1p.gradient u t‖ :=
            setIntegral_mono_set
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hgrad_ii)
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ ht ↦ hsub ht)
        _ = ∫ t in a..b, |W1p.gradient u t| := by
            rw [intervalIntegral.integral_of_le hab.le]
            simp [Real.norm_eq_abs]
    have hsq_le : (f x - m) ^ 2 ≤ (∫ t in a..b, |W1p.gradient u t|) ^ 2 := by
      rw [← sq_abs (f x - m)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    exact hsq_le.trans hcs
  have heq : ∫ x in a..b, (W1p.value u x - m) ^ 2 = ∫ x in a..b, (f x - m) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with x hx
    exact congrArg (fun y ↦ (y - m) ^ 2) hx
  rw [heq]
  have hint_lhs : IntervalIntegrable (fun x ↦ (f x - m) ^ 2) volume a b :=
    ((hf_cont.sub continuous_const).pow 2).intervalIntegrable a b
  have hbound := intervalIntegral.integral_mono_on hab.le hint_lhs intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
  linarith [hbound]

/-- **Sharp one-dimensional Neumann Wirtinger inequality on `(a, b)`** (`a < b`):
for every `u ∈ H¹(a, b)` with mean `m = ⨍ y in a..b, W1p.value u y`,
`∫ x in a..b, (W1p.value u x - m) ^ 2 ≤
  ((b - a) / π) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2`.
Proved by even reflection onto `[2a - b, b]` and application of
`TauCeti.integral_norm_sub_average_sq_le`. -/
theorem W1p.integral_sub_average_sq_le_wirtinger (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in a..b, (W1p.value u x - ⨍ y in a..b, (W1p.value u : ℝ → ℝ) y) ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2 := by
  set m := ⨍ y in a..b, (W1p.value u : ℝ → ℝ) y
  let f : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  let f' : ℝ → ℝ := W1p.gradient u
  have hf_cont : Continuous f :=
    (W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hf_ae := W1p.value_ae_eq_intervalRepresentativeL hab u
  have hm_eq : m = ⨍ y in a..b, f y := by
    simp only [m, interval_average_eq]
    congr 1
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hf_ae
  have hf'_memLp : MemLp f' 2 (volume.restrict (Ioo a b)) := Lp.memLp _
  have hf'_ii : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (hf'_memLp.integrable one_le_two)
  have hf'2_ii : IntervalIntegrable (fun x ↦ f' x ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (by
      change Integrable (fun x ↦ f' x ^ 2) (volume.restrict (Ioo a b))
      simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using W1p.integrable_norm_gradient_sq u)
  let F' : ℝ → ℝ := fun t ↦ if t < a then -f' (2 * a - t) else f' t
  let F : ℝ → ℝ := fun t ↦ f a + ∫ s in a..t, F' s
  have hF'_L : IntervalIntegrable F' volume (2 * a - b) a := by
    refine (intervalIntegrable_reflect_left hf'_ii).neg.congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume a),
      ae_restrict_mem measurableSet_uIoc] with t hne ht
    rw [uIoc_of_le (by linarith)] at ht
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne ht.2 hne) h).symm
  have hF'_R : IntervalIntegrable F' volume a b := by
    refine hf'_ii.congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
    rw [uIoc_of_le hab.le] at ht
    exact (ite_eq_right_iff.mpr fun h ↦ absurd ht.1.le (not_le.mpr h)).symm
  have hF'_ii : IntervalIntegrable F' volume (2 * a - b) b := hF'_L.trans hF'_R
  have hF_AC : AbsolutelyContinuousOnInterval F (2 * a - b) b :=
    (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
      (hF'_ii.absolutelyContinuousOnInterval_intervalIntegral (a_mem_uIcc_reflect hab.le))
  have hF_deriv : ∀ᵐ t, t ∈ uIoc (2 * a - b) b → HasDerivAt F (F' t) t :=
    hF'_ii.ae_hasDerivAt_integral.mono fun t ht hmem ↦
      (ht (uIoc_subset_uIcc hmem) a (a_mem_uIcc_reflect hab.le)).const_add (f a)
  have hF_eq_right : ∀ t ∈ Icc a b, F t = f t := fun t ht ↦ by
    have hsplit : ∫ s in a..t, F' s = ∫ s in a..t, f' s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le ht.1] at hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd hs.1.le (not_le.mpr h)
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
    change f a + ∫ s in a..t, F' s = f t
    rw [hsplit]
    dsimp only [f, f']
    rw [projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), projIcc_of_mem hab.le ht, hftc]
    ring
  have hF_eq_left : ∀ t ∈ Icc (2 * a - b) a, F t = f (2 * a - t) := fun t ht ↦ by
    have h2at : 2 * a - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsplit : ∫ s in a..t, F' s = -∫ s in a..t, f' (2 * a - s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume a] with s hne hs
      rw [uIoc_of_ge ht.2] at hs
      simp [F', lt_of_le_of_ne hs.2 hne]
    have hcomp := intervalIntegral.integral_comp_sub_left f' (2 * a) (a := a) (b := t)
    simp only [show 2 * a - a = a by ring] at hcomp
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨2 * a - t, h2at⟩
    change f a + ∫ s in a..t, F' s = f (2 * a - t)
    rw [hsplit, hcomp, intervalIntegral.integral_symm, neg_neg]
    dsimp only [f, f']
    rw [projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), projIcc_of_mem hab.le h2at, hftc]
    ring
  have hFab : F (2 * a - b) = F b := by
    rw [hF_eq_left (2 * a - b) ⟨le_rfl, by linarith⟩, hF_eq_right b (right_mem_Icc.2 hab.le)]
    simp [show 2 * a - (2 * a - b) = b by ring]
  obtain ⟨hF'_memLp, hRHS⟩ := memLp_reflect_grad hab.le hf'2_ii
    (fun t ht ↦ by simp [F', ht]) (fun t ht ↦ by simp [F', not_lt.mpr ht]) hF'_ii
  have hF_cont : ContinuousOn F (Icc (2 * a - b) b) := by
    simpa only [uIcc_of_le (by linarith : 2 * a - b ≤ b)] using hF_AC.continuousOn
  have hF_int_L : IntervalIntegrable F volume (2 * a - b) a :=
    (hF_cont.mono (Icc_subset_Icc_right hab.le)).intervalIntegrable_of_Icc (by linarith)
  have hF_int_R : IntervalIntegrable F volume a b :=
    (hF_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hab.le
  have hmean : (⨍ y in (2 * a - b)..b, F y) = m := by
    rw [interval_average_eq, ← intervalIntegral.integral_add_adjacent_intervals hF_int_L hF_int_R,
      hm_eq, interval_average_eq]
    have hL : ∫ t in (2 * a - b)..a, F t = ∫ s in a..b, f s := by
      rw [intervalIntegral.integral_congr fun t ht ↦
          hF_eq_left t ((uIcc_of_le (show 2 * a - b ≤ a by linarith)) ▸ ht)]
      exact integral_reflect_left
    have hR : ∫ t in a..b, F t = ∫ t in a..b, f t :=
      intervalIntegral.integral_congr fun t ht ↦ hF_eq_right t (uIcc_of_le hab.le ▸ ht)
    rw [hL, hR, smul_eq_mul, smul_eq_mul]
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    have h2ba : b - (2 * a - b) = 2 * (b - a) := by ring
    rw [h2ba]
    field_simp [hba]
    ring
  have hwirt := TauCeti.integral_norm_sub_average_sq_le (two_mul_a_sub_lt_b hab) hF_AC
    hF_deriv hFab hF'_memLp
  rw [hmean] at hwirt
  simp only [Real.norm_eq_abs, sq_abs] at hwirt
  have hLHS : ∫ t in (2 * a - b)..b, (F t - m) ^ 2 = 2 * ∫ x in a..b, (f x - m) ^ 2 :=
    integral_sq_even_or_odd_reflect hab.le (hF_cont.sub continuousOn_const)
      (fun t ht ↦ by rw [hF_eq_right t ht])
      (fun t ht ↦ by rw [hF_eq_left t ht])
  have hper : ((b - (2 * a - b)) / (2 * Real.pi)) ^ 2 = ((b - a) / Real.pi) ^ 2 := by
    congr 1; field_simp [Real.pi_ne_zero]; ring
  rw [hLHS, hRHS, hper] at hwirt
  have heq : ∫ x in a..b, (W1p.value u x - m) ^ 2 = ∫ x in a..b, (f x - m) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with x hx
    exact congrArg (fun y ↦ (y - m) ^ 2) hx
  rw [heq]
  linarith

private lemma intervalAverage_eq_of_integral_eq {a b c : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ∫ x in a..b, g x = (b - a) * c) : (⨍ x in a..b, g x) = c := by
  rw [interval_average_eq, hg, smul_eq_mul]
  have hba : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
  field_simp [hba]

/-- **Elementary one-dimensional Poincaré inequality with prescribed integral (`W1p` form)**:
if `u ∈ H¹(a, b)` (`a < b`) satisfies `∫ x in a..b, W1p.value u x = (b - a) * c`, then
`∫ x in a..b, (W1p.value u x - c) ^ 2 ≤ (b - a) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2`. -/
theorem W1p.integral_sub_const_sq_le_length_sq_of_integral_eq (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {c : ℝ}
    (hint : ∫ x in a..b, (W1p.value u : ℝ → ℝ) x = (b - a) * c) :
    ∫ x in a..b, (W1p.value u x - c) ^ 2 ≤
      (b - a) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2 := by
  have hm := intervalAverage_eq_of_integral_eq hab hint
  simpa only [hm] using W1p.integral_sub_average_sq_le_length_sq hab u

/-- **Sharp one-dimensional Neumann Wirtinger inequality with prescribed integral (`W1p` form)**:
if `u ∈ H¹(a, b)` (`a < b`) satisfies `∫ x in a..b, W1p.value u x = (b - a) * c`, then
`∫ x in a..b, (W1p.value u x - c) ^ 2 ≤
  ((b - a) / π) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2`. -/
theorem W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {c : ℝ}
    (hint : ∫ x in a..b, (W1p.value u : ℝ → ℝ) x = (b - a) * c) :
    ∫ x in a..b, (W1p.value u x - c) ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2 := by
  have hm := intervalAverage_eq_of_integral_eq hab hint
  simpa only [hm] using W1p.integral_sub_average_sq_le_wirtinger hab u

/-- **Sharp one-dimensional Neumann Wirtinger inequality (`C¹([a, b])` form)** (`a < b`):
if `h ∈ C¹([a, b])`, then
`∫ x in a..b, (h x - ⨍ y in a..b, h y) ^ 2 ≤
  ((b - a) / π) ^ 2 * ∫ x in a..b, deriv h x ^ 2`. -/
theorem integral_sub_average_sq_le_wirtinger_of_contDiffOn (hab : a < b) {h : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 h (Icc a b)) :
    ∫ x in a..b, (h x - ⨍ y in a..b, h y) ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, deriv h x ^ 2 := by
  set m := ⨍ y in a..b, h y
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_of_contDiffOn_Icc hab hc
  have hm_eq : (⨍ y in a..b, (W1p.value u : ℝ → ℝ) y) = m := by
    simp only [m, interval_average_eq]
    congr 1
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hu_val
  have hwirt := W1p.integral_sub_average_sq_le_wirtinger hab u
  rw [hm_eq] at hwirt
  have hL : ∫ x in a..b, (W1p.value u x - m) ^ 2 = ∫ x in a..b, (h x - m) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hu_val] with x hx
    exact congrArg (fun y ↦ (y - m) ^ 2) hx
  have hR : ∫ x in a..b, W1p.gradient u x ^ 2 = ∫ x in a..b, deriv h x ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hu_grad.mono fun x hx ↦ congrArg (· ^ 2) hx)
  rwa [hL, hR] at hwirt

/-- **Elementary zero-mean Poincaré inequality for continuous `H¹(a, b)` functions**:
if `h` is continuous on `[a, b]` (`a < b`), represents an element of `H¹(a, b)`, and
`∫ x in a..b, h x = (b - a) * c`, then
`∫ x in a..b, (h x - c) ^ 2 ≤ (b - a) ^ 2 * ∫ x in a..b, deriv h x ^ 2`. -/
theorem integral_sub_const_sq_le_length_sq_of_integral_eq (hab : a < b) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b))
    (hu : ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] h)
    {c : ℝ} (hint : ∫ x in a..b, h x = (b - a) * c) :
    ∫ x in a..b, (h x - c) ^ 2 ≤ (b - a) ^ 2 * ∫ x in a..b, deriv h x ^ 2 := by
  obtain ⟨u, hu_val⟩ := hu
  have hint_u : ∫ x in a..b, (W1p.value u : ℝ → ℝ) x = (b - a) * c := by
    rw [← hint, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hu_val
  have hpoinc := W1p.integral_sub_const_sq_le_length_sq_of_integral_eq hab u hint_u
  have hL : ∫ x in a..b, (W1p.value u x - c) ^ 2 = ∫ x in a..b, (h x - c) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hu_val.mono fun x hx ↦ congrArg (fun y ↦ (y - c) ^ 2) hx)
  have hR := (W1p.intervalIntegrable_deriv_sq_of_continuousOn hab u hc hu_val).2
  rwa [hL, ← hR] at hpoinc

/-- **Sharp Neumann Wirtinger inequality for continuous `H¹(a, b)` functions**:
if `h` is continuous on `[a, b]` (`a < b`), represents an element of `H¹(a, b)`, and
`∫ x in a..b, h x = (b - a) * c`, then
`∫ x in a..b, (h x - c) ^ 2 ≤ ((b - a) / π) ^ 2 * ∫ x in a..b, deriv h x ^ 2`. -/
theorem integral_sub_const_sq_le_wirtinger_of_integral_eq (hab : a < b) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b))
    (hu : ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] h)
    {c : ℝ} (hint : ∫ x in a..b, h x = (b - a) * c) :
    ∫ x in a..b, (h x - c) ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, deriv h x ^ 2 := by
  obtain ⟨u, hu_val⟩ := hu
  have hint_u : ∫ x in a..b, (W1p.value u : ℝ → ℝ) x = (b - a) * c := by
    rw [← hint, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hu_val
  have hwirt := W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq hab u hint_u
  have hL : ∫ x in a..b, (W1p.value u x - c) ^ 2 = ∫ x in a..b, (h x - c) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hu_val.mono fun x hx ↦ congrArg (fun y ↦ (y - c) ^ 2) hx)
  have hR := (W1p.intervalIntegrable_deriv_sq_of_continuousOn hab u hc hu_val).2
  rwa [hL, ← hR] at hwirt

end ZeroMeanPoincare

/-! ### 4. Sharpness and Boundary-Necessity Witnesses -/

section Sharpness

variable {a b : ℝ}

private lemma sin_half_pi_sq_integral {a b : ℝ} {n : ℕ} (hab : a < b) (hn : n ≠ 0) :
    ∫ x in a..b, Real.sin (((n : ℝ) * Real.pi / (2 * (b - a))) * (x - a)) ^ 2 =
      (b - a) / 2 := by
  set freq := (n : ℝ) * Real.pi / (2 * (b - a))
  have hba : 0 < b - a := sub_pos.2 hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hfreq : freq ≠ 0 := by positivity
  let Φ : ℝ → ℝ := fun x ↦ (x - a) / 2 - Real.sin (2 * freq * (x - a)) / (4 * freq)
  have hderiv :
      ∀ x ∈ uIcc a b, HasDerivAt Φ (Real.sin (freq * (x - a)) ^ 2) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t ↦ 2 * freq * (t - a)) (2 * freq) x := by
      convert ((hasDerivAt_id' x).sub_const a).const_mul (2 * freq) using 1
      ring
    have hsin := hlin.sin
    have hd : HasDerivAt Φ (1 / 2 - Real.cos (2 * freq * (x - a)) * (2 * freq) / (4 * freq)) x :=
      (((hasDerivAt_id' x).sub_const a).div_const 2).sub (hsin.div_const (4 * freq))
    refine hd.congr_deriv ?_
    have h2 : 2 * freq * (x - a) = 2 * (freq * (x - a)) := by ring
    have hsc := Real.sin_sq_add_cos_sq (freq * (x - a))
    rw [h2, Real.cos_two_mul']
    field_simp [hfreq]
    linarith
  have hcont : ContinuousOn (fun x ↦ Real.sin (freq * (x - a)) ^ 2) (uIcc a b) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hΦa : Φ a = 0 := by simp [Φ]
  have hΦb : Φ b = (b - a) / 2 := by
    have harg : 2 * freq * (b - a) = (n : ℝ) * Real.pi := by
      dsimp only [freq]
      field_simp [hba.ne']
    simp [Φ, harg, Real.sin_nat_mul_pi]
  rw [hint, hΦb, hΦa, sub_zero]

private lemma cos_half_pi_sq_integral {a b : ℝ} {n : ℕ} (hab : a < b) (hn : n ≠ 0) :
    ∫ x in a..b, Real.cos (((n : ℝ) * Real.pi / (2 * (b - a))) * (x - a)) ^ 2 =
      (b - a) / 2 := by
  set freq := (n : ℝ) * Real.pi / (2 * (b - a))
  have hsin := sin_half_pi_sq_integral (a := a) (b := b) (n := n) hab hn
  have h1 : ∀ x, Real.cos (freq * (x - a)) ^ 2 = 1 - Real.sin (freq * (x - a)) ^ 2 := fun x ↦ by
    linarith [Real.sin_sq_add_cos_sq (freq * (x - a))]
  have hcont : ContinuousOn (fun x ↦ Real.sin (freq * (x - a)) ^ 2) (uIcc a b) := by fun_prop
  calc ∫ x in a..b, Real.cos (freq * (x - a)) ^ 2
      = ∫ x in a..b, (1 - Real.sin (freq * (x - a)) ^ 2) :=
        intervalIntegral.integral_congr fun x _ ↦ h1 x
    _ = (∫ _ in a..b, (1 : ℝ)) - ∫ x in a..b, Real.sin (freq * (x - a)) ^ 2 :=
        intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable
    _ = (b - a) - (b - a) / 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        simpa only [freq] using congrArg ((b - a) - ·) hsin
    _ = (b - a) / 2 := by ring

/-- **Sharpness witness for 1D Dirichlet Wirtinger**: the first Dirichlet eigenmode
`u x = sin (π * (x - a) / (b - a))` vanishes at `a` and `b`, has strictly positive `L²` norm and
derivative `L²` norm, and achieves exact equality in the Dirichlet Wirtinger inequality. -/
theorem integral_sq_sin_mode_eq_wirtinger (hab : a < b) :
    let u : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * (x - a) / (b - a))
    u a = 0 ∧ u b = 0 ∧
      0 < ∫ x in a..b, u x ^ 2 ∧
      0 < ∫ x in a..b, deriv u x ^ 2 ∧
      ∫ x in a..b, u x ^ 2 = ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, deriv u x ^ 2 := by
  intro u
  have hba : 0 < b - a := sub_pos.2 hab
  let freq := (2 : ℝ) * Real.pi / (2 * (b - a))
  have hfreq_eq : freq = Real.pi / (b - a) := by
    dsimp only [freq]
    field_simp [hba.ne']
  have hu_eq : ∀ x, u x = Real.sin (freq * (x - a)) := fun x ↦ by
    dsimp only [u]
    rw [hfreq_eq]
    ring_nf
  have hua : u a = 0 := by simp [u]
  have hub : u b = 0 := by
    have harg : Real.pi * (b - a) / (b - a) = Real.pi := by field_simp [hba.ne']
    simp [u, harg]
  have hdu : ∀ x, deriv u x = freq * Real.cos (freq * (x - a)) := fun x ↦ by
    have hlin : HasDerivAt (fun t ↦ freq * (t - a)) freq x := by
      convert ((hasDerivAt_id' x).sub_const a).const_mul freq using 1
      ring
    have hsin : HasDerivAt (fun t ↦ Real.sin (freq * (t - a)))
        (Real.cos (freq * (x - a)) * freq) x := hlin.sin
    rw [show u = fun t ↦ Real.sin (freq * (t - a)) from funext hu_eq, hsin.deriv, mul_comm]
  have hint_u : ∫ x in a..b, u x ^ 2 = (b - a) / 2 := by
    simpa only [hu_eq, freq, Nat.cast_ofNat] using
      sin_half_pi_sq_integral (a := a) (b := b) (n := 2) hab (by norm_num)
  have hint_du : ∫ x in a..b, deriv u x ^ 2 = freq ^ 2 * ((b - a) / 2) := by
    have hcos := cos_half_pi_sq_integral (a := a) (b := b) (n := 2) hab (by norm_num)
    simp only [Nat.cast_ofNat] at hcos
    calc ∫ x in a..b, deriv u x ^ 2
        = ∫ x in a..b, (freq ^ 2 * Real.cos (freq * (x - a)) ^ 2) :=
          intervalIntegral.integral_congr fun x _ ↦ by rw [hdu x]; ring
      _ = freq ^ 2 * ∫ x in a..b, Real.cos (freq * (x - a)) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ = freq ^ 2 * ((b - a) / 2) := by dsimp only [freq]; rw [hcos]
  refine ⟨hua, hub, ?_, ?_, ?_⟩
  · rw [hint_u]; positivity
  · rw [hint_du, hfreq_eq]; positivity
  · rw [hint_u, hint_du, hfreq_eq]
    field_simp [hba.ne', Real.pi_ne_zero]

/-- **Sharpness of the Wirtinger constant**: no constant `C < ((b - a) / π) ^ 2` can hold
universally for all `C¹([a, b])` functions vanishing at both endpoints (`a < b`). -/
theorem not_exists_wirtinger_lt_const (hab : a < b) {C : ℝ}
    (hC : C < ((b - a) / Real.pi) ^ 2) :
    ¬ ∀ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Icc a b) → v a = 0 → v b = 0 →
      ∫ x in a..b, v x ^ 2 ≤ C * ∫ x in a..b, deriv v x ^ 2 := by
  intro hall
  let u : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * (x - a) / (b - a))
  have hu_c1 : ContDiffOn ℝ 1 u (Icc a b) := by
    have hcont : ContDiff ℝ 1 u := by fun_prop
    exact hcont.contDiffOn
  obtain ⟨hua, hub, _, hdu_pos, heq⟩ := integral_sq_sin_mode_eq_wirtinger hab
  have hle := hall u hu_c1 hua hub
  have hlt : C * ∫ x in a..b, deriv u x ^ 2 <
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, deriv u x ^ 2 :=
    mul_lt_mul_of_pos_right hC hdu_pos
  linarith

/-- **Necessity of the boundary conditions (arbitrary constant)**: without endpoint vanishing,
no constant `C : ℝ` can bound `∫ v²` by `C * ∫ (v')²` across `C¹([a, b])` (`a < b`). -/
theorem not_wirtinger_without_boundary_zero (hab : a < b) (C : ℝ) :
    ¬ ∀ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Icc a b) →
      ∫ x in a..b, v x ^ 2 ≤ C * ∫ x in a..b, deriv v x ^ 2 := by
  intro hall
  have hle := hall (fun _ ↦ (1 : ℝ)) contDiffOn_const
  have hL : ∫ _ in a..b, (1 : ℝ) ^ 2 = b - a := by simp
  have hR : ∫ x in a..b, deriv (fun _ : ℝ ↦ (1 : ℝ)) x ^ 2 = 0 := by
    simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
  rw [hL, hR, mul_zero] at hle
  linarith

/-- **Necessity of both boundary conditions**: vanishing at only one endpoint `v a = 0` is
insufficient for the Dirichlet constant `((b - a) / π) ^ 2`, as shown by the mixed-boundary
mode `v x = sin (π * (x - a) / (2 * (b - a)))`. -/
theorem not_wirtinger_of_single_boundary_zero (hab : a < b) :
    ¬ ∀ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Icc a b) → v a = 0 →
      ∫ x in a..b, v x ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, deriv v x ^ 2 := by
  intro hall
  have hba : 0 < b - a := sub_pos.2 hab
  let freq := (1 : ℝ) * Real.pi / (2 * (b - a))
  let v : ℝ → ℝ := fun x ↦ Real.sin (freq * (x - a))
  have hv_c1 : ContDiffOn ℝ 1 v (Icc a b) := by
    have hcont : ContDiff ℝ 1 v := by fun_prop
    exact hcont.contDiffOn
  have hva : v a = 0 := by simp [v]
  have hdv : ∀ x, deriv v x = freq * Real.cos (freq * (x - a)) := fun x ↦ by
    have hlin : HasDerivAt (fun t ↦ freq * (t - a)) freq x := by
      convert ((hasDerivAt_id' x).sub_const a).const_mul freq using 1
      ring
    have hsin : HasDerivAt v (Real.cos (freq * (x - a)) * freq) x := hlin.sin
    rw [hsin.deriv, mul_comm]
  have hint_v : ∫ x in a..b, v x ^ 2 = (b - a) / 2 := by
    simpa only [v, freq, Nat.cast_one] using
      sin_half_pi_sq_integral (a := a) (b := b) (n := 1) hab one_ne_zero
  have hint_dv : ∫ x in a..b, deriv v x ^ 2 = freq ^ 2 * ((b - a) / 2) := by
    have hcos := cos_half_pi_sq_integral (a := a) (b := b) (n := 1) hab one_ne_zero
    simp only [Nat.cast_one] at hcos
    calc ∫ x in a..b, deriv v x ^ 2
        = ∫ x in a..b, (freq ^ 2 * Real.cos (freq * (x - a)) ^ 2) :=
          intervalIntegral.integral_congr fun x _ ↦ by rw [hdv x]; ring
      _ = freq ^ 2 * ∫ x in a..b, Real.cos (freq * (x - a)) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ = freq ^ 2 * ((b - a) / 2) := by dsimp only [freq]; rw [hcos]
  have hle := hall v hv_c1 hva
  rw [hint_v, hint_dv] at hle
  have hrhs : ((b - a) / Real.pi) ^ 2 * (freq ^ 2 * ((b - a) / 2)) = (b - a) / 8 := by
    dsimp only [freq]
    field_simp [hba.ne', Real.pi_ne_zero]
    ring
  rw [hrhs] at hle
  linarith

end Sharpness

end TauCeti
