/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# One-Dimensional Spectral Neumann Poincaré and Wirtinger Inequalities

Sharp spectral Poincaré and Poincaré–Wirtinger inequalities on compact intervals `[a, b]` (`a < b`)
at absolutely continuous (`H¹(a, b)`) and `C¹([a, b])` regularity, proved via even reflection
about `a` onto `[2 * a - b, b]` and Parseval's identity for Fourier derivatives:

1. **Mode-`N` spectral Neumann Poincaré inequality**
   (`PDE.interval_neumann_poincare_of_forall_cos_eq_zero`,
   `PDE.interval_neumann_poincare_of_continuousOn_deriv`):
   if `u` is absolutely continuous on `[a, b]` with `u' ∈ L²(Ioc a b)` and `u` is orthogonal to
   all cosine modes `x ↦ cos (j π (x - a) / (b - a))` for `0 ≤ j ≤ N`, then
   `∫ x in a..b, u x ^ 2 ≤ ((b - a) / ((N + 1) * π)) ^ 2 * ∫ x in a..b, u' x ^ 2`.
2. **1D Neumann Poincaré–Wirtinger inequality**
   (`PDE.interval_neumann_poincare_wirtinger`,
   `PDE.interval_neumann_poincare_wirtinger_of_continuousOn_deriv`):
   the `N = 0` specialization bounding `∫ x in a..b, (u x - uBar) ^ 2` by
   `((b - a) / π) ^ 2 * ∫ x in a..b, u' x ^ 2`, where `uBar = (∫ x in a..b, u x) / (b - a)`.
3. **Zero-gradient constancy**
   (`PDE.eq_const_of_integral_deriv_sq_eq_zero`,
   `PDE.eq_const_of_integral_deriv_sq_eq_zero_of_continuousOn_deriv`):
   if `∫ x in a..b, u' x ^ 2 = 0`, then `u x = (∫ y in a..b, u y) / (b - a)` for all `x ∈ [a, b]`.
4. **Equality and sharpness witnesses**
   (`PDE.interval_neumann_poincare_eq_witness`,
   `PDE.interval_neumann_poincare_wirtinger_eq_witness`,
   `PDE.interval_neumann_poincare_without_mean_zero_counterexample`):
   exact equality at the `(N + 1)`-st cosine mode `cos ((N + 1) π (x - a) / (b - a))` (and `N = 0`
   `cos (π (x - a) / (b - a))`), together with the constant function `1` on `[0, 1]` showing the
   necessity of orthogonality / zero mean.

## Main declarations

* `PDE.interval_neumann_poincare_of_forall_cos_eq_zero`
* `PDE.interval_neumann_poincare_of_continuousOn_deriv`
* `PDE.interval_neumann_poincare_wirtinger`
* `PDE.interval_neumann_poincare_wirtinger_of_continuousOn_deriv`
* `PDE.eq_const_of_integral_deriv_sq_eq_zero`
* `PDE.eq_const_of_integral_deriv_sq_eq_zero_of_continuousOn_deriv`
* `PDE.interval_neumann_poincare_eq_witness`
* `PDE.interval_neumann_poincare_wirtinger_eq_witness`
* `PDE.interval_neumann_poincare_without_mean_zero_counterexample`

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PDE

open MeasureTheory Set Complex TauCeti intervalIntegral
open scoped Real Interval

/-! ### Private reflection and regularity helpers -/

section Helpers

private lemma regularity_of_continuousOn_deriv {a b : ℝ} (hab : a < b) {u u' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hu'_cont : ContinuousOn u' (Icc a b))
    (hu' : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x) :
    AbsolutelyContinuousOnInterval u a b ∧
      (∀ᵐ x, x ∈ uIoc a b → HasDerivAt u (u' x) x) ∧
      MemLp u' 2 (volume.restrict (Ioc a b)) := by
  have hu'_cont' : ContinuousOn u' [[a, b]] := by
    simpa only [uIcc_of_le hab.le] using hu'_cont
  have hu'_int : IntervalIntegrable u' volume a b := hu'_cont'.intervalIntegrable
  have hu_ac : AbsolutelyContinuousOnInterval u a b :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (by simpa only [uIcc_of_le hab.le] using hu_cont) countable_empty
      (fun t ht ↦ hu' t (by simpa only [min_eq_left hab.le, max_eq_right hab.le] using ht.1))
      hu'_int
  have hne_b : ∀ᵐ x : ℝ, x ≠ b := by
    rw [ae_iff]
    simp
  have hu'_ae : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt u (u' x) x := by
    filter_upwards [hne_b] with x hxb hx
    rw [uIoc_of_le hab.le] at hx
    exact hu' x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hu'_L2 : MemLp u' 2 (volume.restrict (Ioc a b)) :=
    hu'_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  exact ⟨hu_ac, hu'_ae, hu'_L2⟩

private noncomputable def oddRefl (a : ℝ) (g : ℝ → ℝ) : ℝ → ℂ := by
  classical
  exact (Ioi a).piecewise (fun x ↦ (g x : ℂ)) fun x ↦ -(g (2 * a - x) : ℂ)

private lemma oddRefl_of_lt {a : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : a < x) :
    oddRefl a g x = (g x : ℂ) := by
  classical
  rw [oddRefl, Set.piecewise_eq_of_mem _ _ _ (by simpa using hx)]

private lemma oddRefl_of_le {a : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ a) :
    oddRefl a g x = -(g (2 * a - x) : ℂ) := by
  classical
  rw [oddRefl, Set.piecewise_eq_of_notMem _ _ _ (by simpa using hx)]

private lemma absolutelyContinuousOnInterval_evenExtension {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (evenExtension a u) (2 * a - b) b := by
  have hright : AbsolutelyContinuousOnInterval (evenExtension a u) a b := by
    have huc : AbsolutelyContinuousOnInterval (fun x ↦ (u x : ℂ)) a b :=
      Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hu
    refine huc.congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    rcases hx.1.eq_or_lt with hax | hlt
    · rw [← hax, evenExtension_of_le le_rfl, show 2 * a - a = a by ring]
    · rw [evenExtension_of_lt hlt]
  have hleft : AbsolutelyContinuousOnInterval (evenExtension a u) (2 * a - b) a := by
    have hmap : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + 2 * a) (uIcc (2 * a - b) a) (uIcc a b) := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      rw [uIcc_of_le hab.le]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp : AbsolutelyContinuousOnInterval
        (fun x : ℝ ↦ (u ((-1 : ℝ) * x + 2 * a) : ℂ)) (2 * a - b) a :=
      Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
        (hu.comp_affine (-1) (2 * a) hmap)
    refine hcomp.congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    dsimp only
    rw [evenExtension_of_le hx.2, show (-1 : ℝ) * x + 2 * a = 2 * a - x by ring]
  exact hleft.trans hright

private lemma ae_hasDerivAt_evenExtension {a b : ℝ} (hab : a < b) {u u' : ℝ → ℝ}
    (hu' : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt u (u' x) x) :
    ∀ᵐ x, x ∈ uIoc (2 * a - b) b →
      HasDerivAt (evenExtension a u) (oddRefl a u' x) x := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ 2 * a - x) volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left (2 * a)
  have hu'_refl :
      ∀ᵐ x, 2 * a - x ∈ uIoc a b → HasDerivAt u (u' (2 * a - x)) (2 * a - x) :=
    hmp.quasiMeasurePreserving.ae hu'
  have hne_a : ∀ᵐ x : ℝ, x ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [hu', hu'_refl, hne_a] with x hx hx_refl hxa hmem
  rw [uIoc_of_le (by linarith)] at hmem
  rcases lt_or_gt_of_ne hxa.symm with hax | hxa'
  · have hmem_r : x ∈ uIoc a b := by
      rw [uIoc_of_le hab.le]
      exact ⟨hax, hmem.2⟩
    have hd : HasDerivAt (fun y : ℝ ↦ (u y : ℂ)) (u' x : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hx hmem_r)
    have hev : evenExtension a u =ᶠ[nhds x] fun y : ℝ ↦ (u y : ℂ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hax) fun y hy ↦ evenExtension_of_lt hy
    rw [oddRefl_of_lt hax]
    exact hd.congr_of_eventuallyEq hev
  · have hmem_r : 2 * a - x ∈ uIoc a b := by
      rw [uIoc_of_le hab.le]
      exact ⟨by linarith [hxa'], by linarith [hmem.1]⟩
    have hd_sub : HasDerivAt (fun y : ℝ ↦ 2 * a - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (2 * a)
    have hd_u : HasDerivAt (fun y : ℝ ↦ u (2 * a - y)) (-(u' (2 * a - x))) x :=
      ((hx_refl hmem_r).comp x hd_sub).congr_deriv (by ring)
    have hd_c : HasDerivAt (fun y : ℝ ↦ (u (2 * a - y) : ℂ)) (-(u' (2 * a - x) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_u).congr_deriv (by simp)
    have hev : evenExtension a u =ᶠ[nhds x] fun y : ℝ ↦ (u (2 * a - y) : ℂ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hxa') fun y hy ↦ evenExtension_of_le (le_of_lt hy)
    rw [oddRefl_of_le hxa'.le]
    exact hd_c.congr_of_eventuallyEq hev

private lemma memLp_and_integral_sq_of_reflection {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) {F : ℝ → ℂ} {s : ℂ} (hs : ‖s‖ = 1)
    (hgt : ∀ x, a < x → F x = (f x : ℂ))
    (hle : ∀ x, x ≤ a → F x = s * (f (2 * a - x) : ℂ)) :
    MemLp F 2 (volume.restrict (Ioc (2 * a - b) b)) ∧
      ∫ x in (2 * a - b)..b, ‖F x‖ ^ 2 = 2 * ∫ x in a..b, f x ^ 2 := by
  classical
  have hF_pw : F = (Ioi a).piecewise (fun x ↦ (f x : ℂ)) fun x ↦ s * (f (2 * a - x) : ℂ) := by
    funext x
    by_cases hx : a < x
    · rw [Set.piecewise_eq_of_mem _ _ _ (by simpa using hx), hgt x hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ (by simpa using hx), hle x (not_lt.mp hx)]
  have hset1 : Ioi a ∩ Ioc (2 * a - b) b = Ioc a b := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.1], hx.2⟩⟩
  have hset2 : (Ioi a)ᶜ ∩ Ioc (2 * a - b) b = Ioc (2 * a - b) a := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
  have hmp : MeasurePreserving (fun x ↦ 2 * a - x) (volume.restrict (Ioc (2 * a - b) a))
      (volume.restrict (Ico a b)) := by
    have := ((volume : Measure ℝ).measurePreserving_sub_left (2 * a)).restrict_preimage
      (measurableSet_Ico (a := a) (b := b))
    rwa [preimage_const_sub_Ico, show 2 * a - a = a by ring] at this
  have hf' : MemLp f 2 (volume.restrict (Ico a b)) := by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hMemLp : MemLp F 2 (volume.restrict (Ioc (2 * a - b) b)) := by
    rw [hF_pw]
    refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
    · rw [Measure.restrict_restrict measurableSet_Ioi, hset1]
      exact hf.ofReal
    · rw [Measure.restrict_restrict measurableSet_Ioi.compl, hset2]
      exact (hf'.ofReal.comp_measurePreserving hmp).const_mul s
  have hfi : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hf.integrable_sq
  have hfi_refl : IntervalIntegrable (fun x ↦ f (2 * a - x) ^ 2) volume (2 * a - b) a := by
    simpa [show 2 * a - a = a by ring] using (hfi.comp_sub_left (2 * a)).symm
  have hleft : ∫ x in (2 * a - b)..a, ‖F x‖ ^ 2 = ∫ y in a..b, f y ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun x ↦ f (2 * a - x) ^ 2)
      (a := a) (b := b) (2 * a)
    simp only [sub_sub_cancel, show 2 * a - a = a by ring] at hsub
    have hcongr : ∫ x in (2 * a - b)..a, ‖F x‖ ^ 2 =
        ∫ x in (2 * a - b)..a, f (2 * a - x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by linarith)] at hx
      rw [hle x hx.2, norm_mul, hs, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcongr, ← hsub]
  have hright : ∫ x in a..b, ‖F x‖ ^ 2 = ∫ y in a..b, f y ^ 2 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le hab.le] at hx
    rw [hgt x hx.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hintL : IntervalIntegrable (fun x ↦ ‖F x‖ ^ 2) volume (2 * a - b) a := by
    refine hfi_refl.congr_ae ?_
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hle x hx.2, norm_mul, hs, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hintR : IntervalIntegrable (fun x ↦ ‖F x‖ ^ 2) volume a b := by
    refine hfi.congr_ae ?_
    rw [uIoc_of_le hab.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hgt x hx.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨hMemLp, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright, two_mul]

private lemma fourier_add_fourier_reflect {a b : ℝ} (hab : a < b) (n : ℤ) (y : ℝ) :
    AddCircle.fourier (-n) (y : AddCircle (b - (2 * a - b))) +
        AddCircle.fourier (-n) ((2 * a - y : ℝ) : AddCircle (b - (2 * a - b))) =
      2 * exp (-(π * I * n * a / (b - a))) * (Real.cos (n * π * (y - a) / (b - a)) : ℂ) := by
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.ne')
  set C : ℂ := -(π * I * n * a / (b - a))
  set Y : ℂ := ((n * π * (y - a) / (b - a) : ℝ) : ℂ)
  have hrhs : 2 * exp C * ((exp (Y * I) + exp (-Y * I)) / 2) =
      exp (C + -Y * I) + exp (C + Y * I) := by
    rw [exp_add, exp_add]
    ring
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ofReal_cos, cos, hrhs]
  congr 2 <;>
  · simp only [C, Y]
    push_cast
    rw [show (b : ℂ) - (2 * a - b) = 2 * (b - a) by ring]
    field_simp
    ring

private lemma integral_mul_evenExtension {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioc a b))) {F : ℝ → ℂ} (hFc : Continuous F) :
    ∫ x in (2 * a - b)..b, F x * evenExtension a u x =
      ∫ y in a..b, (F y + F (2 * a - y)) * (u y : ℂ) := by
  have hfi : IntervalIntegrable (fun x ↦ (u x : ℂ)) volume a b := by
    have : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (by simp)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
      (hu.ofReal.integrable one_le_two)
  have hfi' : IntervalIntegrable (fun x ↦ (u (2 * a - x) : ℂ)) volume (2 * a - b) a := by
    simpa [show 2 * a - a = a by ring] using (hfi.comp_sub_left (2 * a)).symm
  have hleft : ∫ x in (2 * a - b)..a, F x * evenExtension a u x =
      ∫ y in a..b, F (2 * a - y) * (u y : ℂ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x ↦ F x * (u (2 * a - x) : ℂ)) (a := a) (b := b) (2 * a)
    simp only [sub_sub_cancel, show 2 * a - a = a by ring] at hsub
    rw [hsub]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [evenExtension_of_le hx.2]
  have hright : ∫ x in a..b, F x * evenExtension a u x = ∫ y in a..b, F y * (u y : ℂ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le hab.le] at hx
    rw [evenExtension_of_lt hx.1]
  have hint1 : IntervalIntegrable (fun y ↦ F y * (u y : ℂ)) volume a b :=
    hfi.continuousOn_mul hFc.continuousOn
  have hint2 : IntervalIntegrable (fun y ↦ F (2 * a - y) * (u y : ℂ)) volume a b :=
    hfi.continuousOn_mul (hFc.comp (continuous_const.sub continuous_id)).continuousOn
  have hintL : IntervalIntegrable (fun x ↦ F x * evenExtension a u x) volume (2 * a - b) a := by
    refine (hfi'.continuousOn_mul hFc.continuousOn).congr_ae ?_
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [evenExtension_of_le hx.2]
  have hintR : IntervalIntegrable (fun x ↦ F x * evenExtension a u x) volume a b := by
    refine hint1.congr_ae ?_
    rw [uIoc_of_le hab.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [evenExtension_of_lt hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
    ← intervalIntegral.integral_add hint2 hint1]
  congr 1 with y
  ring

private lemma fourierCoeffOn_evenExtension_eq_zero_of_le {a b : ℝ} (hab : a < b) {N : ℕ}
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioc a b)))
    (hcos : ∀ j ≤ N, ∫ x in a..b, u x * Real.cos (j * π * (x - a) / (b - a)) = 0)
    {n : ℤ} (hn : n.natAbs ≤ N) :
    AddCircle.fourierCoeffOn (by linarith : 2 * a - b < b) (evenExtension a u) n = 0 := by
  have hcos_n : ∫ x in a..b, u x * Real.cos (n * π * (x - a) / (b - a)) = 0 := by
    set m : ℕ := n.natAbs
    have hm_le : m ≤ N := hn
    rcases Int.natAbs_eq n with h | h
    · have hn_eq : (n : ℝ) = (m : ℝ) := by
        calc (n : ℝ) = ((m : ℤ) : ℝ) := by rw [h]
          _ = (m : ℝ) := Int.cast_natCast m
      have harg : ∀ x : ℝ, (n : ℝ) * π * (x - a) / (b - a) =
          (m : ℝ) * π * (x - a) / (b - a) := fun x ↦ by rw [hn_eq]
      simp_rw [harg]
      exact hcos m hm_le
    · have hn_eq : (n : ℝ) = -(m : ℝ) := by
        calc (n : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) := by rw [h]
          _ = -(m : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
      have harg : ∀ x : ℝ, (n : ℝ) * π * (x - a) / (b - a) =
          -((m : ℝ) * π * (x - a) / (b - a)) := fun x ↦ by
        rw [hn_eq]
        ring
      simp_rw [harg, Real.cos_neg]
      exact hcos m hm_le
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul]
  rw [integral_mul_evenExtension hab hu
    (F := fun x : ℝ ↦ AddCircle.fourier (-n) (x : AddCircle (b - (2 * a - b))))
    ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _))]
  have hpt : ∀ y : ℝ, (AddCircle.fourier (-n) (y : AddCircle (b - (2 * a - b))) +
      AddCircle.fourier (-n) ((2 * a - y : ℝ) : AddCircle (b - (2 * a - b)))) * (u y : ℂ) =
        2 * exp (-(π * I * n * a / (b - a))) *
          ((u y * Real.cos (n * π * (y - a) / (b - a)) : ℝ) : ℂ) := fun y ↦ by
    rw [fourier_add_fourier_reflect hab n y, ofReal_mul]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hcos_n]
  simp

end Helpers

/-! ### Section 1: Mode-`N` Spectral Neumann Poincaré Inequality -/

section SpectralPoincare

/-- **Mode-`N` spectral Neumann Poincaré inequality on `[a, b]`.**
If `a < b`, `u` is absolutely continuous on `[a, b]` with almost-everywhere derivative `u'`
in `L²(Ioc a b)`, and `u` is orthogonal to the cosine modes `cos (j π (x - a) / (b - a))` for
all `0 ≤ j ≤ N`, then
`∫ x in a..b, u x ^ 2 ≤ ((b - a) / ((N + 1) * π)) ^ 2 * ∫ x in a..b, u' x ^ 2`. -/
theorem interval_neumann_poincare_of_forall_cos_eq_zero {a b : ℝ} (hab : a < b) (N : ℕ)
    {u u' : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u a b)
    (hu' : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt u (u' x) x)
    (hu'_L2 : MemLp u' 2 (volume.restrict (Ioc a b)))
    (hcos : ∀ j ≤ N, ∫ x in a..b, u x * Real.cos (j * π * (x - a) / (b - a)) = 0) :
    ∫ x in a..b, u x ^ 2 ≤ ((b - a) / ((N + 1) * π)) ^ 2 * ∫ x in a..b, u' x ^ 2 := by
  have h2ab : 2 * a - b < b := by linarith
  have hu_cont : ContinuousOn u (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hu.continuousOn
  have hu_L2 : MemLp u 2 (volume.restrict (Ioc a b)) :=
    hu_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  set g : ℝ → ℂ := evenExtension a u
  set g' : ℝ → ℂ := oddRefl a u'
  have hgab : g (2 * a - b) = g b := by
    simp only [g]
    rw [evenExtension_of_le (by linarith), evenExtension_of_lt hab]
    ring_nf
  have hg_ac : AbsolutelyContinuousOnInterval g (2 * a - b) b :=
    absolutelyContinuousOnInterval_evenExtension hab hu
  have hg_deriv : ∀ᵐ x, x ∈ uIoc (2 * a - b) b → HasDerivAt g (g' x) x :=
    ae_hasDerivAt_evenExtension hab hu'
  obtain ⟨hg_L2, hg_sq⟩ := memLp_and_integral_sq_of_reflection hab hu_L2 (s := (1 : ℂ))
    (by simp) (fun x hx ↦ evenExtension_of_lt hx)
    (fun x hx ↦ by simpa using evenExtension_of_le hx)
  obtain ⟨hg'_L2, hg'_sq⟩ := memLp_and_integral_sq_of_reflection hab hu'_L2 (s := (-1 : ℂ))
    (by simp) (fun x hx ↦ oddRefl_of_lt hx)
    (fun x hx ↦ by simpa using oddRefl_of_le hx)
  set c : ℤ → ℂ := AddCircle.fourierCoeffOn h2ab g
  set K : ℝ := ((b - a) / ((N + 1) * π)) ^ 2
  have hP : HasSum (fun n : ℤ ↦ ‖c n‖ ^ 2)
      ((b - (2 * a - b))⁻¹ * ∫ x in (2 * a - b)..b, ‖g x‖ ^ 2) := by
    simpa only [smul_eq_mul] using AddCircle.hasSum_sq_fourierCoeffOn h2ab hg_L2
  have hE : HasSum (fun n : ℤ ↦
        K * ((2 * π * (n : ℝ) / (b - (2 * a - b))) ^ 2 * ‖c n‖ ^ 2))
      (K * ((b - (2 * a - b))⁻¹ * ∫ x in (2 * a - b)..b, ‖g' x‖ ^ 2)) :=
    (TauCeti.hasSum_sq_frequency_mul_sq_fourierCoeffOn h2ab hg_ac hg_deriv hgab hg'_L2).mul_left K
  have hterm (n : ℤ) : ‖c n‖ ^ 2 ≤
      K * ((2 * π * (n : ℝ) / (b - (2 * a - b))) ^ 2 * ‖c n‖ ^ 2) := by
    by_cases hn : n.natAbs ≤ N
    · have hcn : c n = 0 := fourierCoeffOn_evenExtension_eq_zero_of_le hab hu_L2 hcos hn
      simp [hcn]
    · have hNlt : N + 1 ≤ n.natAbs := Nat.succ_le_of_lt (lt_of_not_ge hn)
      have hNreal : (N : ℝ) + 1 ≤ (n.natAbs : ℝ) := by exact_mod_cast hNlt
      have hNsq : ((N : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 := by
        calc ((N : ℝ) + 1) ^ 2 ≤ (n.natAbs : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hNreal 2
          _ = (((n.natAbs : ℤ) : ℝ) ^ 2) := by rw [Int.cast_natCast]
          _ = (((n.natAbs : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
          _ = ((n ^ 2 : ℤ) : ℝ) := by rw [Int.natAbs_sq]
          _ = (n : ℝ) ^ 2 := by push_cast; rfl
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      have hNpos : (N : ℝ) + 1 ≠ 0 := by positivity
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hcoeff : K * (2 * π * (n : ℝ) / (b - (2 * a - b))) ^ 2 =
          (n : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2 := by
        simp only [K]
        rw [show b - (2 * a - b) = 2 * (b - a) by ring]
        field_simp
      rw [← mul_assoc, hcoeff]
      have hone : (1 : ℝ) ≤ (n : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2 :=
        (one_le_div (by positivity)).2 hNsq
      nlinarith [sq_nonneg ‖c n‖]
  have htsum : (b - (2 * a - b))⁻¹ * ∫ x in (2 * a - b)..b, ‖g x‖ ^ 2 ≤
      K * ((b - (2 * a - b))⁻¹ * ∫ x in (2 * a - b)..b, ‖g' x‖ ^ 2) := by
    rw [← hP.tsum_eq, ← hE.tsum_eq]
    exact hP.summable.tsum_le_tsum hterm hE.summable
  rw [hg_sq, hg'_sq, show b - (2 * a - b) = 2 * (b - a) by ring] at htsum
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hinv_pos : 0 < (b - a)⁻¹ := inv_pos.mpr hba_pos
  have htsum' : (b - a)⁻¹ * ∫ x in a..b, u x ^ 2 ≤
      (b - a)⁻¹ * (K * ∫ x in a..b, u' x ^ 2) := by
    calc (b - a)⁻¹ * ∫ x in a..b, u x ^ 2
        = (2 * (b - a))⁻¹ * (2 * ∫ x in a..b, u x ^ 2) := by field_simp
      _ ≤ K * ((2 * (b - a))⁻¹ * (2 * ∫ x in a..b, u' x ^ 2)) := htsum
      _ = (b - a)⁻¹ * (K * ∫ x in a..b, u' x ^ 2) := by field_simp
  exact le_of_mul_le_mul_left htsum' hinv_pos

/-- **Mode-`N` spectral Neumann Poincaré inequality (`C¹` convenience form).**
If `a < b`, `u` and `u'` are continuous on `[a, b]`, `HasDerivAt u (u' x) x` holds on `(a, b)`,
and `u` is orthogonal to `cos (j π (x - a) / (b - a))` for all `0 ≤ j ≤ N`, then
`∫ x in a..b, u x ^ 2 ≤ ((b - a) / ((N + 1) * π)) ^ 2 * ∫ x in a..b, u' x ^ 2`. -/
theorem interval_neumann_poincare_of_continuousOn_deriv {a b : ℝ} (hab : a < b) (N : ℕ)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu'_cont : ContinuousOn u' (Icc a b)) (hu' : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hcos : ∀ j ≤ N, ∫ x in a..b, u x * Real.cos (j * π * (x - a) / (b - a)) = 0) :
    ∫ x in a..b, u x ^ 2 ≤ ((b - a) / ((N + 1) * π)) ^ 2 * ∫ x in a..b, u' x ^ 2 := by
  obtain ⟨hu_ac, hu'_ae, hu'_L2⟩ := regularity_of_continuousOn_deriv hab hu_cont hu'_cont hu'
  exact interval_neumann_poincare_of_forall_cos_eq_zero hab N hu_ac hu'_ae hu'_L2 hcos

end SpectralPoincare

/-! ### Section 2: 1D Neumann Poincaré–Wirtinger Inequality -/

section Wirtinger

/-- **1D Neumann Poincaré–Wirtinger inequality on `[a, b]`.**
If `a < b` and `u` is absolutely continuous on `[a, b]` with almost-everywhere derivative `u'`
in `L²(Ioc a b)`, then the `L²` deviation of `u` from its interval mean
`uBar := (∫ x in a..b, u x) / (b - a)` satisfies
`∫ x in a..b, (u x - uBar) ^ 2 ≤ ((b - a) / π) ^ 2 * ∫ x in a..b, u' x ^ 2`. -/
theorem interval_neumann_poincare_wirtinger {a b : ℝ} (hab : a < b) {u u' : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hu' : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt u (u' x) x)
    (hu'_L2 : MemLp u' 2 (volume.restrict (Ioc a b))) :
    ∫ x in a..b, (u x - (∫ y in a..b, u y) / (b - a)) ^ 2 ≤
      ((b - a) / π) ^ 2 * ∫ x in a..b, u' x ^ 2 := by
  set uBar : ℝ := (∫ y in a..b, u y) / (b - a)
  set v : ℝ → ℝ := fun x ↦ u x - uBar
  have hv_ac : AbsolutelyContinuousOnInterval v a b :=
    hu.sub (LipschitzWith.const uBar).lipschitzOnWith.absolutelyContinuousOnInterval
  have hv' : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt v (u' x) x := by
    filter_upwards [hu'] with x hx hmem
    exact (hx hmem).sub_const uBar
  have hcos : ∀ j : ℕ, j ≤ 0 →
      ∫ x in a..b, v x * Real.cos (j * π * (x - a) / (b - a)) = 0 := by
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
    have hui : IntervalIntegrable u volume a b := hu.continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_sub hui intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    simp only [uBar]
    field_simp
    ring
  simpa using interval_neumann_poincare_of_forall_cos_eq_zero hab 0 hv_ac hv' hu'_L2 hcos

/-- **1D Neumann Poincaré–Wirtinger inequality (`C¹` convenience form).**
If `a < b`, `u` and `u'` are continuous on `[a, b]`, and `HasDerivAt u (u' x) x` holds on
`(a, b)`, then `∫ x in a..b, (u x - uBar) ^ 2 ≤ ((b - a) / π) ^ 2 * ∫ x in a..b, u' x ^ 2`, where
`uBar := (∫ y in a..b, u y) / (b - a)`. -/
theorem interval_neumann_poincare_wirtinger_of_continuousOn_deriv {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu'_cont : ContinuousOn u' (Icc a b)) (hu' : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x) :
    ∫ x in a..b, (u x - (∫ y in a..b, u y) / (b - a)) ^ 2 ≤
      ((b - a) / π) ^ 2 * ∫ x in a..b, u' x ^ 2 := by
  obtain ⟨hu_ac, hu'_ae, hu'_L2⟩ := regularity_of_continuousOn_deriv hab hu_cont hu'_cont hu'
  exact interval_neumann_poincare_wirtinger hab hu_ac hu'_ae hu'_L2

end Wirtinger

/-! ### Section 3: Zero-Gradient Constancy -/

section Constancy

/-- **Zero-gradient constancy on `[a, b]`.**
If `a < b` and `u` is absolutely continuous on `[a, b]` with almost-everywhere derivative
`u' ∈ L²(Ioc a b)` satisfying `∫ x in a..b, u' x ^ 2 = 0`, then `u` equals its interval mean
`(∫ y in a..b, u y) / (b - a)` at every point `x ∈ [a, b]`. -/
theorem eq_const_of_integral_deriv_sq_eq_zero {a b : ℝ} (hab : a < b) {u u' : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hu' : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt u (u' x) x)
    (hu'_L2 : MemLp u' 2 (volume.restrict (Ioc a b)))
    (hzero : ∫ x in a..b, u' x ^ 2 = 0) :
    ∀ x ∈ Icc a b, u x = (∫ y in a..b, u y) / (b - a) := by
  set uBar : ℝ := (∫ y in a..b, u y) / (b - a)
  have hpw := interval_neumann_poincare_wirtinger hab hu hu' hu'_L2
  rw [hzero, mul_zero] at hpw
  have hnonneg : 0 ≤ ∫ x in a..b, (u x - uBar) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  have hint_zero : ∫ x in a..b, (u x - uBar) ^ 2 = 0 := le_antisymm hpw hnonneg
  rw [intervalIntegral.integral_of_le hab.le] at hint_zero
  have hu_cont : ContinuousOn u (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hu.continuousOn
  have hdiff_cont : ContinuousOn (fun x ↦ (u x - uBar) ^ 2) (Icc a b) :=
    (hu_cont.sub continuousOn_const).pow 2
  have hdiff_int : IntegrableOn (fun x ↦ (u x - uBar) ^ 2) (Ioc a b) :=
    hdiff_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hae_sq : (fun x ↦ (u x - uBar) ^ 2) =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hdiff_int).1 hint_zero
  have hae : u =ᵐ[volume.restrict (Ioc a b)] fun _ ↦ uBar := by
    filter_upwards [hae_sq] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne
    (by rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae) hu_cont continuousOn_const

/-- **Zero-gradient constancy on `[a, b]` (`C¹` convenience form).**
If `a < b`, `u` and `u'` are continuous on `[a, b]`, `HasDerivAt u (u' x) x` holds on `(a, b)`,
and `∫ x in a..b, u' x ^ 2 = 0`, then `u` equals its interval mean `(∫ y in a..b, u y) / (b - a)`
at every point `x ∈ [a, b]`. -/
theorem eq_const_of_integral_deriv_sq_eq_zero_of_continuousOn_deriv {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu'_cont : ContinuousOn u' (Icc a b)) (hu' : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hzero : ∫ x in a..b, u' x ^ 2 = 0) :
    ∀ x ∈ Icc a b, u x = (∫ y in a..b, u y) / (b - a) := by
  obtain ⟨hu_ac, hu'_ae, hu'_L2⟩ := regularity_of_continuousOn_deriv hab hu_cont hu'_cont hu'
  exact eq_const_of_integral_deriv_sq_eq_zero hab hu_ac hu'_ae hu'_L2 hzero

end Constancy

/-! ### Section 4: Sharpness and Equality Witnesses -/

section Witnesses

/-- **Exact equality witness for the mode-`N` spectral Neumann Poincaré inequality.**
For `a < b` and `N : ℕ`, the `(N + 1)`-st Neumann cosine mode
`u(x) = cos ((N + 1) π (x - a) / (b - a))` is smooth on `ℝ`, orthogonal to all modes
`0 ≤ j ≤ N`, has `∫ x in a..b, u x ^ 2 = (b - a) / 2 > 0`, and attains equality in
`PDE.interval_neumann_poincare_of_forall_cos_eq_zero`. -/
theorem interval_neumann_poincare_eq_witness {a b : ℝ} (hab : a < b) (N : ℕ) :
    let u : ℝ → ℝ := fun x ↦ Real.cos ((N + 1 : ℝ) * π * (x - a) / (b - a))
    let u' : ℝ → ℝ := fun x ↦
      -(((N + 1 : ℝ) * π) / (b - a)) * Real.sin ((N + 1 : ℝ) * π * (x - a) / (b - a))
    ContinuousOn u (Icc a b) ∧
      ContinuousOn u' (Icc a b) ∧
      (∀ x, HasDerivAt u (u' x) x) ∧
      (∀ j ≤ N, ∫ x in a..b, u x * Real.cos (j * π * (x - a) / (b - a)) = 0) ∧
      ∫ x in a..b, u x ^ 2 = (b - a) / 2 ∧
      ∫ x in a..b, u x ^ 2 = ((b - a) / ((N + 1) * π)) ^ 2 * ∫ x in a..b, u' x ^ 2 := by
  let k : ℝ := (N + 1 : ℝ) * π / (b - a)
  let u : ℝ → ℝ := fun x ↦ Real.cos ((N + 1 : ℝ) * π * (x - a) / (b - a))
  let u' : ℝ → ℝ := fun x ↦
    -(((N + 1 : ℝ) * π) / (b - a)) * Real.sin ((N + 1 : ℝ) * π * (x - a) / (b - a))
  have hcont_u : ContinuousOn u (Icc a b) :=
    (Real.continuous_cos.comp (by fun_prop)).continuousOn
  have hcont_u' : ContinuousOn u' (Icc a b) :=
    (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).continuousOn
  have hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (N + 1 : ℝ) * π * (y - a) / (b - a)) k x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
      have hmul := (hsub.const_mul ((N + 1 : ℝ) * π)).div_const (b - a)
      exact hmul.congr_deriv (by simp [k])
    have hc := (Real.hasDerivAt_cos ((N + 1 : ℝ) * π * (x - a) / (b - a))).comp x hlin
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ rfl)
      |>.congr_deriv (by simp [u', k]; ring)
  have hortho : ∀ j ≤ N, ∫ x in a..b, u x * Real.cos (j * π * (x - a) / (b - a)) = 0 := by
    intro j hj
    have hne : j ≠ N + 1 := by omega
    have h := TauCeti.integral_cos_mul_cos_eq_zero (a := a) (b := b) hne.symm
    simpa [u, Nat.cast_add, Nat.cast_one] using h
  have hsq_u : ∫ x in a..b, u x ^ 2 = (b - a) / 2 := by
    have h := TauCeti.integral_cos_sq_pos (a := a) (b := b) (Nat.succ_pos N)
    simpa [u, Nat.cast_add, Nat.cast_one] using h
  have hsin_sq :
      ∫ x in a..b, Real.sin ((N + 1 : ℝ) * π * (x - a) / (b - a)) ^ 2 = (b - a) / 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b :=
      continuous_const.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun x : ℝ ↦ u x ^ 2) volume a b :=
      ((hcont_u.pow 2).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
    have hsub : (fun x : ℝ ↦ Real.sin ((N + 1 : ℝ) * π * (x - a) / (b - a)) ^ 2) =
        fun x : ℝ ↦ 1 - u x ^ 2 := by
      funext x
      simp only [u]
      linarith [Real.sin_sq_add_cos_sq ((N + 1 : ℝ) * π * (x - a) / (b - a))]
    rw [hsub, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, hsq_u]
    ring
  have hsq_u' : ∫ x in a..b, u' x ^ 2 = k ^ 2 * ((b - a) / 2) := by
    have hpt : (fun x : ℝ ↦ u' x ^ 2) =
        fun x : ℝ ↦ k ^ 2 * Real.sin ((N + 1 : ℝ) * π * (x - a) / (b - a)) ^ 2 := by
      funext x
      simp only [u', k]
      ring
    rw [hpt, intervalIntegral.integral_const_mul, hsin_sq]
  have heq : ∫ x in a..b, u x ^ 2 = ((b - a) / ((N + 1) * π)) ^ 2 * ∫ x in a..b, u' x ^ 2 := by
    rw [hsq_u, hsq_u']
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    have hpi : π ≠ 0 := Real.pi_ne_zero
    simp only [k]
    field_simp
  exact ⟨hcont_u, hcont_u', hderiv, hortho, hsq_u, heq⟩

/-- **Exact equality witness for the 1D Neumann Poincaré–Wirtinger inequality.**
For `a < b`, the first positive cosine mode `u(x) = cos (π (x - a) / (b - a))` has zero
interval mean, positive `L²` norm squared `(b - a) / 2`, and attains equality in
`PDE.interval_neumann_poincare_wirtinger`. -/
theorem interval_neumann_poincare_wirtinger_eq_witness {a b : ℝ} (hab : a < b) :
    let u : ℝ → ℝ := fun x ↦ Real.cos (π * (x - a) / (b - a))
    let u' : ℝ → ℝ := fun x ↦ -(π / (b - a)) * Real.sin (π * (x - a) / (b - a))
    ContinuousOn u (Icc a b) ∧
      ContinuousOn u' (Icc a b) ∧
      (∀ x, HasDerivAt u (u' x) x) ∧
      ((∫ x in a..b, u x) / (b - a) = 0) ∧
      ∫ x in a..b, (u x - (∫ y in a..b, u y) / (b - a)) ^ 2 = (b - a) / 2 ∧
      ∫ x in a..b, (u x - (∫ y in a..b, u y) / (b - a)) ^ 2 =
        ((b - a) / π) ^ 2 * ∫ x in a..b, u' x ^ 2 := by
  obtain ⟨hcont_u, hcont_u', hderiv, hortho, hsq, heq⟩ :=
    interval_neumann_poincare_eq_witness hab 0
  have hmean : (∫ x in a..b, Real.cos (π * (x - a) / (b - a))) / (b - a) = 0 := by
    have h0 := hortho 0 le_rfl
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one, zero_add, one_mul] at h0
    rw [h0, zero_div]
  simp only [Nat.cast_zero, zero_add, one_mul] at hcont_u hcont_u' hderiv hsq heq
  refine ⟨hcont_u, hcont_u', hderiv, hmean, ?_, ?_⟩
  · simpa [hmean] using hsq
  · simpa [hmean] using heq

/-- **Sharpness counterexample: orthogonality / zero mean cannot be omitted.**
On `[0, 1]`, the constant function `u ≡ 1` is smooth with derivative `u' ≡ 0` and
`∫ x in (0 : ℝ)..1, u' x ^ 2 = 0`, yet `∫ x in (0 : ℝ)..1, u x ^ 2 = 1 > 0`, so the
spectral Poincaré inequality fails for every `N : ℕ` without mode orthogonality. -/
theorem interval_neumann_poincare_without_mean_zero_counterexample :
    let u : ℝ → ℝ := fun _ ↦ 1
    let u' : ℝ → ℝ := fun _ ↦ 0
    AbsolutelyContinuousOnInterval u 0 1 ∧
      (∀ x, HasDerivAt u (u' x) x) ∧
      MemLp u' 2 (volume.restrict (Ioc 0 1)) ∧
      (∫ x in (0 : ℝ)..1, u' x ^ 2 = 0) ∧
      ∫ x in (0 : ℝ)..1, u x ^ 2 = 1 ∧
      ∀ N : ℕ, ((1 - 0) / ((N + 1) * π)) ^ 2 * ∫ x in (0 : ℝ)..1, u' x ^ 2 <
        ∫ x in (0 : ℝ)..1, u x ^ 2 := by
  refine ⟨(LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
    fun x ↦ hasDerivAt_const x (1 : ℝ), memLp_const (0 : ℝ), ?_, ?_, ?_⟩
  · simp
  · simp
  · intro N
    simp

end Witnesses

end PDE
