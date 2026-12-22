module

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Analysis.Prestarlike.StieltjesClass
public import PaperLib.Analysis.UnivalentFunctions.Convexity

import PaperLib.Analysis.UnivalentFunctions.Subordination
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.SlitPlane

/-!
# General-Domain Close-to-Convexity and Wirths' Univalence Theorem

This module generalizes the convex-image close-to-convexity criterion from the open unit disc
to arbitrary open sets `G ⊆ ℂ`, establishes the convex-strip mapping properties of
`z ↦ -Complex.log (1 - z)` on the half-plane `{z : ℂ | z.re < 1}`, and deduces both
Wirths' half-plane univalence theorem for generating functions `∑ xₙ z^{n+1}` of completely
monotone sequences and the univalence of unit-interval Stieltjes transforms
`Complex.unitStieltjesTransform ρ` with positive first moment.

## Main declarations

- `Complex.closeToConvex_injOn_of_isOpen`: general-domain Kaplan close-to-convexity criterion
  on an arbitrary open set `G ⊆ ℂ`.
- `Complex.differentiableOn_negLogOneSub_halfPlane`, `Complex.negLogOneSub_mapsTo_strip`,
  `Complex.negLogOneSub_image_halfPlane`, `Complex.convex_image_negLogOneSub_halfPlane`,
  `Complex.negLogOneSub_injOn_halfPlane`: holomorphic univalent mapping of `{z : ℂ | z.re < 1}`
  onto the convex horizontal strip `{w : ℂ | |w.im| < Real.pi / 2}`.
- `Complex.re_one_sub_div_one_sub_mul_sq_pos`: pointwise kernel positivity on `{z.re < 1}`
  for all `t ∈ unitInterval`.
- `Complex.unitStieltjesTransform_injOn_halfPlane`: univalence of `unitStieltjesTransform ρ` on
  `{z : ℂ | z.re < 1}` whenever `0 < ∫ x : unitInterval, (x : ℝ) ∂ρ`.
- `Complex.hasDerivAt_mul_unitStieltjesTransform`,
  `Complex.differentiableOn_mul_unitStieltjesTransform`,
  `Complex.hasSum_mul_unitStieltjesTransform_ball`,
  `Complex.mul_unitStieltjesTransform_injOn_halfPlane`, `Complex.wirths_univalent_halfPlane`:
  analytic continuation, power series expansion, and half-plane univalence for Wirths' theorem.
- `Complex.injOn_unitStieltjesTransform_volume_halfPlane`,
  `Complex.not_injOn_unitStieltjesTransform_dirac_zero`,
  `Complex.not_injOn_mul_unitStieltjesTransform_zero`: positive and sharpness witnesses.

## References

* Jiangtao Li, *The derived set of multiple star polylogarithms*, arXiv:2609.03653 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval

namespace Complex

private lemma one_sub_mem_slitPlane_of_re_lt_one {z : ℂ} (hz : z.re < 1) :
    1 - z ∈ slitPlane :=
  Or.inl (by rw [sub_re, one_re]; linarith)

private lemma one_sub_mul_ne_zero_of_re_lt_one {z : ℂ} (hz : z.re < 1) (t : unitInterval) :
    1 - z * (t : ℝ) ≠ 0 := by
  have hre : 0 < (1 - z * (t : ℝ)).re := by
    rw [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rcases t.property.1.eq_or_lt with h0 | ht0
    · rw [← h0]; norm_num
    · nlinarith [mul_pos ht0 (sub_pos.mpr hz), t.property.2]
  intro h0
  rw [h0, zero_re] at hre
  exact lt_irrefl 0 hre

private lemma one_sub_mul_slitOne_mem {z : ℂ} (hz : z.re < 1) :
    z ∈ {w : ℂ | w.im ≠ 0 ∨ w.re < 1} := Or.inr hz

/-! ### General-domain close-to-convexity and the half-plane logarithm -/

section CloseToConvexGeneral

/-- **General-domain close-to-convexity criterion (Kaplan / Graham–Kohr):** if `G ⊆ ℂ` is open,
`f` and `g` are complex differentiable on `G`, `g` is injective on `G` with real-convex image
`g '' G`, and `0 < (deriv f z / deriv g z).re` for every `z ∈ G`, then `f` is injective on `G`.
-/
theorem closeToConvex_injOn_of_isOpen {G : Set ℂ} (hG : IsOpen G) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f G) (hg : DifferentiableOn ℂ g G)
    (hg_inj : InjOn g G) (hg_conv : Convex ℝ (g '' G))
    (hre : ∀ z ∈ G, 0 < (deriv f z / deriv g z).re) : InjOn f G := by
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne
  let U : Set ℂ := g '' G
  let invg : ℂ → ℂ := Function.invFunOn g G
  let h : ℂ → ℂ := f ∘ invg
  have hU_open : IsOpen U := TauCeti.isOpen_image_of_differentiableOn_of_injOn hG hg hg_inj
  have hinv_diff : DifferentiableOn ℂ invg U := DifferentiableOn.invFunOn hg hG hg_inj
  have hh_deriv_re : ∀ w ∈ U, 0 < (deriv h w).re := fun w hw ↦ by
    let z : ℂ := invg w
    have hz : z ∈ G := Function.invFunOn_mem hw
    have hg_deriv : deriv g z ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hg hG hg_inj hz
    have hgcont : ContinuousAt invg w :=
      (hinv_diff.differentiableAt (hU_open.mem_nhds hw)).continuousAt
    have hgz : HasDerivAt g (deriv g z) (invg w) :=
      (hg.differentiableAt (hG.mem_nhds hz)).hasDerivAt
    have hfg : ∀ᶠ y in 𝓝 w, g (invg y) = y :=
      Filter.eventually_of_mem (hU_open.mem_nhds hw) fun _ hy ↦ Function.invFunOn_eq hy
    have hinv_at : HasDerivAt invg (deriv g z)⁻¹ w :=
      HasDerivAt.of_local_left_inverse hgcont hgz hg_deriv hfg
    have hf_at : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (hG.mem_nhds hz)).hasDerivAt
    have hh_at : HasDerivAt h (deriv f z * (deriv g z)⁻¹) w := hf_at.comp w hinv_at
    rw [hh_at.deriv, ← div_eq_mul_inv]
    exact hre z hz
  have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos hg_conv hh_deriv_re
    (mem_image_of_mem g hz₁) (mem_image_of_mem g hz₂) (fun hgeq ↦ hne (hg_inj hz₁ hz₂ hgeq))
  have hh1 : h (g z₁) = f z₁ := congrArg f (hg_inj.leftInvOn_invFunOn hz₁)
  have hh2 : h (g z₂) = f z₂ := congrArg f (hg_inj.leftInvOn_invFunOn hz₂)
  rw [hh1, hh2, hfeq, sub_self, zero_div, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- The function `z ↦ -Complex.log (1 - z)` is complex differentiable on `{z : ℂ | z.re < 1}`. -/
theorem differentiableOn_negLogOneSub_halfPlane :
    DifferentiableOn ℂ (fun z : ℂ ↦ -Complex.log (1 - z)) {z : ℂ | z.re < 1} := fun _ hz ↦
  (hasDerivAt_neg_log_one_sub (one_sub_mem_slitPlane_of_re_lt_one hz)).differentiableAt
    |>.differentiableWithinAt

/-- The map `z ↦ -Complex.log (1 - z)` takes `{z : ℂ | z.re < 1}` into the horizontal strip
`{w : ℂ | |w.im| < Real.pi / 2}`. -/
theorem negLogOneSub_mapsTo_strip :
    MapsTo (fun z : ℂ ↦ -Complex.log (1 - z)) {z : ℂ | z.re < 1}
      {w : ℂ | |w.im| < Real.pi / 2} := fun z hz ↦ by
  have hre : 0 < (1 - z).re := by rw [sub_re, one_re]; linarith [mem_ofPred_eq.mp hz]
  simpa [neg_im, abs_neg, log_im] using abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)

/-- The image of `{z : ℂ | z.re < 1}` under `z ↦ -Complex.log (1 - z)` is the horizontal strip
`{w : ℂ | |w.im| < Real.pi / 2}`. -/
theorem negLogOneSub_image_halfPlane :
    (fun z : ℂ ↦ -Complex.log (1 - z)) '' {z : ℂ | z.re < 1} =
      {w : ℂ | |w.im| < Real.pi / 2} := by
  refine Subset.antisymm negLogOneSub_mapsTo_strip.image_subset fun w hw ↦ ?_
  have hw_abs : |w.im| < Real.pi / 2 := hw
  obtain ⟨hw_lo, hw_hi⟩ := abs_lt.mp hw_abs
  refine ⟨1 - Complex.exp (-w), ?_, ?_⟩
  · have hcos : 0 < Real.cos (-w.im) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hexp_re : 0 < (Complex.exp (-w)).re := by
      rw [exp_re]
      exact mul_pos (Real.exp_pos _) (by simpa using hcos)
    rw [mem_ofPred_eq, sub_re, one_re]
    linarith
  · dsimp only
    rw [sub_sub_cancel]
    have him1 : -Real.pi < (-w).im := by rw [neg_im]; linarith [Real.pi_pos]
    have him2 : (-w).im ≤ Real.pi := by rw [neg_im]; linarith [Real.pi_pos]
    rw [Complex.log_exp him1 him2, neg_neg]

/-- The image of `{z : ℂ | z.re < 1}` under `z ↦ -Complex.log (1 - z)` is convex over `ℝ`. -/
theorem convex_image_negLogOneSub_halfPlane :
    Convex ℝ ((fun z : ℂ ↦ -Complex.log (1 - z)) '' {z : ℂ | z.re < 1}) := by
  rw [negLogOneSub_image_halfPlane]
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  obtain ⟨h1_lo, h1_hi⟩ := abs_lt.mp (mem_ofPred_eq.mp hw₁)
  obtain ⟨h2_lo, h2_hi⟩ := abs_lt.mp (mem_ofPred_eq.mp hw₂)
  rw [mem_ofPred_eq, abs_lt]
  have him : (a • w₁ + b • w₂).im = a * w₁.im + b * w₂.im := by
    simp [Complex.real_smul]
  rw [him]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    constructor <;> linarith
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      constructor <;> linarith
    · have hlt_lo : -(Real.pi / 2) * (a + b) < a * w₁.im + b * w₂.im := by
        nlinarith [mul_lt_mul_of_pos_left h1_lo ha_pos, mul_lt_mul_of_pos_left h2_lo hb_pos]
      have hlt_hi : a * w₁.im + b * w₂.im < (Real.pi / 2) * (a + b) := by
        nlinarith [mul_lt_mul_of_pos_left h1_hi ha_pos, mul_lt_mul_of_pos_left h2_hi hb_pos]
      rw [hab, mul_one] at hlt_lo hlt_hi
      exact ⟨hlt_lo, hlt_hi⟩

/-- The map `z ↦ -Complex.log (1 - z)` is injective on `{z : ℂ | z.re < 1}`. -/
theorem negLogOneSub_injOn_halfPlane :
    InjOn (fun z : ℂ ↦ -Complex.log (1 - z)) {z : ℂ | z.re < 1} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hlog : Complex.log (1 - z₁) = Complex.log (1 - z₂) := by
    linear_combination -hEq
  have h1 : 1 - z₁ ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_re_lt_one hz₁)
  have h2 : 1 - z₂ ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_re_lt_one hz₂)
  have hexp := congrArg Complex.exp hlog
  rw [Complex.exp_log h1, Complex.exp_log h2] at hexp
  linear_combination -hexp

end CloseToConvexGeneral

/-! ### Stieltjes transforms and Wirths' half-plane univalence theorem -/

section WirthsTheorem

/-- Pointwise kernel positivity on the half-plane `{z : ℂ | z.re < 1}`: for every `z` with
`z.re < 1` and every `t ∈ unitInterval`, `0 < ((1 - z) / (1 - z * t) ^ 2).re`. -/
theorem re_one_sub_div_one_sub_mul_sq_pos {z : ℂ} (hz : z.re < 1) (t : unitInterval) :
    0 < ((1 - z) / (1 - z * (t : ℝ)) ^ 2).re := by
  have hne : (1 - z * (t : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (one_sub_mul_ne_zero_of_re_lt_one hz t)
  have hdiv : ((1 - z) / (1 - z * (t : ℝ)) ^ 2).re =
      ((1 - z) * starRingEnd ℂ ((1 - z * (t : ℝ)) ^ 2)).re /
        normSq ((1 - z * (t : ℝ)) ^ 2) := by
    rw [div_re, mul_re, conj_re, conj_im]
    ring
  rw [hdiv]
  refine div_pos ?_ (normSq_pos.mpr hne)
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have h1a : 0 < 1 - z.re := sub_pos.mpr hz
  have h1ta : 0 < 1 - (t : ℝ) * z.re := by
    rcases ht0.eq_or_lt with h0 | hpos
    · rw [← h0]; norm_num
    · nlinarith [mul_pos hpos h1a]
  have hlin : 0 < 2 - (1 + z.re) * (t : ℝ) := by
    rcases le_or_gt (1 + z.re) 0 with hneg | hpos
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left ht1 hpos.le]
  have hident :
      ((1 - z) * starRingEnd ℂ ((1 - z * (t : ℝ)) ^ 2)).re =
        (1 - z.re) * (1 - (t : ℝ) * z.re) ^ 2 +
          (t : ℝ) * z.im ^ 2 * (2 - (1 + z.re) * (t : ℝ)) := by
    simp only [sq, mul_re, mul_im, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im,
      conj_re, conj_im]
    ring
  rw [hident]
  have h1 : 0 < (1 - z.re) * (1 - (t : ℝ) * z.re) ^ 2 := mul_pos h1a (sq_pos_of_pos h1ta)
  have h2 : 0 ≤ (t : ℝ) * z.im ^ 2 * (2 - (1 + z.re) * (t : ℝ)) := by positivity
  linarith

private lemma exists_pos_forall_unitInterval_le_re_kernel {z : ℂ} (hz : z.re < 1) :
    ∃ m > 0, ∀ t : unitInterval, m ≤ ((1 - z) / (1 - z * (t : ℝ)) ^ 2).re := by
  have hcont : Continuous (fun t : unitInterval ↦ ((1 - z) / (1 - z * (t : ℝ)) ^ 2).re) :=
    continuous_re.comp (continuous_const.div
      ((continuous_const.sub (continuous_const.mul (continuous_ofReal.comp continuous_subtypeVal)))
        |>.pow 2) fun t ↦ pow_ne_zero 2 (one_sub_mul_ne_zero_of_re_lt_one hz t))
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨((1 - z) / (1 - z * (t₀ : ℝ)) ^ 2).re, re_one_sub_div_one_sub_mul_sq_pos hz t₀,
    fun t ↦ ht₀ (mem_univ t)⟩

private lemma integrable_kernel_unitInterval {z : ℂ} (hz : z.re < 1) (ρ : Measure unitInterval)
    [IsFiniteMeasure ρ] :
    Integrable (fun t : unitInterval ↦ (1 - z) / (1 - z * (t : ℝ)) ^ 2) ρ := by
  have hcont : Continuous (fun t : unitInterval ↦ (1 - z) / (1 - z * (t : ℝ)) ^ 2) :=
    continuous_const.div
      ((continuous_const.sub (continuous_const.mul (continuous_ofReal.comp continuous_subtypeVal)))
        |>.pow 2) fun t ↦ pow_ne_zero 2 (one_sub_mul_ne_zero_of_re_lt_one hz t)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_mul_kernel_unitInterval {z : ℂ} (hz : z.re < 1) (ρ : Measure unitInterval)
    [IsFiniteMeasure ρ] :
    Integrable (fun t : unitInterval ↦ ((t : ℝ) : ℂ) * ((1 - z) / (1 - z * (t : ℝ)) ^ 2)) ρ := by
  have hcont : Continuous (fun t : unitInterval ↦
      ((t : ℝ) : ℂ) * ((1 - z) / (1 - z * (t : ℝ)) ^ 2)) :=
    (continuous_ofReal.comp continuous_subtypeVal).mul
      (continuous_const.div
        ((continuous_const.sub (continuous_const.mul
          (continuous_ofReal.comp continuous_subtypeVal))) |>.pow 2)
        fun t ↦ pow_ne_zero 2 (one_sub_mul_ne_zero_of_re_lt_one hz t))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Shifted Stieltjes half-plane univalence:** if `ρ` is a finite Borel measure on `unitInterval`
with strictly positive first moment `0 < ∫ x : unitInterval, (x : ℝ) ∂ρ`, then
`unitStieltjesTransform ρ` is injective on `{z : ℂ | z.re < 1}`. -/
theorem unitStieltjesTransform_injOn_halfPlane (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    (hpos : 0 < ∫ x : unitInterval, (x : ℝ) ∂ρ) :
    InjOn (unitStieltjesTransform ρ) {z : ℂ | z.re < 1} := by
  have hD_open : IsOpen {z : ℂ | z.re < 1} := isOpen_lt continuous_re continuous_const
  refine closeToConvex_injOn_of_isOpen hD_open
    ((differentiableOn_unitStieltjesTransform ρ).mono fun _ hz ↦ one_sub_mul_slitOne_mem hz)
    differentiableOn_negLogOneSub_halfPlane negLogOneSub_injOn_halfPlane
    convex_image_negLogOneSub_halfPlane fun z hz ↦ ?_
  have hg_deriv : deriv (fun w : ℂ ↦ -Complex.log (1 - w)) z = (1 - z)⁻¹ :=
    (hasDerivAt_neg_log_one_sub (one_sub_mem_slitPlane_of_re_lt_one hz)).deriv
  have hf_deriv : deriv (unitStieltjesTransform ρ) z =
      ∫ x : unitInterval, ((x : ℝ) : ℂ) / (1 - z * (x : ℝ)) ^ 2 ∂ρ :=
    deriv_unitStieltjesTransform_eq_div ρ (one_sub_mul_slitOne_mem hz)
  have hint_x : Integrable (fun x : unitInterval ↦ (x : ℝ)) ρ :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint := integrable_mul_kernel_unitInterval hz ρ
  have hquot : deriv (unitStieltjesTransform ρ) z / deriv (fun w : ℂ ↦ -Complex.log (1 - w)) z =
      ∫ x : unitInterval, ((x : ℝ) : ℂ) * ((1 - z) / (1 - z * (x : ℝ)) ^ 2) ∂ρ := by
    rw [hf_deriv, hg_deriv, div_inv_eq_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  have hre_int :
      (∫ x : unitInterval, ((x : ℝ) : ℂ) * ((1 - z) / (1 - z * (x : ℝ)) ^ 2) ∂ρ).re =
        ∫ x : unitInterval, (((x : ℝ) : ℂ) * ((1 - z) / (1 - z * (x : ℝ)) ^ 2)).re ∂ρ :=
    (integral_re hint).symm
  rw [hquot, hre_int]
  obtain ⟨m, hm, hm_le⟩ := exists_pos_forall_unitInterval_le_re_kernel hz
  have hm_int : Integrable (fun x : unitInterval ↦ m * (x : ℝ)) ρ := hint_x.const_mul m
  have hle : ∫ x : unitInterval, m * (x : ℝ) ∂ρ ≤
      ∫ x : unitInterval, (((x : ℝ) : ℂ) * ((1 - z) / (1 - z * (x : ℝ)) ^ 2)).re ∂ρ := by
    refine integral_mono hm_int hint.re fun x ↦ ?_
    rw [re_ofReal_mul, mul_comm m (x : ℝ)]
    exact mul_le_mul_of_nonneg_left (hm_le x) x.property.1
  rw [integral_const_mul] at hle
  linarith [mul_pos hm hpos]

private lemma one_sub_mul_ne_zero_of_slitOne {z : ℂ}
    (hz : z ∈ {w : ℂ | w.im ≠ 0 ∨ w.re < 1}) (x : unitInterval) :
    1 - z * (x : ℝ) ≠ 0 := by
  rcases hz with him | hre
  · intro h0
    have hzx : z * (x : ℝ) = 1 := (sub_eq_zero.mp h0).symm
    have him0 : (z * (x : ℝ)).im = 0 := by rw [hzx, one_im]
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add] at him0
    rcases mul_eq_zero.mp him0 with h | h
    · exact him h
    · rw [h, ofReal_zero, mul_zero] at hzx; norm_num at hzx
  · exact one_sub_mul_ne_zero_of_re_lt_one hre x

/-- Explicit derivative formula for the weighted transform `z ↦ z * unitStieltjesTransform ρ z`
on `{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem hasDerivAt_mul_unitStieltjesTransform (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < 1}) :
    HasDerivAt (fun w : ℂ ↦ w * unitStieltjesTransform ρ w)
      (∫ x : unitInterval, ((1 - z * (x : ℝ)) ^ 2)⁻¹ ∂ρ) z := by
  have hprod := (hasDerivAt_id z).mul (hasDerivAt_unitStieltjesTransform ρ hz)
  refine hprod.congr_deriv ?_
  have hne := one_sub_mul_ne_zero_of_slitOne hz
  have hint₁ : Integrable (fun x : unitInterval ↦ (1 - z * (x : ℝ))⁻¹) ρ :=
    integrable_inv_one_sub_mul_unitInterval ρ hz
  have hint₂' : Integrable (fun x : unitInterval ↦ ((x : ℝ) : ℂ) * (1 - z * (x : ℝ)) ^ (-2 : ℤ))
      ρ := by
    have hfun : (fun x : unitInterval ↦ ((x : ℝ) : ℂ) * (1 - z * (x : ℝ)) ^ (-2 : ℤ)) =
        fun x : unitInterval ↦ ((x : ℝ) : ℂ) * ((1 - z * (x : ℝ)) ^ 2)⁻¹ := by
      ext x; rw [zpow_neg, zpow_ofNat]
    rw [hfun]
    have hcont : Continuous (fun x : unitInterval ↦
        ((x : ℝ) : ℂ) * ((1 - z * (x : ℝ)) ^ 2)⁻¹) :=
      (continuous_ofReal.comp continuous_subtypeVal).mul
        (Continuous.inv₀ ((continuous_const.sub (continuous_const.mul
          (continuous_ofReal.comp continuous_subtypeVal))).pow 2)
          fun x ↦ pow_ne_zero 2 (hne x))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint₂ : Integrable (fun x : unitInterval ↦
      z * (((x : ℝ) : ℂ) * (1 - z * (x : ℝ)) ^ (-2 : ℤ))) ρ := hint₂'.const_mul z
  simp only [id_eq, one_mul, unitStieltjesTransform_apply]
  rw [← integral_const_mul z, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [zpow_neg, zpow_ofNat]
  have h1 : 1 - z * (x : ℝ) ≠ 0 := hne x
  field_simp [h1]
  ring

/-- The weighted transform `z ↦ z * unitStieltjesTransform ρ z` is complex differentiable on
`{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem differentiableOn_mul_unitStieltjesTransform (ρ : Measure unitInterval)
    [IsFiniteMeasure ρ] :
    DifferentiableOn ℂ (fun w : ℂ ↦ w * unitStieltjesTransform ρ w)
      {z : ℂ | z.im ≠ 0 ∨ z.re < 1} := fun _ hz ↦
  (hasDerivAt_mul_unitStieltjesTransform ρ hz).differentiableAt.differentiableWithinAt

/-- Power series expansion of `z ↦ z * unitStieltjesTransform ρ z` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_mul_unitStieltjesTransform_ball (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((∫ x : unitInterval, (x : ℝ) ^ n ∂ρ : ℝ) : ℂ) * z ^ (n + 1))
      (z * unitStieltjesTransform ρ z) := by
  have hs := (hasSum_unitStieltjesTransform_ball ρ hz).mul_left z
  refine hs.congr_fun fun n ↦ ?_
  rw [pow_succ']
  ring

/-- **Half-plane univalence of weighted unit-interval Stieltjes transforms:** if `ρ` is a finite
nonzero Borel measure on `unitInterval` (`0 < ρ.real Set.univ`), then
`z ↦ z * unitStieltjesTransform ρ z` is injective on `{z : ℂ | z.re < 1}`. -/
theorem mul_unitStieltjesTransform_injOn_halfPlane (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    (hpos : 0 < ρ.real Set.univ) :
    InjOn (fun w : ℂ ↦ w * unitStieltjesTransform ρ w) {z : ℂ | z.re < 1} := by
  have hD_open : IsOpen {z : ℂ | z.re < 1} := isOpen_lt continuous_re continuous_const
  refine closeToConvex_injOn_of_isOpen hD_open
    ((differentiableOn_mul_unitStieltjesTransform ρ).mono fun _ hz ↦ one_sub_mul_slitOne_mem hz)
    differentiableOn_negLogOneSub_halfPlane negLogOneSub_injOn_halfPlane
    convex_image_negLogOneSub_halfPlane fun z hz ↦ ?_
  have hg_deriv : deriv (fun w : ℂ ↦ -Complex.log (1 - w)) z = (1 - z)⁻¹ :=
    (hasDerivAt_neg_log_one_sub (one_sub_mem_slitPlane_of_re_lt_one hz)).deriv
  have hf_deriv : deriv (fun w : ℂ ↦ w * unitStieltjesTransform ρ w) z =
      ∫ x : unitInterval, ((1 - z * (x : ℝ)) ^ 2)⁻¹ ∂ρ :=
    (hasDerivAt_mul_unitStieltjesTransform ρ (one_sub_mul_slitOne_mem hz)).deriv
  have hint := integrable_kernel_unitInterval hz ρ
  have hquot :
      deriv (fun w : ℂ ↦ w * unitStieltjesTransform ρ w) z /
          deriv (fun w : ℂ ↦ -Complex.log (1 - w)) z =
        ∫ x : unitInterval, (1 - z) / (1 - z * (x : ℝ)) ^ 2 ∂ρ := by
    rw [hf_deriv, hg_deriv, div_inv_eq_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  have hre_int :
      (∫ x : unitInterval, (1 - z) / (1 - z * (x : ℝ)) ^ 2 ∂ρ).re =
        ∫ x : unitInterval, ((1 - z) / (1 - z * (x : ℝ)) ^ 2).re ∂ρ :=
    (integral_re hint).symm
  rw [hquot, hre_int]
  obtain ⟨m, hm, hm_le⟩ := exists_pos_forall_unitInterval_le_re_kernel hz
  have hle : ∫ _ : unitInterval, m ∂ρ ≤
      ∫ x : unitInterval, ((1 - z) / (1 - z * (x : ℝ)) ^ 2).re ∂ρ :=
    integral_mono (integrable_const m) hint.re hm_le
  rw [integral_const, smul_eq_mul] at hle
  linarith [mul_pos hpos hm]

/-- **Wirths' univalence theorem:** if `a : ℕ → ℝ` is completely monotone with `0 < a 0`, then
`f z = z * unitStieltjesTransform (TauCeti.hausdorffMeasure a) z` is holomorphic on
`{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`, satisfies `HasSum (fun n ↦ (a n : ℂ) * z ^ (n + 1)) (f z)` on
`Metric.ball (0 : ℂ) 1`, and is injective on `{z : ℂ | z.re < 1}`. -/
theorem wirths_univalent_halfPlane {a : ℕ → ℝ} (ha : TauCeti.IsCompletelyMonotoneSeq a)
    (ha0 : 0 < a 0) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z * unitStieltjesTransform (TauCeti.hausdorffMeasure a) z)
        {z : ℂ | z.im ≠ 0 ∨ z.re < 1} ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ (n + 1))
          (z * unitStieltjesTransform (TauCeti.hausdorffMeasure a) z)) ∧
      InjOn (fun z : ℂ ↦ z * unitStieltjesTransform (TauCeti.hausdorffMeasure a) z)
        {z : ℂ | z.re < 1} := by
  let ρ := TauCeti.hausdorffMeasure a
  refine ⟨differentiableOn_mul_unitStieltjesTransform ρ, fun z hz ↦ ?_,
    mul_unitStieltjesTransform_injOn_halfPlane ρ ?_⟩
  · refine (hasSum_mul_unitStieltjesTransform_ball ρ hz).congr_fun fun n ↦ ?_
    rw [TauCeti.integral_pow_hausdorffMeasure ha n]
  · rw [TauCeti.hausdorffMeasure_real_univ ha]
    exact ha0

/-! ### Positive and sharpness witnesses -/

/-- Positive non-vacuity witness: the Lebesgue Stieltjes transform on `unitInterval` (i.e.
`-Complex.log (1 - z) / z` extended by `1`) is injective on `{z : ℂ | z.re < 1}`. -/
theorem injOn_unitStieltjesTransform_volume_halfPlane :
    InjOn (unitStieltjesTransform (volume : Measure unitInterval)) {z : ℂ | z.re < 1} := by
  refine unitStieltjesTransform_injOn_halfPlane volume ?_
  have h1 := TauCeti.representsHausdorffMoment_volume.integral_pow_eq 1
  simp only [pow_one] at h1
  linarith

/-- Sharpness witness for `unitStieltjesTransform_injOn_halfPlane`: when the first moment is
`0` (at `Measure.dirac 0`), `unitStieltjesTransform (Measure.dirac 0)` is constant and fails to be
injective on `{z : ℂ | z.re < 1}`. -/
theorem not_injOn_unitStieltjesTransform_dirac_zero :
    ¬ InjOn (unitStieltjesTransform (Measure.dirac (0 : unitInterval))) {z : ℂ | z.re < 1} := by
  intro hinj
  have hEq : unitStieltjesTransform (Measure.dirac (0 : unitInterval)) 0 =
      unitStieltjesTransform (Measure.dirac (0 : unitInterval)) (-1) := by
    simp [unitStieltjesTransform_apply]
  have h01 := hinj (by norm_num : (0 : ℂ).re < 1) (by norm_num : (-1 : ℂ).re < 1) hEq
  norm_num at h01

/-- Sharpness witness for `wirths_univalent_halfPlane`: when `a 0 = 0`, the weighted Hausdorff
transform vanishes identically and fails to be injective on `{z : ℂ | z.re < 1}`. -/
theorem not_injOn_mul_unitStieltjesTransform_zero :
    ¬ InjOn
        (fun z : ℂ ↦ z * unitStieltjesTransform (TauCeti.hausdorffMeasure (0 : ℕ → ℝ)) z)
        {z : ℂ | z.re < 1} := by
  intro hinj
  have hEq :
      (0 : ℂ) * unitStieltjesTransform (TauCeti.hausdorffMeasure (0 : ℕ → ℝ)) 0 =
        (-1 : ℂ) * unitStieltjesTransform (TauCeti.hausdorffMeasure (0 : ℕ → ℝ)) (-1) := by
    simp [TauCeti.hausdorffMeasure_zero, unitStieltjesTransform_apply]
  have h01 := hinj (by norm_num : (0 : ℂ).re < 1) (by norm_num : (-1 : ℂ).re < 1) hEq
  norm_num at h01

end WirthsTheorem

end Complex

end
