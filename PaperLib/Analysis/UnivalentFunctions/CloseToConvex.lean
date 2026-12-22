module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Close-to-Convex Functions, Convex Functions of Order $\mu$, and Pole-Exclusion Rigidity

This module develops close-to-convex functions on `Metric.ball (0 : ℂ) 1`
(`Complex.IsCloseToConvex`) and Kaplan's univalence theorem via convex-image reduction to the
Noshiro–Warschawski criterion, convex functions of order $\mu$ (`Complex.IsConvexOfOrder`) and
Alexander's duality theorem with starlike functions of order $\mu$ (`Complex.IsStarlikeOfOrder`),
complex half-plane / unit-disc inversion equivalences, pole-exclusion lemmas for logarithmic
derivatives, and harmonic maximum principle rigidity for `Re ≤ 1`.

## Main declarations

- Half-plane / unit-disc inversion equivalences: `Complex.norm_sub_one_lt_one_iff_re_inv_gt_half`,
  `Complex.re_gt_half_iff_norm_inv_sub_one_lt_one`, `Complex.re_pos_of_norm_sub_one_lt_one`.
- Close-to-convex class and Kaplan's theorem: `Complex.IsCloseToConvex`,
  `Complex.isCloseToConvex_def`, `Complex.isCloseToConvex_iff`,
  `Complex.isSchlicht_of_convex_image_of_re_deriv_div_pos`, `Complex.IsCloseToConvex.isSchlicht`,
  `Complex.IsNoshiroWarschawski.isCloseToConvex`, `Complex.IsConvexAnalytic.isCloseToConvex`,
  `Complex.isCloseToConvex_of_norm_deriv_sub_one_lt_one`,
  `Complex.isSchlicht_of_norm_deriv_sub_one_lt_one`.
- Convex functions of order $\mu$ and Alexander's theorem: `Complex.IsConvexOfOrder`,
  `Complex.isConvexOfOrder_def`, `Complex.isConvexOfOrder_iff`,
  `Complex.isConvexOfOrder_zero_iff_isConvexAnalytic`,
  `Complex.isConvexOfOrder_iff_isStarlikeOfOrder`,
  `Complex.isConvexAnalytic_iff_isStarlikeOfOrder_zero`.
- Pole-exclusion and removable singularity lemmas for logarithmic derivatives:
  `Complex.IsNormalizedAnalytic.dslope_ne_zero_of_re_mul_deriv_div_lt`,
  `Complex.IsNormalizedAnalytic.re_logDerivNormalized_lt_of_re_mul_deriv_div_lt`,
  `Complex.IsNormalizedAnalytic.isStarlikeOfOrder_of_re_mul_deriv_div_gt`.
- Harmonic maximum principle rigidity: `Complex.eqOn_const_of_differentiableOn_re_le`,
  `Complex.IsNormalizedAnalytic.eqOn_id_of_re_deriv_add_mul_deriv_deriv_le_one`.

## References

* M. M. Motamedinezhad, R. Kargar, *Some new inequalities for univalent functions*,
  arXiv:1809.03022 (2018) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Complex half-plane / unit-disc inversion equivalences -/

section HalfPlaneInversion

/-- Open-disc characterization around `1`: `‖w - 1‖ < 1` if and only if `w ≠ 0` and
`(1 / 2 : ℝ) < (w⁻¹).re`. -/
theorem norm_sub_one_lt_one_iff_re_inv_gt_half {w : ℂ} :
    ‖w - 1‖ < 1 ↔ w ≠ 0 ∧ (1 / 2 : ℝ) < (w⁻¹).re := by
  have hsq : ‖w - 1‖ < 1 ↔ normSq w < 2 * w.re := by
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← normSq_eq_norm_sq, normSq_apply,
      sub_re, sub_im, one_re, one_im, sub_zero]
    have hns : normSq w = w.re * w.re + w.im * w.im := normSq_apply w
    constructor <;> intro h <;> linarith
  rw [hsq]
  constructor
  · intro h
    have hre : 0 < w.re := by linarith [normSq_nonneg w]
    have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hre
    have hpos : 0 < normSq w := normSq_pos.mpr hw
    refine ⟨hw, ?_⟩
    rw [inv_re, lt_div_iff₀ hpos]
    linarith
  · rintro ⟨hw, hinv⟩
    have hpos : 0 < normSq w := normSq_pos.mpr hw
    rw [inv_re, lt_div_iff₀ hpos] at hinv
    linarith

/-- Half-plane characterization: `(1 / 2 : ℝ) < w.re` if and only if `w ≠ 0` and
`‖w⁻¹ - 1‖ < 1`. -/
theorem re_gt_half_iff_norm_inv_sub_one_lt_one {w : ℂ} :
    (1 / 2 : ℝ) < w.re ↔ w ≠ 0 ∧ ‖w⁻¹ - 1‖ < 1 := by
  rw [norm_sub_one_lt_one_iff_re_inv_gt_half, inv_inv]
  refine ⟨fun h ↦ ?_, fun h ↦ h.2.2⟩
  have hw : w ≠ 0 := fun h0 ↦ by norm_num [h0] at h
  exact ⟨hw, _root_.inv_ne_zero hw, h⟩

/-- Every complex number `w` with `‖w - 1‖ < 1` has strictly positive real part `0 < w.re`. -/
theorem re_pos_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) : 0 < w.re := by
  have h := Complex.re_le_norm (1 - w)
  rw [norm_sub_rev, sub_re, one_re] at h
  linarith

end HalfPlaneInversion

/-! ### Close-to-convex class and Kaplan's univalence theorem -/

section CloseToConvex

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

/-- The close-to-convex class $\mathcal{CK}$ on `Metric.ball (0 : ℂ) 1`: functions in
`Complex.IsNormalizedAnalytic` for which there exists `g ∈ Complex.IsConvexAnalytic` satisfying
`0 < (deriv f z / deriv g z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsCloseToConvex (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∃ g : ℂ → ℂ, IsConvexAnalytic g ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / deriv g z).re

/-- Definitional characterization of `Complex.IsCloseToConvex`. -/
theorem isCloseToConvex_def {f : ℂ → ℂ} :
    IsCloseToConvex f ↔
      IsNormalizedAnalytic f ∧
        ∃ g : ℂ → ℂ,
          IsConvexAnalytic g ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / deriv g z).re :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsCloseToConvex`. -/
@[simp, grind =]
theorem isCloseToConvex_iff {f : ℂ → ℂ} :
    IsCloseToConvex f ↔
      IsNormalizedAnalytic f ∧
        ∃ g : ℂ → ℂ,
          IsConvexAnalytic g ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / deriv g z).re :=
  Iff.rfl

/-- Every close-to-convex function belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsCloseToConvex.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsCloseToConvex f) :
    IsNormalizedAnalytic f := hf.1

/-- Membership in `Complex.IsCloseToConvex` is preserved by agreement on `Metric.ball 0 1`. -/
theorem IsCloseToConvex.congr {f₁ f₂ : ℂ → ℂ} (hf : IsCloseToConvex f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsCloseToConvex f₂ := by
  obtain ⟨hfA, g, hg, hre⟩ := hf
  have hd := deriv_eqOn_of_eqOn_ball heq
  exact ⟨hfA.congr heq, g, hg, fun z hz ↦ by rw [← hd hz]; exact hre z hz⟩

/-- The identity map belongs to `Complex.IsCloseToConvex`. -/
theorem isCloseToConvex_id : IsCloseToConvex id :=
  ⟨isNormalizedAnalytic_id, id, isConvexAnalytic_id, fun _ _ ↦ by simp⟩

/-- Negative witness: `z ↦ z ^ 2` does not belong to `Complex.IsCloseToConvex`. -/
theorem not_isCloseToConvex_sq : ¬ IsCloseToConvex (fun z : ℂ ↦ z ^ 2) := fun hf ↦ by
  have h0 : deriv (fun z : ℂ ↦ z ^ 2) 0 = 0 := by
    simp
  exact one_ne_zero (hf.isNormalizedAnalytic.deriv_zero.symm.trans h0)

/-- Positive non-vacuity witness for `Complex.IsCloseToConvex`. -/
theorem exists_isCloseToConvex : ∃ f : ℂ → ℂ, IsCloseToConvex f := ⟨id, isCloseToConvex_id⟩

/-- Negative non-tautology witness for `Complex.IsCloseToConvex`. -/
theorem exists_not_isCloseToConvex : ∃ f : ℂ → ℂ, ¬ IsCloseToConvex f :=
  ⟨fun z ↦ z ^ 2, not_isCloseToConvex_sq⟩

/-- **Kaplan's univalence criterion via convex-image reduction.** If `f ∈ IsNormalizedAnalytic`,
`g` is holomorphic and injective on `Metric.ball 0 1` with real-convex image `g '' Metric.ball 0 1`
and nonvanishing derivative on `Metric.ball 0 1`, and `0 < (deriv f z / deriv g z).re` for all
`z ∈ Metric.ball 0 1`, then `f` is univalent and belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_of_convex_image_of_re_deriv_div_pos {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_inj : Set.InjOn g (Metric.ball 0 1)) (hg_conv : Convex ℝ (g '' Metric.ball 0 1))
    (hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z ≠ 0)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / deriv g z).re) : IsSchlicht f := by
  rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  refine ⟨hf, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_⟩
  by_contra hne
  let U : Set ℂ := g '' Metric.ball 0 1
  let invg : ℂ → ℂ := Function.invFunOn g (Metric.ball 0 1)
  let h : ℂ → ℂ := f ∘ invg
  have hU_open : IsOpen U :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hg_diff hg_inj
  have hinv_diff : DifferentiableOn ℂ invg U :=
    DifferentiableOn.invFunOn hg_diff isOpen_ball hg_inj
  have hh_deriv_re : ∀ w ∈ U, 0 < (deriv h w).re := fun w hw ↦ by
    let z : ℂ := invg w
    have hz : z ∈ Metric.ball (0 : ℂ) 1 := Function.invFunOn_mem hw
    have hgcont : ContinuousAt invg w :=
      (hinv_diff.differentiableAt (hU_open.mem_nhds hw)).continuousAt
    have hgz : HasDerivAt g (deriv g z) (invg w) :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hfg : ∀ᶠ y in 𝓝 w, g (invg y) = y :=
      Filter.eventually_of_mem (hU_open.mem_nhds hw) fun _ hy ↦ Function.invFunOn_eq hy
    have hinv_at : HasDerivAt invg (deriv g z)⁻¹ w :=
      HasDerivAt.of_local_left_inverse hgcont hgz (hg_deriv z hz) hfg
    have hf_at : HasDerivAt f (deriv f z) z :=
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hh_at : HasDerivAt h (deriv f z * (deriv g z)⁻¹) w := hf_at.comp w hinv_at
    rw [hh_at.deriv, ← div_eq_mul_inv]
    exact hre z hz
  have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos hg_conv hh_deriv_re
    (mem_image_of_mem g hz₁) (mem_image_of_mem g hz₂) (fun hgeq ↦ hne (hg_inj hz₁ hz₂ hgeq))
  have hh1 : h (g z₁) = f z₁ := congrArg f (hg_inj.leftInvOn_invFunOn hz₁)
  have hh2 : h (g z₂) = f z₂ := congrArg f (hg_inj.leftInvOn_invFunOn hz₂)
  rw [hh1, hh2, hfeq, sub_self, zero_div, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Kaplan's theorem:** every close-to-convex function is univalent (`Complex.IsSchlicht`). -/
theorem IsCloseToConvex.isSchlicht {f : ℂ → ℂ} (hf : IsCloseToConvex f) : IsSchlicht f := by
  obtain ⟨hfA, g, hg, hre⟩ := hf
  exact isSchlicht_of_convex_image_of_re_deriv_div_pos hfA hg.isNormalizedAnalytic.differentiableOn
    hg.isSchlicht.injOn hg.convex_image_ball (fun _ hz ↦ hg.deriv_ne_zero hz) hre

/-- Every function in the Noshiro–Warschawski class `Complex.IsNoshiroWarschawski` is
close-to-convex (witnessed by `g = id`). -/
theorem IsNoshiroWarschawski.isCloseToConvex {f : ℂ → ℂ} (hf : IsNoshiroWarschawski f) :
    IsCloseToConvex f := by
  obtain ⟨hfA, hre⟩ := isNoshiroWarschawski_iff_deriv_re_pos.mp hf
  exact isCloseToConvex_iff.mpr ⟨hfA, id, isConvexAnalytic_id, fun z hz ↦ by
    simpa [deriv_id] using hre z hz⟩

/-- Every analytic convex function in `Complex.IsConvexAnalytic` is close-to-convex (witnessed by
`g = f`). -/
theorem IsConvexAnalytic.isCloseToConvex {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsCloseToConvex f :=
  isCloseToConvex_iff.mpr ⟨hf.isNormalizedAnalytic, f, hf, fun z hz ↦ by
    rw [div_self (hf.deriv_ne_zero hz), one_re]
    exact zero_lt_one⟩

/-- Any `f ∈ Complex.IsNormalizedAnalytic` satisfying `‖deriv f z - 1‖ < 1` on `Metric.ball 0 1`
is close-to-convex. -/
theorem isCloseToConvex_of_norm_deriv_sub_one_lt_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z - 1‖ < 1) : IsCloseToConvex f :=
  (isNoshiroWarschawski_iff_deriv_re_pos.mpr
    ⟨hf, fun z hz ↦ re_pos_of_norm_sub_one_lt_one (hd z hz)⟩).isCloseToConvex

/-- Any `f ∈ Complex.IsNormalizedAnalytic` satisfying `‖deriv f z - 1‖ < 1` on `Metric.ball 0 1`
belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_of_norm_deriv_sub_one_lt_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z - 1‖ < 1) : IsSchlicht f :=
  (isCloseToConvex_of_norm_deriv_sub_one_lt_one hf hd).isSchlicht

end CloseToConvex

/-! ### Convex functions of order `μ` and Alexander's theorem -/

section ConvexOfOrder

/-- The class of convex functions of real order `μ` on `Metric.ball (0 : ℂ) 1`: functions in
`Complex.IsNormalizedAnalytic` with nonvanishing derivative satisfying
`μ < (1 + z * deriv (deriv f) z / deriv f z).re` on `Metric.ball (0 : ℂ) 1`. -/
def IsConvexOfOrder (μ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, μ < (1 + z * deriv (deriv f) z / deriv f z).re

/-- Definitional characterization of `Complex.IsConvexOfOrder`. -/
theorem isConvexOfOrder_def {μ : ℝ} {f : ℂ → ℂ} :
    IsConvexOfOrder μ f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, μ < (1 + z * deriv (deriv f) z / deriv f z).re :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsConvexOfOrder`. -/
@[simp, grind =]
theorem isConvexOfOrder_iff {μ : ℝ} {f : ℂ → ℂ} :
    IsConvexOfOrder μ f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, μ < (1 + z * deriv (deriv f) z / deriv f z).re :=
  Iff.rfl

/-- Every function in `Complex.IsConvexOfOrder μ` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsConvexOfOrder.isNormalizedAnalytic {μ : ℝ} {f : ℂ → ℂ} (hf : IsConvexOfOrder μ f) :
    IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsConvexOfOrder μ` has nonvanishing derivative on `Metric.ball 0 1`.
-/
theorem IsConvexOfOrder.deriv_ne_zero {μ : ℝ} {f : ℂ → ℂ} (hf : IsConvexOfOrder μ f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.1 z hz

/-- Every function in `Complex.IsConvexOfOrder μ` satisfies
`μ < (1 + z * deriv (deriv f) z / deriv f z).re` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsConvexOfOrder.re_one_add_mul_deriv_div_gt {μ : ℝ} {f : ℂ → ℂ} (hf : IsConvexOfOrder μ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    μ < (1 + z * deriv (deriv f) z / deriv f z).re := hf.2.2 z hz

/-- Any `f ∈ Complex.IsConvexOfOrder μ` forces `μ < 1` via evaluation at `0`. -/
theorem IsConvexOfOrder.lt_one {μ : ℝ} {f : ℂ → ℂ} (hf : IsConvexOfOrder μ f) : μ < 1 := by
  simpa using hf.re_one_add_mul_deriv_div_gt (mem_ball_self one_pos)

/-- Membership in `Complex.IsConvexOfOrder μ` is preserved by agreement on `Metric.ball 0 1`. -/
theorem IsConvexOfOrder.congr {μ : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsConvexOfOrder μ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsConvexOfOrder μ f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq
  have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.isNormalizedAnalytic.congr heq,
    fun z hz ↦ by rw [← hd1 hz]; exact hf.deriv_ne_zero hz,
    fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.re_one_add_mul_deriv_div_gt hz⟩

/-- Convexity of order `0` coincides with `Complex.IsConvexAnalytic`. -/
theorem isConvexOfOrder_zero_iff_isConvexAnalytic {f : ℂ → ℂ} :
    IsConvexOfOrder 0 f ↔ IsConvexAnalytic f := by
  rw [isConvexOfOrder_iff, isConvexAnalytic_iff]

/-- Positive witness: for every `μ < 1`, the identity map belongs to `Complex.IsConvexOfOrder μ`.
-/
theorem isConvexOfOrder_id {μ : ℝ} (hμ : μ < 1) : IsConvexOfOrder μ id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero,
    fun _ _ ↦ by rw [hd, deriv_const]; simpa using hμ⟩

/-- Negative witness: no constant function belongs to `Complex.IsConvexOfOrder μ`. -/
theorem not_isConvexOfOrder_const (μ : ℝ) (c : ℂ) : ¬ IsConvexOfOrder μ (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

private lemma logDerivNormalized_mul_deriv_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedHolomorphicOn (Metric.ball 0 1) (fun z ↦ z * deriv f z) ∧
      (∀ z : ℂ, dslope (fun w ↦ w * deriv f w) 0 z = deriv f z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized (fun w ↦ w * deriv f w) z = 1 + z * deriv (deriv f) z / deriv f z := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_at0 : HasDerivAt g (deriv f 0) 0 := by
    have hd0 := (hf1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hd0
  have hg_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) g := by
    rw [isNormalizedHolomorphicOn_iff]
    exact ⟨differentiableOn_id.mul hf1, by simp [g], hg_at0.deriv.trans hf.deriv_zero⟩
  have hdslope : ∀ z : ℂ, dslope g 0 z = deriv f z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hg_at0.deriv]
    · rw [dslope_of_ne _ hz0, slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hz0]
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized g z = 1 + z * deriv (deriv f) z / deriv f z := fun z _ ↦ by
    rw [logDerivNormalized_def, show dslope g 0 = deriv f from funext hdslope]
  exact ⟨hg_norm, hdslope, hlog⟩

/-- **Alexander's duality theorem of order `μ`.** A function `f` belongs to
`Complex.IsConvexOfOrder μ` if and only if `f ∈ Complex.IsNormalizedAnalytic` and
`z ↦ z * deriv f z` belongs to `Complex.IsStarlikeOfOrder μ`. -/
theorem isConvexOfOrder_iff_isStarlikeOfOrder {μ : ℝ} {f : ℂ → ℂ} :
    IsConvexOfOrder μ f ↔ IsNormalizedAnalytic f ∧ IsStarlikeOfOrder μ (fun z ↦ z * deriv f z) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hfA, hg⟩ ↦ ?_⟩
  · obtain ⟨hg_norm, hdslope, hlog⟩ := logDerivNormalized_mul_deriv_eq hf.isNormalizedAnalytic
    rw [isStarlikeOfOrder_iff]
    refine ⟨hf.isNormalizedAnalytic, hg_norm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hdslope z]; exact hf.deriv_ne_zero hz
    · rw [hlog z hz]; exact hf.re_one_add_mul_deriv_div_gt hz
  · obtain ⟨_, hdslope, hlog⟩ := logDerivNormalized_mul_deriv_eq hfA
    rw [isStarlikeOfOrder_iff] at hg
    rw [isConvexOfOrder_iff]
    refine ⟨hfA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [← hdslope z]; exact hg.2.1 z hz
    · rw [← hlog z hz]; exact hg.2.2 z hz

/-- **Alexander's theorem (order `0`).** A function `f` belongs to `Complex.IsConvexAnalytic` if
and only if `f ∈ Complex.IsNormalizedAnalytic` and `z ↦ z * deriv f z` belongs to
`Complex.IsStarlikeOfOrder 0`. -/
theorem isConvexAnalytic_iff_isStarlikeOfOrder_zero {f : ℂ → ℂ} :
    IsConvexAnalytic f ↔ IsNormalizedAnalytic f ∧ IsStarlikeOfOrder 0 (fun z ↦ z * deriv f z) :=
  isConvexOfOrder_zero_iff_isConvexAnalytic.symm.trans isConvexOfOrder_iff_isStarlikeOfOrder

end ConvexOfOrder

/-! ### Pole exclusion for logarithmic derivatives and `Re ≤ 1` rigidity -/

section PoleExclusionAndRigidity

private lemma exists_logDeriv_tendsto_nhds_zero_of_zero
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z₀ : ℂ} (hz₀B : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hz₀ : z₀ ≠ 0) (hfz₀ : f z₀ = 0) :
    ∃ (m : ℕ) (u : ℂ → ℂ), 1 ≤ m ∧ AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧
      (∀ᶠ t : ℝ in 𝓝[≠] 0, z₀ * (1 + (t : ℂ)) ∈ Metric.ball (0 : ℂ) 1 ∧
        z₀ * (1 + (t : ℂ)) ≠ 0 ∧ f (z₀ * (1 + (t : ℂ))) ≠ 0 ∧
        ((z₀ * (1 + (t : ℂ))) * deriv f (z₀ * (1 + (t : ℂ))) /
          f (z₀ * (1 + (t : ℂ)))).re =
          (m : ℝ) + (m : ℝ) / t +
            ((z₀ * (1 + (t : ℂ))) * deriv u (z₀ * (1 + (t : ℂ))) /
              u (z₀ * (1 + (t : ℂ)))).re) := by
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) := hf.differentiableOn.analyticOnNhd isOpen_ball
  have hf_not_ev : ¬ ∀ᶠ z in 𝓝 z₀, f z = 0 := fun hev ↦ by
    have hzero : Set.EqOn f 0 (Metric.ball 0 1) :=
      hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hz₀B hev
    have hd0 : deriv f 0 = 0 := by
      have h0 : f =ᶠ[𝓝 (0 : ℂ)] 0 :=
        hzero.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      simpa using h0.deriv_eq
    exact one_ne_zero (hf.deriv_zero.symm.trans hd0)
  obtain ⟨m, u, hu_an, hu_ne, hf_eq⟩ :=
    (hf_an z₀ hz₀B).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hf_not_ev
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    have hself := hf_eq.self_of_nhds
    simp [hm0, hfz₀] at hself
    exact hu_ne hself.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  refine ⟨k + 1, u, Nat.succ_pos k, hu_an, hu_ne, ?_⟩
  let γ : ℝ → ℂ := fun t ↦ z₀ * (1 + (t : ℂ))
  have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 z₀) := by
    have hc : Continuous γ := continuous_const.mul (continuous_const.add continuous_ofReal)
    have hγ0 : γ 0 = z₀ := by simp [γ]
    rw [← hγ0]
    exact hc.tendsto 0
  have hγ_ne : ∀ᶠ t : ℝ in 𝓝[≠] 0, γ t ≠ z₀ :=
    eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) hgt ↦ by
      have hmul : z₀ * (t : ℂ) = 0 := by linear_combination hgt
      exact (mul_eq_zero.mp hmul).elim hz₀ (Complex.ofReal_eq_zero.mp · |> ht)
  have hγ_ball : ∀ᶠ t : ℝ in 𝓝[≠] 0, γ t ∈ Metric.ball (0 : ℂ) 1 :=
    (hγ_tend.eventually (isOpen_ball.mem_nhds hz₀B)).filter_mono nhdsWithin_le_nhds
  have hγ_ne0 : ∀ᶠ t : ℝ in 𝓝[≠] 0, γ t ≠ 0 :=
    (hγ_tend.eventually (isOpen_ne.mem_nhds hz₀)).filter_mono nhdsWithin_le_nhds
  have hu_ne_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, u (γ t) ≠ 0 :=
    ((hu_an.continuousAt.tendsto.comp hγ_tend).eventually (isOpen_ne.mem_nhds hu_ne)).filter_mono
      nhdsWithin_le_nhds
  have hu_an_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, AnalyticAt ℂ u (γ t) :=
    (hγ_tend.eventually hu_an.eventually_analyticAt).filter_mono nhdsWithin_le_nhds
  have hf_eq_mul : f =ᶠ[𝓝 z₀] fun w ↦ (w - z₀) ^ (k + 1) * u w :=
    hf_eq.mono fun _ hw ↦ by simpa [smul_eq_mul] using hw
  have hf_nhds_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      f =ᶠ[𝓝 (γ t)] fun w ↦ (w - z₀) ^ (k + 1) * u w :=
    (hγ_tend.eventually (eventually_eventually_nhds.mpr hf_eq_mul)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hγ_ne, hγ_ball, hγ_ne0, hu_ne_ev, hu_an_ev,
    hf_nhds_ev] with t (ht : t ≠ 0) hgt hzB hz0 huz hu_at hfev
  have hsub : γ t - z₀ ≠ 0 := sub_ne_zero.mpr hgt
  have hfz : f (γ t) = (γ t - z₀) ^ (k + 1) * u (γ t) := hfev.self_of_nhds
  have hfz_ne : f (γ t) ≠ 0 := by
    rw [hfz]
    exact mul_ne_zero (pow_ne_zero _ hsub) huz
  have hpow : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * (γ t - z₀) ^ k) (γ t) := by
    simpa using ((hasDerivAt_id' (γ t)).sub_const z₀).fun_pow (k + 1)
  have hdf : deriv f (γ t) =
      ((k + 1 : ℕ) : ℂ) * (γ t - z₀) ^ k * u (γ t) + (γ t - z₀) ^ (k + 1) * deriv u (γ t) := by
    rw [hfev.deriv_eq]
    exact (hpow.mul hu_at.differentiableAt.hasDerivAt).deriv
  have hlog_eq : γ t * deriv f (γ t) / f (γ t) =
      ((k + 1 : ℕ) : ℂ) * γ t / (γ t - z₀) + γ t * deriv u (γ t) / u (γ t) := by
    rw [hdf, hfz]
    have hpow_ne : (γ t - z₀) ^ k ≠ 0 := pow_ne_zero k hsub
    field_simp [hsub, hpow_ne, huz]
    ring
  have hlead : ((k + 1 : ℕ) : ℂ) * γ t / (γ t - z₀) =
      (((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / t : ℝ) := by
    have hdiff : γ t - z₀ = z₀ * (t : ℂ) := by dsimp [γ]; ring
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [hdiff]
    dsimp [γ]
    push_cast
    field_simp [hz0, htc, ht]
    ring
  refine ⟨hzB, hz0, hfz_ne, ?_⟩
  rw [hlog_eq, add_re, hlead, ofReal_re]

/-- **Pole-exclusion lemma (upper bound).** If `f ∈ Complex.IsNormalizedAnalytic` satisfies
`(z * deriv f z / f z).re < δ` whenever `z ∈ Metric.ball 0 1`, `z ≠ 0`, and `f z ≠ 0`, then
`dslope f 0 z ≠ 0` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalytic.dslope_ne_zero_of_re_mul_deriv_div_lt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {δ : ℝ}
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → (z * deriv f z / f z).re < δ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
  intro z₀ hz₀B hd0
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    exact one_ne_zero (hf.dslope_zero.symm.trans hd0)
  have hfz₀ : f z₀ = 0 := by
    have hmul := hf.eq_mul_dslope z₀
    rw [hd0, mul_zero] at hmul
    exact hmul
  obtain ⟨m, u, hm, hu_an, hu_ne, hev⟩ :=
    exists_logDeriv_tendsto_nhds_zero_of_zero hf hz₀B hz₀ hfz₀
  let γ : ℝ → ℂ := fun t ↦ z₀ * (1 + (t : ℂ))
  have hcont_rem : Tendsto (fun t : ℝ ↦
      (m : ℝ) + (γ t * deriv u (γ t) / u (γ t)).re) (𝓝[>] (0 : ℝ))
      (𝓝 ((m : ℝ) + (z₀ * deriv u z₀ / u z₀).re)) := by
    have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
      have hc : Continuous γ := continuous_const.mul (continuous_const.add continuous_ofReal)
      have hγ0 : γ 0 = z₀ := by simp [γ]
      rw [← hγ0]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hrem : ContinuousAt (fun z ↦ (z * deriv u z / u z).re) z₀ :=
      Complex.continuous_re.continuousAt.comp
        ((continuousAt_id.mul hu_an.deriv.continuousAt).div hu_an.continuousAt hu_ne)
    exact tendsto_const_nhds.add (hrem.tendsto.comp hγ_tend)
  have hdiv_top : Tendsto (fun t : ℝ ↦ (m : ℝ) / t) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hm) tendsto_inv_nhdsGT_zero
  have hsum_top : Tendsto (fun t : ℝ ↦
      (m : ℝ) / t + ((m : ℝ) + (γ t * deriv u (γ t) / u (γ t)).re)) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.atTop_add hdiv_top hcont_rem
  have hev_gt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ Metric.ball (0 : ℂ) 1 ∧ γ t ≠ 0 ∧ f (γ t) ≠ 0 ∧
      (γ t * deriv f (γ t) / f (γ t)).re =
        (m : ℝ) + (m : ℝ) / t + (γ t * deriv u (γ t) / u (γ t)).re :=
    hev.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  obtain ⟨t, ht_ge, hzB, hz0, hfz0, heq⟩ :=
    ((hsum_top.eventually (Ici_mem_atTop δ)).and hev_gt).exists
  have hcontra := hlt (γ t) hzB hz0 hfz0
  linarith

/-- **Removable-singularity upper bound on `logDerivNormalized`.** Under `1 < δ`, if
`f ∈ Complex.IsNormalizedAnalytic` satisfies `(z * deriv f z / f z).re < δ` whenever
`z ∈ Metric.ball 0 1`, `z ≠ 0`, and `f z ≠ 0`, then `(logDerivNormalized f z).re < δ` for every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalytic.re_logDerivNormalized_lt_of_re_mul_deriv_div_lt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {δ : ℝ} (hδ : 1 < δ)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → (z * deriv f z / f z).re < δ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < δ := by
  have hdne := hf.dslope_ne_zero_of_re_mul_deriv_div_lt hlt
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    simpa [logDerivNormalized_zero] using hδ
  · have hfz : f z ≠ 0 := fun h0 ↦ by
      have hds := hdne z hz
      rw [hf.dslope_eq_div hz0, h0, zero_div] at hds
      exact hds rfl
    rw [logDerivNormalized_eq_mul_deriv_div
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz]
    exact hlt z hz hz0 hfz

/-- **Pole-exclusion criterion for `Complex.IsStarlikeOfOrder`.** Under `μ < 1`, if
`f ∈ Complex.IsNormalizedAnalytic` satisfies `μ < (z * deriv f z / f z).re` whenever
`z ∈ Metric.ball 0 1`, `z ≠ 0`, and `f z ≠ 0`, then `IsStarlikeOfOrder μ f`. -/
theorem IsNormalizedAnalytic.isStarlikeOfOrder_of_re_mul_deriv_div_gt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {μ : ℝ} (hμ : μ < 1)
    (hgt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → μ < (z * deriv f z / f z).re) :
    IsStarlikeOfOrder μ f := by
  have hdne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    intro z₀ hz₀B hd0
    by_cases hz₀ : z₀ = 0
    · subst hz₀
      exact one_ne_zero (hf.dslope_zero.symm.trans hd0)
    have hfz₀ : f z₀ = 0 := by
      have hmul := hf.eq_mul_dslope z₀
      rw [hd0, mul_zero] at hmul
      exact hmul
    obtain ⟨m, u, hm, hu_an, hu_ne, hev⟩ :=
      exists_logDeriv_tendsto_nhds_zero_of_zero hf hz₀B hz₀ hfz₀
    let γ : ℝ → ℂ := fun t ↦ z₀ * (1 + (t : ℂ))
    have hcont_rem : Tendsto (fun t : ℝ ↦
        (m : ℝ) + (γ t * deriv u (γ t) / u (γ t)).re) (𝓝[<] (0 : ℝ))
        (𝓝 ((m : ℝ) + (z₀ * deriv u z₀ / u z₀).re)) := by
      have hγ_tend : Tendsto γ (𝓝[<] (0 : ℝ)) (𝓝 z₀) := by
        have hc : Continuous γ := continuous_const.mul (continuous_const.add continuous_ofReal)
        have hγ0 : γ 0 = z₀ := by simp [γ]
        rw [← hγ0]
        exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hrem : ContinuousAt (fun z ↦ (z * deriv u z / u z).re) z₀ :=
        Complex.continuous_re.continuousAt.comp
          ((continuousAt_id.mul hu_an.deriv.continuousAt).div hu_an.continuousAt hu_ne)
      exact tendsto_const_nhds.add (hrem.tendsto.comp hγ_tend)
    have hdiv_bot : Tendsto (fun t : ℝ ↦ (m : ℝ) / t) (𝓝[<] (0 : ℝ)) atBot := by
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atBot (Nat.cast_pos.mpr hm) tendsto_inv_nhdsLT_zero
    have hsum_bot : Tendsto (fun t : ℝ ↦
        (m : ℝ) / t + ((m : ℝ) + (γ t * deriv u (γ t) / u (γ t)).re)) (𝓝[<] (0 : ℝ)) atBot :=
      Filter.Tendsto.atBot_add hdiv_bot hcont_rem
    have hev_lt : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), γ t ∈ Metric.ball (0 : ℂ) 1 ∧ γ t ≠ 0 ∧ f (γ t) ≠ 0 ∧
        (γ t * deriv f (γ t) / f (γ t)).re =
          (m : ℝ) + (m : ℝ) / t + (γ t * deriv u (γ t) / u (γ t)).re :=
      hev.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
    obtain ⟨t, ht_le, hzB, hz0, hfz0, heq⟩ :=
      ((hsum_bot.eventually (Iic_mem_atBot μ)).and hev_lt).exists
    have hcontra := hgt (γ t) hzB hz0 hfz0
    linarith
  rw [isStarlikeOfOrder_iff]
  refine ⟨isNormalizedHolomorphicOn_ball_iff.mpr hf, hdne, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    simpa [logDerivNormalized_zero] using hμ
  · have hfz : f z ≠ 0 := fun h0 ↦ by
      have hds := hdne z hz
      rw [hf.dslope_eq_div hz0, h0, zero_div] at hds
      exact hds rfl
    rw [logDerivNormalized_eq_mul_deriv_div
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz]
    exact hgt z hz hz0 hfz

/-- **Harmonic maximum principle rigidity.** Any holomorphic function `h` on `Metric.ball (0 : ℂ) 1`
with `h 0 = c` and `(h z).re ≤ c.re` throughout `Metric.ball (0 : ℂ) 1` is identically equal to
`c` on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_const_of_differentiableOn_re_le {h : ℂ → ℂ} {c : ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = c)
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, (h z).re ≤ c.re) :
    Set.EqOn h (Function.const ℂ c) (Metric.ball 0 1) := by
  let F : ℂ → ℂ := fun z ↦ c - h z
  have hF : IsCaratheodoryOnDisc F := by
    rw [isCaratheodoryOnDisc_iff]
    exact ⟨(differentiableOn_const c).sub hh, fun z hz ↦ by
      simp only [F, sub_re]
      linarith [hle z hz]⟩
  rcases hF.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
  · exfalso
    have h0 := hpos 0 (mem_ball_self one_pos)
    simp [F, hh0] at h0
  · have hb0 : (b : ℂ) * I = 0 := by
      have h0 := hb 0 (mem_ball_self one_pos)
      simpa [F, hh0] using h0.symm
    intro z hz
    have hz_eq := hb z hz
    rw [hb0] at hz_eq
    have hsub : c - h z = 0 := hz_eq
    exact (sub_eq_zero.mp hsub).symm

/-- **Differential rigidity for `Re(f'(z) + z f''(z)) ≤ 1`.** Every function
`f ∈ Complex.IsNormalizedAnalytic` satisfying `(deriv f z + z * deriv (deriv f) z).re ≤ 1`
throughout `Metric.ball (0 : ℂ) 1` agrees with `id` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalytic.eqOn_id_of_re_deriv_add_mul_deriv_deriv_le_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, (deriv f z + z * deriv (deriv f) z).re ≤ 1) :
    Set.EqOn f id (Metric.ball 0 1) := by
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hf2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hf1.deriv isOpen_ball
  let h : ℂ → ℂ := fun z ↦ deriv f z + z * deriv (deriv f) z
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hf1.add (differentiableOn_id.mul hf2)
  have hh0 : h 0 = 1 := by simp [h, hf.deriv_zero]
  have hh_const : Set.EqOn h (Function.const ℂ 1) (Metric.ball 0 1) :=
    eqOn_const_of_differentiableOn_re_le hh_diff hh0 (fun z hz ↦ by
      simpa only [one_re] using hle z hz)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hconn : IsPreconnected (Metric.ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPreconnected
  let g : ℂ → ℂ := fun z ↦ z * deriv f z - z
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g 0 z := fun z hz ↦ by
    have hd := (hf1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hprod := ((hasDerivAt_id' z).fun_mul hd).sub (hasDerivAt_id' z)
    refine hprod.congr_deriv ?_
    have h1 := hh_const hz
    dsimp [h] at h1
    simp only [one_mul, h1, sub_self]
  have hg_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, z * deriv f z = z := fun z hz ↦ by
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero hconn
      (fun w hw ↦ (hg_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hg_deriv w hw).deriv) hz h0
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hconst
    exact sub_eq_zero.mp hconst
  have hdf_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = 1 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact hf.deriv_zero
    · exact mul_left_cancel₀ hz0 (by simpa using hg_zero z hz)
  have hk_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun w ↦ f w - w) 0 z := fun z hz ↦ by
    have hd := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hd.sub (hasDerivAt_id' z)).congr_deriv (by rw [hdf_one z hz, sub_self])
  intro z hz
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero hconn
    (fun w hw ↦ (hk_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hk_deriv w hw).deriv) hz h0
  have hk0 : f 0 - 0 = 0 := by simp [hf.map_zero]
  rw [hk0] at hconst
  exact sub_eq_zero.mp hconst

end PoleExclusionAndRigidity

end Complex
