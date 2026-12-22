/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Order.SaddlePoint

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Function.Uniform

/-!
# Parametric Envelope Theorems, Partial Moreau–Yosida Surrogates, and Implicit Differentiation

Hilbert-space parametric optimization and envelope calculus without finite-dimensionality:

1. **Constrained strongly convex minimization & Danskin's envelope theorem**: quadratic growth,
   unique minimizers on closed convex sets, Lipschitz/continuity stability, and constrained Danskin
   gradient theorems (`hasGradientAt_inf_of_isMinOn`, `hasGradientAt_sup_of_isMaxOn`).
2. **Bivariate partial Moreau–Yosida proximal surrogate**: `PaperLib.Optimization.proximalObj`,
   `PaperLib.Optimization.proximalMinimizer`, `PaperLib.Optimization.proximalSurrogate` for
   `S : E → F → ℝ` (`ρ > 0`), bridges to `TauCeti.proximalMap` and `TauCeti.moreauEnvelope`,
   convexity-concavity, optimality, perturbation continuity, primal/dual gradients, and
   `IsSaddlePointOn` invariance.
3. **Strongly monotone linear operator inversion & implicit differentiation**:
   `continuousLinearEquivOfStronglyMonotone`, `strongMonotone_add_smul_id`, and implicit Fréchet
   derivatives of `proximalMinimizer`.
4. **Concrete witness**: closed-form quadratic saddle witness on `ℝ × ℝ`.

## Main declarations

* `PaperLib.Optimization.half_mul_norm_sub_sq_le_of_isMinOn`,
  `PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed`,
  `PaperLib.Optimization.norm_sub_le_of_strongConvexOn_isMinOn`,
  `PaperLib.Optimization.continuousAt_isMinOn_of_strongConvexOn`,
  `PaperLib.Optimization.hasGradientAt_inf_of_isMinOn`,
  `PaperLib.Optimization.hasGradientAt_sup_of_isMaxOn`.
* `PaperLib.Optimization.proximalObj`, `PaperLib.Optimization.proximalMinimizer`,
  `PaperLib.Optimization.proximalSurrogate`,
  `PaperLib.Optimization.proximalMinimizer_eq_proximalMap`,
  `PaperLib.Optimization.proximalSurrogate_eq_moreauEnvelope`,
  `PaperLib.Optimization.existsUnique_isMinOn_proximalObj`,
  `PaperLib.Optimization.isMinOn_proximalMinimizer`,
  `PaperLib.Optimization.proximalMinimizer_eq_iff_isMinOn`,
  `PaperLib.Optimization.proximalSurrogate_le`,
  `PaperLib.Optimization.proximalSurrogate_le_self`,
  `PaperLib.Optimization.proximalMinimizer_eq_iff_gradX_add`,
  `PaperLib.Optimization.gradX_proximalMinimizer_add_eq_zero`,
  `PaperLib.Optimization.norm_proximalMinimizer_sub_le`,
  `PaperLib.Optimization.continuousAt_proximalMinimizer`,
  `PaperLib.Optimization.continuous_proximalMinimizer`,
  `PaperLib.Optimization.convexOn_proximalSurrogate_left`,
  `PaperLib.Optimization.concaveOn_proximalSurrogate_right`,
  `PaperLib.Optimization.hasGradientAt_proximalSurrogate_left`,
  `PaperLib.Optimization.hasGradientAt_proximalSurrogate_right`,
  `PaperLib.Optimization.proximalMinimizer_eq_of_isSaddlePointOn`,
  `PaperLib.Optimization.isSaddlePointOn_proximalSurrogate_iff`.
* `PaperLib.Optimization.continuousLinearEquivOfStronglyMonotone`,
  `PaperLib.Optimization.opNorm_symm_continuousLinearEquivOfStronglyMonotone_le`,
  `PaperLib.Optimization.strongMonotone_add_smul_id`,
  `PaperLib.Optimization.hasFDerivAt_proximalMinimizer_left`,
  `PaperLib.Optimization.hasFDerivAt_proximalMinimizer_right`.

## References

* John M. Danskin, *The Theory of Max-Min, with Applications*, SIAM Journal on Applied Mathematics
  (1966), https://doi.org/10.1137/0114053.
* J. Frédéric Bonnans and Alexander Shapiro, *Perturbation Analysis of Optimization Problems*,
  Springer (2000), https://doi.org/10.1007/978-1-4612-1394-9.
* Asen L. Dontchev and R. Tyrrell Rockafellar, *Implicit Functions and Solution Mappings*,
  Springer (2014), https://doi.org/10.1007/978-1-4939-1037-3.
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.Optimization

section ParametricMinimization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quadratic growth at a constrained minimizer** of an `m`-strongly convex function on `C`. -/
theorem half_mul_norm_sub_sq_le_of_isMinOn {C : Set E} {m : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn C m f) {xStar : E} (hxStar : xStar ∈ C) (hmin : IsMinOn f C xStar)
    {x : E} (hx : x ∈ C) : m / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  simpa only [norm_sub_rev] using hf.mul_norm_sub_sq_le_sub_of_isMinOn hxStar hmin hx

/-- **Existence and uniqueness of a constrained strongly convex minimizer** on a nonempty closed
convex subset `C` of a real Hilbert space (`0 < m`). -/
theorem existsUnique_isMinOn_of_strongConvexOn_closed [CompleteSpace E] {C : Set E} {m : ℝ}
    {f : E → ℝ} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (hm : 0 < m)
    (hf : StrongConvexOn C m f) (hlsc : LowerSemicontinuousOn f C) :
    ∃! xStar : E, xStar ∈ C ∧ IsMinOn f C xStar := by
  classical
  let g : E → ℝ := fun x ↦ f x - m / 2 * ‖x‖ ^ 2
  let φ : E → EReal := fun x ↦ if x ∈ C then (g x : EReal) else ⊤
  let τ : ℝ≥0 := Real.toNNReal m⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hm)
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_ite hC_ne g
  have hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.1 (strongConvexOn_iff_convex.1 hf)
  have hφ_lsc : LowerSemicontinuous φ := fun x a ha ↦ by
    by_cases hx : x ∈ C
    · rcases EReal.lt_iff_exists_real_btwn.1 (by simpa [φ, hx] using ha) with ⟨r, har, hrg⟩
      have hg_lsc : LowerSemicontinuousOn g C := hlsc.add
        ((continuous_const.mul (continuous_norm.pow 2)).neg.continuousOn.lowerSemicontinuousOn)
      filter_upwards [eventually_nhdsWithin_iff.1
        (hg_lsc x hx r (EReal.coe_lt_coe_iff.1 hrg))] with y hy
      by_cases hyC : y ∈ C
      · simpa [φ, hyC] using har.trans (EReal.coe_lt_coe_iff.2 (hy hyC))
      · simp only [φ, hyC, ↓reduceIte]; exact lt_of_lt_of_le (har.trans hrg) le_top
    · filter_upwards [hC_closed.isOpen_compl.mem_nhds hx] with y (hyC : y ∉ C)
      simp only [φ, hyC, ↓reduceIte]; exact lt_top_iff_ne_top.2 (ne_top_of_lt ha)
  have hpen_eq (y : E) : φ y + (((edist (0 : E) y ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal)) =
      if y ∈ C then (f y : EReal) else ⊤ := by
    dsimp only [φ]
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_left,
      Real.coe_toNNReal _ (inv_nonneg.2 hm.le)]
    by_cases hy : y ∈ C
    · simp only [hy, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff]; dsimp only [g]
      field_simp; ring
    · simp only [hy, ↓reduceIte, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hmem_iff (y : E) : y ∈ TauCeti.moreauYosidaResolvent φ τ 0 ↔ y ∈ C ∧ IsMinOn f C y := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    simp only [ne_eq, edist_ne_top, not_false_eq_true, forall_const, true_and, hpen_eq]
    refine ⟨fun hle ↦ ?_, fun ⟨hyC, hmin⟩ z ↦ ?_⟩
    · have hyC : y ∈ C := by
        by_contra hyC; obtain ⟨z₀, hz₀⟩ := hC_ne; have h0 := hle z₀
        simp only [hyC, ↓reduceIte, hz₀, top_le_iff] at h0; exact EReal.coe_ne_top (f z₀) h0
      exact ⟨hyC, fun z hz ↦ by
        have h := hle z; simp only [hyC, hz, ↓reduceIte, EReal.coe_le_coe_iff] at h; exact h⟩
    · by_cases hz : z ∈ C
      · simp only [hyC, hz, ↓reduceIte, EReal.coe_le_coe_iff]; exact isMinOn_iff.1 hmin z hz
      · simp only [hz, ↓reduceIte, le_top]
  obtain ⟨xStar, hxStar, huniq⟩ :=
    TauCeti.existsUnique_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hτ 0
  exact ⟨xStar, (hmem_iff xStar).1 hxStar, fun y hy ↦ huniq y ((hmem_iff y).2 hy)⟩

/-- **Quadratic-growth Lipschitz stability** of parametric `m`-strongly convex minimizers. -/
theorem norm_sub_le_of_strongConvexOn_isMinOn {F : Type*} [NormedAddCommGroup F] {C : Set E}
    {m L : ℝ} {Φ : F → E → ℝ} {xStar : F → E} {y₀ y : F} (hm : 0 < m) (hL : 0 ≤ L)
    (hsc₀ : StrongConvexOn C m (Φ y₀)) (hmin₀ : xStar y₀ ∈ C ∧ IsMinOn (Φ y₀) C (xStar y₀))
    (hmin : xStar y ∈ C ∧ IsMinOn (Φ y) C (xStar y))
    (hcross : |(Φ y (xStar y) - Φ y (xStar y₀)) - (Φ y₀ (xStar y) - Φ y₀ (xStar y₀))| ≤
      L * ‖y - y₀‖ * ‖xStar y - xStar y₀‖) :
    ‖xStar y - xStar y₀‖ ≤ 2 * L / m * ‖y - y₀‖ := by
  have hqg : m / 2 * ‖xStar y - xStar y₀‖ ^ 2 ≤ Φ y₀ (xStar y) - Φ y₀ (xStar y₀) := by
    simpa only [norm_sub_rev] using hsc₀.mul_norm_sub_sq_le_sub_of_isMinOn hmin₀.1 hmin₀.2 hmin.1
  have hmin_y : Φ y (xStar y) ≤ Φ y (xStar y₀) := isMinOn_iff.1 hmin.2 _ hmin₀.1
  have hbound : m / 2 * ‖xStar y - xStar y₀‖ ^ 2 ≤ L * ‖y - y₀‖ * ‖xStar y - xStar y₀‖ := by
    linarith [(abs_le.1 hcross).1]
  by_cases h0 : xStar y = xStar y₀
  · rw [h0, sub_self, norm_zero]; positivity
  · have hlin : m / 2 * ‖xStar y - xStar y₀‖ ≤ L * ‖y - y₀‖ :=
      le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.2 (sub_ne_zero.2 h0))
    rw [show 2 * L / m * ‖y - y₀‖ = (L * ‖y - y₀‖) / (m / 2) by field_simp]
    exact (le_div_iff₀ (half_pos hm)).2 (by linarith)

/-- **Continuity of a constrained strongly convex parametric minimizer** at `y₀`. -/
theorem continuousAt_isMinOn_of_strongConvexOn {F : Type*} [NormedAddCommGroup F] {C : Set E}
    {m L : ℝ} {Φ : F → E → ℝ} {xStar : F → E} {y₀ : F} (hm : 0 < m) (hL : 0 ≤ L)
    (hsc₀ : StrongConvexOn C m (Φ y₀)) (hmin₀ : xStar y₀ ∈ C ∧ IsMinOn (Φ y₀) C (xStar y₀))
    (hmin : ∀ᶠ y in 𝓝 y₀, xStar y ∈ C ∧ IsMinOn (Φ y) C (xStar y))
    (hcross : ∀ᶠ y in 𝓝 y₀,
      |(Φ y (xStar y) - Φ y (xStar y₀)) - (Φ y₀ (xStar y) - Φ y₀ (xStar y₀))| ≤
        L * ‖y - y₀‖ * ‖xStar y - xStar y₀‖) :
    ContinuousAt xStar y₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 <| hmin.and hcross |>.mono
    fun y ⟨hy, hcy⟩ ↦ norm_sub_le_of_strongConvexOn_isMinOn hm hL hsc₀ hmin₀ hy hcy
  refine ⟨min δ₁ (ε / (2 * L / m + 1)), lt_min hδ₁ (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  have hy2 : ‖y - y₀‖ < ε / (2 * L / m + 1) := by
    simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  calc ‖xStar y - xStar y₀‖ ≤ 2 * L / m * ‖y - y₀‖ := hball₁ (hy.trans_le (min_le_left _ _))
    _ ≤ (2 * L / m + 1) * ‖y - y₀‖ := by nlinarith [norm_nonneg (y - y₀)]
    _ < (2 * L / m + 1) * (ε / (2 * L / m + 1)) := mul_lt_mul_of_pos_left hy2 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)
end ParametricMinimization

section DanskinEnvelope
private lemma mem_ball_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y₀ y : F} {r t : ℝ} (hy : y ∈ Metric.ball y₀ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    y₀ + t • (y - y₀) ∈ Metric.ball y₀ r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt
    (by simpa [one_mul, dist_eq_norm] using Metric.mem_ball.1 hy)

variable {E F : Type*} [TopologicalSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma hasGradientAt_neg_of_hasGradientAt {f : F → ℝ} {v y : F} (h : HasGradientAt f v y) :
    HasGradientAt (fun z ↦ -f z) (-v) y :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 <| by
    simpa only [map_neg] using (hasGradientAt_iff_hasFDerivAt_innerSL.1 h).fun_neg

/-- **Danskin's envelope theorem for a constrained parametric infimum**: requires neither
interiority of `xStar y₀ ∈ C` nor differentiability of `xStar`. -/
theorem hasGradientAt_inf_of_isMinOn {C : Set E} {Φ : F → E → ℝ} {g : F → E → F} {xStar : F → E}
    {y₀ : F} (hmin : ∀ᶠ y in 𝓝 y₀, xStar y ∈ C ∧ IsMinOn (Φ y) C (xStar y))
    (hx_cont : ContinuousAt xStar y₀)
    (hg : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ C, HasGradientAt (fun y' ↦ Φ y' x) (g y x) y)
    (hg_cont : ContinuousAt (Function.uncurry g) (y₀, xStar y₀)) :
    HasGradientAt (fun y ↦ Φ y (xStar y)) (g y₀ (xStar y₀)) y₀ := by
  have hmin₀ := hmin.self_of_nhds
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r₁, hr₁, hball_g⟩ := Metric.eventually_nhds_iff_ball.1 hg
  obtain ⟨r₂, hr₂, hball_min⟩ := Metric.eventually_nhds_iff_ball.1 hmin
  have hball_cont : ∀ᶠ p : F × E in 𝓝 (y₀, xStar y₀), ‖g p.1 p.2 - g y₀ (xStar y₀)‖ ≤ c :=
    (hg_cont.eventually (Metric.ball_mem_nhds (g y₀ (xStar y₀)) hc)).mono fun p hp ↦
      (dist_eq_norm (g p.1 p.2) (g y₀ (xStar y₀)) ▸ Metric.mem_ball.1 hp).le
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hball_cont
  rcases hball_cont with ⟨P, hP, Q, hQ, hPQ⟩
  obtain ⟨r₃, hr₃, hball_P⟩ := Metric.mem_nhds_iff.1 hP
  obtain ⟨r₄, hr₄, hball_Q⟩ := Metric.eventually_nhds_iff_ball.1 (hx_cont.eventually hQ)
  filter_upwards [Metric.ball_mem_nhds y₀ (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄))] with y hy
  have hy_r₁ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy
  have hy_r₂ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy
  have hy_r₃ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
  have hy_r₄ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy
  have hmvt : ∀ x ∈ C, ∃ t ∈ Ioo (0 : ℝ) 1,
      Φ y x - Φ y₀ x = ⟪g (y₀ + t • (y - y₀)) x, y - y₀⟫_ℝ := fun x hx ↦ by
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Φ (y₀ + s • (y - y₀)) x)
        ⟪g (y₀ + t • (y - y₀)) x, y - y₀⟫_ℝ t := fun t ht ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ y₀ + s • (y - y₀)) (y - y₀) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - y₀)).const_add y₀
      have hfd :=
        hasGradientAt_iff_hasFDerivAt_innerSL.1 (hball_g _ (mem_ball_segment hy_r₁ ht) x hx)
      simpa [Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivAt t hpath
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Φ (y₀ + s • (y - y₀)) x)
      (fun s ↦ ⟪g (y₀ + s • (y - y₀)) x, y - y₀⟫_ℝ) zero_lt_one
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
    exact ⟨t, ht, hslope.symm⟩
  have hmin_y := hball_min y hy_r₂
  have hup_val := sub_le_sub_right (isMinOn_iff.1 hmin_y.2 _ hmin₀.1) (Φ y₀ (xStar y₀))
  have hlow_val := sub_le_sub_left (isMinOn_iff.1 hmin₀.2 _ hmin_y.1) (Φ y (xStar y))
  obtain ⟨t₀, ht₀, hdiff₀⟩ := hmvt (xStar y₀) hmin₀.1
  obtain ⟨t₁, ht₁, hdiff₁⟩ := hmvt (xStar y) hmin_y.1
  have hbd₀ := hPQ (hball_P (mem_ball_segment hy_r₃ (Ioo_subset_Icc_self ht₀)))
    (hball_Q y₀ (Metric.mem_ball_self hr₄))
  have hbd₁ := hPQ (hball_P (mem_ball_segment hy_r₃ (Ioo_subset_Icc_self ht₁))) (hball_Q y hy_r₄)
  have hcs₀ := (real_inner_le_norm _ (y - y₀)).trans
    (mul_le_mul_of_nonneg_right hbd₀ (norm_nonneg _))
  have hcs₁ := (abs_le.1 ((abs_real_inner_le_norm _ (y - y₀)).trans
    (mul_le_mul_of_nonneg_right hbd₁ (norm_nonneg _)))).1
  rw [inner_sub_left] at hcs₀ hcs₁
  rw [innerSL_apply_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- **Danskin's envelope theorem for a constrained parametric supremum**: dual to
`hasGradientAt_inf_of_isMinOn`, proved by applying the infimum theorem to `-Φ`. -/
theorem hasGradientAt_sup_of_isMaxOn {C : Set E} {Φ : F → E → ℝ} {g : F → E → F} {xStar : F → E}
    {y₀ : F} (hmax : ∀ᶠ y in 𝓝 y₀, xStar y ∈ C ∧ IsMaxOn (Φ y) C (xStar y))
    (hx_cont : ContinuousAt xStar y₀)
    (hg : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ C, HasGradientAt (fun y' ↦ Φ y' x) (g y x) y)
    (hg_cont : ContinuousAt (Function.uncurry g) (y₀, xStar y₀)) :
    HasGradientAt (fun y ↦ Φ y (xStar y)) (g y₀ (xStar y₀)) y₀ := by
  have hinf := hasGradientAt_inf_of_isMinOn (Φ := fun y x ↦ -Φ y x) (g := fun y x ↦ -g y x)
    (hmax.mono fun y hy ↦ ⟨hy.1, fun x hx ↦ neg_le_neg (isMaxOn_iff.1 hy.2 x hx)⟩) hx_cont
    (hg.mono fun y hy x hx ↦ hasGradientAt_neg_of_hasGradientAt (hy x hx))
    (continuous_neg.continuousAt.comp hg_cont)
  simpa only [neg_neg] using hasGradientAt_neg_of_hasGradientAt hinf
end DanskinEnvelope

section ProximalSurrogateDefs
variable {E F : Type*} [NormedAddCommGroup E]

/-- Quadratically regularized partial objective `x ↦ S x y + (ρ / 2) * ‖x - u‖ ^ 2`. -/
@[expose]
noncomputable def proximalObj (S : E → F → ℝ) (ρ : ℝ) (u : E) (y : F) (x : E) : ℝ :=
  S x y + ρ / 2 * ‖x - u‖ ^ 2

/-- Definitional formula for `PaperLib.Optimization.proximalObj`. -/
theorem proximalObj_def (S : E → F → ℝ) (ρ : ℝ) (u : E) (y : F) (x : E) :
    proximalObj S ρ u y x = S x y + ρ / 2 * ‖x - u‖ ^ 2 := rfl

/-- At `x = u`, `proximalObj S ρ u y u = S u y`. -/
@[simp, grind =]
theorem proximalObj_self (S : E → F → ℝ) (ρ : ℝ) (u : E) (y : F) :
    proximalObj S ρ u y u = S u y := by simp [proximalObj_def]

/-- Proximal minimizer `x̃(u, y) = argmin_x {S x y + (ρ / 2) * ‖x - u‖ ^ 2}` (defaulting to `u`). -/
@[expose]
noncomputable def proximalMinimizer (S : E → F → ℝ) (ρ : ℝ) (u : E) (y : F) : E := by
  classical
  exact if h : ∃ x : E, IsMinOn (proximalObj S ρ u y) univ x then Classical.choose h else u

/-- Definitional `dite` formula for `PaperLib.Optimization.proximalMinimizer`. -/
theorem proximalMinimizer_def (S : E → F → ℝ) (ρ : ℝ) (u : E) (y : F) :
    proximalMinimizer S ρ u y =
      @dite E (∃ x : E, IsMinOn (proximalObj S ρ u y) univ x) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ u) := rfl

/-- Bivariate partial Moreau–Yosida proximal surrogate `S̃(u, y) = min_x proximalObj S ρ u y x`. -/
@[expose]
noncomputable def proximalSurrogate (S : E → F → ℝ) (ρ : ℝ) (u : E) (y : F) : ℝ :=
  proximalObj S ρ u y (proximalMinimizer S ρ u y)

/-- Definitional formula for `PaperLib.Optimization.proximalSurrogate`. -/
theorem proximalSurrogate_def (S : E → F → ℝ) (ρ : ℝ) (u : E) (y : F) :
    proximalSurrogate S ρ u y =
      S (proximalMinimizer S ρ u y) y + ρ / 2 * ‖proximalMinimizer S ρ u y - u‖ ^ 2 := rfl
end ProximalSurrogateDefs

section ProximalSurrogatePrelims
private lemma strongConvexOn_proximalObj {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : E → F → ℝ} {ρ : ℝ} {u : E} {y : F}
    (hconv : ConvexOn ℝ univ (fun x ↦ S x y)) :
    StrongConvexOn univ ρ (proximalObj S ρ u y) := by
  rw [strongConvexOn_iff_convex]
  have hlin : ConvexOn ℝ univ (fun x : E ↦ -(ρ * ⟪x, u⟫_ℝ) + ρ / 2 * ‖u‖ ^ 2) :=
    ⟨convex_univ, fun x _ z _ a b _ _ hab ↦ by
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
      linarith [show a * (ρ / 2 * ‖u‖ ^ 2) + b * (ρ / 2 * ‖u‖ ^ 2) = ρ / 2 * ‖u‖ ^ 2 by
        rw [← add_mul, hab, one_mul]]⟩
  have heq : (fun x : E ↦ proximalObj S ρ u y x - ρ / 2 * ‖x‖ ^ 2) =
      fun x : E ↦ S x y + (-(ρ * ⟪x, u⟫_ℝ) + ρ / 2 * ‖u‖ ^ 2) := by
    ext x; simp only [proximalObj_def, norm_sub_sq_real]; ring
  rw [heq]; exact hconv.add hlin

private lemma lowerSemicontinuous_coe_ereal {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : LowerSemicontinuous f) : LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
  continuous_coe_real_ereal.comp_lowerSemicontinuous hf EReal.coe_strictMono.monotone
end ProximalSurrogatePrelims

section ProximalSurrogateHilbert
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Existence and uniqueness of the proximal minimizer** (`0 < ρ`). -/
theorem existsUnique_isMinOn_proximalObj {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : LowerSemicontinuous (fun x ↦ S x y)) (u : E) :
    ∃! xStar : E, IsMinOn (proximalObj S ρ u y) univ xStar := by
  have hpen_cont : Continuous (fun x : E ↦ ρ / 2 * ‖x - u‖ ^ 2) := by fun_prop
  obtain ⟨xStar, ⟨-, hmin⟩, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn_closed isClosed_univ
    univ_nonempty hρ (strongConvexOn_proximalObj hconv)
    ((hlsc.add hpen_cont.lowerSemicontinuous).lowerSemicontinuousOn univ)
  exact ⟨xStar, hmin, fun x hx ↦ huniq x ⟨mem_univ x, hx⟩⟩

/-- `proximalMinimizer S ρ u y` globally minimizes `proximalObj S ρ u y`. -/
theorem isMinOn_proximalMinimizer {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : LowerSemicontinuous (fun x ↦ S x y)) (u : E) :
    IsMinOn (proximalObj S ρ u y) univ (proximalMinimizer S ρ u y) := by
  have hex := (existsUnique_isMinOn_proximalObj hρ hconv hlsc u).exists
  rw [proximalMinimizer_def]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- Characterization of `proximalMinimizer S ρ u y` as the unique global minimizer of
`proximalObj S ρ u y`. -/
theorem proximalMinimizer_eq_iff_isMinOn {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : LowerSemicontinuous (fun x ↦ S x y)) (u x : E) :
    proximalMinimizer S ρ u y = x ↔ IsMinOn (proximalObj S ρ u y) univ x :=
  ⟨fun h ↦ h ▸ isMinOn_proximalMinimizer hρ hconv hlsc u, fun hmin ↦
    (existsUnique_isMinOn_proximalObj hρ hconv hlsc u).unique
      (isMinOn_proximalMinimizer hρ hconv hlsc u) hmin⟩

/-- Upper bound `proximalSurrogate S ρ u y ≤ S x y + (ρ / 2) * ‖x - u‖ ^ 2`. -/
theorem proximalSurrogate_le {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : LowerSemicontinuous (fun x ↦ S x y)) (u x : E) :
    proximalSurrogate S ρ u y ≤ S x y + ρ / 2 * ‖x - u‖ ^ 2 :=
  isMinOn_proximalMinimizer hρ hconv hlsc u (mem_univ x)

/-- Upper bound `proximalSurrogate S ρ u y ≤ S u y` at `x = u`. -/
theorem proximalSurrogate_le_self {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : LowerSemicontinuous (fun x ↦ S x y)) (u : E) :
    proximalSurrogate S ρ u y ≤ S u y := by simpa using proximalSurrogate_le hρ hconv hlsc u u

/-- Bridge identifying `PaperLib.Optimization.proximalMinimizer` with `TauCeti.proximalMap`. -/
theorem proximalMinimizer_eq_proximalMap {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : LowerSemicontinuous (fun x ↦ S x y)) (u : E) :
    proximalMinimizer S ρ u y =
      TauCeti.proximalMap (fun x ↦ (S x y : EReal)) (Real.toNNReal ρ⁻¹) u := by
  let τ : ℝ≥0 := Real.toNNReal ρ⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hρ)
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe _)
    hconv.convex_epigraph_coe (lowerSemicontinuous_coe_ereal hlsc) hτ,
    TauCeti.mem_moreauYosidaResolvent_iff]
  refine ⟨edist_ne_top u _, fun z _ ↦ ?_⟩
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal _ (inv_nonneg.2 hρ.le), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff, norm_sub_rev u _, norm_sub_rev u z]
  have hdiv : ∀ a : ℝ, a / (2 * ρ⁻¹) = ρ / 2 * a := fun a ↦ by field_simp
  rw [hdiv, hdiv]; simpa only [proximalSurrogate_def] using proximalSurrogate_le hρ hconv hlsc u z

/-- Bridge identifying `PaperLib.Optimization.proximalSurrogate` with `TauCeti.moreauEnvelope`. -/
theorem proximalSurrogate_eq_moreauEnvelope {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : LowerSemicontinuous (fun x ↦ S x y)) (u : E) :
    proximalSurrogate S ρ u y =
      TauCeti.moreauEnvelope (fun x ↦ (S x y : EReal)) (Real.toNNReal ρ⁻¹) u := by
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div (TauCeti.isProper_coe _)
    hconv.convex_epigraph_coe (lowerSemicontinuous_coe_ereal hlsc)
    (Real.toNNReal_pos.2 (inv_pos.2 hρ)) u,
    ← proximalMinimizer_eq_proximalMap hρ hconv hlsc u, proximalSurrogate_def,
    Real.coe_toNNReal _ (inv_nonneg.2 hρ.le), norm_sub_rev u _]
  simp only [EReal.toReal_coe]; field_simp

/-- **First-order optimality characterization of `proximalMinimizer`**. -/
theorem proximalMinimizer_eq_iff_gradX_add {S : E → F → ℝ} {gX : E → F → E} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hgX : ∀ x, HasGradientAt (fun x' ↦ S x' y) (gX x y) x) (u x : E) :
    proximalMinimizer S ρ u y = x ↔ gX x y + ρ • (x - u) = 0 := by
  have hlsc : LowerSemicontinuous (fun x' ↦ S x' y) :=
    (continuous_iff_continuousAt.2 fun x' ↦ (hgX x').continuousAt).lowerSemicontinuous
  rw [proximalMinimizer_eq_iff_isMinOn hρ hconv hlsc u x]
  have hgrad_obj : ∀ z : E, HasGradientAt (proximalObj S ρ u y) (gX z y + ρ • (z - u)) z :=
    fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.2 <| by
      have hsub : HasFDerivAt (fun x' : E ↦ x' - u) (ContinuousLinearMap.id ℝ E) z :=
        (hasFDerivAt_id z).sub_const u
      have h2 : HasFDerivAt (fun x' : E ↦ ρ / 2 * ‖x' - u‖ ^ 2) (innerSL ℝ (ρ • (z - u))) z := by
        convert hsub.norm_sq.const_mul (ρ / 2) using 1; ext v
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
        ring
      have h12 := (hasGradientAt_iff_hasFDerivAt_innerSL.1 (hgX z)).fun_add h2
      rwa [← map_add (innerSL ℝ)] at h12
  exact isMinOn_iff_gradient_eq_zero_of_convexOn
    ((strongConvexOn_proximalObj hconv).convexOn (fun r ↦ by positivity)) hgrad_obj x

/-- First-order optimality identity `gX (x̃(u, y)) y + ρ • (x̃(u, y) - u) = 0`. -/
theorem gradX_proximalMinimizer_add_eq_zero {S : E → F → ℝ} {gX : E → F → E} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hgX : ∀ x, HasGradientAt (fun x' ↦ S x' y) (gX x y) x) (u : E) :
    gX (proximalMinimizer S ρ u y) y + ρ • (proximalMinimizer S ρ u y - u) = 0 :=
  (proximalMinimizer_eq_iff_gradX_add hρ hconv hgX u _).1 rfl

/-- **Perturbation bound for `proximalMinimizer`**:
`‖x̃(u', y') - x̃(u, y)‖ ≤ ‖u' - u‖ + ρ⁻¹ * ‖gX (x̃(u, y)) y - gX (x̃(u, y)) y'‖`. -/
theorem norm_proximalMinimizer_sub_le {S : E → F → ℝ} {gX : E → F → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hconv : ∀ y, ConvexOn ℝ univ (fun x ↦ S x y))
    (hgX : ∀ y x, HasGradientAt (fun x' ↦ S x' y) (gX x y) x) (u u' : E) (y y' : F) :
    ‖proximalMinimizer S ρ u' y' - proximalMinimizer S ρ u y‖ ≤
      ‖u' - u‖ + ρ⁻¹ * ‖gX (proximalMinimizer S ρ u y) y - gX (proximalMinimizer S ρ u y) y'‖ := by
  set x₀ := proximalMinimizer S ρ u y; set x₁ := proximalMinimizer S ρ u' y'
  by_cases hx : x₁ = x₀
  · rw [hx, sub_self, norm_zero]; positivity
  have hmono : 0 ≤ ⟪gX x₁ y' - gX x₀ y', x₁ - x₀⟫_ℝ :=
    (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun x _ ↦ hgX y' x)).1
      (hconv y') x₀ (mem_univ _) x₁ (mem_univ _)
  have hsub : ρ • (x₁ - x₀) + (gX x₁ y' - gX x₀ y') = ρ • (u' - u) + (gX x₀ y - gX x₀ y') := by
    have hdiff : (gX x₁ y' + ρ • (x₁ - u')) - (gX x₀ y + ρ • (x₀ - u)) = 0 := by
      rw [gradX_proximalMinimizer_add_eq_zero hρ (hconv y') (hgX y') u',
        gradX_proximalMinimizer_add_eq_zero hρ (hconv y) (hgX y) u, sub_self]
    calc ρ • (x₁ - x₀) + (gX x₁ y' - gX x₀ y')
        = ((gX x₁ y' + ρ • (x₁ - u')) - (gX x₀ y + ρ • (x₀ - u))) +
            (ρ • (u' - u) + (gX x₀ y - gX x₀ y')) := by module
      _ = ρ • (u' - u) + (gX x₀ y - gX x₀ y') := by rw [hdiff, zero_add]
  have hinner : ρ * ‖x₁ - x₀‖ ^ 2 ≤ ⟪ρ • (u' - u) + (gX x₀ y - gX x₀ y'), x₁ - x₀⟫_ℝ := by
    rw [← hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith
  have hcs : ⟪ρ • (u' - u) + (gX x₀ y - gX x₀ y'), x₁ - x₀⟫_ℝ ≤
      (ρ * ‖u' - u‖ + ‖gX x₀ y - gX x₀ y'‖) * ‖x₁ - x₀‖ :=
    (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right (norm_add_le _ _)
      (norm_nonneg _)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hρ.le])
  have hlin : ρ * ‖x₁ - x₀‖ ≤ ρ * ‖u' - u‖ + ‖gX x₀ y - gX x₀ y'‖ :=
    le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.2 (sub_ne_zero.2 hx))
  calc ‖x₁ - x₀‖ ≤ (ρ * ‖u' - u‖ + ‖gX x₀ y - gX x₀ y'‖) / ρ := (le_div_iff₀' hρ).2 hlin
    _ = ‖u' - u‖ + ρ⁻¹ * ‖gX x₀ y - gX x₀ y'‖ := by
        rw [add_div, mul_div_cancel_left₀ _ hρ.ne', div_eq_inv_mul]

/-- **Joint continuity of `proximalMinimizer`** at `(u₀, y₀)`. -/
theorem continuousAt_proximalMinimizer [TopologicalSpace F] {S : E → F → ℝ} {gX : E → F → E}
    {ρ : ℝ} (hρ : 0 < ρ) (hconv : ∀ y, ConvexOn ℝ univ (fun x ↦ S x y))
    (hgX : ∀ y x, HasGradientAt (fun x' ↦ S x' y) (gX x y) x) {u₀ : E} {y₀ : F}
    (hgX_cont : ContinuousAt (fun y' ↦ gX (proximalMinimizer S ρ u₀ y₀) y') y₀) :
    ContinuousAt (Function.uncurry (proximalMinimizer S ρ)) (u₀, y₀) := by
  rw [Metric.continuousAt_iff']; intro ε hε; set x₀ := proximalMinimizer S ρ u₀ y₀
  have h1 : ∀ᶠ u' in 𝓝 u₀, ‖u' - u₀‖ < ε / 2 := by
    filter_upwards [Metric.ball_mem_nhds u₀ (half_pos hε)] with u' hu'
    simpa [dist_eq_norm] using Metric.mem_ball.1 hu'
  have h2 : ∀ᶠ y' in 𝓝 y₀, ‖gX x₀ y₀ - gX x₀ y'‖ < ρ * (ε / 2) :=
    (hgX_cont.eventually (Metric.ball_mem_nhds (gX x₀ y₀) (mul_pos hρ (half_pos hε)))).mono
      fun y' hy' ↦ by rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.1 hy'
  have h12 : ∀ᶠ p : E × F in 𝓝 (u₀, y₀),
      ‖p.1 - u₀‖ < ε / 2 ∧ ‖gX x₀ y₀ - gX x₀ p.2‖ < ρ * (ε / 2) := by
    rw [nhds_prod_eq]; exact h1.prod_mk h2
  filter_upwards [h12] with p hp
  have hbound := norm_proximalMinimizer_sub_le hρ hconv hgX u₀ p.1 y₀ p.2
  have hinv : ρ⁻¹ * ‖gX x₀ y₀ - gX x₀ p.2‖ < ε / 2 :=
    (mul_lt_mul_of_pos_left hp.2 (inv_pos.2 hρ)).trans_eq (inv_mul_cancel_left₀ hρ.ne' _)
  change dist (proximalMinimizer S ρ p.1 p.2) x₀ < ε; rw [dist_eq_norm]; linarith [hp.1]

/-- Global joint continuity of `Function.uncurry (proximalMinimizer S ρ)`. -/
theorem continuous_proximalMinimizer [TopologicalSpace F] {S : E → F → ℝ} {gX : E → F → E}
    {ρ : ℝ} (hρ : 0 < ρ) (hconv : ∀ y, ConvexOn ℝ univ (fun x ↦ S x y))
    (hgX : ∀ y x, HasGradientAt (fun x' ↦ S x' y) (gX x y) x)
    (hgX_cont : ∀ x, Continuous (fun y ↦ gX x y)) :
    Continuous (Function.uncurry (proximalMinimizer S ρ)) :=
  continuous_iff_continuousAt.2 fun _ ↦
    continuousAt_proximalMinimizer hρ hconv hgX (hgX_cont _).continuousAt

/-- **Convexity of `proximalSurrogate` in the primal argument `u`**. -/
theorem convexOn_proximalSurrogate_left {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : LowerSemicontinuous (fun x ↦ S x y)) :
    ConvexOn ℝ univ (fun u ↦ proximalSurrogate S ρ u y) := by
  rw [funext fun u ↦ proximalSurrogate_eq_moreauEnvelope hρ hconv hlsc u]
  exact TauCeti.convexOn_moreauEnvelope (TauCeti.isProper_coe (fun x ↦ S x y))
    hconv.convex_epigraph_coe (lowerSemicontinuous_coe_ereal hlsc)
    (Real.toNNReal_pos.2 (inv_pos.2 hρ))

/-- **Concavity of `proximalSurrogate` in the dual argument `y`**. -/
theorem concaveOn_proximalSurrogate_right [AddCommMonoid F] [Module ℝ F] {S : E → F → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hconv : ∀ y, ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : ∀ y, LowerSemicontinuous (fun x ↦ S x y))
    (hconc : ∀ x, ConcaveOn ℝ univ (fun y ↦ S x y)) (u : E) :
    ConcaveOn ℝ univ (fun y ↦ proximalSurrogate S ρ u y) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  set y := a • y₁ + b • y₂; set x := proximalMinimizer S ρ u y
  have h1 := proximalSurrogate_le hρ (hconv y₁) (hlsc y₁) u x
  have h2 := proximalSurrogate_le hρ (hconv y₂) (hlsc y₂) u x
  have hc := (hconc x).2 (mem_univ y₁) (mem_univ y₂) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have hy_val : proximalSurrogate S ρ u y = S x y + ρ / 2 * ‖x - u‖ ^ 2 := rfl
  have hpen : a * (ρ / 2 * ‖x - u‖ ^ 2) + b * (ρ / 2 * ‖x - u‖ ^ 2) = ρ / 2 * ‖x - u‖ ^ 2 := by
    rw [← add_mul, hab, one_mul]
  change a * proximalSurrogate S ρ u y₁ + b * proximalSurrogate S ρ u y₂ ≤ proximalSurrogate S ρ u y
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- **Primal gradient of `proximalSurrogate`**: `∇_u S̃(u, y) = ρ • (u - x̃(u, y))`. -/
theorem hasGradientAt_proximalSurrogate_left {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x y))
    (hlsc : LowerSemicontinuous (fun x ↦ S x y)) (u : E) :
    HasGradientAt (fun u' ↦ proximalSurrogate S ρ u' y)
      (ρ • (u - proximalMinimizer S ρ u y)) u := by
  have hg := TauCeti.hasGradientAt_moreauEnvelope (TauCeti.isProper_coe (fun x ↦ S x y))
    hconv.convex_epigraph_coe (lowerSemicontinuous_coe_ereal hlsc)
    (Real.toNNReal_pos.2 (inv_pos.2 hρ)) u
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hρ.le), inv_inv,
    ← proximalMinimizer_eq_proximalMap hρ hconv hlsc u] at hg
  rwa [funext fun u' ↦ proximalSurrogate_eq_moreauEnvelope hρ hconv hlsc u']

/-- **Dual gradient of `proximalSurrogate`** via Danskin's theorem:
`∇_y S̃(u, y₀) = gY (x̃(u, y₀)) y₀`. -/
theorem hasGradientAt_proximalSurrogate_right
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {S : E → F → ℝ} {gX : E → F → E} {gY : E → F → F} {ρ : ℝ} (hρ : 0 < ρ)
    (hconv : ∀ y, ConvexOn ℝ univ (fun x ↦ S x y))
    (hgX : ∀ y x, HasGradientAt (fun x' ↦ S x' y) (gX x y) x)
    (hgY : ∀ y x, HasGradientAt (fun y' ↦ S x y') (gY x y) y) {u : E} {y₀ : F}
    (hgX_cont : ContinuousAt (fun y' ↦ gX (proximalMinimizer S ρ u y₀) y') y₀)
    (hgY_cont : ContinuousAt (Function.uncurry gY) (proximalMinimizer S ρ u y₀, y₀)) :
    HasGradientAt (fun y' ↦ proximalSurrogate S ρ u y')
      (gY (proximalMinimizer S ρ u y₀) y₀) y₀ := by
  have hx_cont := (continuousAt_proximalMinimizer hρ hconv hgX hgX_cont).comp
    (continuousAt_const.prodMk continuousAt_id)
  have hmin : ∀ᶠ y' in 𝓝 y₀, proximalMinimizer S ρ u y' ∈ (univ : Set E) ∧
      IsMinOn (fun x ↦ S x y' + ρ / 2 * ‖x - u‖ ^ 2) univ (proximalMinimizer S ρ u y') :=
    Eventually.of_forall fun y' ↦ ⟨mem_univ _, isMinOn_proximalMinimizer hρ (hconv y')
      (continuous_iff_continuousAt.2 fun x ↦ (hgX y' x).continuousAt).lowerSemicontinuous u⟩
  have hg : ∀ᶠ y' in 𝓝 y₀, ∀ x ∈ (univ : Set E),
      HasGradientAt (fun y'' ↦ S x y'' + ρ / 2 * ‖x - u‖ ^ 2) (gY x y') y' :=
    Eventually.of_forall fun y' x _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.2
      ((hasGradientAt_iff_hasFDerivAt_innerSL.1 (hgY y' x)).add_const (ρ / 2 * ‖x - u‖ ^ 2))
  exact hasGradientAt_inf_of_isMinOn hmin hx_cont hg
    (Filter.Tendsto.comp hgY_cont (continuous_swap.continuousAt (x := (y₀, _))))

/-- **Fixed-point identity at a saddle point of `S`**: `x̃(uStar, yStar) = uStar` and
`S̃(uStar, yStar) = S uStar yStar`. -/
theorem proximalMinimizer_eq_of_isSaddlePointOn {S : E → F → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {uStar : E} {yStar : F} (hconv : ConvexOn ℝ univ (fun x ↦ S x yStar))
    (hlsc : LowerSemicontinuous (fun x ↦ S x yStar))
    (hsaddle : IsSaddlePointOn univ univ S uStar yStar) :
    proximalMinimizer S ρ uStar yStar = uStar ∧
      proximalSurrogate S ρ uStar yStar = S uStar yStar := by
  have hmin : IsMinOn (proximalObj S ρ uStar yStar) univ uStar := fun x _ ↦ by
    change proximalObj S ρ uStar yStar uStar ≤ proximalObj S ρ uStar yStar x
    rw [proximalObj_self, proximalObj_def]
    linarith [hsaddle x (mem_univ _) yStar (mem_univ _),
      show 0 ≤ ρ / 2 * ‖x - uStar‖ ^ 2 by positivity]
  have heq := (proximalMinimizer_eq_iff_isMinOn hρ hconv hlsc uStar uStar).2 hmin
  exact ⟨heq, by simp [proximalSurrogate_def, heq]⟩

/-- **Saddle-point invariance of `proximalSurrogate`**: `(uStar, yStar)` is a global saddle point
of `proximalSurrogate S ρ` on `univ × univ` iff it is a global saddle point of `S` on
`univ × univ`. -/
theorem isSaddlePointOn_proximalSurrogate_iff
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {S : E → F → ℝ} {gX : E → F → E} {gY : E → F → F} {ρ : ℝ} (hρ : 0 < ρ)
    (hconv : ∀ y, ConvexOn ℝ univ (fun x ↦ S x y))
    (hconc : ∀ x, ConcaveOn ℝ univ (fun y ↦ S x y))
    (hgX : ∀ y x, HasGradientAt (fun x' ↦ S x' y) (gX x y) x)
    (hgY : ∀ y x, HasGradientAt (fun y' ↦ S x y') (gY x y) y)
    (hgX_cont : ∀ x, Continuous (fun y ↦ gX x y))
    (hgY_cont : Continuous (Function.uncurry gY)) (uStar : E) (yStar : F) :
    IsSaddlePointOn univ univ (proximalSurrogate S ρ) uStar yStar ↔
      IsSaddlePointOn univ univ S uStar yStar := by
  have hlsc : ∀ y, LowerSemicontinuous (fun x ↦ S x y) := fun y ↦
    (continuous_iff_continuousAt.2 fun x ↦ (hgX y x).continuousAt).lowerSemicontinuous
  refine ⟨fun hsaddle ↦ ?_, fun hsaddle u _ y _ ↦ ?_⟩
  · set xStar := proximalMinimizer S ρ uStar yStar with hxStar_def
    have hlow := hsaddle xStar (mem_univ _) yStar (mem_univ _)
    have hup := proximalSurrogate_le_self hρ (hconv yStar) (hlsc yStar) xStar
    have hnorm0 : ρ / 2 * ‖xStar - uStar‖ ^ 2 ≤ 0 := by
      rw [proximalSurrogate_def, ← hxStar_def] at hlow; linarith
    have hxeq : xStar = uStar := sub_eq_zero.1 <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      le_antisymm (nonpos_of_mul_nonpos_right hnorm0 (half_pos hρ)) (sq_nonneg _)
    have hval : proximalSurrogate S ρ uStar yStar = S uStar yStar := by
      simp [proximalSurrogate_def, ← hxStar_def, hxeq]
    have hmin_x : ∀ x : E, S uStar yStar ≤ S x yStar := fun x ↦
      (hval ▸ hsaddle x (mem_univ _) yStar (mem_univ _)).trans
        (proximalSurrogate_le_self hρ (hconv yStar) (hlsc yStar) x)
    have hgy_surr : HasGradientAt (fun y' ↦ proximalSurrogate S ρ uStar y')
        (gY uStar yStar) yStar := by
      have h := hasGradientAt_proximalSurrogate_right hρ hconv hgX hgY (u := uStar) (y₀ := yStar)
        (hgX_cont _).continuousAt hgY_cont.continuousAt
      rwa [show proximalMinimizer S ρ uStar yStar = uStar from hxeq] at h
    have hloc_min : IsLocalMin (fun y' ↦ -proximalSurrogate S ρ uStar y') yStar :=
      Eventually.of_forall fun y ↦ neg_le_neg (hsaddle uStar (mem_univ _) y (mem_univ _))
    have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc_min
      (hasGradientAt_iff_hasFDerivAt_innerSL.1 (hasGradientAt_neg_of_hasGradientAt hgy_surr))
    have hgy0 : gY uStar yStar = 0 :=
      neg_eq_zero.1 (innerSL_inj.1 (hf0.trans (map_zero (innerSL ℝ)).symm))
    have hmax_y : ∀ y : F, S uStar y ≤ S uStar yStar := fun y ↦ by
      have hmin_neg : IsMinOn (fun y' ↦ -S uStar y') univ yStar :=
        (isMinOn_iff_gradient_eq_zero_of_convexOn (hconc uStar).neg
          (fun y' ↦ hasGradientAt_neg_of_hasGradientAt (hgY y' uStar)) yStar).2 (by simp [hgy0])
      exact neg_le_neg_iff.1 (isMinOn_iff.1 hmin_neg y (mem_univ y))
    intro x _ y _; exact (hmax_y y).trans (hmin_x x)
  · have h1 := proximalSurrogate_le_self hρ (hconv y) (hlsc y) uStar
    have h2 := hsaddle uStar (mem_univ _) y (mem_univ _)
    have h3 : S uStar yStar ≤ proximalSurrogate S ρ u yStar := by
      rw [proximalSurrogate_def]
      linarith [hsaddle (proximalMinimizer S ρ u yStar) (mem_univ _) yStar (mem_univ _),
        show 0 ≤ ρ / 2 * ‖proximalMinimizer S ρ u yStar - u‖ ^ 2 by positivity]
    exact (h1.trans h2).trans h3
end ProximalSurrogateHilbert

section StronglyMonotoneInversion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Hilbert-space inversion of a strongly monotone continuous linear map** (`0 < m`). -/
@[expose]
noncomputable def continuousLinearEquivOfStronglyMonotone (T : E →L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hT : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ) : E ≃L[ℝ] E :=
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hcoerc : IsCoercive B := ⟨m, hm, fun x ↦ by simpa [B, sq, mul_assoc] using hT x⟩
  let e : E ≃L[ℝ] E := IsCoercive.continuousLinearEquivOfBilin hcoerc
  have he : ∀ x, e x = T x := fun x ↦ ext_inner_right ℝ fun w ↦ by
    simpa only [B, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
      IsCoercive.continuousLinearEquivOfBilin_apply hcoerc x w
  { toLinearEquiv :=
      { toFun := T, map_add' := T.map_add, map_smul' := T.map_smul, invFun := e.symm
        left_inv := fun x ↦ by rw [← he x]; exact e.symm_apply_apply x
        right_inv := fun x ↦ by rw [← he (e.symm x)]; exact e.apply_symm_apply x }
    continuous_toFun := T.continuous, continuous_invFun := e.symm.continuous }

/-- Forward evaluation of `continuousLinearEquivOfStronglyMonotone` agrees with `T`. -/
@[simp, grind =]
theorem continuousLinearEquivOfStronglyMonotone_apply (T : E →L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hT : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ) (x : E) :
    continuousLinearEquivOfStronglyMonotone T hm hT x = T x := rfl

/-- Coercion of `continuousLinearEquivOfStronglyMonotone` to `E →L[ℝ] E` equals `T`. -/
@[simp]
theorem coe_continuousLinearEquivOfStronglyMonotone (T : E →L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hT : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ) :
    (continuousLinearEquivOfStronglyMonotone T hm hT : E →L[ℝ] E) = T := rfl

/-- **Inverse operator norm bound**: `‖(T_equiv.symm : E →L[ℝ] E)‖ ≤ 1 / m`. -/
theorem opNorm_symm_continuousLinearEquivOfStronglyMonotone_le (T : E →L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hT : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ) :
    ‖((continuousLinearEquivOfStronglyMonotone T hm hT).symm : E →L[ℝ] E)‖ ≤ 1 / m := by
  let e := continuousLinearEquivOfStronglyMonotone T hm hT
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set x := e.symm v
  have hTx : T x = v := e.apply_symm_apply v
  by_cases hx : x = 0
  · change ‖x‖ ≤ 1 / m * ‖v‖; rw [hx, norm_zero]; positivity
  · have hle : m * ‖x‖ ^ 2 ≤ ‖v‖ * ‖x‖ := (hT x).trans (hTx ▸ real_inner_le_norm v x)
    have hlin : m * ‖x‖ ≤ ‖v‖ := le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.2 hx)
    change ‖x‖ ≤ 1 / m * ‖v‖; rw [one_div, inv_mul_eq_div]; exact (le_div_iff₀' hm).2 hlin
end StronglyMonotoneInversion

section ImplicitDiffHelpers
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Adding `ρ • id` to a monotone continuous linear operator yields a `ρ`-strongly monotone map. -/
theorem strongMonotone_add_smul_id {A : E →L[ℝ] E} {ρ : ℝ} (hA : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ) (v : E) :
    ρ * ‖v‖ ^ 2 ≤ ⟪(A + ρ • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ := by
  have happ : (A + ρ • ContinuousLinearMap.id ℝ E) v = A v + ρ • v := rfl
  rw [happ, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith [hA v]

private lemma hasFDerivAt_slice_left {gX : E → F → E} {x₀ : E} {y : F} {A : E →L[ℝ] E}
    {B : F →L[ℝ] E} (hgX : HasFDerivAt (Function.uncurry gX) (A.coprod B) (x₀, y)) :
    HasFDerivAt (fun x' ↦ gX x' y) A x₀ := by
  have hlin : (A.coprod B).comp (ContinuousLinearMap.inl ℝ E F) = A := by ext v; simp
  simpa only [Function.comp_def, Function.uncurry, hlin] using
    hgX.comp x₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) x₀ y)

private lemma implicit_rem_eq {gX xTilde : E → F → E} {ρ : ℝ}
    (heq : ∀ u' y', gX (xTilde u' y') y' + ρ • (xTilde u' y' - u') = 0)
    (A : E →L[ℝ] E) (B : F →L[ℝ] E) (u u' : E) (y y' : F) :
    gX (xTilde u' y') y' - gX (xTilde u y) y - (A (xTilde u' y' - xTilde u y) + B (y' - y)) =
      -(A (xTilde u' y' - xTilde u y) + ρ • (xTilde u' y' - xTilde u y)) +
        ρ • (u' - u) - B (y' - y) := by
  have hdiff : (gX (xTilde u' y') y' + ρ • (xTilde u' y' - u')) -
      (gX (xTilde u y) y + ρ • (xTilde u y - u)) = 0 := by rw [heq u' y', heq u y, sub_self]
  calc gX (xTilde u' y') y' - gX (xTilde u y) y - (A (xTilde u' y' - xTilde u y) + B (y' - y))
      = ((gX (xTilde u' y') y' + ρ • (xTilde u' y' - u')) -
          (gX (xTilde u y) y + ρ • (xTilde u y - u))) +
          (-(A (xTilde u' y' - xTilde u y) + ρ • (xTilde u' y' - xTilde u y)) +
            ρ • (u' - u) - B (y' - y)) := by module
    _ = -(A (xTilde u' y' - xTilde u y) + ρ • (xTilde u' y' - xTilde u y)) +
          ρ • (u' - u) - B (y' - y) := by rw [hdiff, zero_add]

private lemma isBigO_implicit_left {gX xTilde : E → F → E} {ρ : ℝ} (hρ : 0 < ρ)
    {u : E} {y : F} {A : E →L[ℝ] E} {B : F →L[ℝ] E}
    (heq : ∀ u' y', gX (xTilde u' y') y' + ρ • (xTilde u' y' - u') = 0)
    (hcont : ContinuousAt (fun u' ↦ xTilde u' y) u)
    (hgX : HasFDerivAt (Function.uncurry gX) (A.coprod B) (xTilde u y, y))
    (hA : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ) :
    (fun u' ↦ xTilde u' y - xTilde u y) =O[𝓝 u] (fun u' ↦ u' - u) := by
  have hev := (Asymptotics.isLittleO_iff.1 ((hasFDerivAt_iff_isLittleO.1
    (hasFDerivAt_slice_left hgX)).comp_tendsto hcont)) (half_pos hρ)
  refine Asymptotics.isBigO_iff.2 ⟨2, hev.mono fun u' hu' ↦ ?_⟩
  set dx := xTilde u' y - xTilde u y
  have hrel : A dx + ρ • dx = ρ • (u' - u) - (gX (xTilde u' y) y - gX (xTilde u y) y - A dx) := by
    have h0 := implicit_rem_eq heq A B u u' y y
    simp only [sub_self, map_zero, add_zero, sub_zero] at h0
    dsimp only [dx]; rw [h0]; module
  have hinner : ρ * ‖dx‖ ^ 2 ≤
      ⟪ρ • (u' - u) - (gX (xTilde u' y) y - gX (xTilde u y) y - A dx), dx⟫_ℝ := by
    rw [← hrel, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith [hA dx]
  have hcs : ⟪ρ • (u' - u) - (gX (xTilde u' y) y - gX (xTilde u y) y - A dx), dx⟫_ℝ ≤
      (ρ * ‖u' - u‖ + ρ / 2 * ‖dx‖) * ‖dx‖ :=
    (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
      (norm_nonneg _)).trans <| mul_le_mul_of_nonneg_right (by
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
        exact add_le_add_right (by simpa [Function.comp_def, dx] using hu') _) (norm_nonneg _)
  by_cases hdx : dx = 0
  · rw [hdx, norm_zero]; positivity
  · have hlin : ρ * ‖dx‖ ≤ ρ * ‖u' - u‖ + ρ / 2 * ‖dx‖ :=
      le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.2 hdx)
    nlinarith

private lemma isBigO_implicit_right {gX xTilde : E → F → E} {ρ : ℝ} (hρ : 0 < ρ)
    {u : E} {y : F} {A : E →L[ℝ] E} {B : F →L[ℝ] E}
    (heq : ∀ u' y', gX (xTilde u' y') y' + ρ • (xTilde u' y' - u') = 0)
    (hcont : ContinuousAt (fun y' ↦ xTilde u y') y)
    (hgX : HasFDerivAt (Function.uncurry gX) (A.coprod B) (xTilde u y, y))
    (hA : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ) :
    (fun y' ↦ xTilde u y' - xTilde u y) =O[𝓝 y] (fun y' ↦ y' - y) := by
  have hev := (Asymptotics.isLittleO_iff.1 ((hasFDerivAt_iff_isLittleO.1 hgX).comp_tendsto
    (hcont.prodMk continuousAt_id))) (half_pos hρ)
  refine Asymptotics.isBigO_iff.2 ⟨2 * (‖B‖ + ρ / 2) / ρ, hev.mono fun y' hy' ↦ ?_⟩
  set dx := xTilde u y' - xTilde u y; set dy := y' - y
  have hrel : A dx + ρ • dx =
      -(B dy) - (gX (xTilde u y') y' - gX (xTilde u y) y - (A dx + B dy)) := by
    have h0 := implicit_rem_eq heq A B u u y y'
    simp only [sub_self, smul_zero, add_zero] at h0
    dsimp only [dx, dy]; rw [h0]; module
  have hinner : ρ * ‖dx‖ ^ 2 ≤
      ⟪-(B dy) - (gX (xTilde u y') y' - gX (xTilde u y) y - (A dx + B dy)), dx⟫_ℝ := by
    rw [← hrel, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith [hA dx]
  have hrem : ‖gX (xTilde u y') y' - gX (xTilde u y) y - (A dx + B dy)‖ ≤
      ρ / 2 * (‖dx‖ + ‖dy‖) := by
    have hy'' : ‖gX (xTilde u y') y' - gX (xTilde u y) y - (A dx + B dy)‖ ≤
        ρ / 2 * ‖(xTilde u y', y') - (xTilde u y, y)‖ := by
      simpa [Function.comp_def, Function.uncurry, ContinuousLinearMap.coprod_apply, dx, dy]
        using hy'
    have hmax : ‖(xTilde u y', y') - (xTilde u y, y)‖ ≤ ‖dx‖ + ‖dy‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg dy))
        (le_add_of_nonneg_left (norm_nonneg dx))
    exact hy''.trans (mul_le_mul_of_nonneg_left hmax (half_pos hρ).le)
  have hcs : ⟪-(B dy) - (gX (xTilde u y') y' - gX (xTilde u y) y - (A dx + B dy)), dx⟫_ℝ ≤
      (‖B‖ * ‖dy‖ + ρ / 2 * (‖dx‖ + ‖dy‖)) * ‖dx‖ :=
    (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
      (norm_nonneg _)).trans <| mul_le_mul_of_nonneg_right
      (add_le_add ((norm_neg _).trans_le (B.le_opNorm dy)) hrem) (norm_nonneg _)
  by_cases hdx : dx = 0
  · rw [hdx, norm_zero]; positivity
  · have hlin : ρ * ‖dx‖ ≤ ‖B‖ * ‖dy‖ + ρ / 2 * (‖dx‖ + ‖dy‖) :=
      le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.2 hdx)
    rw [show 2 * (‖B‖ + ρ / 2) / ρ * ‖dy‖ = ((‖B‖ + ρ / 2) * ‖dy‖) / (ρ / 2) by field_simp]
    exact (le_div_iff₀ (half_pos hρ)).2 (by linarith)
end ImplicitDiffHelpers

section ImplicitDifferentiation
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Implicit Fréchet differentiation of `x̃` with respect to `u`**:
`HasFDerivAt (fun u' ↦ xTilde u' y) (ρ • (M.symm : E →L[ℝ] E)) u`. -/
theorem hasFDerivAt_proximalMinimizer_left {gX xTilde : E → F → E} {ρ : ℝ}
    (hρ : 0 < ρ) {u : E} {y : F} {A : E →L[ℝ] E} {B : F →L[ℝ] E}
    (heq : ∀ u' y', gX (xTilde u' y') y' + ρ • (xTilde u' y' - u') = 0)
    (hcont : ContinuousAt (fun u' ↦ xTilde u' y) u)
    (hgX : HasFDerivAt (Function.uncurry gX) (A.coprod B) (xTilde u y, y))
    (hA : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ) :
    HasFDerivAt (fun u' ↦ xTilde u' y)
      (ρ • ((continuousLinearEquivOfStronglyMonotone (A + ρ • ContinuousLinearMap.id ℝ E) hρ
        (strongMonotone_add_smul_id hA)).symm : E →L[ℝ] E)) u := by
  let M := continuousLinearEquivOfStronglyMonotone (A + ρ • ContinuousLinearMap.id ℝ E) hρ
    (strongMonotone_add_smul_id hA)
  have ho_comp := ((hasFDerivAt_iff_isLittleO.1 (hasFDerivAt_slice_left hgX)).comp_tendsto
    hcont).trans_isBigO (isBigO_implicit_left hρ heq hcont hgX hA)
  have ho_M := ((-(M.symm : E →L[ℝ] E)).isBigO_comp _ _).trans_isLittleO ho_comp
  rw [hasFDerivAt_iff_isLittleO]
  refine ho_M.congr' (Eventually.of_forall fun u' ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Function.comp_def]
  have h0 := implicit_rem_eq heq A B u u' y y
  simp only [sub_self, map_zero, add_zero, sub_zero] at h0
  have hM_app : M (xTilde u' y - xTilde u y) =
      A (xTilde u' y - xTilde u y) + ρ • (xTilde u' y - xTilde u y) := rfl
  rw [h0, ← hM_app]
  simp only [FunLike.coe_neg, FunLike.coe_smul, Pi.neg_apply, Pi.smul_apply, map_add,
    map_neg, map_smul, ContinuousLinearEquiv.coe_coe, M.symm_apply_apply]; module

/-- **Implicit Fréchet differentiation of `x̃` with respect to `y`**:
`HasFDerivAt (fun y' ↦ xTilde u y') (-((M.symm : E →L[ℝ] E).comp B)) y`. -/
theorem hasFDerivAt_proximalMinimizer_right {gX xTilde : E → F → E} {ρ : ℝ}
    (hρ : 0 < ρ) {u : E} {y : F} {A : E →L[ℝ] E} {B : F →L[ℝ] E}
    (heq : ∀ u' y', gX (xTilde u' y') y' + ρ • (xTilde u' y' - u') = 0)
    (hcont : ContinuousAt (fun y' ↦ xTilde u y') y)
    (hgX : HasFDerivAt (Function.uncurry gX) (A.coprod B) (xTilde u y, y))
    (hA : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ) :
    HasFDerivAt (fun y' ↦ xTilde u y')
      (-(((continuousLinearEquivOfStronglyMonotone (A + ρ • ContinuousLinearMap.id ℝ E) hρ
        (strongMonotone_add_smul_id hA)).symm : E →L[ℝ] E).comp B)) y := by
  let M := continuousLinearEquivOfStronglyMonotone (A + ρ • ContinuousLinearMap.id ℝ E) hρ
    (strongMonotone_add_smul_id hA)
  have hO_pair : (fun y' : F ↦ (xTilde u y', y') - (xTilde u y, y)) =O[𝓝 y] (fun y' ↦ y' - y) :=
    (isBigO_implicit_right hρ heq hcont hgX hA).prod_left (Asymptotics.isBigO_refl _ _)
  have ho_comp := ((hasFDerivAt_iff_isLittleO.1 hgX).comp_tendsto
    (hcont.prodMk continuousAt_id)).trans_isBigO hO_pair
  have ho_M := ((-(M.symm : E →L[ℝ] E)).isBigO_comp _ _).trans_isLittleO ho_comp
  rw [hasFDerivAt_iff_isLittleO]
  refine ho_M.congr' (Eventually.of_forall fun y' ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Function.comp_def, Function.uncurry, id]
  have h0 := implicit_rem_eq heq A B u u y y'
  simp only [sub_self, smul_zero, add_zero] at h0
  have hM_app : M (xTilde u y' - xTilde u y) =
      A (xTilde u y' - xTilde u y) + ρ • (xTilde u y' - xTilde u y) := rfl
  have hcop : (A.coprod B) ((xTilde u y', y') - (xTilde u y, y)) =
      A (xTilde u y' - xTilde u y) + B (y' - y) := rfl
  rw [hcop, h0, ← hM_app]
  simp only [FunLike.coe_neg, ContinuousLinearMap.comp_apply, Pi.neg_apply, map_sub,
    map_neg, ContinuousLinearEquiv.coe_coe, M.symm_apply_apply]; module
end ImplicitDifferentiation

section ConcreteWitness
/-- Concrete nontrivial witness on `ℝ × ℝ`: for `S(x, y) = x ^ 2 / 2 + x * y - y ^ 2 / 2` and
`ρ = 1`, verifies `proximalMinimizer`, `proximalSurrogate`, and both partial gradients. -/
private theorem quadraticSaddle_proximal_witness (u y : ℝ) :
    let S : ℝ → ℝ → ℝ := fun x y' ↦ x ^ 2 / 2 + x * y' - y' ^ 2 / 2
    proximalMinimizer S 1 u y = (u - y) / 2 ∧
      proximalSurrogate S 1 u y = (u ^ 2 + 2 * u * y - 3 * y ^ 2) / 4 ∧
      HasGradientAt (fun u' ↦ proximalSurrogate S 1 u' y) ((u + y) / 2) u ∧
      HasGradientAt (fun y' ↦ proximalSurrogate S 1 u y') ((u - 3 * y) / 2) y := by
  intro S
  have hderivX : ∀ y' x : ℝ, HasDerivAt (fun x' ↦ S x' y') (x + y') x := fun y' x ↦ by
    simpa [S] using (((hasDerivAt_pow 2 x).div_const (2 : ℝ)).fun_add
      ((hasDerivAt_id x).mul_const y')).sub_const (y' ^ 2 / 2)
  have hconv : ∀ y' : ℝ, ConvexOn ℝ univ (fun x ↦ S x y') := fun y' ↦
    (strongConvexOn_of_deriv2_ge convex_univ (m := 1) (fun x _ ↦ hderivX y' x)
      (fun x _ ↦ by simpa using (hasDerivAt_id x).add_const y') (fun _ _ ↦ le_rfl)).convexOn
      (fun r ↦ by positivity)
  have hgX : ∀ y' x : ℝ, HasGradientAt (fun x' ↦ S x' y') (x + y') x := fun y' x ↦
    (hderivX y' x).hasGradientAt'
  have hgY : ∀ y' x : ℝ, HasGradientAt (fun y'' ↦ S x y'') (x - y') y' := fun y' x ↦
    (((((hasDerivAt_id y').const_mul x).const_add (x ^ 2 / 2)).fun_sub
      ((hasDerivAt_pow 2 y').div_const (2 : ℝ))).congr_deriv (by ring)).hasGradientAt'
  have hlsc : ∀ y' : ℝ, LowerSemicontinuous (fun x ↦ S x y') := fun y' ↦
    (continuous_iff_continuousAt.2 fun x ↦ (hgX y' x).continuousAt).lowerSemicontinuous
  have hxmin : ∀ u' y' : ℝ, proximalMinimizer S 1 u' y' = (u' - y') / 2 := fun u' y' ↦ by
    rw [proximalMinimizer_eq_iff_gradX_add zero_lt_one (hconv y') (hgX y') u']
    simp only [one_smul]; ring
  have hsurr : proximalSurrogate S 1 u y = (u ^ 2 + 2 * u * y - 3 * y ^ 2) / 4 := by
    rw [proximalSurrogate_def, hxmin u y, Real.norm_eq_abs, sq_abs]; dsimp only [S]; ring
  have hgu : HasGradientAt (fun u' ↦ proximalSurrogate S 1 u' y) ((u + y) / 2) u := by
    have h := hasGradientAt_proximalSurrogate_left zero_lt_one (hconv y) (hlsc y) u
    rw [hxmin u y] at h; convert h using 1; simp only [one_smul]; ring
  have hgy : HasGradientAt (fun y' ↦ proximalSurrogate S 1 u y') ((u - 3 * y) / 2) y := by
    have h := hasGradientAt_proximalSurrogate_right zero_lt_one hconv hgX hgY
      (u := u) (y₀ := y) (by fun_prop) (by fun_prop)
    rw [hxmin u y] at h; convert h using 1; ring
  exact ⟨hxmin u y, hsurr, hgu, hgy⟩
end ConcreteWitness

end PaperLib.Optimization
