module

public import PaperLib.Analysis.PDE.BacksteppingKernel.Existence
public import PaperLib.Analysis.PDE.BacksteppingKernel.Stabilization
public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# $C^1$ Kernel Regularity and Goursat PDE for the Backstepping Kernel

Joint $C^1$ regularity and Goursat PDE for the 1D normalized hyperbolic backstepping kernel
$k(\sigma, y)$ on $\mathcal{T} = \{(\sigma, y) : 0 \le y \le \sigma \le 1\}$.

## Main declarations

* `BacksteppingKernel.backsteppingTriangleRetract`,
  `BacksteppingKernel.mapsTo_backsteppingTriangleRetract`,
  `BacksteppingKernel.backsteppingTriangleRetract_of_mem`,
  `BacksteppingKernel.backsteppingCharKernel_zero_fst`,
  `BacksteppingKernel.backsteppingKernel_diag`,
  `BacksteppingKernel.hasDerivWithinAt_backsteppingKernel_diag`,
  `BacksteppingKernel.contDiffOn_backsteppingCharKernel`,
  `BacksteppingKernel.contDiffOn_backsteppingKernel`,
  `BacksteppingKernel.backsteppingKernel_goursat_pde`.

## References

* Mohamed Camil Belhadjoudja, *Backstepping Control of First-Order Hyperbolic Equations in
  Arbitrary Dimensions with Non-Trapping Characteristics*, arXiv:2605.25217 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace BacksteppingKernel

open Filter MeasureTheory Set Topology
open scoped Interval NNReal

/-! ### 1. Retractions, Fubini Helpers, and 2D $C^1$ Partial-Derivative Bridges -/

section AnalyticHelpers

private def retractCharSimplex (q : ℝ × ℝ) : ℝ × ℝ :=
  let a := max 0 q.1; let b := max 0 q.2; let s := max 1 (a + b); (a / s, b / s)

private lemma continuous_retractCharSimplex : Continuous retractCharSimplex := by
  unfold retractCharSimplex
  have hden : ∀ q : ℝ × ℝ, max 1 (max 0 q.1 + max 0 q.2) ≠ 0 :=
    fun _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine Continuous.prodMk ?_ ?_ <;> exact Continuous.div (by fun_prop) (by fun_prop) hden

private lemma retractCharSimplex_mem (q : ℝ × ℝ) :
    retractCharSimplex q ∈ backsteppingCharSimplex := by
  simp only [retractCharSimplex, mem_backsteppingCharSimplex]
  have hs : 0 < max 1 (max 0 q.1 + max 0 q.2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨div_nonneg (le_max_left _ _) hs.le, div_nonneg (le_max_left _ _) hs.le, ?_⟩
  rw [← add_div]; exact div_le_one_of_le₀ (le_max_right _ _) hs.le

private lemma retractCharSimplex_of_mem {q : ℝ × ℝ} (hq : q ∈ backsteppingCharSimplex) :
    retractCharSimplex q = q := by
  simp only [mem_backsteppingCharSimplex] at hq
  simp only [retractCharSimplex, max_eq_right hq.1, max_eq_right hq.2.1, max_eq_left hq.2.2,
    div_one]

/-- Continuous retraction of $\mathbb{R}^2$ onto the closed triangular domain
$\mathcal{T} = \{(\sigma, y) : 0 \le y \le \sigma \le 1\}$. -/
@[expose] def backsteppingTriangleRetract (p : ℝ × ℝ) : ℝ × ℝ :=
  let q := backsteppingTriangleToChar p
  let a := max 0 q.1; let b := max 0 q.2; let s := max 1 (a + b)
  backsteppingCharToTriangle (a / s, b / s)

/-- Definitional equation for `backsteppingTriangleRetract`. -/
theorem backsteppingTriangleRetract_def :
    backsteppingTriangleRetract = fun p ↦
      let q := backsteppingTriangleToChar p
      let a := max 0 q.1; let b := max 0 q.2; let s := max 1 (a + b)
      backsteppingCharToTriangle (a / s, b / s) := rfl

private lemma backsteppingTriangleRetract_eq_retractCharSimplex (p : ℝ × ℝ) :
    backsteppingTriangleRetract p =
      backsteppingCharToTriangle (retractCharSimplex (backsteppingTriangleToChar p)) := rfl

/-- `backsteppingTriangleRetract` maps every point of $\mathbb{R}^2$ into `backsteppingTriangle`. -/
theorem mapsTo_backsteppingTriangleRetract :
    MapsTo backsteppingTriangleRetract univ backsteppingTriangle := fun _ _ ↦
  mapsTo_backsteppingCharToTriangle (retractCharSimplex_mem _)

/-- `backsteppingTriangleRetract` fixes every point of `backsteppingTriangle`. -/
theorem backsteppingTriangleRetract_of_mem {p : ℝ × ℝ} (hp : p ∈ backsteppingTriangle) :
    backsteppingTriangleRetract p = p := by
  simp only [backsteppingTriangleRetract_eq_retractCharSimplex,
    retractCharSimplex_of_mem (mapsTo_backsteppingTriangleToChar hp),
    backsteppingCharToTriangle_backsteppingTriangleToChar]

private lemma continuous_backsteppingTriangleRetract : Continuous backsteppingTriangleRetract :=
  continuous_backsteppingCharToTriangle.comp
    (continuous_retractCharSimplex.comp continuous_backsteppingTriangleToChar)

private def extTri (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f (backsteppingTriangleRetract p)

private def extSimp (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := u (retractCharSimplex q)

private def extIcc01 (g : ℝ → ℝ) (x : ℝ) : ℝ := g (projIcc 0 1 zero_le_one x)

private lemma extTri_of_mem {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ backsteppingTriangle) :
    extTri f p = f p := by simp [extTri, backsteppingTriangleRetract_of_mem hp]

private lemma extSimp_of_mem {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∈ backsteppingCharSimplex) :
    extSimp u q = u q := by simp [extSimp, retractCharSimplex_of_mem hq]

private lemma extIcc01_of_mem {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    extIcc01 g x = g x := by simp [extIcc01, projIcc_of_mem zero_le_one hx]

private lemma continuous_extTri {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f backsteppingTriangle) :
    Continuous (extTri f) :=
  hf.comp_continuous continuous_backsteppingTriangleRetract fun p ↦
    mapsTo_backsteppingTriangleRetract (mem_univ p)

private lemma continuous_extSimp {u : ℝ × ℝ → ℝ} (hu : ContinuousOn u backsteppingCharSimplex) :
    Continuous (extSimp u) :=
  hu.comp_continuous continuous_retractCharSimplex retractCharSimplex_mem

private lemma continuous_extIcc01 {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Continuous (extIcc01 g) :=
  hg.comp_continuous (continuous_subtypeVal.comp (continuous_projIcc (h := zero_le_one)))
    fun x ↦ (projIcc 0 1 zero_le_one x).property

private lemma continuous_parametric_intervalIntegral_both {X : Type*} [TopologicalSpace X]
    {a b : X → ℝ} {Ψ : X → ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hΨ : Continuous Ψ.uncurry) :
    Continuous fun x ↦ ∫ ξ in a x..b x, Ψ x ξ := by
  have hA := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := (0 : ℝ)) (μ := volume) hΨ hb
  have hB := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := (0 : ℝ)) (μ := volume) hΨ ha
  have heq : (fun x ↦ ∫ ξ in a x..b x, Ψ x ξ) =
      fun x ↦ (∫ ξ in (0 : ℝ)..b x, Ψ x ξ) - ∫ ξ in (0 : ℝ)..a x, Ψ x ξ := by
    ext x
    have hc : Continuous (Ψ x) := hΨ.comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (a x)) (hc.intervalIntegrable (a x) (b x)), add_sub_cancel_left]
  exact heq ▸ hA.sub hB

private lemma intervalIntegral_tri_swap {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, ∫ y in a..x, g x y) = ∫ y in a..b, ∫ x in y..b, g x y := by
  classical
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hbase : IntegrableOn (Function.uncurry g) (uIoc a b ×ˢ uIoc a b) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  let H : ℝ → ℝ → ℝ := fun x y ↦ if y ≤ x then g x y else 0
  have hHeq : H.uncurry = S.indicator (Function.uncurry g) := by
    ext ⟨x, y⟩; simp [H, S, Set.indicator_apply]
  have hswap := intervalIntegral_intervalIntegral_swap
    (hHeq ▸ hbase.indicator (isClosed_le continuous_snd continuous_fst).measurableSet)
  have hL : (∫ x in a..b, ∫ y in a..b, H x y) = ∫ x in a..b, ∫ y in a..x, g x y :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ by
      rw [uIoc_of_le hab] at hx
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hx.1.le,
        ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hx.2),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun y hy ↦ ?_)
      by_cases hyx : y ≤ x <;> simp [H, hyx, hy.1])
  have hR : (∫ y in a..b, ∫ x in a..b, H x y) = ∫ y in a..b, ∫ x in y..b, g x y :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ by
      rw [uIoc_of_le hab] at hy
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hy.2,
        ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hy.1.le),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_iff.2 (show volume {x : ℝ | ¬ x ≠ y} = 0 by simp)] with x hne hx
      by_cases hyx : y ≤ x
      · simp [H, hyx, lt_of_le_of_ne hyx (Ne.symm hne), hx.2]
      · simp [H, hyx, not_lt.mpr (le_of_not_ge hyx)])
  rw [← hL, ← hR, hswap]

private lemma hasDerivWithinAt_integral_const_limits {F Ft : ℝ → ℝ → ℝ}
    {A B t₁ t₂ a b t₀ : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t)
    (ha : a ∈ Icc A B) (hb : b ∈ Icc A B) (ht₀ : t₀ ∈ Icc t₁ t₂) :
    HasDerivWithinAt (fun t ↦ ∫ x in a..b, F x t) (∫ x in a..b, Ft x t₀) (Icc t₁ t₂) t₀ := by
  simpa using intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hF hFt hderiv ha ht₀
    (Eventually.of_forall fun _ ↦ hb) (hasDerivWithinAt_const t₀ (Icc t₁ t₂) b)

private lemma integral_sub_eq_of_hasDerivWithinAt_Icc {a b : ℝ}
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) :
    f x - f x₀ = ∫ t in x₀..x, g t := by
  have hle : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → f v - f u = ∫ t in u..v, g t :=
    fun {u v} hau huv hvb ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
        (hf.mono (Icc_subset_Icc hau hvb))
        (fun t ht ↦ (hderiv t ⟨hau.trans ht.1.le, le_trans ht.2.le hvb⟩).hasDerivAt
          (Icc_mem_nhds (hau.trans_lt ht.1) (lt_of_lt_of_le ht.2 hvb)))
        ((hg.mono (uIcc_of_le huv ▸ Icc_subset_Icc hau hvb)).intervalIntegrable)).symm
  rcases le_total x₀ x with h | h
  · exact hle hx₀.1 h hx.2
  · rw [intervalIntegral.integral_symm, ← hle hx.1 h hx₀.2]; ring

private lemma uniqueDiffOn_backsteppingTriangle : UniqueDiffOn ℝ backsteppingTriangle := by
  refine uniqueDiffOn_convex (fun x hx y hy a b ha hb hab ↦ ?_) ⟨((1 / 2 : ℝ), (1 / 4 : ℝ)),
    mem_interior.mpr ⟨{p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1},
      fun p hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩,
      (isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_snd continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)),
      by norm_num⟩⟩
  simp only [mem_backsteppingTriangle, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩

private lemma hasFDerivWithinAt_of_corner_segments {S : Set (ℝ × ℝ)} (hS_comp : IsCompact S)
    {f fx fy : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f S) (hfx_cont : ContinuousOn fx S) (hfy_cont : ContinuousOn fy S)
    (hfx : ∀ u v y : ℝ, (∀ r ∈ uIcc u v, (r, y) ∈ S) →
      ∀ x ∈ uIcc u v, HasDerivWithinAt (fun r ↦ f (r, y)) (fx (x, y)) (uIcc u v) x)
    (hfy : ∀ x u v : ℝ, (∀ s ∈ uIcc u v, (x, s) ∈ S) →
      ∀ y ∈ uIcc u v, HasDerivWithinAt (fun s ↦ f (x, s)) (fy (x, y)) (uIcc u v) y)
    (hcorner : ∀ p₀ ∈ S, ∀ p ∈ S,
      ((∀ r ∈ uIcc p₀.1 p.1, (r, p₀.2) ∈ S) ∧ (∀ s ∈ uIcc p₀.2 p.2, (p.1, s) ∈ S)) ∨
      ((∀ s ∈ uIcc p₀.2 p.2, (p₀.1, s) ∈ S) ∧ (∀ r ∈ uIcc p₀.1 p.1, (r, p.2) ∈ S)))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ S) :
    HasFDerivWithinAt f
      (fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) S p₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hx_close⟩ := Metric.uniformContinuousOn_iff.mp
    (hS_comp.uniformContinuousOn_of_continuous hfx_cont) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hy_close⟩ := Metric.uniformContinuousOn_iff.mp
    (hS_comp.uniformContinuousOn_of_continuous hfy_cont) (ε / 2) (half_pos hε)
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds p₀ (lt_min hδ₁ hδ₂))] with p hp hdist
  rw [Metric.mem_ball] at hdist
  have hseg : ∀ {g g' : ℝ → ℝ} {g'₀ u v : ℝ},
      ContinuousOn g (uIcc u v) → ContinuousOn g' (uIcc u v) →
      (∀ t ∈ uIcc u v, HasDerivWithinAt g (g' t) (uIcc u v) t) →
      (∀ t ∈ uIcc u v, |g' t - g'₀| ≤ ε / 2) →
      |g v - g u - g'₀ * (v - u)| ≤ (ε / 2) * |v - u| := by
    intro g g' g'₀ u v hg hg' hgd hbd
    have hftc := integral_sub_eq_of_hasDerivWithinAt_Icc hg hg' hgd left_mem_uIcc right_mem_uIcc
    have heq : g v - g u - g'₀ * (v - u) = ∫ t in u..v, (g' t - g'₀) := by
      rw [hftc, intervalIntegral.integral_sub hg'.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [heq, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      by rw [Real.norm_eq_abs]; exact hbd t (uIoc_subset_uIcc ht)
  have huIcc_ball : ∀ {a b c : ℝ}, |a - c| < b → ∀ t ∈ uIcc a c, |t - c| < b := fun ha t ht ↦ by
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at ha ⊢ <;> constructor <;> linarith
  have h1_le : |p.1 - p₀.1| ≤ ‖p - p₀‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (p - p₀)
  have h2_le : |p.2 - p₀.2| ≤ ‖p - p₀‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (p - p₀)
  have hlin : (fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p - p₀) =
      fx p₀ * (p.1 - p₀.1) + fy p₀ * (p.2 - p₀.2) := by simp [smul_eq_mul]
  rw [Real.norm_eq_abs, hlin]
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hdist
  have hhor : ∀ {y : ℝ}, |y - p₀.2| < δ₁ → (∀ r ∈ uIcc p₀.1 p.1, (r, y) ∈ S) →
      |f (p.1, y) - f (p₀.1, y) - fx p₀ * (p.1 - p₀.1)| ≤ (ε / 2) * |p.1 - p₀.1| :=
    fun {y} hy hsub ↦ hseg (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) hsub)
      (hfx_cont.comp (continuousOn_id.prodMk continuousOn_const) hsub)
      (hfx p₀.1 p.1 y hsub) fun r hr ↦ by
        rw [← Real.dist_eq]; refine (hx_close (r, y) (hsub r hr) p₀ hp₀ ?_).le
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨huIcc_ball hdist.1.1 r (Set.uIcc_comm (a := p₀.1) (b := p.1) ▸ hr), hy⟩
  have hver : ∀ {x : ℝ}, |x - p₀.1| < δ₂ → (∀ s ∈ uIcc p₀.2 p.2, (x, s) ∈ S) →
      |f (x, p.2) - f (x, p₀.2) - fy p₀ * (p.2 - p₀.2)| ≤ (ε / 2) * |p.2 - p₀.2| :=
    fun {x} hx hsub ↦ hseg (hf_cont.comp (continuousOn_const.prodMk continuousOn_id) hsub)
      (hfy_cont.comp (continuousOn_const.prodMk continuousOn_id) hsub)
      (hfy x p₀.2 p.2 hsub) fun s hs ↦ by
        rw [← Real.dist_eq]; refine (hy_close (x, s) (hsub s hs) p₀ hp₀ ?_).le
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨hx, huIcc_ball hdist.2.2 s (Set.uIcc_comm (a := p₀.2) (b := p.2) ▸ hs)⟩
  have hcomb : ∀ {m : ℝ × ℝ},
      |f m - f p₀ - (fx p₀ * (m.1 - p₀.1) + fy p₀ * (m.2 - p₀.2))| ≤
        (ε / 2) * (|m.1 - p₀.1| + |m.2 - p₀.2|) →
      |f p - f m - (fx p₀ * (p.1 - m.1) + fy p₀ * (p.2 - m.2))| ≤
        (ε / 2) * (|p.1 - m.1| + |p.2 - m.2|) →
      |p.1 - m.1| + |m.1 - p₀.1| = |p.1 - p₀.1| →
      |p.2 - m.2| + |m.2 - p₀.2| = |p.2 - p₀.2| →
      |f p - f p₀ - (fx p₀ * (p.1 - p₀.1) + fy p₀ * (p.2 - p₀.2))| ≤ ε * ‖p - p₀‖ := by
    intro m hm1 hm2 hx_add hy_add
    calc |f p - f p₀ - (fx p₀ * (p.1 - p₀.1) + fy p₀ * (p.2 - p₀.2))|
        ≤ |f m - f p₀ - (fx p₀ * (m.1 - p₀.1) + fy p₀ * (m.2 - p₀.2))| +
            |f p - f m - (fx p₀ * (p.1 - m.1) + fy p₀ * (p.2 - m.2))| :=
          le_of_eq_of_le (by ring_nf) (abs_add_le _ _)
      _ ≤ (ε / 2) * ((|p.1 - m.1| + |m.1 - p₀.1|) + (|p.2 - m.2| + |m.2 - p₀.2|)) := by
          linarith [add_le_add hm1 hm2]
      _ ≤ ε * ‖p - p₀‖ := by rw [hx_add, hy_add]; nlinarith [h1_le, h2_le]
  rcases hcorner p₀ hp₀ p hp with ⟨hx_sub, hy_sub⟩ | ⟨hy_sub, hx_sub⟩
  · exact hcomb (m := (p.1, p₀.2))
      (by simpa using hhor (by simpa [Real.dist_eq] using hδ₁) hx_sub)
      (by simpa using hver (by simpa [Real.dist_eq] using hdist.1.2) hy_sub) (by simp) (by simp)
  · exact hcomb (m := (p₀.1, p.2))
      (by simpa using hver (by simpa [Real.dist_eq] using hδ₂) hy_sub)
      (by simpa using hhor (by simpa [Real.dist_eq] using hdist.2.1) hx_sub) (by simp) (by simp)

private lemma contDiffOn_of_hasFDerivWithinAt_grad {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {f fx fy : ℝ × ℝ → ℝ} (hfx_cont : ContinuousOn fx S) (hfy_cont : ContinuousOn fy S)
    (hfd : ∀ p ∈ S, HasFDerivWithinAt f
      (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p • ContinuousLinearMap.snd ℝ ℝ ℝ) S p) :
    ContDiffOn ℝ 1 f S :=
  contDiffOn_succ_of_fderivWithin (fun p hp ↦ (hfd p hp).differentiableWithinAt) (by simp)
    (contDiffOn_zero.mpr (((hfx_cont.smul continuousOn_const).add
      (hfy_cont.smul continuousOn_const)).congr fun p hp ↦ (hfd p hp).fderivWithin (hS p hp)))

private lemma contDiffOn_backsteppingTriangle_of_partial_derivs {f fσ fy : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f backsteppingTriangle)
    (hfσ_cont : ContinuousOn fσ backsteppingTriangle)
    (hfy_cont : ContinuousOn fy backsteppingTriangle)
    (hfσ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc y 1,
      HasDerivWithinAt (fun σ' ↦ f (σ', y)) (fσ (σ, y)) (Icc y 1) σ)
    (hfy : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc 0 σ,
      HasDerivWithinAt (fun y' ↦ f (σ, y')) (fy (σ, y)) (Icc 0 σ) y) :
    ContDiffOn ℝ 1 f backsteppingTriangle :=
  contDiffOn_of_hasFDerivWithinAt_grad uniqueDiffOn_backsteppingTriangle hfσ_cont hfy_cont
    fun p₀ hp₀ ↦ hasFDerivWithinAt_of_corner_segments isCompact_backsteppingTriangle
      hf_cont hfσ_cont hfy_cont
      (fun _ _ y hsub x hx ↦
        (hfσ y ⟨(hsub x hx).1, (hsub x hx).2.1.trans (hsub x hx).2.2⟩ x
          ⟨(hsub x hx).2.1, (hsub x hx).2.2⟩).mono fun r hr ↦ ⟨(hsub r hr).2.1, (hsub r hr).2.2⟩)
      (fun x _ _ hsub y hy ↦
        (hfy x ⟨(hsub y hy).1.trans (hsub y hy).2.1, (hsub y hy).2.2⟩ y
          ⟨(hsub y hy).1, (hsub y hy).2.1⟩).mono fun s hs ↦ ⟨(hsub s hs).1, (hsub s hs).2.1⟩)
      (fun a ha b hb ↦ by
        rcases le_total a.2 b.2 with hab | hba
        · refine Or.inl ⟨fun r hr ↦ ?_, fun s hs ↦ ?_⟩ <;>
            rcases mem_uIcc.mp ‹_› with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact ⟨by linarith [ha.1, hb.1], by linarith [hab, ha.2.1, hb.2.1],
              by linarith [ha.2.2, hb.2.2]⟩
        · refine Or.inr ⟨fun s hs ↦ ?_, fun r hr ↦ ?_⟩ <;>
            rcases mem_uIcc.mp ‹_› with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact ⟨by linarith [ha.1, hb.1], by linarith [hba, ha.2.1, hb.2.1],
              by linarith [ha.2.2, hb.2.2]⟩)
      hp₀

private lemma interior_backsteppingTriangle_eq :
    interior backsteppingTriangle = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1} := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 1} :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  refine Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ mem_interior.mpr
    ⟨{q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 1}, fun q hq ↦ ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩,
      hopen, hp⟩)
  rcases mem_interior.mp hp with ⟨U, hU_sub, hU_open, hpU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open p hpU
  have hp_mem := hU_sub hpU
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle; have hy0 : p.2 = 0 := le_antisymm (not_lt.mp hle) hp_mem.1
    linarith [(hU_sub (hball (a := (p.1, -ε / 2)) (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, hy0]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩))).1]
  · by_contra hle; have hyσ : p.2 = p.1 := le_antisymm hp_mem.2.1 (not_lt.mp hle)
    linarith [(hU_sub (hball (a := (p.1, p.1 + ε / 2)) (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, hyσ]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩))).2.1]
  · by_contra hle; have hσ1 : p.1 = 1 := le_antisymm hp_mem.2.2 (not_lt.mp hle)
    linarith [(hU_sub (hball (a := (1 + ε / 2, p.2)) (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, hσ1]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩))).2.2]

private lemma contDiffOn_rect_of_partial_derivs {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f fx fy : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hfx_cont : ContinuousOn fx (Icc a b ×ˢ Icc c d))
    (hfy_cont : ContinuousOn fy (Icc a b ×ˢ Icc c d))
    (hfx : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun x' ↦ f (x', y)) (fx (x, y)) (Icc a b) x)
    (hfy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivWithinAt (fun y' ↦ f (x, y')) (fy (x, y)) (Icc c d) y) :
    ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d) :=
  contDiffOn_of_hasFDerivWithinAt_grad ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd))
    hfx_cont hfy_cont fun _ hp₀ ↦ hasFDerivWithinAt_of_corner_segments
      (isCompact_Icc.prod isCompact_Icc) hf_cont hfx_cont hfy_cont
      (fun _ _ y hsub x hx ↦ (hfx y (hsub x hx).2 x (hsub x hx).1).mono fun r hr ↦ (hsub r hr).1)
      (fun x _ _ hsub y hy ↦ (hfy x (hsub y hy).1 y (hsub y hy).2).mono fun s hs ↦ (hsub s hs).2)
      (fun _ hp₁ _ hp₂ ↦ Or.inl
        ⟨fun _ hr ↦ ⟨uIcc_subset_Icc hp₁.1 hp₂.1 hr, hp₁.2⟩,
         fun _ hs ↦ ⟨hp₂.1, uIcc_subset_Icc hp₁.2 hp₂.2 hs⟩⟩)
      hp₀

private def triAB (a b : ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}

private lemma hasDerivWithinAt_volterra_integral_IccAB {a b : ℝ} (_hab : a < b)
    {K Kσ : ℝ × ℝ → ℝ} {v : ℝ → ℝ}
    (hK_cont : ContinuousOn K (triAB a b))
    (hKσ_cont : ContinuousOn Kσ (triAB a b))
    (hKσ : ∀ y ∈ Icc a b, ∀ σ ∈ Icc y b,
      HasDerivWithinAt (fun σ' ↦ K (σ', y)) (Kσ (σ, y)) (Icc y b) σ)
    (hv : ContinuousOn v (Icc a b))
    {σ : ℝ} (hσ : σ ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ y in a..s, K (s, y) * v y)
      (K (σ, σ) * v σ + ∫ y in a..σ, Kσ (σ, y) * v y) (Icc a b) σ := by
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc a b
  let S₁ : Set (ℝ × ℝ) := S ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
  let S₂ : Set (ℝ × ℝ) := S ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_eq : S₁ ∪ S₂ = S := by
    ext p; simp only [S₁, S₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦
      (le_total p.1 p.2).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩)⟩
  let K_ext : ℝ → ℝ → ℝ := fun y r ↦ if y ≤ r then K (r, y) else K (y, y) + (r - y) * Kσ (y, y)
  let Kσ_ext : ℝ → ℝ → ℝ := fun y r ↦ if y ≤ r then Kσ (r, y) else Kσ (y, y)
  have hS_pw : ∀ {g₁ g₂ : ℝ × ℝ → ℝ}, ContinuousOn g₁ S₁ → ContinuousOn g₂ S₂ →
      (∀ p, p.1 = p.2 → g₁ p = g₂ p) →
      ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then g₁ p else g₂ p) S := by
    intro g₁ g₂ hg₁ hg₂ heq; rw [← hS_eq]
    refine ContinuousOn.union_of_isClosed
      (hg₁.congr fun p hp ↦ by simp only [S₁, mem_inter_iff, mem_ofPred_eq] at hp; simp [hp.2])
      (hg₂.congr fun p hp ↦ by
        simp only [S₂, mem_inter_iff, mem_ofPred_eq] at hp
        by_cases hle : p.1 ≤ p.2
        · simp [hle, heq p (le_antisymm hle hp.2)]
        · simp [hle])
      ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd))
      ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_snd continuous_fst))
  have hS1_tri : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) S₁ (triAB a b) := fun p hp ↦ by
    simp only [S₁, S, mem_inter_iff, mem_prod, mem_ofPred_eq] at hp
    exact ⟨hp.1.1.1, hp.2, hp.1.2.2⟩
  have hS2_tri : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.1)) S₂ (triAB a b) := fun p hp ↦ by
    simp only [S₂, S, mem_inter_iff, mem_prod] at hp; exact ⟨hp.1.1.1, le_rfl, hp.1.1.2⟩
  have hK_ext : ContinuousOn K_ext.uncurry S := hS_pw
    (hK_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hS1_tri)
    ((hK_cont.comp (continuousOn_fst.prodMk continuousOn_fst) hS2_tri).add
      ((continuousOn_snd.sub continuousOn_fst).mul
        (hKσ_cont.comp (continuousOn_fst.prodMk continuousOn_fst) hS2_tri)))
    (fun p hp ↦ by simp [hp])
  have hKσ_ext : ContinuousOn Kσ_ext.uncurry S := hS_pw
    (hKσ_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hS1_tri)
    (hKσ_cont.comp (continuousOn_fst.prodMk continuousOn_fst) hS2_tri) (fun p hp ↦ by simp [hp])
  have hd_ext : ∀ y ∈ Icc a b, ∀ r ∈ Icc a b,
      HasDerivWithinAt (K_ext y) (Kσ_ext y r) (Icc a b) r := by
    intro y hy r hr
    have hd_left : ∀ t ∈ Icc a y, HasDerivWithinAt (K_ext y) (Kσ (y, y)) (Icc a y) t :=
      fun t ht ↦
        ((((hasDerivAt_id' t).sub_const y).mul_const (Kσ (y, y))).const_add
          (K (y, y))).congr_deriv (one_mul _) |>.hasDerivWithinAt.congr
          (fun u hu ↦ by dsimp [K_ext]; split_ifs with hle <;> [simp [le_antisymm hu.2 hle]; rfl])
          (by dsimp [K_ext]; split_ifs with hle <;> [simp [le_antisymm ht.2 hle]; rfl])
    have hd_right : ∀ t ∈ Icc y b, HasDerivWithinAt (K_ext y) (Kσ (t, y)) (Icc y b) t :=
      fun t ht ↦ (hKσ y hy t ht).congr (fun u hu ↦ by simp [K_ext, hu.1]) (by simp [K_ext, ht.1])
    rcases lt_trichotomy r y with hlt | heq | hgt
    · simpa [Kσ_ext, not_le.mpr hlt] using (hd_left r ⟨hr.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Iic_mem_nhds hlt))
          fun u hu ↦ ⟨hu.1.1, hu.2⟩)
    · subst heq
      have hd := (hd_left r ⟨hy.1, le_rfl⟩).union (hd_right r ⟨le_rfl, hy.2⟩)
      rw [Icc_union_Icc_eq_Icc hy.1 hy.2] at hd; simpa [Kσ_ext] using hd
    · simpa [Kσ_ext, hgt.le] using (hd_right r ⟨hgt.le, hr.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Ici_mem_nhds hgt))
          fun u hu ↦ ⟨hu.2, hu.1.2⟩)
  have hmain := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun y r ↦ K_ext y r * v y) (Ft := fun y r ↦ Kσ_ext y r * v y)
    (hK_ext.mul (hv.comp continuousOn_fst fun _ hp ↦ hp.1))
    (hKσ_ext.mul (hv.comp continuousOn_fst fun _ hp ↦ hp.1))
    (fun y hy r hr ↦ (hd_ext y hy r hr).mul_const (v y))
    ⟨le_rfl, hσ.1.trans hσ.2⟩ hσ eventually_mem_nhdsWithin (hasDerivWithinAt_id σ (Icc a b))
  refine hmain.congr_deriv ?_ |>.congr (fun s hs ↦ ?_) ?_
  · simp only [K_ext, Kσ_ext, le_rfl, ↓reduceIte, mul_one]; congr 1
    exact intervalIntegral.integral_congr fun y hy ↦ by rw [uIcc_of_le hσ.1] at hy; simp [hy.2]
  · exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hs.1] at hy; simp [K_ext, hy.2]
  · exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hσ.1] at hy; simp [K_ext, hy.2]

private lemma partial_derivs_of_contDiffOn_tri {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle) :
    ∃ Fσ Fy : ℝ × ℝ → ℝ,
      ContinuousOn Fσ backsteppingTriangle ∧ ContinuousOn Fy backsteppingTriangle ∧
      ∀ p ∈ backsteppingTriangle,
        HasFDerivWithinAt (Function.uncurry F)
          (Fσ p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fy p • ContinuousLinearMap.snd ℝ ℝ ℝ)
          backsteppingTriangle p := by
  obtain ⟨hdiff, _, hcont⟩ :=
    (contDiffOn_succ_iff_fderivWithin (n := 0) uniqueDiffOn_backsteppingTriangle).mp hF
  have hcont' := contDiffOn_zero.mp hcont
  let Fσ : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ (Function.uncurry F) backsteppingTriangle p (1, 0)
  let Fy : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ (Function.uncurry F) backsteppingTriangle p (0, 1)
  refine ⟨Fσ, Fy, hcont'.clm_apply continuousOn_const, hcont'.clm_apply continuousOn_const, ?_⟩
  intro p hp
  have hlin : fderivWithin ℝ (Function.uncurry F) backsteppingTriangle p =
      Fσ p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fy p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    have hv : ((v₁, v₂) : ℝ × ℝ) = v₁ • (1, 0) + v₂ • (0, 1) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul]; simp [Fσ, Fy, smul_eq_mul, mul_comm]
  rw [← hlin]; exact (hdiff p hp).hasFDerivWithinAt

private lemma contDiffOn_backsteppingCharSimplex_of_partial_derivs {u uα uβ : ℝ × ℝ → ℝ}
    (hu_cont : ContinuousOn u backsteppingCharSimplex)
    (huα_cont : ContinuousOn uα backsteppingCharSimplex)
    (huβ_cont : ContinuousOn uβ backsteppingCharSimplex)
    (huα : ∀ β ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc 0 (1 - β),
      HasDerivWithinAt (fun r ↦ u (r, β)) (uα (α, β)) (Icc 0 (1 - β)) α)
    (huβ : ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc 0 (1 - α),
      HasDerivWithinAt (fun s ↦ u (α, s)) (uβ (α, β)) (Icc 0 (1 - α)) β) :
    ContDiffOn ℝ 1 u backsteppingCharSimplex := by
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, 1 - p.1)
  have hψ_cont : Continuous ψ := continuous_snd.prodMk (continuous_const.sub continuous_fst)
  have hψ_maps : MapsTo ψ backsteppingTriangle backsteppingCharSimplex := fun p hp ↦
    ⟨hp.1, sub_nonneg.mpr hp.2.2, by linarith [hp.2.1]⟩
  have hf_tri : ContDiffOn ℝ 1 (fun p ↦ u (ψ p)) backsteppingTriangle := by
    refine contDiffOn_backsteppingTriangle_of_partial_derivs
      (hu_cont.comp hψ_cont.continuousOn hψ_maps)
      (huβ_cont.comp hψ_cont.continuousOn hψ_maps).neg
      (huα_cont.comp hψ_cont.continuousOn hψ_maps) ?_ ?_
    · intro y hy σ hσ
      have hsub : HasDerivWithinAt (fun r : ℝ ↦ 1 - r) (-1) (Icc y 1) σ := by
        simpa using ((hasDerivAt_const σ (1 : ℝ)).fun_sub (hasDerivAt_id' σ)).hasDerivWithinAt
      exact ((huβ y hy (1 - σ) ⟨sub_nonneg.mpr hσ.2, by linarith [hσ.1]⟩).comp σ hsub
        fun r hr ↦ ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩).congr_deriv (by simp [ψ])
    · intro σ hσ y hy
      have hIcc : Icc (0 : ℝ) (1 - (1 - σ)) = Icc 0 σ := by ring_nf
      have hd := huα (1 - σ) ⟨sub_nonneg.mpr hσ.2, by linarith [hσ.1]⟩ y ⟨hy.1, by linarith [hy.2]⟩
      rwa [hIcc] at hd
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (1 - q.2, q.1)
  have hφ_cd : ContDiff ℝ ⊤ φ := (contDiff_const.sub contDiff_snd).prodMk contDiff_fst
  have hφ_maps : MapsTo φ backsteppingCharSimplex backsteppingTriangle := fun q hq ↦
    ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
  exact (hf_tri.comp (hφ_cd.of_le le_top).contDiffOn hφ_maps).congr fun q _ ↦ by
    simp [ψ, φ, sub_sub_cancel]

private lemma hasDerivWithinAt_tri_integral_upper {K₁ K₁σ K₂ : ℝ × ℝ → ℝ}
    (hK₁_cont : ContinuousOn K₁ backsteppingTriangle)
    (hK₁σ_cont : ContinuousOn K₁σ backsteppingTriangle)
    (hK₁σ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc τ 1,
      HasDerivWithinAt (fun σ' ↦ K₁ (σ', τ)) (K₁σ (σ, τ)) (Icc τ 1) σ)
    (hK₂_cont : ContinuousOn K₂ backsteppingTriangle)
    {y σ : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc y 1) :
    HasDerivWithinAt (fun σ' ↦ ∫ τ in y..σ', K₁ (σ', τ) * K₂ (τ, y))
      (K₁ (σ, σ) * K₂ (σ, y) + ∫ τ in y..σ, K₁σ (σ, τ) * K₂ (τ, y)) (Icc y 1) σ := by
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · obtain rfl : σ = 1 := le_antisymm hσ.2 hσ.1
    simpa [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton] using
      tendsto_pure_nhds (fun x' : ℝ ↦ |x' - 1|⁻¹ *
        |(∫ τ in (1 : ℝ)..x', K₁ (x', τ) * K₂ (τ, 1)) -
          (x' - 1) * (K₁ (1, 1) * K₂ (1, 1))|) (1 : ℝ)
  · have hsub : triAB y 1 ⊆ backsteppingTriangle := fun p hp ↦ ⟨hy.1.trans hp.1, hp.2.1, hp.2.2⟩
    exact hasDerivWithinAt_volterra_integral_IccAB hy_lt (hK₁_cont.mono hsub) (hK₁σ_cont.mono hsub)
      (fun τ hτ s hs ↦ hK₁σ τ ⟨hy.1.trans hτ.1, hτ.2⟩ s hs)
      (hK₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hy.1, hτ.1, hτ.2⟩) hσ

private lemma hasDerivWithinAt_tri_integral_lower {K₁ K₂ K₂y : ℝ × ℝ → ℝ}
    (hK₁_cont : ContinuousOn K₁ backsteppingTriangle)
    (hK₂_cont : ContinuousOn K₂ backsteppingTriangle)
    (hK₂y_cont : ContinuousOn K₂y backsteppingTriangle)
    (hK₂y : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc 0 τ,
      HasDerivWithinAt (fun y' ↦ K₂ (τ, y')) (K₂y (τ, y)) (Icc 0 τ) y)
    {σ y : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc 0 σ) :
    HasDerivWithinAt (fun y' ↦ ∫ τ in y'..σ, K₁ (σ, τ) * K₂ (τ, y'))
      (-K₁ (σ, y) * K₂ (y, y) + ∫ τ in y..σ, K₁ (σ, τ) * K₂y (τ, y)) (Icc 0 σ) y := by
  rcases eq_or_lt_of_le hσ.1 with rfl | hσ_pos
  · obtain rfl : y = 0 := le_antisymm hy.2 hy.1
    simpa [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton] using
      tendsto_pure_nhds (fun x' : ℝ ↦ |x'|⁻¹ *
        |(∫ τ in x'..(0 : ℝ), K₁ (0, τ) * K₂ (τ, x')) + x' * (K₁ (0, 0) * K₂ (0, 0))|) (0 : ℝ)
  · have hshift : MapsTo (fun p : ℝ × ℝ ↦ (σ - p.2, σ - p.1)) (triAB 0 σ) backsteppingTriangle :=
      fun p hp ↦ ⟨sub_nonneg.mpr hp.2.2, by linarith [hp.2.1], by linarith [hp.1, hσ.2]⟩
    have hd_s := hasDerivWithinAt_volterra_integral_IccAB hσ_pos
      (K := fun p ↦ K₂ (σ - p.2, σ - p.1)) (Kσ := fun p ↦ -K₂y (σ - p.2, σ - p.1))
      (v := fun u ↦ K₁ (σ, σ - u))
      (hK₂_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (σ - p.2, σ - p.1)).continuousOn
        hshift)
      (hK₂y_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (σ - p.2, σ - p.1)).continuousOn
        hshift).neg
      (fun u hu s hs ↦ by
        have hsub : HasDerivWithinAt (fun r : ℝ ↦ σ - r) (-1) (Icc u σ) s := by
          simpa using ((hasDerivAt_const s σ).fun_sub (hasDerivAt_id' s)).hasDerivWithinAt
        exact ((hK₂y (σ - u) ⟨sub_nonneg.mpr hu.2, by linarith [hu.1, hσ.2]⟩ (σ - s)
          ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩).comp s hsub
          fun r hr ↦ ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩).congr_deriv (by simp))
      (hK₁_cont.comp (by fun_prop : Continuous fun u : ℝ ↦ (σ, σ - u)).continuousOn
        fun u hu ↦ ⟨sub_nonneg.mpr hu.2, by linarith [hu.1], hσ.2⟩)
      (show σ - y ∈ Icc 0 σ from ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩)
    have hsub_d : HasDerivWithinAt (fun y' : ℝ ↦ σ - y') (-1) (Icc 0 σ) y := by
      simpa using ((hasDerivAt_const y σ).fun_sub (hasDerivAt_id' y)).hasDerivWithinAt
    have h_ch : ∀ {g : ℝ → ℝ} (y' : ℝ),
        (∫ u in (0 : ℝ)..(σ - y'), g (σ - u)) = ∫ τ in y'..σ, g τ := fun {g} y' ↦ by
      have hch := intervalIntegral.integral_comp_sub_left g σ (a := 0) (b := σ - y')
      simp only [sub_zero, sub_sub_cancel] at hch; exact hch
    have hcomp : HasDerivWithinAt _
        (-K₁ (σ, y) * K₂ (y, y) + ∫ τ in y..σ, K₁ (σ, τ) * K₂y (τ, y)) (Icc 0 σ) y :=
      (hd_s.comp y hsub_d fun y' (hy' : y' ∈ Icc 0 σ) ↦
        (⟨sub_nonneg.mpr hy'.2, by linarith [hy'.1]⟩ : σ - y' ∈ Icc 0 σ)).congr_deriv (by
        simp only [sub_sub_cancel]
        have hneg : (∫ u in (0 : ℝ)..(σ - y), -K₂y (σ - u, y) * K₁ (σ, σ - u)) =
            -∫ τ in y..σ, K₁ (σ, τ) * K₂y (τ, y) := by
          rw [← h_ch (g := fun τ ↦ K₁ (σ, τ) * K₂y (τ, y)) y, ← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun u _ ↦ by ring
        rw [hneg]; ring)
    have heq_int : ∀ y' : ℝ,
        (∫ u in (0 : ℝ)..(σ - y'), K₂ (σ - u, y') * K₁ (σ, σ - u)) =
          ∫ τ in y'..σ, K₁ (σ, τ) * K₂ (τ, y') := fun y' ↦ by
      rw [← h_ch (g := fun τ ↦ K₁ (σ, τ) * K₂ (τ, y')) y']
      exact intervalIntegral.integral_congr fun u _ ↦ by simp [mul_comm]
    refine hcomp.congr (fun y' _ ↦ ?_) ?_
    · simp only [Function.comp_apply, sub_sub_cancel]; exact (heq_int y').symm
    · simp only [Function.comp_apply, sub_sub_cancel]; exact (heq_int y).symm

end AnalyticHelpers

/-! ### 2. $C^1$ Kernel Regularity and Goursat Partial Differential Equation -/

section KernelRegularity

/-- Evaluation of `backsteppingCharKernel G F` along the characteristic boundary $\alpha = 0$:
$$
  \tilde{k}(0, \beta) = -G(0) - \int_0^\beta F(s, s)\,\mathrm{d}s \qquad (\beta \in [0, 1]).
$$ -/
theorem backsteppingCharKernel_zero_fst {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {β : ℝ} (hβ : β ∈ Icc 0 1) :
    backsteppingCharKernel G F (0, β) = -G 0 - ∫ s in (0 : ℝ)..β, F s s := by
  have hmem : ((0 : ℝ), β) ∈ backsteppingCharSimplex := ⟨le_rfl, hβ.1, by linarith [hβ.2]⟩
  have hsol := (isBacksteppingCharKernelSol_backsteppingCharKernel hG hF).2 (0, β) hmem
  rw [hsol, backsteppingCharOp_apply]
  simp only [intervalIntegral.integral_same, zero_add, zero_sub, intervalIntegral.integral_neg]
  ring

/-- Diagonal trace of the triangular backstepping kernel:
$$
  k(\sigma, \sigma) = -G(0) - \int_0^\sigma F(s, s)\,\mathrm{d}s \qquad (\sigma \in [0, 1]).
$$ -/
theorem backsteppingKernel_diag {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {σ : ℝ} (hσ : σ ∈ Icc 0 1) :
    backsteppingKernel G F (σ, σ) = -G 0 - ∫ s in (0 : ℝ)..σ, F s s := by
  simp only [backsteppingKernel_apply, sub_self]
  exact backsteppingCharKernel_zero_fst hG hF hσ

/-- Relative derivative of the diagonal trace $\sigma \mapsto k(\sigma, \sigma)$ within $[0, 1]$. -/
theorem hasDerivWithinAt_backsteppingKernel_diag {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {σ : ℝ} (hσ : σ ∈ Icc 0 1) :
    HasDerivWithinAt (fun s ↦ backsteppingKernel G F (s, s)) (-F σ σ) (Icc 0 1) σ := by
  let fd : ℝ → ℝ := fun s ↦ extTri (Function.uncurry F) (s, s)
  have hfd_cont : Continuous fd := (continuous_extTri hF).comp (continuous_id.prodMk continuous_id)
  have hfd_eq : ∀ s ∈ Icc (0 : ℝ) 1, fd s = F s s := fun s hs ↦ by
    simp [fd, extTri, backsteppingTriangleRetract_of_mem
      (show (s, s) ∈ backsteppingTriangle from ⟨hs.1, le_rfl, hs.2⟩)]
  have hd_int : HasDerivAt (fun s ↦ -G 0 - ∫ τ in (0 : ℝ)..s, fd τ) (-fd σ) σ := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hfd_cont.intervalIntegrable 0 σ)
      hfd_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hfd_cont.continuousAt).const_sub (-G 0)
  have hval : EqOn (fun s ↦ backsteppingKernel G F (s, s))
      (fun s ↦ -G 0 - ∫ τ in (0 : ℝ)..s, fd τ) (Icc 0 1) := fun s hs ↦ by
    dsimp only; rw [backsteppingKernel_diag hG hF hs]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs.1] at hτ; exact (hfd_eq τ ⟨hτ.1, hτ.2.trans hs.2⟩).symm
  rw [← hfd_eq σ hσ]; exact hd_int.hasDerivWithinAt.congr hval (hval hσ)

private lemma integral_exp_neg_le {M a b : ℝ} (hM : 0 < M) (_hab : a ≤ b) :
    ∫ x in a..b, Real.exp (-M * x) ≤ Real.exp (-M * a) / M := by
  have hd : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ -(Real.exp (-M * t) / M)) (Real.exp (-M * x)) x := fun x _ ↦ by
    convert (((hasDerivAt_id' x).const_mul (-M)).exp.div_const M).neg using 1
    field_simp [hM.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x ↦ Real.exp (-M * x)).intervalIntegrable a b)]
  have hpos : 0 ≤ Real.exp (-M * b) / M := div_nonneg (Real.exp_pos _).le hM.le
  linarith

private lemma integral_exp_pos_le {M b : ℝ} (hM : 0 < M) (_hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, Real.exp (M * x) ≤ Real.exp (M * b) / M := by
  have hd : ∀ x ∈ uIcc 0 b,
      HasDerivAt (fun t ↦ Real.exp (M * t) / M) (Real.exp (M * x)) x := fun x _ ↦ by
    convert ((hasDerivAt_id' x).const_mul M).exp.div_const M using 1
    field_simp [hM.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x ↦ Real.exp (M * x)).intervalIntegrable 0 b)]
  simp only [mul_zero, Real.exp_zero]
  have hpos : 0 ≤ 1 / M := div_nonneg zero_le_one hM.le
  linarith

private def bieleckiLinearOp (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (∫ η in (0 : ℝ)..q.1, w (q.1 - η, η) * G η) +
    ∫ s in (0 : ℝ)..q.2, ∫ ξ in s..(q.1 + s), w (q.1 + s - ξ, ξ) * F ξ s

private lemma bieleckiLinearOp_congr {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {w₁ w₂ : ℝ × ℝ → ℝ}
    (hw : EqOn w₁ w₂ backsteppingCharSimplex) {q : ℝ × ℝ}
    (hq : q ∈ backsteppingCharSimplex) :
    bieleckiLinearOp G F w₁ q = bieleckiLinearOp G F w₂ q := by
  simp only [mem_backsteppingCharSimplex] at hq
  simp only [bieleckiLinearOp]; congr 1
  · refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_of_le hq.1] at hη; rw [hw ⟨sub_nonneg.mpr hη.2, hη.1, by linarith [hq.2.1, hq.2.2]⟩]
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hq.2.1] at hs
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le (by linarith [hq.1])] at hξ
    rw [hw ⟨sub_nonneg.mpr hξ.2, hs.1.trans hξ.1, by linarith [hs.2, hq.2.2]⟩]

private lemma continuousOn_bieleckiLinearOp {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w backsteppingCharSimplex) :
    ContinuousOn (bieleckiLinearOp G F w) backsteppingCharSimplex := by
  let G' := extIcc01 G; have hG' : Continuous G' := continuous_extIcc01 hG
  let F' := extTri (Function.uncurry F); have hF' : Continuous F' := continuous_extTri hF
  let w' := extSimp w; have hw' : Continuous w' := continuous_extSimp hw
  have h1 : Continuous fun q : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..q.1, w' (q.1 - η, η) * G' η :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
      ((hw'.comp (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
        continuous_snd)).mul (hG'.comp continuous_snd)) continuous_fst
  let Ψout : (ℝ × ℝ) → ℝ → ℝ := fun q s ↦ ∫ ξ in s..(q.1 + s), w' (q.1 + s - ξ, ξ) * F' (ξ, s)
  have hΨout : Continuous Ψout.uncurry :=
    continuous_parametric_intervalIntegral_both
      (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ ↦ p.2)
      (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 + p.2)
      (by fun_prop : Continuous (Function.uncurry fun (p : (ℝ × ℝ) × ℝ) (ξ : ℝ) ↦
        w' (p.1.1 + p.2 - ξ, ξ) * F' (ξ, p.2)))
  have h2 : Continuous fun q : ℝ × ℝ ↦
      ∫ s in (0 : ℝ)..q.2, ∫ ξ in s..(q.1 + s), w' (q.1 + s - ξ, ξ) * F' (ξ, s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
      hΨout continuous_snd
  refine (h1.add h2).continuousOn.congr fun q hq ↦ ?_
  simp only [mem_backsteppingCharSimplex] at hq
  have hq1_mem : q.1 ∈ Icc 0 1 := ⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩
  simp only [bieleckiLinearOp, Pi.add_apply]; congr 1
  · refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_of_le hq.1] at hη
    simp [w', G', extSimp, extIcc01, retractCharSimplex_of_mem
      (show (q.1 - η, η) ∈ backsteppingCharSimplex from
        ⟨sub_nonneg.mpr hη.2, hη.1, by linarith [hq1_mem.2]⟩),
      projIcc_of_mem zero_le_one ⟨hη.1, hη.2.trans hq1_mem.2⟩]
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hq.2.1] at hs
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le (by linarith [hq.1])] at hξ
    simp [w', F', extSimp, extTri, retractCharSimplex_of_mem
      (show (q.1 + s - ξ, ξ) ∈ backsteppingCharSimplex from
        ⟨sub_nonneg.mpr hξ.2, hs.1.trans hξ.1, by linarith [hs.2, hq.2.2]⟩),
      backsteppingTriangleRetract_of_mem
        (show (ξ, s) ∈ backsteppingTriangle from ⟨hs.1, hξ.1, hξ.2.trans (by linarith [hs.2])⟩)]

private lemma exists_unique_bielecki_linear_fixed {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H backsteppingCharSimplex) :
    ∃ w : ℝ × ℝ → ℝ, ContinuousOn w backsteppingCharSimplex ∧
      ∀ q ∈ backsteppingCharSimplex, w q = bieleckiLinearOp G F w q + H q := by
  have : CompactSpace backsteppingCharSimplex :=
    isCompact_iff_compactSpace.mp isCompact_backsteppingCharSimplex
  obtain ⟨CG0, hCG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  obtain ⟨CF0, hCF0⟩ := isCompact_backsteppingTriangle.exists_bound_of_continuousOn hF
  set CG : ℝ := max CG0 0 + 1; set CF : ℝ := max CF0 0 + 1
  have hCG_pos : 0 < CG := by positivity
  have hCF_pos : 0 < CF := by positivity
  have hCG_bd : ∀ η ∈ Icc (0 : ℝ) 1, |G η| ≤ CG := fun η hη ↦ by
    have h1 := hCG0 η hη; rw [Real.norm_eq_abs] at h1; linarith [le_max_left CG0 0]
  have hCF_bd : ∀ p ∈ backsteppingTriangle, |Function.uncurry F p| ≤ CF := fun p hp ↦ by
    have h1 := hCF0 p hp; rw [Real.norm_eq_abs] at h1; linarith [le_max_left CF0 0]
  set M : ℝ := 3 * CG + 3 * Real.sqrt CF + 3
  have hM_pos : 0 < M := by positivity
  have hcontr : CG / M + CF / M ^ 2 ≤ 1 / 2 := by
    have h1 : CG / M ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num)]; nlinarith [Real.sqrt_nonneg CF]
    have h2 : CF / M ^ 2 ≤ 1 / 9 := by
      have hsq : 9 * CF ≤ M ^ 2 := by
        calc 9 * CF = (3 * Real.sqrt CF) ^ 2 := by rw [mul_pow, Real.sq_sqrt hCF_pos.le]; ring
          _ ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_nonneg CF]) 2
      rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) (by norm_num)]; linarith
    linarith
  let lift : C(backsteppingCharSimplex, ℝ) → ℝ × ℝ → ℝ := fun v q ↦
    Real.exp (M * (2 * q.1 + q.2)) * v ⟨retractCharSimplex q, retractCharSimplex_mem q⟩
  have hlift_cont_all : ∀ v : C(backsteppingCharSimplex, ℝ), Continuous (lift v) := fun v ↦
    (Real.continuous_exp.comp (by fun_prop)).mul
      (v.continuous.comp (continuous_retractCharSimplex.subtype_mk retractCharSimplex_mem))
  let T : C(backsteppingCharSimplex, ℝ) → C(backsteppingCharSimplex, ℝ) := fun v ↦
    ⟨fun q ↦ Real.exp (-M * (2 * q.val.1 + q.val.2)) * (bieleckiLinearOp G F (lift v) q.val +
        H q.val),
      (Real.continuous_exp.comp (by fun_prop)).mul
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_bieleckiLinearOp hG hF (hlift_cont_all v).continuousOn)).add
          (continuousOn_iff_continuous_domRestrict.mp hH))⟩
  let Gext := extIcc01 G; have hGext : Continuous Gext := continuous_extIcc01 hG
  let Fext := extTri (Function.uncurry F); have hFext : Continuous Fext := continuous_extTri hF
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
    intro ⟨q, hq⟩; simp only [mem_backsteppingCharSimplex] at hq
    set D := dist v₁ v₂
    have hdiff_pt : ∀ p, |lift v₁ p - lift v₂ p| ≤ D * Real.exp (M * (2 * p.1 + p.2)) := fun p ↦ by
      have hpt := ContinuousMap.dist_apply_le_dist (f := v₁) (g := v₂)
        ⟨retractCharSimplex p, retractCharSimplex_mem p⟩
      rw [Real.dist_eq] at hpt
      have hsub : lift v₁ p - lift v₂ p = Real.exp (M * (2 * p.1 + p.2)) *
          (v₁ ⟨retractCharSimplex p, retractCharSimplex_mem p⟩ -
            v₂ ⟨retractCharSimplex p, retractCharSimplex_mem p⟩) := by dsimp [lift]; ring
      rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm D]
      exact mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
    have hbound_int : ∀ {u v : ℝ} (φ : ℝ → ℝ) (C k : ℝ), u ≤ v →
        (∀ t ∈ Ioc u v, |φ t| ≤ C * Real.exp (k * t)) →
        |∫ t in u..v, φ t| ≤ C * ∫ t in u..v, Real.exp (k * t) := fun {u v} φ C k huv hpt ↦ by
      rw [← Real.norm_eq_abs, ← smul_eq_mul, ← intervalIntegral.integral_smul]
      exact intervalIntegral.norm_integral_le_of_norm_le huv
        (ae_of_all _ fun t ht ↦ by simpa [Real.norm_eq_abs, smul_eq_mul] using hpt t ht)
        ((by fun_prop : Continuous fun t ↦ C • Real.exp (k * t)).intervalIntegrable u v)
    have hbound_neg : ∀ {u v : ℝ} (φ : ℝ → ℝ) (C : ℝ), 0 ≤ C → u ≤ v →
        (∀ t ∈ Ioc u v, |φ t| ≤ C * Real.exp (-M * t)) →
        |∫ t in u..v, φ t| ≤ C * (Real.exp (-M * u) / M) := fun {u v} φ C hC huv hpt ↦
      (hbound_int φ C (-M) huv hpt).trans
        (mul_le_mul_of_nonneg_left (integral_exp_neg_le hM_pos huv) hC)
    have hterm1 : |(∫ η in (0 : ℝ)..q.1, lift v₁ (q.1 - η, η) * G η) -
        (∫ η in (0 : ℝ)..q.1, lift v₂ (q.1 - η, η) * G η)| ≤
        (CG / M) * D * Real.exp (M * (2 * q.1 + q.2)) := by
      have hi : ∀ v, IntervalIntegrable (fun η ↦ lift v (q.1 - η, η) * Gext η) volume 0 q.1 :=
        fun v ↦ (((hlift_cont_all v).comp ((continuous_const.sub continuous_id).prodMk
          continuous_id)).mul hGext).intervalIntegrable 0 q.1
      have hG_eq : ∀ v, (∫ η in (0 : ℝ)..q.1, lift v (q.1 - η, η) * G η) =
          ∫ η in (0 : ℝ)..q.1, lift v (q.1 - η, η) * Gext η := fun v ↦
        intervalIntegral.integral_congr fun η hη ↦ by
          rw [uIcc_of_le hq.1] at hη
          simp [Gext, extIcc01, projIcc_of_mem zero_le_one
            (show η ∈ Icc 0 1 from ⟨hη.1, by linarith [hη.2, hq.2.1, hq.2.2]⟩)]
      rw [hG_eq v₁, hG_eq v₂, ← intervalIntegral.integral_sub (hi v₁) (hi v₂)]
      have h1 := hbound_neg
        (fun η ↦ lift v₁ (q.1 - η, η) * Gext η - lift v₂ (q.1 - η, η) * Gext η)
        (CG * D * Real.exp (2 * M * q.1)) (by positivity) hq.1 fun η hη ↦ by
        rw [← sub_mul, abs_mul]
        have hη01 : η ∈ Icc (0 : ℝ) 1 := ⟨hη.1.le, by linarith [hη.2, hq.2.1, hq.2.2]⟩
        calc |lift v₁ (q.1 - η, η) - lift v₂ (q.1 - η, η)| * |Gext η|
            ≤ (D * Real.exp (M * (2 * (q.1 - η) + η))) * CG :=
              mul_le_mul (hdiff_pt _)
                (by simpa [Gext, extIcc01, projIcc_of_mem zero_le_one hη01] using hCG_bd η hη01)
                (abs_nonneg _) (by positivity)
          _ = (CG * D * Real.exp (2 * M * q.1)) * Real.exp (-M * η) := by
              rw [show M * (2 * (q.1 - η) + η) = 2 * M * q.1 + (-M * η) by ring, Real.exp_add]; ring
      simp only [mul_zero, Real.exp_zero] at h1
      exact (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hq.2.1])) (by positivity))
    have hterm2 : |(∫ s in (0 : ℝ)..q.2, ∫ ξ in s..(q.1 + s), lift v₁ (q.1 + s - ξ, ξ) * F ξ s) -
        (∫ s in (0 : ℝ)..q.2, ∫ ξ in s..(q.1 + s), lift v₂ (q.1 + s - ξ, ξ) * F ξ s)| ≤
        (CF / M ^ 2) * D * Real.exp (M * (2 * q.1 + q.2)) := by
      let I_w : (ℝ × ℝ → ℝ) → ℝ → ℝ :=
        fun w s ↦ ∫ ξ in s..(q.1 + s), w (q.1 + s - ξ, ξ) * Fext (ξ, s)
      have hi : ∀ v, IntervalIntegrable (I_w (lift v)) volume 0 q.2 := fun v ↦
        (continuous_parametric_intervalIntegral_both (a := id) (b := fun s : ℝ ↦ q.1 + s)
          (Ψ := fun s ξ ↦ lift v (q.1 + s - ξ, ξ) * Fext (ξ, s))
          continuous_id (continuous_const.add continuous_id)
          (((hlift_cont_all v).comp (((continuous_const.add continuous_fst).sub
            continuous_snd).prodMk continuous_snd)).mul
            (hFext.comp (continuous_snd.prodMk continuous_fst)))).intervalIntegrable 0 q.2
      have houter : ∀ v,
          (∫ s in (0 : ℝ)..q.2, ∫ ξ in s..(q.1 + s), lift v (q.1 + s - ξ, ξ) * F ξ s) =
          ∫ s in (0 : ℝ)..q.2, I_w (lift v) s := fun v ↦
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hq.2.1] at hs
          refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
          rw [uIcc_of_le (by linarith [hq.1])] at hξ
          simp [Fext, extTri, backsteppingTriangleRetract_of_mem
            (show (ξ, s) ∈ backsteppingTriangle from
              ⟨hs.1, hξ.1, hξ.2.trans (by linarith [hs.2])⟩)]
      rw [houter v₁, houter v₂, ← intervalIntegral.integral_sub (hi v₁) (hi v₂)]
      have hnb_s := hbound_int (fun s ↦ I_w (lift v₁) s - I_w (lift v₂) s)
        (CF / M * D * Real.exp (2 * M * q.1)) M hq.2.1 fun s hs ↦ by
        have hin : ∀ v, IntervalIntegrable
            (fun ξ ↦ lift v (q.1 + s - ξ, ξ) * Fext (ξ, s)) volume s (q.1 + s) := fun v ↦
          (((hlift_cont_all v).comp ((continuous_const.sub continuous_id).prodMk continuous_id)).mul
            (hFext.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
        dsimp only [I_w]; rw [← intervalIntegral.integral_sub (hin v₁) (hin v₂)]
        have h1 := hbound_neg
          (fun ξ ↦ lift v₁ (q.1 + s - ξ, ξ) * Fext (ξ, s) - lift v₂ (q.1 + s - ξ, ξ) * Fext (ξ, s))
          (CF * D * Real.exp (M * (2 * q.1 + 2 * s))) (by positivity)
          (show s ≤ q.1 + s by linarith [hq.1]) fun ξ hξ ↦ by
          have htri : (ξ, s) ∈ backsteppingTriangle :=
            ⟨hs.1.le, hξ.1.le, by linarith [hξ.2, hs.2, hq.2.2]⟩
          rw [← sub_mul, abs_mul]
          calc |lift v₁ (q.1 + s - ξ, ξ) - lift v₂ (q.1 + s - ξ, ξ)| * |Fext (ξ, s)|
              ≤ (D * Real.exp (M * (2 * (q.1 + s - ξ) + ξ))) * CF :=
                mul_le_mul (hdiff_pt _) (by simpa [Fext, extTri,
                  backsteppingTriangleRetract_of_mem htri] using hCF_bd (ξ, s) htri)
                  (abs_nonneg _) (by positivity)
            _ = (CF * D * Real.exp (M * (2 * q.1 + 2 * s))) * Real.exp (-M * ξ) := by
                rw [show M * (2 * (q.1 + s - ξ) + ξ) = M * (2 * q.1 + 2 * s) + (-M * ξ) by ring,
                  Real.exp_add]; ring
        refine h1.trans_eq ?_
        rw [mul_div_assoc', mul_assoc (CF * D), ← Real.exp_add,
          show M * (2 * q.1 + 2 * s) + -M * s = 2 * M * q.1 + M * s by ring, Real.exp_add]; ring
      refine (hnb_s.trans (mul_le_mul_of_nonneg_left
        (integral_exp_pos_le hM_pos hq.2.1) (by positivity))).trans_eq ?_
      rw [mul_div_assoc', mul_assoc (CF / M * D), ← Real.exp_add,
        show 2 * M * q.1 + M * q.2 = M * (2 * q.1 + q.2) by ring]; ring_nf
    rw [Real.dist_eq]
    have hsub_T : T v₁ ⟨q, hq⟩ - T v₂ ⟨q, hq⟩ = Real.exp (-M * (2 * q.1 + q.2)) *
        (((∫ η in (0 : ℝ)..q.1, lift v₁ (q.1 - η, η) * G η) -
            (∫ η in (0 : ℝ)..q.1, lift v₂ (q.1 - η, η) * G η)) +
          ((∫ s in (0 : ℝ)..q.2, ∫ ξ in s..(q.1 + s), lift v₁ (q.1 + s - ξ, ξ) * F ξ s) -
            (∫ s in (0 : ℝ)..q.2, ∫ ξ in s..(q.1 + s), lift v₂ (q.1 + s - ξ, ξ) * F ξ s))) := by
      simp only [T, ContinuousMap.coe_mk, bieleckiLinearOp]; ring
    rw [hsub_T, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-M * (2 * q.1 + q.2)) * _
        ≤ Real.exp (-M * (2 * q.1 + q.2)) *
            ((CG / M + CF / M ^ 2) * D * Real.exp (M * (2 * q.1 + q.2))) :=
          mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (by linarith [hterm1, hterm2])) (Real.exp_pos _).le
      _ = (CG / M + CF / M ^ 2) * D := by rw [mul_left_comm, ← Real.exp_add]; simp
      _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hcontr dist_nonneg
  have _ : Nonempty C(backsteppingCharSimplex, ℝ) := ⟨ContinuousMap.const backsteppingCharSimplex 0⟩
  let vStar := hT_contr.fixedPoint T
  let w : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (M * (2 * q.1 + q.2)) * vStar ⟨retractCharSimplex q, retractCharSimplex_mem q⟩
  refine ⟨w, ((Real.continuous_exp.comp (by fun_prop)).mul
    (vStar.continuous.comp (continuous_retractCharSimplex.subtype_mk
      retractCharSimplex_mem))).continuousOn, fun q hq ↦ ?_⟩
  have hfix := DFunLike.congr_fun hT_contr.fixedPoint_isFixedPt ⟨q, hq⟩
  have heq_lw : EqOn (lift vStar) w backsteppingCharSimplex :=
    fun p hp ↦ by simp [lift, w, retractCharSimplex_of_mem hp]
  have hsub_eq : (⟨retractCharSimplex q, retractCharSimplex_mem q⟩ : backsteppingCharSimplex) =
      ⟨q, hq⟩ := Subtype.ext (retractCharSimplex_of_mem hq)
  rw [← bieleckiLinearOp_congr heq_lw hq]
  dsimp only [w, vStar]; rw [hsub_eq, ← hfix]; simp only [T, ContinuousMap.coe_mk]
  rw [← mul_assoc, ← Real.exp_add]; simp

private lemma exists_charKernel_partial_derivs {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle) :
    ∃ uα uβ : ℝ × ℝ → ℝ,
      ContinuousOn uα backsteppingCharSimplex ∧ ContinuousOn uβ backsteppingCharSimplex ∧
      (∀ q : ℝ × ℝ, uβ q =
        (∫ ξ in q.2..(q.1 + q.2), backsteppingCharKernel G F (q.1 + q.2 - ξ, ξ) * F ξ q.2) -
          F (q.1 + q.2) q.2) ∧
      (∀ β ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc 0 (1 - β),
        HasDerivWithinAt (fun r ↦ backsteppingCharKernel G F (r, β))
          (uα (α, β)) (Icc 0 (1 - β)) α) ∧
      (∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc 0 (1 - α),
        HasDerivWithinAt (fun s ↦ backsteppingCharKernel G F (α, s))
          (uβ (α, β)) (Icc 0 (1 - α)) β) := by
  let kTilde := backsteppingCharKernel G F
  have hk_sol := isBacksteppingCharKernelSol_backsteppingCharKernel hG.continuousOn hF.continuousOn
  obtain ⟨hG_diff, _, hG'_cd⟩ :=
    (contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Icc zero_lt_one)).mp hG
  let G' := derivWithin G (Icc 0 1)
  have hG'_cont : ContinuousOn G' (Icc 0 1) := contDiffOn_zero.mp hG'_cd
  obtain ⟨Fσ, _, hFσ_cont, _, hF_fd⟩ := partial_derivs_of_contDiffOn_tri hF
  have hFσ_d : ∀ {σ y : ℝ}, (σ, y) ∈ backsteppingTriangle →
      HasDerivWithinAt (fun r ↦ F r y) (Fσ (σ, y)) (Icc y 1) σ := fun {σ y} hp ↦ by
    have hc := (hF_fd (σ, y) hp).comp_hasDerivWithinAt σ
      ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ y)).hasDerivWithinAt
      fun r (hr : r ∈ Icc y 1) ↦ (⟨hp.1, hr.1, hr.2⟩ : (r, y) ∈ backsteppingTriangle)
    convert hc using 1
    · rfl
    · simp
  let k0 : ℝ → ℝ := fun x ↦ extSimp kTilde (0, x)
  have hk0 : Continuous k0 :=
    (continuous_extSimp hk_sol.1).comp (continuous_const.prodMk continuous_id)
  let Gext := extIcc01 G; let G'ext := extIcc01 G'
  have hGext : Continuous Gext := continuous_extIcc01 hG.continuousOn
  have hG'ext : Continuous G'ext := continuous_extIcc01 hG'_cont
  let Fext := extTri (Function.uncurry F); let Fσext := extTri Fσ
  have hFext : Continuous Fext := continuous_extTri hF.continuousOn
  have hFσext : Continuous Fσext := continuous_extTri hFσ_cont
  let ΨH : (ℝ × ℝ) → ℝ → ℝ := fun q s ↦ k0 (q.1 + s) * Fext (q.1 + s, s) - Fσext (q.1 + s, s)
  have hΨH : Continuous ΨH.uncurry :=
    ((hk0.comp ((continuous_fst.comp continuous_fst).add continuous_snd)).mul
      (hFext.comp (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk
        continuous_snd))).sub
      (hFσext.comp
        (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk continuous_snd))
  let H : ℝ × ℝ → ℝ := fun q ↦ k0 q.1 * Gext q.1 - G'ext q.1 + ∫ s in (0 : ℝ)..q.2, ΨH q s
  have hH_cont : Continuous H :=
    (((hk0.comp continuous_fst).mul (hGext.comp continuous_fst)).sub
      (hG'ext.comp continuous_fst)).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨH continuous_snd)
  obtain ⟨w, hw_cont, hw_fix⟩ :=
    exists_unique_bielecki_linear_fixed hG.continuousOn hF.continuousOn hH_cont.continuousOn
  let wext := extSimp w; have hwext : Continuous wext := continuous_extSimp hw_cont
  let U : ℝ × ℝ → ℝ := fun q ↦ k0 q.2 + ∫ r in (0 : ℝ)..q.1, wext (r, q.2)
  have hU_cont : Continuous U := (hk0.comp continuous_snd).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun q r ↦ wext (r, q.2))
      (hwext.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst)
  have hU_dα : ∀ β ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc 0 (1 - β),
      HasDerivWithinAt (fun r ↦ U (r, β)) (w (α, β)) (Icc 0 (1 - β)) α := by
    intro β hβ α hα
    have hc : Continuous fun r : ℝ ↦ wext (r, β) :=
      hwext.comp (continuous_id.prodMk continuous_const)
    have hd := ((hasDerivAt_const α (k0 β)).add
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 α)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)).hasDerivWithinAt
      (s := Icc 0 (1 - β))
    rw [zero_add] at hd
    exact hd.congr_deriv (by simp [wext, extSimp, retractCharSimplex_of_mem
      (show (α, β) ∈ backsteppingCharSimplex from ⟨hα.1, hβ.1, by linarith [hα.2]⟩)])
  have hshift_int_cont : ∀ {u : ℝ × ℝ → ℝ}, Continuous u →
      Continuous fun p : ℝ × ℝ ↦ ∫ ξ in p.2..(p.1 + p.2), u (p.1 + p.2 - ξ, ξ) * Fext (ξ, p.2) :=
    fun {u} hu ↦ continuous_parametric_intervalIntegral_both continuous_snd
      (continuous_fst.add continuous_snd)
      ((hu.comp ((((continuous_fst.comp continuous_fst).add
        (continuous_snd.comp continuous_fst)).sub continuous_snd).prodMk continuous_snd)).mul
        (hFext.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  have hshift_int_eq : ∀ {u u' : ℝ × ℝ → ℝ}, (∀ q ∈ backsteppingCharSimplex, u q = u' q) →
      ∀ {α s : ℝ}, (α, s) ∈ backsteppingCharSimplex →
        (∫ ξ in s..(α + s), u (α + s - ξ, ξ) * Fext (ξ, s)) =
          ∫ ξ in s..(α + s), u' (α + s - ξ, ξ) * F ξ s := by
    intro u u' hu α s hq
    simp only [mem_backsteppingCharSimplex] at hq
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le (by linarith [hq.1])] at hξ
    rw [hu _ ⟨sub_nonneg.mpr hξ.2, hq.2.1.trans hξ.1, by linarith [hq.2.2]⟩]
    simp [Fext, extTri, backsteppingTriangleRetract_of_mem
      (show (ξ, s) ∈ backsteppingTriangle from ⟨hq.2.1, hξ.1, hξ.2.trans hq.2.2⟩)]
  have hU_sol : IsBacksteppingCharKernelSol G F U := by
    refine ⟨hU_cont.continuousOn, fun q hq ↦ ?_⟩
    simp only [mem_backsteppingCharSimplex] at hq
    have hq2 : q.2 ∈ Icc 0 1 := ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩
    have hd_op : ∀ α ∈ Icc 0 (1 - q.2),
        HasDerivWithinAt (fun r ↦ backsteppingCharOp G F U (r, q.2))
          (w (α, q.2)) (Icc 0 (1 - q.2)) α := by
      intro α hα
      rcases eq_or_lt_of_le hq2.2 with hq2_1 | hq2_lt
      · have h0 : 1 - q.2 = 0 := by linarith
        have hα0 : α = 0 := by linarith [hα.1, hα.2]
        subst hα0; rw [h0, Icc_self]
        simpa [hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton] using
          tendsto_pure_nhds (fun x' : ℝ ↦ |x'|⁻¹ *
            |backsteppingCharOp G F U (x', q.2) - backsteppingCharOp G F U (0, q.2) -
              x' * w (0, q.2)|) (0 : ℝ)
      · have hα01 : α ∈ Icc 0 1 := ⟨hα.1, by linarith [hα.2, hq2.1]⟩
        have hd1 : HasDerivWithinAt (fun r ↦ ∫ η in (0 : ℝ)..r, U (r - η, η) * G η)
            (k0 α * Gext α + ∫ η in (0 : ℝ)..α, w (α - η, η) * G η) (Icc 0 (1 - q.2)) α := by
          have h1 := hasDerivWithinAt_volterra_integral_IccAB (sub_pos.mpr hq2_lt)
            (K := fun p ↦ U (p.1 - p.2, p.2)) (Kσ := fun p ↦ w (p.1 - p.2, p.2)) (v := G)
            (hU_cont.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)).continuousOn
            (hw_cont.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd).continuousOn
              fun p hp ↦ ⟨sub_nonneg.mpr hp.2.1, hp.1, by linarith [hp.2.2]⟩)
            (fun η hη r hr ↦ by
              simpa [sub_sub_cancel, Function.comp_def] using
                (hU_dα η ⟨hη.1, hη.2.trans (by linarith [hq2.1])⟩ (r - η)
                  ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩).comp r
                  (by simpa using ((hasDerivAt_id' r).sub_const η).hasDerivWithinAt :
                    HasDerivWithinAt (fun r' ↦ r' - η) 1 (Icc η (1 - q.2)) r)
                  fun r' (hr' : r' ∈ Icc η (1 - q.2)) ↦
                    ⟨sub_nonneg.mpr hr'.1, by linarith [hr'.2]⟩)
            (hG.continuousOn.mono (Icc_subset_Icc_right (by linarith [hq2.1]))) hα
          exact h1.congr_deriv (by simp [U, k0, Gext, extIcc01, extSimp, retractCharSimplex_of_mem
            (show ((0 : ℝ), α) ∈ backsteppingCharSimplex from
              ⟨le_rfl, hα01.1, by linarith [hα01.2]⟩), projIcc_of_mem zero_le_one hα01])
        have hd2 : HasDerivWithinAt G (G'ext α) (Icc 0 (1 - q.2)) α := by
          simpa [G'ext, extIcc01, G', projIcc_of_mem zero_le_one hα01] using
            (hG_diff α hα01).hasDerivWithinAt.mono (Icc_subset_Icc_right (by linarith [hq2.1]))
        have hF_ext_eq : ∀ {r : ℝ}, r ∈ Icc 0 (1 - q.2) →
            (∫ s in (0 : ℝ)..q.2,
              ((∫ ξ in s..(r + s), U (r + s - ξ, ξ) * Fext (ξ, s)) - Fext (r + s, s))) =
              ∫ s in (0 : ℝ)..q.2,
                ((∫ ξ in s..(r + s), U (r + s - ξ, ξ) * F ξ s) - F (r + s) s) := fun {r} hr ↦
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hq2.1] at hs
            rw [hshift_int_eq (fun _ _ ↦ rfl) ⟨hr.1, hs.1, by linarith [hr.2, hs.2]⟩]
            simp [Fext, extTri, backsteppingTriangleRetract_of_mem
              (show (r + s, s) ∈ backsteppingTriangle from
                ⟨hs.1, by linarith [hr.1], by linarith [hs.2, hr.2]⟩)]
        have hd34 : HasDerivWithinAt
            (fun r ↦ ∫ s in (0 : ℝ)..q.2,
              ((∫ ξ in s..(r + s), U (r + s - ξ, ξ) * F ξ s) - F (r + s) s))
            (∫ s in (0 : ℝ)..q.2,
              (ΨH (α, q.2) s + ∫ ξ in s..(α + s), wext (α + s - ξ, ξ) * Fext (ξ, s)))
            (Icc 0 (1 - q.2)) α :=
          (hasDerivWithinAt_integral_const_limits
            (F := fun s r ↦ (∫ ξ in s..(r + s), U (r + s - ξ, ξ) * Fext (ξ, s)) - Fext (r + s, s))
            (Ft := fun s r ↦
              ΨH (r, q.2) s + ∫ ξ in s..(r + s), wext (r + s - ξ, ξ) * Fext (ξ, s))
            (((hshift_int_cont hU_cont).comp (continuous_snd.prodMk continuous_fst)).sub
              (hFext.comp ((continuous_snd.add continuous_fst).prodMk continuous_fst))).continuousOn
            ((hΨH.comp ((continuous_snd.prodMk continuous_const).prodMk continuous_fst)).add
              ((hshift_int_cont hwext).comp (continuous_snd.prodMk continuous_fst))).continuousOn
            (fun s hs r hr ↦ by
              have htri_pt : (r + s, s) ∈ backsteppingTriangle :=
                ⟨hs.1, by linarith [hr.1], by linarith [hs.2, hr.2]⟩
              have htri := hasDerivWithinAt_tri_integral_upper
                (K₁ := fun p ↦ U (p.1 - p.2, p.2)) (K₁σ := fun p ↦ wext (p.1 - p.2, p.2))
                (K₂ := Fext) (y := s) (σ := r + s)
                (hU_cont.comp
                  ((continuous_fst.sub continuous_snd).prodMk continuous_snd)).continuousOn
                (hwext.comp
                  ((continuous_fst.sub continuous_snd).prodMk continuous_snd)).continuousOn
                (fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) v (hv : v ∈ Icc ξ 1) ↦ by
                  simpa [wext, extSimp, retractCharSimplex_of_mem
                    (show (v - ξ, ξ) ∈ backsteppingCharSimplex from
                      ⟨sub_nonneg.mpr hv.1, hξ.1, by linarith [hv.2]⟩),
                    sub_sub_cancel, Function.comp_def] using
                    (hU_dα ξ hξ (v - ξ) ⟨sub_nonneg.mpr hv.1, by linarith [hv.2]⟩).comp v
                      (by simpa using ((hasDerivAt_id' v).sub_const ξ).hasDerivWithinAt :
                        HasDerivWithinAt (fun v' ↦ v' - ξ) 1 (Icc ξ 1) v)
                      fun v' (hv' : v' ∈ Icc ξ 1) ↦
                        (⟨sub_nonneg.mpr hv'.1, by linarith [hv'.2]⟩ : v' - ξ ∈ Icc 0 (1 - ξ)))
                (hFext.continuousOn : ContinuousOn Fext backsteppingTriangle)
                ⟨hs.1, hs.2.trans hq2.2⟩ ⟨by linarith [hr.1], by linarith [hs.2, hr.2]⟩
              have hd_F : HasDerivWithinAt (fun r' ↦ Fext (r' + s, s)) (Fσext (r + s, s))
                  (Icc 0 (1 - q.2)) r := by
                have hc : HasDerivWithinAt (fun r' ↦ F (r' + s) s) (Fσext (r + s, s))
                    (Icc 0 (1 - q.2)) r := by
                  simpa [Fσext, extTri, backsteppingTriangleRetract_of_mem htri_pt,
                    Function.comp_def] using
                    (hFσ_d htri_pt).comp r ((hasDerivAt_id' r).add_const s).hasDerivWithinAt
                      fun r' (hr' : r' ∈ Icc 0 (1 - q.2)) ↦
                        ⟨by linarith [hr'.1], by linarith [hs.2, hr'.2]⟩
                exact hc.congr
                  (fun r' hr' ↦ by simp [Fext, extTri, backsteppingTriangleRetract_of_mem
                    (show (r' + s, s) ∈ backsteppingTriangle from
                      ⟨hs.1, by linarith [hr'.1], by linarith [hs.2, hr'.2]⟩)])
                  (by simp [Fext, extTri, backsteppingTriangleRetract_of_mem htri_pt])
              refine ((htri.comp r ((hasDerivAt_id' r).add_const s).hasDerivWithinAt
                fun r' (hr' : r' ∈ Icc 0 (1 - q.2)) ↦
                  ⟨by linarith [hr'.1], by linarith [hs.2, hr'.2]⟩).sub hd_F).congr_deriv ?_
              simp [ΨH, U, k0, extSimp, retractCharSimplex_of_mem
                (show ((0 : ℝ), r + s) ∈ backsteppingCharSimplex from
                  ⟨le_rfl, by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩)]; ring)
            ⟨le_rfl, hq2.1⟩ ⟨hq2.1, le_rfl⟩ hα).congr
            (fun _ hr ↦ (hF_ext_eq hr).symm) (hF_ext_eq hα).symm
        refine (((hd1.sub hd2).add hd34).congr
          (fun r _ ↦ by simp only [backsteppingCharOp_apply, Pi.add_apply, Pi.sub_apply])
          (by simp only [backsteppingCharOp_apply, Pi.add_apply, Pi.sub_apply])).congr_deriv ?_
        rw [hw_fix (α, q.2) ⟨hα.1, hq2.1, by linarith [hα.2]⟩]
        simp only [bieleckiLinearOp, H]
        rw [intervalIntegral.integral_add
          (f := fun s ↦ ΨH (α, q.2) s)
          (g := fun s ↦ ∫ ξ in s..(α + s), wext (α + s - ξ, ξ) * Fext (ξ, s))
          ((hΨH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 q.2)
          (((hshift_int_cont hwext).comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable 0 q.2)]
        have heq_w : (∫ s in (0 : ℝ)..q.2, ∫ ξ in s..(α + s), w (α + s - ξ, ξ) * F ξ s) =
            ∫ s in (0 : ℝ)..q.2, ∫ ξ in s..(α + s), wext (α + s - ξ, ξ) * Fext (ξ, s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hq2.1] at hs
            exact (hshift_int_eq (fun p hp ↦ by simp [wext, extSimp, retractCharSimplex_of_mem hp])
              ⟨hα.1, hs.1, by linarith [hα.2, hs.2]⟩).symm
        rw [heq_w]; ring
    have hop_cont : ContinuousOn (fun r ↦ backsteppingCharOp G F U (r, q.2)) (Icc 0 (1 - q.2)) :=
      (continuousOn_backsteppingCharOp hG.continuousOn hF.continuousOn hU_cont.continuousOn).comp
        (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hr.1, hq2.1, by linarith [hr.2]⟩
    have hftc := integral_sub_eq_of_hasDerivWithinAt_Icc hop_cont
      (hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun r (hr : r ∈ Icc 0 (1 - q.2)) ↦
          (⟨hr.1, hq2.1, by linarith [hr.2]⟩ : (r, q.2) ∈ backsteppingCharSimplex))
      hd_op ⟨le_rfl, sub_nonneg.mpr hq2.2⟩ ⟨hq.1, by linarith [hq.2.2]⟩
    have hop0 : backsteppingCharOp G F U (0, q.2) = k0 q.2 := by
      simp only [backsteppingCharOp_apply, intervalIntegral.integral_same, zero_add, zero_sub,
        intervalIntegral.integral_neg, k0, kTilde, extSimp, retractCharSimplex_of_mem
        (show ((0 : ℝ), q.2) ∈ backsteppingCharSimplex from ⟨le_rfl, hq2.1, by linarith [hq.2.2]⟩)]
      rw [backsteppingCharKernel_zero_fst hG.continuousOn hF.continuousOn hq2]; ring
    have hU_eq : U q = k0 q.2 + ∫ r in (0 : ℝ)..q.1, w (r, q.2) := by
      dsimp [U]; congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hq.1] at hr
      simp [wext, extSimp, retractCharSimplex_of_mem
        (show (r, q.2) ∈ backsteppingCharSimplex from ⟨hr.1, hq2.1, by linarith [hr.2, hq.2.2]⟩)]
    simp only [Function.comp_def, id_eq] at hftc; linarith
  have hUk_eq : EqOn U kTilde backsteppingCharSimplex :=
    hU_sol.eqOn hG.continuousOn hF.continuousOn hk_sol
  let uβ : ℝ × ℝ → ℝ := fun q ↦
    (∫ ξ in q.2..(q.1 + q.2), kTilde (q.1 + q.2 - ξ, ξ) * F ξ q.2) - F (q.1 + q.2) q.2
  let kText := extSimp kTilde; have hkText : Continuous kText := continuous_extSimp hk_sol.1
  let gβ : ℝ → ℝ → ℝ := fun α s ↦
    (∫ ξ in s..(α + s), kText (α + s - ξ, ξ) * Fext (ξ, s)) - Fext (α + s, s)
  have hgβ_cont : Continuous gβ.uncurry := (hshift_int_cont hkText).sub
    (hFext.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd))
  have hgβ_eq : ∀ {α s : ℝ}, (α, s) ∈ backsteppingCharSimplex → gβ α s = uβ (α, s) := by
    intro α s hq; dsimp [gβ, uβ]; congr 1
    · exact hshift_int_eq (fun p hp ↦ by simp [kText, extSimp, retractCharSimplex_of_mem hp]) hq
    · simp [Fext, extTri, backsteppingTriangleRetract_of_mem
        (show (α + s, s) ∈ backsteppingTriangle from ⟨hq.2.1, by linarith [hq.1], hq.2.2⟩)]
  refine ⟨w, uβ, hw_cont,
    hgβ_cont.continuousOn.congr fun q (hq : q ∈ backsteppingCharSimplex) ↦ (hgβ_eq hq).symm,
    fun _ ↦ rfl, ?_, ?_⟩
  · intro β hβ α hα
    exact (hU_dα β hβ α hα).congr
      (fun r hr ↦ (hUk_eq (show (r, β) ∈ backsteppingCharSimplex from
        ⟨hr.1, hβ.1, by linarith [hr.2]⟩)).symm)
      ((hUk_eq (show (α, β) ∈ backsteppingCharSimplex from
        ⟨hα.1, hβ.1, by linarith [hα.2]⟩)).symm)
  · intro α hα β hβ
    have hc : Continuous (gβ α) := hgβ_cont.comp (continuous_const.prodMk continuous_id)
    let C₀ := (∫ η in (0 : ℝ)..α, kTilde (α - η, η) * G η) - G α
    let evalβ : ℝ → ℝ := fun s ↦ C₀ + ∫ τ in (0 : ℝ)..s, gβ α τ
    have heval : ∀ {s : ℝ}, s ∈ Icc 0 (1 - α) → evalβ s = backsteppingCharKernel G F (α, s) := by
      intro s hs
      rw [hk_sol.2 (α, s) ⟨hα.1, hs.1, by linarith [hs.2]⟩, backsteppingCharOp_apply]
      dsimp only [evalβ, C₀]; congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hs.1] at hτ
      exact hgβ_eq ⟨hα.1, hτ.1, by linarith [hτ.2, hs.2]⟩
    have hd : HasDerivAt evalβ (gβ α β) β :=
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 β)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add C₀
    rw [← hgβ_eq ⟨hα.1, hβ.1, by linarith [hβ.2]⟩]
    exact hd.hasDerivWithinAt.congr (fun _ hs ↦ (heval hs).symm) (heval hβ).symm

/-- Joint $C^1$ regularity of the characteristic backstepping kernel $\tilde{k}(\alpha, \beta)$ on
$\Delta = \{(\alpha, \beta) : 0 \le \alpha,\, 0 \le \beta,\, \alpha + \beta \le 1\}$ when
$G \in C^1([0, 1])$ and $F \in C^1(\mathcal{T})$. -/
theorem contDiffOn_backsteppingCharKernel {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle) :
    ContDiffOn ℝ 1 (backsteppingCharKernel G F) backsteppingCharSimplex := by
  obtain ⟨uα, uβ, huα_cont, huβ_cont, _, huα, huβ⟩ := exists_charKernel_partial_derivs hG hF
  exact contDiffOn_backsteppingCharSimplex_of_partial_derivs
    (continuousOn_backsteppingCharKernel hG.continuousOn hF.continuousOn)
    huα_cont huβ_cont huα huβ

/-- Joint $C^1$ regularity of the triangular backstepping kernel $k(\sigma, y)$ on
$\mathcal{T} = \{(\sigma, y) : 0 \le y \le \sigma \le 1\}$ when $G \in C^1([0, 1])$ and
$F \in C^1(\mathcal{T})$. -/
theorem contDiffOn_backsteppingKernel {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle) :
    ContDiffOn ℝ 1 (backsteppingKernel G F) backsteppingTriangle :=
  ((contDiffOn_backsteppingCharKernel hG hF).comp
    ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd).contDiffOn
    mapsTo_backsteppingTriangleToChar).congr fun _ _ ↦ rfl

/-- Classical Goursat partial differential equation for $k(\sigma, y)$ on
$\mathrm{int}(\mathcal{T})$:
$$
  \partial_\sigma k(\sigma, y) + \partial_y k(\sigma, y)
    = \int_y^\sigma k(\sigma, \xi)\,F(\xi, y)\,\mathrm{d}\xi - F(\sigma, y).
$$ -/
theorem backsteppingKernel_goursat_pde {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle)
    {p : ℝ × ℝ} (hp : p ∈ interior backsteppingTriangle) :
    deriv (fun σ' ↦ backsteppingKernel G F (σ', p.2)) p.1 +
      deriv (fun y' ↦ backsteppingKernel G F (p.1, y')) p.2 =
      (∫ ξ in p.2..p.1, backsteppingKernel G F (p.1, ξ) * F ξ p.2) - F p.1 p.2 := by
  obtain ⟨_, uβ, _, _, huβ_eq, _, huβ⟩ := exists_charKernel_partial_derivs hG hF
  have hkT_cd := contDiffOn_backsteppingCharKernel hG hF
  let L := fderivWithin ℝ (backsteppingCharKernel G F) backsteppingCharSimplex
    (backsteppingTriangleToChar p)
  have hL_char : HasFDerivWithinAt (backsteppingCharKernel G F) L backsteppingCharSimplex
      (backsteppingTriangleToChar p) :=
    ((hkT_cd.differentiableOn (by simp)) _
      (mapsTo_backsteppingTriangleToChar (interior_subset hp))).hasFDerivWithinAt
  have hφ : HasFDerivAt backsteppingTriangleToChar
      ((ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa [backsteppingTriangleToChar_def] using
      (hasFDerivAt_fst.sub hasFDerivAt_snd).prodMk hasFDerivAt_snd
  have hat : HasFDerivAt (backsteppingKernel G F)
      (L.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    ((hL_char.comp p hφ.hasFDerivWithinAt mapsTo_backsteppingTriangleToChar).congr
      (fun _ _ ↦ rfl) rfl).hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)
  have hdσ_raw := hat.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hdσ : HasDerivAt (fun σ' ↦ backsteppingKernel G F (σ', p.2)) (L (1, 0)) p.1 := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
      using hdσ_raw
  have hdy_raw := hat.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hdy : HasDerivAt (fun y' ↦ backsteppingKernel G F (p.1, y')) (L (-1, 1)) p.2 := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
      using hdy_raw
  rw [hdσ.deriv, hdy.deriv, ← ContinuousLinearMap.map_add,
    show (((1 : ℝ), (0 : ℝ)) + ((-1 : ℝ), (1 : ℝ))) = ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  have hp_int := hp; rw [interior_backsteppingTriangle_eq] at hp_int
  have hα : p.1 - p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hp_int.2.1], by linarith [hp_int.1, hp_int.2.2]⟩
  have hβ_le : p.2 ∈ Icc (0 : ℝ) (1 - (p.1 - p.2)) := ⟨hp_int.1.le, by linarith [hp_int.2.2]⟩
  have hcurve : HasDerivWithinAt (fun s ↦ backsteppingCharKernel G F (p.1 - p.2, s))
      (L (0, 1)) (Icc 0 (1 - (p.1 - p.2))) p.2 :=
    (by simpa [backsteppingTriangleToChar_apply] using hL_char :
      HasFDerivWithinAt (backsteppingCharKernel G F) L backsteppingCharSimplex
        (p.1 - p.2, p.2)).comp_hasDerivWithinAt p.2
      ((hasDerivAt_const p.2 (p.1 - p.2)).prodMk (hasDerivAt_id' p.2)).hasDerivWithinAt
      fun s (hs : s ∈ Icc 0 (1 - (p.1 - p.2))) ↦ ⟨hα.1, hs.1, by linarith [hs.2]⟩
  have hu_diff := uniqueDiffOn_Icc (by linarith [hp_int.1, hp_int.2.2]) p.2 hβ_le
  rw [(hcurve.derivWithin hu_diff).symm.trans ((huβ (p.1 - p.2) hα p.2 hβ_le).derivWithin hu_diff),
    huβ_eq]
  simp [backsteppingKernel_apply, sub_add_cancel]

end KernelRegularity

end BacksteppingKernel
