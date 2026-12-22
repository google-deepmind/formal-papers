module

public import PaperLib.Analysis.PDE.BacksteppingKernel.Regularity
public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scalar Volterra Resolvent Kernel and Inverse Backstepping Transform

Scalar Volterra resolvent kernel $r(\sigma, y)$ associated with the 1D normalized hyperbolic
backstepping kernel $k(\sigma, y)$ on $\mathcal{T} = \{(\sigma, y) : 0 \le y \le \sigma \le 1\}$,
two-sided resolvent equations, mutual Volterra inversion, $C^1$ regularity, dual Goursat PDE, and
$C^1$ preservation under the inverse backstepping transform.

## Main declarations

* `BacksteppingKernel.backsteppingResolventKernel`,
  `BacksteppingKernel.continuousOn_backsteppingResolventKernel`,
  `BacksteppingKernel.backsteppingResolventKernel_sub_eq_integral_right`,
  `BacksteppingKernel.backsteppingResolventKernel_sub_eq_integral_left`,
  `BacksteppingKernel.backsteppingResolventKernel_zero_snd`,
  `BacksteppingKernel.contDiffOn_backsteppingResolventKernel`,
  `BacksteppingKernel.backsteppingResolventKernel_goursat_pde`.
* `BacksteppingKernel.backsteppingInverseTransform`,
  `BacksteppingKernel.backsteppingInverseTransform_backsteppingTransform`,
  `BacksteppingKernel.backsteppingTransform_backsteppingInverseTransform`,
  `BacksteppingKernel.contDiffOn_backsteppingInverseTransform_Icc`,
  `BacksteppingKernel.contDiffOn_backsteppingInverseTransform`.

## References

* Mohamed Camil Belhadjoudja, *Backstepping Control of First-Order Hyperbolic Equations in
  Arbitrary Dimensions with Non-Trapping Characteristics*, arXiv:2605.25217 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace BacksteppingKernel

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Extension and Fubini Helpers -/

section Helpers

private def extTri (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f (backsteppingTriangleRetract p)

private def extIcc01 (g : ℝ → ℝ) (x : ℝ) : ℝ := g (projIcc 0 1 zero_le_one x)

private lemma continuous_extTri {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f backsteppingTriangle) :
    Continuous (extTri f) := by
  have hret : Continuous backsteppingTriangleRetract := by
    rw [backsteppingTriangleRetract_def]
    have hden : ∀ q : ℝ × ℝ, max 1 (max 0 q.1 + max 0 q.2) ≠ 0 :=
      fun _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have hmid : Continuous fun q : ℝ × ℝ ↦
        (max 0 q.1 / max 1 (max 0 q.1 + max 0 q.2),
         max 0 q.2 / max 1 (max 0 q.1 + max 0 q.2)) :=
      (Continuous.div (by fun_prop) (by fun_prop) hden).prodMk
        (Continuous.div (by fun_prop) (by fun_prop) hden)
    exact continuous_backsteppingCharToTriangle.comp
      (hmid.comp continuous_backsteppingTriangleToChar)
  exact hf.comp_continuous hret fun p ↦ mapsTo_backsteppingTriangleRetract (mem_univ p)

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

private lemma integral_sub_eq_of_hasDerivWithinAt_Icc {a b : ℝ}
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) :
    f x - f x₀ = ∫ t in x₀..x, g t := by
  have hle : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → f v - f u = ∫ t in u..v, g t :=
    fun {u v} hau huv hvb ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv (hf.mono (Icc_subset_Icc hau hvb))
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
          (isOpen_lt continuous_fst continuous_const)), by norm_num⟩⟩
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
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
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
      (∀ t ∈ uIcc u v, |g' t - g'₀| ≤ ε / 2) → |g v - g u - g'₀ * (v - u)| ≤ (ε / 2) * |v - u| := by
    intro g g' g'₀ u v hg hg' hgd hbd
    have hftc := integral_sub_eq_of_hasDerivWithinAt_Icc hg hg' hgd left_mem_uIcc right_mem_uIcc
    have heq : g v - g u - g'₀ * (v - u) = ∫ t in u..v, (g' t - g'₀) := by
      rw [hftc, intervalIntegral.integral_sub hg'.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [heq, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      by rw [Real.norm_eq_abs]; exact hbd t (uIoc_subset_uIcc ht)
  have huIcc_ball : ∀ {a b c : ℝ}, |a - c| < b → ∀ t ∈ uIcc a c, |t - c| < b := fun ha t ht ↦ by
    rcases mem_uIcc.mp ht with _ | _ <;> rw [abs_lt] at ha ⊢ <;> constructor <;> linarith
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
      |p.1 - m.1| + |m.1 - p₀.1| = |p.1 - p₀.1| → |p.2 - m.2| + |m.2 - p₀.2| = |p.2 - p₀.2| →
      |f p - f p₀ - (fx p₀ * (p.1 - p₀.1) + fy p₀ * (p.2 - p₀.2))| ≤ ε * ‖p - p₀‖ := by
    intro m hm1 hm2 hx_add hy_add
    have hsplit : f p - f p₀ - (fx p₀ * (p.1 - p₀.1) + fy p₀ * (p.2 - p₀.2)) =
        (f m - f p₀ - (fx p₀ * (m.1 - p₀.1) + fy p₀ * (m.2 - p₀.2))) +
          (f p - f m - (fx p₀ * (p.1 - m.1) + fy p₀ * (p.2 - m.2))) := by ring
    calc |f p - f p₀ - (fx p₀ * (p.1 - p₀.1) + fy p₀ * (p.2 - p₀.2))|
        ≤ |f m - f p₀ - (fx p₀ * (m.1 - p₀.1) + fy p₀ * (m.2 - p₀.2))| +
            |f p - f m - (fx p₀ * (p.1 - m.1) + fy p₀ * (p.2 - m.2))| := by
          rw [hsplit]; exact abs_add_le _ _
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
        · refine Or.inl ⟨fun r hr ↦ ?_, fun s hs ↦ ?_⟩ <;> rcases mem_uIcc.mp ‹_› with _ | _ <;>
            exact ⟨by linarith [ha.1, hb.1], by linarith [hab, ha.2.1, hb.2.1],
              by linarith [ha.2.2, hb.2.2]⟩
        · refine Or.inr ⟨fun s hs ↦ ?_, fun r hr ↦ ?_⟩ <;> rcases mem_uIcc.mp ‹_› with _ | _ <;>
            exact ⟨by linarith [ha.1, hb.1], by linarith [hba, ha.2.1, hb.2.1],
              by linarith [ha.2.2, hb.2.2]⟩) hp₀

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
      (fun _ hp₁ _ hp₂ ↦ Or.inl ⟨fun _ hr ↦ ⟨uIcc_subset_Icc hp₁.1 hp₂.1 hr, hp₁.2⟩,
        fun _ hs ↦ ⟨hp₂.1, uIcc_subset_Icc hp₁.2 hp₂.2 hs⟩⟩) hp₀

private def triAB (a b : ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}

private lemma hasDerivWithinAt_volterra_integral_IccAB {a b : ℝ} (_hab : a < b)
    {K Kσ : ℝ × ℝ → ℝ} {v : ℝ → ℝ}
    (hK_cont : ContinuousOn K (triAB a b)) (hKσ_cont : ContinuousOn Kσ (triAB a b))
    (hKσ : ∀ y ∈ Icc a b, ∀ σ ∈ Icc y b,
      HasDerivWithinAt (fun σ' ↦ K (σ', y)) (Kσ (σ, y)) (Icc y b) σ)
    (hv : ContinuousOn v (Icc a b)) {σ : ℝ} (hσ : σ ∈ Icc a b) :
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
      fun t ht ↦ ((((hasDerivAt_id' t).sub_const y).mul_const (Kσ (y, y))).const_add
        (K (y, y))).congr_deriv (one_mul _) |>.hasDerivWithinAt.congr
        (fun u hu ↦ by dsimp [K_ext]; split_ifs with hle <;> [simp [le_antisymm hu.2 hle]; rfl])
        (by dsimp [K_ext]; split_ifs with hle <;> [simp [le_antisymm ht.2 hle]; rfl])
    have hd_right : ∀ t ∈ Icc y b, HasDerivWithinAt (K_ext y) (Kσ (t, y)) (Icc y b) t :=
      fun t ht ↦ (hKσ y hy t ht).congr (fun u hu ↦ by simp [K_ext, hu.1]) (by simp [K_ext, ht.1])
    rcases lt_trichotomy r y with hlt | heq | hgt
    · simpa [Kσ_ext, not_le.mpr hlt] using (hd_left r ⟨hr.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Iic_mem_nhds hlt))
          fun u hu ↦ ⟨hu.1.1, hu.2⟩)
    · subst heq; have hd := (hd_left r ⟨hy.1, le_rfl⟩).union (hd_right r ⟨le_rfl, hy.2⟩)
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

private lemma partial_derivs_of_contDiffOn {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) :
    ∃ fx fy : ℝ × ℝ → ℝ, ContinuousOn fx S ∧ ContinuousOn fy S ∧ ∀ p ∈ S,
      HasFDerivWithinAt f
        (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p • ContinuousLinearMap.snd ℝ ℝ ℝ) S p := by
  obtain ⟨hdiff, _, hcont⟩ := (contDiffOn_succ_iff_fderivWithin (n := 0) hS).mp hf
  have hcont' := contDiffOn_zero.mp hcont
  let fx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ f S p (1, 0)
  let fy : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ f S p (0, 1)
  refine ⟨fx, fy, hcont'.clm_apply continuousOn_const, hcont'.clm_apply continuousOn_const, ?_⟩
  intro p hp
  have hlin : fderivWithin ℝ f S p =
      fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    have hv : ((v₁, v₂) : ℝ × ℝ) = v₁ • (1, 0) + v₂ • (0, 1) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul]; simp [fx, fy, smul_eq_mul, mul_comm]
  rw [← hlin]; exact (hdiff p hp).hasFDerivWithinAt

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

end Helpers

/-! ### 2. Scalar Volterra Resolvent Kernel and Mutual Inversion -/

section ResolventAndInverse

private def volterraScalarKernel (k : ℝ × ℝ → ℝ) (σ y : ℝ) : ℝ →L[ℝ] ℝ :=
  extTri k (σ, y) • ContinuousLinearMap.id ℝ ℝ

private lemma continuousOn_volterraScalarKernel {k : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k backsteppingTriangle) :
    ContinuousOn (Function.uncurry (volterraScalarKernel k)) (Icc 0 1 ×ˢ Icc 0 1) :=
  (continuous_extTri hk).continuousOn.smul continuousOn_const

/-- Scalar Volterra resolvent kernel $r_{G, F}(\sigma, y)$ associated with the triangular
backstepping kernel $k_{G, F}(\sigma, y)$ on
$\mathcal{T} = \{(\sigma, y) : 0 \le y \le \sigma \le 1\}$. -/
@[expose] def backsteppingResolventKernel (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  MeasureTheory.volterraResolventKernel
    (fun σ y ↦ backsteppingKernel G F (backsteppingTriangleRetract (σ, y)) •
      ContinuousLinearMap.id ℝ ℝ) p.1 p.2 1

/-- Definitional equation for `backsteppingResolventKernel`. -/
theorem backsteppingResolventKernel_def :
    backsteppingResolventKernel = fun G F p ↦
      MeasureTheory.volterraResolventKernel
        (fun σ y ↦ backsteppingKernel G F (backsteppingTriangleRetract (σ, y)) •
          ContinuousLinearMap.id ℝ ℝ) p.1 p.2 1 := rfl

/-- Pointwise evaluation of `backsteppingResolventKernel`. -/
@[simp, grind =] theorem backsteppingResolventKernel_apply (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (p : ℝ × ℝ) :
    backsteppingResolventKernel G F p =
      MeasureTheory.volterraResolventKernel
        (fun σ y ↦ backsteppingKernel G F (backsteppingTriangleRetract (σ, y)) •
          ContinuousLinearMap.id ℝ ℝ) p.1 p.2 1 := rfl

/-- Joint continuity of `backsteppingResolventKernel G F` on `backsteppingTriangle`. -/
theorem continuousOn_backsteppingResolventKernel {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    ContinuousOn (backsteppingResolventKernel G F) backsteppingTriangle :=
  ((MeasureTheory.continuousOn_volterraResolventKernel zero_le_one
    (continuousOn_volterraScalarKernel (continuousOn_backsteppingKernel hG hF))).clm_apply
    continuousOn_const).mono backsteppingTriangle_subset_unitSquare

private lemma continuousOn_volterraResolvent_left_comp {K : ℝ → ℝ → ℝ →L[ℝ] ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    {σ y : ℝ} (hy : 0 ≤ y) (hyσ : y ≤ σ) (hσ : σ ≤ 1) :
    ContinuousOn (fun τ : ℝ ↦ MeasureTheory.volterraResolventKernel K σ τ ∘SL K τ y)
      (Icc y σ) := by
  have hR := MeasureTheory.continuousOn_volterraResolventKernel zero_le_one hK
  have hmap1 : MapsTo (fun τ : ℝ ↦ (σ, τ)) (Icc y σ) (Icc 0 1 ×ˢ Icc 0 1) := fun _ hτ ↦
    ⟨⟨hy.trans hyσ, hσ⟩, ⟨hy.trans hτ.1, hτ.2.trans hσ⟩⟩
  have hmap2 : MapsTo (fun τ : ℝ ↦ (τ, y)) (Icc y σ) (Icc 0 1 ×ˢ Icc 0 1) := fun _ hτ ↦
    ⟨⟨hy.trans hτ.1, hτ.2.trans hσ⟩, ⟨hy, hyσ.trans hσ⟩⟩
  exact (hR.comp (continuousOn_const.prodMk continuousOn_id) hmap1).clm_comp
    (hK.comp (continuousOn_id.prodMk continuousOn_const) hmap2)

private lemma volterraScalarKernel_eq_sub {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1)) (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    (leftMode : Bool) {p : ℝ × ℝ} (hp : p ∈ backsteppingTriangle) :
    backsteppingResolventKernel G F p - backsteppingKernel G F p =
      ∫ τ in p.2..p.1,
        (if leftMode then backsteppingResolventKernel G F (p.1, τ) * backsteppingKernel G F (τ, p.2)
         else backsteppingKernel G F (p.1, τ) * backsteppingResolventKernel G F (τ, p.2)) := by
  rcases p with ⟨σ, y⟩
  have htri : (σ, y) ∈ backsteppingTriangle := hp
  simp only [mem_backsteppingTriangle] at hp
  let K := volterraScalarKernel (backsteppingKernel G F)
  have hK : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_volterraScalarKernel (continuousOn_backsteppingKernel hG hF)
  have hR := MeasureTheory.continuousOn_volterraResolventKernel zero_le_one hK
  have hmap1 : MapsTo (fun τ : ℝ ↦ (σ, τ)) (Icc y σ) (Icc 0 1 ×ˢ Icc 0 1) := fun _ hτ ↦
    ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1.trans hτ.1, hτ.2.trans hp.2.2⟩⟩
  have hmap2 : MapsTo (fun τ : ℝ ↦ (τ, y)) (Icc y σ) (Icc 0 1 ×ˢ Icc 0 1) := fun _ hτ ↦
    ⟨⟨hp.1.trans hτ.1, hτ.2.trans hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
  have hKeq : K = fun σ y ↦ backsteppingKernel G F (backsteppingTriangleRetract (σ, y)) •
      ContinuousLinearMap.id ℝ ℝ := rfl
  have hr_eq : ∀ a b : ℝ,
      MeasureTheory.volterraResolventKernel K a b 1 = backsteppingResolventKernel G F (a, b) :=
    fun a b ↦ by rw [backsteppingResolventKernel_apply, ← hKeq]
  have hlhs : (MeasureTheory.volterraResolventKernel K σ y - K σ y) 1 =
      backsteppingResolventKernel G F (σ, y) - backsteppingKernel G F (σ, y) := by
    simp only [sub_apply, K, volterraScalarKernel, extTri, backsteppingTriangleRetract_of_mem htri,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, hr_eq]
  cases leftMode
  · have hop := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      (MeasureTheory.volterraResolventKernel_sub_eq_integral_comp_right hK hp.1 hp.2.1 hp.2.2)
    have hc : ContinuousOn (fun τ : ℝ ↦ K σ τ ∘SL MeasureTheory.volterraResolventKernel K τ y)
        (Icc y σ) :=
      (hK.comp (continuousOn_const.prodMk continuousOn_id) hmap1).clm_comp
        (hR.comp (continuousOn_id.prodMk continuousOn_const) hmap2)
    have hc_ioc : IntegrableOn (fun τ : ℝ ↦ K σ τ ∘SL MeasureTheory.volterraResolventKernel K τ y)
        (Ioc y σ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.2.1).mp
        ((uIcc_of_le hp.2.1 ▸ hc).intervalIntegrable)
    rw [intervalIntegral.integral_of_le hp.2.1, ContinuousLinearMap.integral_apply hc_ioc 1,
      ← intervalIntegral.integral_of_le hp.2.1, hlhs] at hop
    refine hop.trans (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    rw [uIcc_of_le hp.2.1] at hτ
    have htri1 : (σ, τ) ∈ backsteppingTriangle := ⟨hp.1.trans hτ.1, hτ.2, hp.2.2⟩
    have h1 : K σ τ 1 = backsteppingKernel G F (σ, τ) := by
      simp [K, volterraScalarKernel, extTri, backsteppingTriangleRetract_of_mem htri1]
    have h2 : MeasureTheory.volterraResolventKernel K τ y 1 =
        backsteppingResolventKernel G F (τ, y) := hr_eq τ y
    have h3 : (K σ τ ∘SL MeasureTheory.volterraResolventKernel K τ y) 1 =
        K σ τ (MeasureTheory.volterraResolventKernel K τ y 1) := rfl
    have h4 : K σ τ (backsteppingResolventKernel G F (τ, y)) =
        backsteppingResolventKernel G F (τ, y) • K σ τ 1 := by
      simpa [smul_eq_mul, mul_one] using
        (K σ τ).map_smul (backsteppingResolventKernel G F (τ, y)) 1
    simp only [Bool.false_eq_true, ↓reduceIte, h3, h2, h4, smul_eq_mul, h1, mul_comm]
  · have hop := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      (MeasureTheory.volterraResolventKernel_sub_eq_integral_comp_left hK hp.1 hp.2.1 hp.2.2)
    have hc : ContinuousOn (fun τ : ℝ ↦ MeasureTheory.volterraResolventKernel K σ τ ∘SL K τ y)
        (Icc y σ) :=
      continuousOn_volterraResolvent_left_comp hK hp.1 hp.2.1 hp.2.2
    have hc_ioc : IntegrableOn (fun τ : ℝ ↦ MeasureTheory.volterraResolventKernel K σ τ ∘SL K τ y)
        (Ioc y σ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.2.1).mp
        ((uIcc_of_le hp.2.1 ▸ hc).intervalIntegrable)
    rw [intervalIntegral.integral_of_le hp.2.1, ContinuousLinearMap.integral_apply hc_ioc 1,
      ← intervalIntegral.integral_of_le hp.2.1, hlhs] at hop
    refine hop.trans (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    rw [uIcc_of_le hp.2.1] at hτ
    have htri2 : (τ, y) ∈ backsteppingTriangle := ⟨hp.1, hτ.1, hτ.2.trans hp.2.2⟩
    have h1 : MeasureTheory.volterraResolventKernel K σ τ 1 =
        backsteppingResolventKernel G F (σ, τ) := hr_eq σ τ
    have h2 : K τ y 1 = backsteppingKernel G F (τ, y) := by
      simp [K, volterraScalarKernel, extTri, backsteppingTriangleRetract_of_mem htri2]
    have h3 : (MeasureTheory.volterraResolventKernel K σ τ ∘SL K τ y) 1 =
        MeasureTheory.volterraResolventKernel K σ τ (K τ y 1) := rfl
    have h4 : MeasureTheory.volterraResolventKernel K σ τ (backsteppingKernel G F (τ, y)) =
        backsteppingKernel G F (τ, y) • MeasureTheory.volterraResolventKernel K σ τ 1 := by
      simpa [smul_eq_mul, mul_one] using
        (MeasureTheory.volterraResolventKernel K σ τ).map_smul (backsteppingKernel G F (τ, y)) 1
    simp only [↓reduceIte, h3, h2, h4, smul_eq_mul, h1, mul_comm]

/-- Right Volterra resolvent equation for $r = r_{G, F}$ on $\mathcal{T}$:
$$
  r(\sigma, y) - k(\sigma, y) = \int_y^\sigma k(\sigma, \tau)\,r(\tau, y)\,\mathrm{d}\tau.
$$ -/
theorem backsteppingResolventKernel_sub_eq_integral_right {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1)) (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {p : ℝ × ℝ} (hp : p ∈ backsteppingTriangle) :
    backsteppingResolventKernel G F p - backsteppingKernel G F p =
      ∫ τ in p.2..p.1, backsteppingKernel G F (p.1, τ) *
        backsteppingResolventKernel G F (τ, p.2) := by
  simpa using volterraScalarKernel_eq_sub hG hF false hp

/-- Left Volterra resolvent equation for $r = r_{G, F}$ on $\mathcal{T}$:
$$
  r(\sigma, y) - k(\sigma, y) = \int_y^\sigma r(\sigma, \tau)\,k(\tau, y)\,\mathrm{d}\tau.
$$ -/
theorem backsteppingResolventKernel_sub_eq_integral_left {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1)) (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {p : ℝ × ℝ} (hp : p ∈ backsteppingTriangle) :
    backsteppingResolventKernel G F p - backsteppingKernel G F p =
      ∫ τ in p.2..p.1, backsteppingResolventKernel G F (p.1, τ) *
        backsteppingKernel G F (τ, p.2) := by
  simpa using volterraScalarKernel_eq_sub hG hF true hp

/-- Boundary identity $r_{G, F}(\sigma, 0) = -G(\sigma)$ for all $\sigma \in [0, 1]$. -/
theorem backsteppingResolventKernel_zero_snd {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {σ : ℝ} (hσ : σ ∈ Icc 0 1) :
    backsteppingResolventKernel G F (σ, 0) = -G σ := by
  let K := volterraScalarKernel (backsteppingKernel G F)
  have hK := continuousOn_volterraScalarKernel (continuousOn_backsteppingKernel hG hF)
  let d : ℝ → ℝ := fun s ↦ backsteppingResolventKernel G F (s, 0) + G s
  have hd : MeasureTheory.IsVolterraSecondKindSolutionOn K 0 1 0 d := by
    refine ⟨((continuousOn_backsteppingResolventKernel hG hF).comp
      (continuousOn_id.prodMk continuousOn_const :
        ContinuousOn (fun s : ℝ ↦ (s, (0 : ℝ))) (Icc 0 1))
      fun s hs ↦ ⟨le_rfl, hs.1, hs.2⟩).add hG, fun s hs ↦ ?_⟩
    have hr := backsteppingResolventKernel_sub_eq_integral_right hG hF
      (p := (s, 0)) ⟨le_rfl, hs.1, hs.2⟩
    dsimp only at hr
    have hk := (isBacksteppingKernelIntegralSol_backsteppingKernel hG hF).2.2
      (s, 0) ⟨hs.1, le_rfl, by linarith [hs.2]⟩
    simp only [add_zero, backsteppingCharOp_apply, intervalIntegral.integral_same,
      sub_add_cancel] at hk
    rw [MeasureTheory.volterraOp_apply]
    simp only [K, volterraScalarKernel, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Pi.zero_apply]
    have hi1 : ContinuousOn (fun τ ↦ backsteppingKernel G F (s, τ) *
        backsteppingResolventKernel G F (τ, 0)) (Icc 0 s) :=
      ((continuousOn_backsteppingKernel hG hF).comp
        (continuousOn_const.prodMk continuousOn_id : ContinuousOn (fun τ : ℝ ↦ (s, τ)) (Icc 0 s))
        fun τ hτ ↦ ⟨hτ.1, hτ.2, hs.2⟩).mul
        ((continuousOn_backsteppingResolventKernel hG hF).comp
          (continuousOn_id.prodMk continuousOn_const :
            ContinuousOn (fun τ : ℝ ↦ (τ, (0 : ℝ))) (Icc 0 s))
          fun τ hτ ↦ ⟨le_rfl, hτ.1, hτ.2.trans hs.2⟩)
    have hi2 : ContinuousOn (fun τ ↦ backsteppingKernel G F (s, τ) * G τ) (Icc 0 s) :=
      ((continuousOn_backsteppingKernel hG hF).comp
        (continuousOn_const.prodMk continuousOn_id : ContinuousOn (fun τ : ℝ ↦ (s, τ)) (Icc 0 s))
        fun τ hτ ↦ ⟨hτ.1, hτ.2, hs.2⟩).mul (hG.mono (Icc_subset_Icc_right hs.2))
    have heq : (∫ τ in (0 : ℝ)..s, extTri (backsteppingKernel G F) (s, τ) * d τ) =
        (∫ τ in (0 : ℝ)..s, backsteppingKernel G F (s, τ) *
          backsteppingResolventKernel G F (τ, 0)) +
          ∫ τ in (0 : ℝ)..s, backsteppingKernel G F (s, τ) * G τ := by
      rw [← intervalIntegral.integral_add (uIcc_of_le hs.1 ▸ hi1).intervalIntegrable
        (uIcc_of_le hs.1 ▸ hi2).intervalIntegrable]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hs.1] at hτ
      simp only [d, extTri, backsteppingTriangleRetract_of_mem
        (show (s, τ) ∈ backsteppingTriangle from ⟨hτ.1, hτ.2, hs.2⟩)]; ring
    dsimp only [d]; linarith
  have h := hd.eqOn hK
    (hu₂ := (⟨continuousOn_const, fun s _ ↦ by simp [MeasureTheory.volterraOp_apply]⟩ :
      MeasureTheory.IsVolterraSecondKindSolutionOn K 0 1 0 0)) hσ
  simp only [d, Pi.zero_apply] at h; linarith

/-! ### 3. $C^1$ Regularity and Dual Goursat PDE for the Resolvent Kernel -/

private lemma exists_backsteppingResolvent_partial_derivs {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle) :
    ∃ rσ ry : ℝ × ℝ → ℝ,
      ContinuousOn rσ backsteppingTriangle ∧ ContinuousOn ry backsteppingTriangle ∧
      (∀ p : ℝ × ℝ, rσ p =
        fderivWithin ℝ (backsteppingKernel G F) backsteppingTriangle p (1, 0) +
          backsteppingKernel G F (p.1, p.1) * backsteppingResolventKernel G F p +
          ∫ τ in p.2..p.1,
            fderivWithin ℝ (backsteppingKernel G F) backsteppingTriangle (p.1, τ) (1, 0) *
              backsteppingResolventKernel G F (τ, p.2)) ∧
      (∀ p : ℝ × ℝ, ry p =
        fderivWithin ℝ (backsteppingKernel G F) backsteppingTriangle p (0, 1) -
          backsteppingResolventKernel G F p * backsteppingKernel G F (p.2, p.2) +
          ∫ τ in p.2..p.1,
            backsteppingResolventKernel G F (p.1, τ) *
              fderivWithin ℝ (backsteppingKernel G F) backsteppingTriangle (τ, p.2) (0, 1)) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc y 1,
        HasDerivWithinAt (fun σ' ↦ backsteppingResolventKernel G F (σ', y))
          (rσ (σ, y)) (Icc y 1) σ) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc 0 σ,
        HasDerivWithinAt (fun y' ↦ backsteppingResolventKernel G F (σ, y'))
          (ry (σ, y)) (Icc 0 σ) y) := by
  let k := backsteppingKernel G F
  let r := backsteppingResolventKernel G F
  have hk_cont : ContinuousOn k backsteppingTriangle :=
    continuousOn_backsteppingKernel hG.continuousOn hF.continuousOn
  have hr_cont : ContinuousOn r backsteppingTriangle :=
    continuousOn_backsteppingResolventKernel hG.continuousOn hF.continuousOn
  have hk_cd : ContDiffOn ℝ 1 k backsteppingTriangle := contDiffOn_backsteppingKernel hG hF
  obtain ⟨hdiff_k, _, hcont_k'⟩ :=
    (contDiffOn_succ_iff_fderivWithin (n := 0) uniqueDiffOn_backsteppingTriangle).mp hk_cd
  have hcont_k'' := contDiffOn_zero.mp hcont_k'
  let kσ : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k backsteppingTriangle p (1, 0)
  let ky : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k backsteppingTriangle p (0, 1)
  have hkσ_cont : ContinuousOn kσ backsteppingTriangle := hcont_k''.clm_apply continuousOn_const
  have hky_cont : ContinuousOn ky backsteppingTriangle := hcont_k''.clm_apply continuousOn_const
  have hk_fd : ∀ p ∈ backsteppingTriangle,
      HasFDerivWithinAt k
        (kσ p • ContinuousLinearMap.fst ℝ ℝ ℝ + ky p • ContinuousLinearMap.snd ℝ ℝ ℝ)
        backsteppingTriangle p := by
    intro p hp
    have hlin : fderivWithin ℝ k backsteppingTriangle p =
        kσ p • ContinuousLinearMap.fst ℝ ℝ ℝ + ky p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
      have hv : ((v₁, v₂) : ℝ × ℝ) = v₁ • (1, 0) + v₂ • (0, 1) := by ext <;> simp
      rw [hv, map_add, map_smul, map_smul]; simp [kσ, ky, smul_eq_mul, mul_comm]
    rw [← hlin]; exact (hdiff_k p hp).hasFDerivWithinAt
  have hk_dσ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc y 1,
      HasDerivWithinAt (fun σ' ↦ k (σ', y)) (kσ (σ, y)) (Icc y 1) σ := by
    intro y hy σ hσ
    simpa [Function.comp_def] using ((hk_fd (σ, y) ⟨hy.1, hσ.1, hσ.2⟩).comp σ
      ((hasDerivWithinAt_id σ (Icc y 1)).prodMk (hasDerivWithinAt_const σ (Icc y 1) y))
      fun s (hs : s ∈ Icc y 1) ↦
        (⟨hy.1, hs.1, hs.2⟩ : (s, y) ∈ backsteppingTriangle)).hasDerivWithinAt
  have hk_dy : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc 0 σ,
      HasDerivWithinAt (fun y' ↦ k (σ, y')) (ky (σ, y)) (Icc 0 σ) y := by
    intro σ hσ y hy
    simpa [Function.comp_def] using ((hk_fd (σ, y) ⟨hy.1, hy.2, hσ.2⟩).comp y
      ((hasDerivWithinAt_const y (Icc 0 σ) σ).prodMk (hasDerivWithinAt_id y (Icc 0 σ)))
      fun s (hs : s ∈ Icc 0 σ) ↦
        (⟨hs.1, hs.2, hσ.2⟩ : (σ, s) ∈ backsteppingTriangle)).hasDerivWithinAt
  let rσ : ℝ × ℝ → ℝ := fun p ↦
    kσ p + k (p.1, p.1) * r p + ∫ τ in p.2..p.1, kσ (p.1, τ) * r (τ, p.2)
  let ry : ℝ × ℝ → ℝ := fun p ↦
    ky p - r p * k (p.2, p.2) + ∫ τ in p.2..p.1, r (p.1, τ) * ky (τ, p.2)
  let ke := extTri k; have hke : Continuous ke := continuous_extTri hk_cont
  let re := extTri r; have hre : Continuous re := continuous_extTri hr_cont
  let kσe := extTri kσ; have hkσe : Continuous kσe := continuous_extTri hkσ_cont
  let kye := extTri ky; have hkye : Continuous kye := continuous_extTri hky_cont
  have hrσ_cont : ContinuousOn rσ backsteppingTriangle := by
    have hall : Continuous fun p : ℝ × ℝ ↦
        kσe p + ke (p.1, p.1) * re p + ∫ τ in p.2..p.1, kσe (p.1, τ) * re (τ, p.2) :=
      (hkσe.add ((hke.comp (continuous_fst.prodMk continuous_fst)).mul hre)).add
        (continuous_parametric_intervalIntegral_both continuous_snd continuous_fst
          (by fun_prop : Continuous (Function.uncurry fun p : ℝ × ℝ ↦ fun τ ↦
            kσe (p.1, τ) * re (τ, p.2))))
    refine hall.continuousOn.congr fun p hp ↦ ?_
    dsimp only [rσ]
    simp only [ke, re, kσe, extTri, backsteppingTriangleRetract_of_mem hp,
      backsteppingTriangleRetract_of_mem (show (p.1, p.1) ∈ backsteppingTriangle from
        ⟨hp.1.trans hp.2.1, le_rfl, hp.2.2⟩)]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hp.2.1] at hτ
    simp [backsteppingTriangleRetract_of_mem (show (p.1, τ) ∈ backsteppingTriangle from
        ⟨hp.1.trans hτ.1, hτ.2, hp.2.2⟩),
      backsteppingTriangleRetract_of_mem (show (τ, p.2) ∈ backsteppingTriangle from
        ⟨hp.1, hτ.1, hτ.2.trans hp.2.2⟩)]
  have hry_cont : ContinuousOn ry backsteppingTriangle := by
    have hall : Continuous fun p : ℝ × ℝ ↦
        kye p - re p * ke (p.2, p.2) + ∫ τ in p.2..p.1, re (p.1, τ) * kye (τ, p.2) :=
      (hkye.sub (hre.mul (hke.comp (continuous_snd.prodMk continuous_snd)))).add
        (continuous_parametric_intervalIntegral_both continuous_snd continuous_fst
          (by fun_prop : Continuous (Function.uncurry fun p : ℝ × ℝ ↦ fun τ ↦
            re (p.1, τ) * kye (τ, p.2))))
    refine hall.continuousOn.congr fun p hp ↦ ?_
    dsimp only [ry]
    simp only [ke, re, kye, extTri, backsteppingTriangleRetract_of_mem hp,
      backsteppingTriangleRetract_of_mem (show (p.2, p.2) ∈ backsteppingTriangle from
        ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩)]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hp.2.1] at hτ
    simp [backsteppingTriangleRetract_of_mem (show (p.1, τ) ∈ backsteppingTriangle from
        ⟨hp.1.trans hτ.1, hτ.2, hp.2.2⟩),
      backsteppingTriangleRetract_of_mem (show (τ, p.2) ∈ backsteppingTriangle from
        ⟨hp.1, hτ.1, hτ.2.trans hp.2.2⟩)]
  refine ⟨rσ, ry, hrσ_cont, hry_cont, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro y hy σ hσ
    have hd := (hk_dσ y hy σ hσ).add
      (hasDerivWithinAt_tri_integral_upper hk_cont hkσ_cont hk_dσ hr_cont hy hσ)
    refine (hd.congr (fun σ' hσ' ↦ ?_) ?_).congr_deriv (by dsimp [rσ]; ring)
    · have hr := backsteppingResolventKernel_sub_eq_integral_right hG.continuousOn hF.continuousOn
        (p := (σ', y)) ⟨hy.1, hσ'.1, hσ'.2⟩
      simp only [Pi.add_apply]; dsimp only [r, k]; linarith
    · have hr := backsteppingResolventKernel_sub_eq_integral_right hG.continuousOn hF.continuousOn
        (p := (σ, y)) ⟨hy.1, hσ.1, hσ.2⟩
      simp only [Pi.add_apply]; dsimp only [r, k]; linarith
  · intro σ hσ y hy
    have hd := (hk_dy σ hσ y hy).add
      (hasDerivWithinAt_tri_integral_lower hr_cont hk_cont hky_cont hk_dy hσ hy)
    refine (hd.congr (fun y' hy' ↦ ?_) ?_).congr_deriv (by dsimp [ry]; ring)
    · have hr := backsteppingResolventKernel_sub_eq_integral_left hG.continuousOn hF.continuousOn
        (p := (σ, y')) ⟨hy'.1, hy'.2, hσ.2⟩
      simp only [Pi.add_apply]; dsimp only [r, k]; linarith
    · have hr := backsteppingResolventKernel_sub_eq_integral_left hG.continuousOn hF.continuousOn
        (p := (σ, y)) ⟨hy.1, hy.2, hσ.2⟩
      simp only [Pi.add_apply]; dsimp only [r, k]; linarith

/-- Joint $C^1$ regularity of the scalar Volterra resolvent kernel $r_{G, F}(\sigma, y)$ on
$\mathcal{T} = \{(\sigma, y) : 0 \le y \le \sigma \le 1\}$ when $G \in C^1([0, 1])$ and
$F \in C^1(\mathcal{T})$. -/
theorem contDiffOn_backsteppingResolventKernel {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle) :
    ContDiffOn ℝ 1 (backsteppingResolventKernel G F) backsteppingTriangle := by
  obtain ⟨rσ, ry, hrσ_cont, hry_cont, _, _, hrσ, hry⟩ :=
    exists_backsteppingResolvent_partial_derivs hG hF
  exact contDiffOn_backsteppingTriangle_of_partial_derivs
    (continuousOn_backsteppingResolventKernel hG.continuousOn hF.continuousOn)
    hrσ_cont hry_cont hrσ hry

private lemma k_partial_sum_eq_goursat {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle)
    {p : ℝ × ℝ} (hp : p ∈ backsteppingTriangle) :
    fderivWithin ℝ (backsteppingKernel G F) backsteppingTriangle p (1, 0) +
      fderivWithin ℝ (backsteppingKernel G F) backsteppingTriangle p (0, 1) =
      (∫ ξ in p.2..p.1, backsteppingKernel G F (p.1, ξ) * F ξ p.2) - F p.1 p.2 := by
  let k := backsteppingKernel G F
  have hk_cd := contDiffOn_backsteppingKernel hG hF
  obtain ⟨_, _, hcont_k'⟩ :=
    (contDiffOn_succ_iff_fderivWithin (n := 0) uniqueDiffOn_backsteppingTriangle).mp hk_cd
  have hcont_k'' := contDiffOn_zero.mp hcont_k'
  let lhs : ℝ × ℝ → ℝ := fun q ↦
    fderivWithin ℝ k backsteppingTriangle q (1, 0) +
      fderivWithin ℝ k backsteppingTriangle q (0, 1)
  let rhs : ℝ × ℝ → ℝ := fun q ↦
    (∫ ξ in q.2..q.1, k (q.1, ξ) * F ξ q.2) - F q.1 q.2
  have hlhs_cont : ContinuousOn lhs backsteppingTriangle :=
    (hcont_k''.clm_apply continuousOn_const).add (hcont_k''.clm_apply continuousOn_const)
  let ke := extTri k; have hke : Continuous ke := continuous_extTri hk_cd.continuousOn
  let Fe := extTri (Function.uncurry F)
  have hFe : Continuous Fe := continuous_extTri hF.continuousOn
  have hrhs_cont : ContinuousOn rhs backsteppingTriangle := by
    have hall : Continuous fun q : ℝ × ℝ ↦ (∫ ξ in q.2..q.1, ke (q.1, ξ) * Fe (ξ, q.2)) - Fe q :=
      (continuous_parametric_intervalIntegral_both continuous_snd continuous_fst
        (by fun_prop : Continuous (Function.uncurry fun q : ℝ × ℝ ↦ fun ξ ↦
          ke (q.1, ξ) * Fe (ξ, q.2)))).sub hFe
    refine hall.continuousOn.congr fun q hq ↦ ?_
    dsimp only [rhs]; simp only [ke, Fe, extTri, backsteppingTriangleRetract_of_mem hq]
    congr 1; refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hq.2.1] at hξ
    simp [backsteppingTriangleRetract_of_mem (show (q.1, ξ) ∈ backsteppingTriangle from
        ⟨hq.1.trans hξ.1, hξ.2, hq.2.2⟩),
      backsteppingTriangleRetract_of_mem (show (ξ, q.2) ∈ backsteppingTriangle from
        ⟨hq.1, hξ.1, hξ.2.trans hq.2.2⟩)]
  let seq : ℕ → ℝ × ℝ := fun n ↦
    let t : ℝ := 1 / (n + 2 : ℝ); ((1 - t) * p.1 + t * (1 / 2), (1 - t) * p.2 + t * (1 / 4))
  have hseq_int : ∀ n : ℕ, seq n ∈ interior backsteppingTriangle := fun n ↦ by
    rw [interior_backsteppingTriangle_eq]
    have ht0 : 0 < (1 : ℝ) / (n + 2 : ℝ) := by positivity
    have ht1 : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    dsimp only [seq]; exact ⟨by nlinarith [hp.1], by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩
  have hseq_mem : ∀ n : ℕ, seq n ∈ backsteppingTriangle := fun n ↦ interior_subset (hseq_int n)
  have hseq_tendsto : Tendsto seq atTop (𝓝 p) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / (n + 2 : ℝ)) * p.1 +
        ((1 : ℝ) / (n + 2 : ℝ)) * (1 / 2)) atTop (𝓝 p.1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0 |>.mul_const p.1).add
        (ht0.mul_const (1 / 2 : ℝ))
    have h2 : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / (n + 2 : ℝ)) * p.2 +
        ((1 : ℝ) / (n + 2 : ℝ)) * (1 / 4)) atTop (𝓝 p.2) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0 |>.mul_const p.2).add
        (ht0.mul_const (1 / 4 : ℝ))
    exact h1.prodMk_nhds h2
  have hseq_nhds : Tendsto seq atTop (𝓝[backsteppingTriangle] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, Eventually.of_forall hseq_mem⟩
  have hseq_eq : ∀ n : ℕ, lhs (seq n) = rhs (seq n) := fun n ↦ by
    have hL : HasFDerivAt k (fderivWithin ℝ k backsteppingTriangle (seq n)) (seq n) :=
      ((hk_cd.differentiableOn (by simp)) (seq n) (hseq_mem n)).hasFDerivWithinAt.hasFDerivAt
        (mem_interior_iff_mem_nhds.mp (hseq_int n))
    have hd1 : HasDerivAt (fun σ' ↦ k (σ', (seq n).2))
        (fderivWithin ℝ k backsteppingTriangle (seq n) (1, 0)) (seq n).1 := by
      simpa [Function.comp_def] using
        (hL.comp (seq n).1 ((hasDerivAt_id' (seq n).1).prodMk
          (hasDerivAt_const (seq n).1 (seq n).2))).hasDerivAt
    have hd2 : HasDerivAt (fun y' ↦ k ((seq n).1, y'))
        (fderivWithin ℝ k backsteppingTriangle (seq n) (0, 1)) (seq n).2 :=
      ((hL.comp (seq n).2 ((hasDerivAt_const (seq n).2 (seq n).1).prodMk
        (hasDerivAt_id' (seq n).2))).hasDerivAt).congr_deriv (by simp)
    dsimp only [lhs, rhs]; rw [← hd1.deriv, ← hd2.deriv]
    exact backsteppingKernel_goursat_pde hG hF (hseq_int n)
  exact tendsto_nhds_unique ((hlhs_cont p hp).tendsto.comp hseq_nhds)
    (((hrhs_cont p hp).tendsto.comp hseq_nhds).congr fun n ↦ (hseq_eq n).symm)

/-- Dual Goursat partial differential equation for the scalar Volterra resolvent kernel
$r_{G, F}(\sigma, y)$ on $\mathrm{int}(\mathcal{T})$:
$$
  \partial_\sigma r(\sigma, y) + \partial_y r(\sigma, y)
    = -F(\sigma, y) - \int_y^\sigma F(\sigma, \tau)\,r(\tau, y)\,\mathrm{d}\tau.
$$ -/
theorem backsteppingResolventKernel_goursat_pde {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle)
    {p : ℝ × ℝ} (hp : p ∈ interior backsteppingTriangle) :
    deriv (fun σ' ↦ backsteppingResolventKernel G F (σ', p.2)) p.1 +
      deriv (fun y' ↦ backsteppingResolventKernel G F (p.1, y')) p.2 =
      -F p.1 p.2 - ∫ τ in p.2..p.1, F p.1 τ * backsteppingResolventKernel G F (τ, p.2) := by
  let k := backsteppingKernel G F
  let r := backsteppingResolventKernel G F
  have hk_cont : ContinuousOn k backsteppingTriangle :=
    continuousOn_backsteppingKernel hG.continuousOn hF.continuousOn
  have hr_cont : ContinuousOn r backsteppingTriangle :=
    continuousOn_backsteppingResolventKernel hG.continuousOn hF.continuousOn
  have hk_cd : ContDiffOn ℝ 1 k backsteppingTriangle := contDiffOn_backsteppingKernel hG hF
  obtain ⟨hdiff_k, _, hcont_k'⟩ :=
    (contDiffOn_succ_iff_fderivWithin (n := 0) uniqueDiffOn_backsteppingTriangle).mp hk_cd
  have hcont_k'' := contDiffOn_zero.mp hcont_k'
  let kσ : ℝ × ℝ → ℝ := fun q ↦ fderivWithin ℝ k backsteppingTriangle q (1, 0)
  let ky : ℝ × ℝ → ℝ := fun q ↦ fderivWithin ℝ k backsteppingTriangle q (0, 1)
  have hkσ_cont : ContinuousOn kσ backsteppingTriangle := hcont_k''.clm_apply continuousOn_const
  have hky_cont : ContinuousOn ky backsteppingTriangle := hcont_k''.clm_apply continuousOn_const
  obtain ⟨rσ, ry, hrσ_cont, hry_cont, hrσ_eq, hry_eq, hrσ_d, hry_d⟩ :=
    exists_backsteppingResolvent_partial_derivs hG hF
  have hk_dy : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc 0 σ,
      HasDerivWithinAt (fun y' ↦ k (σ, y')) (ky (σ, y)) (Icc 0 σ) y := fun σ hσ y hy ↦
    (((hdiff_k (σ, y) ⟨hy.1, hy.2, hσ.2⟩).hasFDerivWithinAt.comp y
      ((hasDerivWithinAt_const y (Icc 0 σ) σ).prodMk (hasDerivWithinAt_id y (Icc 0 σ)))
      fun s (hs : s ∈ Icc 0 σ) ↦
        (⟨hs.1, hs.2, hσ.2⟩ : (σ, s) ∈ backsteppingTriangle)).hasDerivWithinAt).congr_deriv
      (by simp [ky])
  have hp_int := hp; rw [interior_backsteppingTriangle_eq] at hp_int
  set y₀ : ℝ := p.2
  have hy₀ : y₀ ∈ Icc (0 : ℝ) 1 := ⟨hp_int.1.le, hp_int.2.1.le.trans hp_int.2.2.le⟩
  let E : ℝ → ℝ := fun σ ↦
    rσ (σ, y₀) + ry (σ, y₀) + F σ y₀ + ∫ τ in y₀..σ, F σ τ * r (τ, y₀)
  let Fe := extTri (Function.uncurry F)
  have hFe : Continuous Fe := continuous_extTri hF.continuousOn
  let re := extTri r; have hre : Continuous re := continuous_extTri hr_cont
  let ke := extTri k; have hke : Continuous ke := continuous_extTri hk_cont
  let kye := extTri ky; have hkye : Continuous kye := continuous_extTri hky_cont
  have hret : ∀ {a b : ℝ}, 0 ≤ b → b ≤ a → a ≤ 1 →
      backsteppingTriangleRetract (a, b) = (a, b) := fun h1 h2 h3 ↦
    backsteppingTriangleRetract_of_mem ⟨h1, h2, h3⟩
  have hE_cont : ContinuousOn E (Icc y₀ 1) := by
    have hmap : MapsTo (fun σ : ℝ ↦ (σ, y₀)) (Icc y₀ 1) backsteppingTriangle :=
      fun σ hσ ↦ ⟨hy₀.1, hσ.1, hσ.2⟩
    have hint : Continuous fun σ : ℝ ↦ ∫ τ in y₀..σ, Fe (σ, τ) * re (τ, y₀) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := y₀)
        (by fun_prop : Continuous (Function.uncurry fun σ τ ↦ Fe (σ, τ) * re (τ, y₀)))
        continuous_id
    refine (((hrσ_cont.comp (continuousOn_id.prodMk continuousOn_const) hmap).add
      (hry_cont.comp (continuousOn_id.prodMk continuousOn_const) hmap)).add
      (hF.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hmap)).add
      (hint.continuousOn.congr fun σ hσ ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    rw [uIcc_of_le hσ.1] at hτ
    simp [Fe, re, extTri, hret (hy₀.1.trans hτ.1) hτ.2 hσ.2, hret hy₀.1 hτ.1 (hτ.2.trans hσ.2)]
  have hE_volterra : ∀ σ ∈ Icc y₀ 1, E σ = ∫ τ in y₀..σ, k (σ, τ) * E τ := by
    intro σ hσ
    have hslice_c : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g backsteppingTriangle →
        ContinuousOn (fun τ ↦ g (σ, τ)) (Icc y₀ σ) := fun hg ↦
      hg.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨hy₀.1.trans hτ.1, hτ.2, hσ.2⟩
    have hslice_y₀ : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g backsteppingTriangle →
        ContinuousOn (fun τ ↦ g (τ, y₀)) (Icc y₀ σ) := fun hg ↦
      hg.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hy₀.1, hτ.1, hτ.2.trans hσ.2⟩
    have hk_pde_σ : kσ (σ, y₀) + ky (σ, y₀) + F σ y₀ = ∫ τ in y₀..σ, k (σ, τ) * F τ y₀ := by
      linarith [k_partial_sum_eq_goursat hG hF (p := (σ, y₀)) ⟨hy₀.1, hσ.1, hσ.2⟩]
    have hibp := integral_sub_eq_of_hasDerivWithinAt_Icc
      ((hslice_c hk_cont).mul (hslice_y₀ hr_cont))
      (((hslice_c hky_cont).mul (hslice_y₀ hr_cont)).add
        ((hslice_c hk_cont).mul (hslice_y₀ hrσ_cont)))
      (fun τ hτ ↦ ((hk_dy σ ⟨hy₀.1.trans hσ.1, hσ.2⟩ τ ⟨hy₀.1.trans hτ.1, hτ.2⟩).mono
          (Icc_subset_Icc_left hy₀.1) |>.mul
        ((hrσ_d y₀ hy₀ τ ⟨hτ.1, hτ.2.trans hσ.2⟩).mono (Icc_subset_Icc_right hσ.2))).congr_deriv
        (by dsimp only [Pi.add_apply, Pi.mul_apply])) ⟨le_rfl, hσ.1⟩ ⟨hσ.1, le_rfl⟩
    have hryy : r (y₀, y₀) = k (y₀, y₀) := by
      have h0 := backsteppingResolventKernel_sub_eq_integral_right hG.continuousOn hF.continuousOn
        (p := (y₀, y₀)) ⟨hy₀.1, le_rfl, hy₀.2⟩
      simp only [intervalIntegral.integral_same] at h0; dsimp only [r, k]; linarith
    have hfub1 : (∫ τ in y₀..σ, (∫ ξ in τ..σ, k (σ, ξ) * F ξ τ) * r (τ, y₀)) =
        ∫ ξ in y₀..σ, k (σ, ξ) * ∫ τ in y₀..ξ, F ξ τ * r (τ, y₀) := by
      have hL : (∫ τ in y₀..σ, (∫ ξ in τ..σ, k (σ, ξ) * F ξ τ) * r (τ, y₀)) =
          ∫ τ in y₀..σ, ∫ ξ in τ..σ, ke (σ, ξ) * Fe (ξ, τ) * re (τ, y₀) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hσ.1] at hτ; rw [← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
          rw [uIcc_of_le hτ.2] at hξ
          simp [ke, Fe, re, extTri, hret (hy₀.1.trans (hτ.1.trans hξ.1)) hξ.2 hσ.2,
            hret (hy₀.1.trans hτ.1) hξ.1 (hξ.2.trans hσ.2), hret hy₀.1 hτ.1 (hτ.2.trans hσ.2)]
      rw [hL, ← intervalIntegral_tri_swap
        (g := fun ξ τ ↦ ke (σ, ξ) * Fe (ξ, τ) * re (τ, y₀)) (by fun_prop) hσ.1]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hσ.1] at hξ
      have hin : (∫ τ in y₀..ξ, ke (σ, ξ) * Fe (ξ, τ) * re (τ, y₀)) =
          ∫ τ in y₀..ξ, k (σ, ξ) * (F ξ τ * r (τ, y₀)) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hξ.1] at hτ
          simp [ke, Fe, re, extTri, mul_assoc, hret (hy₀.1.trans hξ.1) hξ.2 hσ.2,
            hret (hy₀.1.trans hτ.1) hτ.2 (hξ.2.trans hσ.2),
            hret hy₀.1 hτ.1 (hτ.2.trans (hξ.2.trans hσ.2))]
      rw [hin, intervalIntegral.integral_const_mul]
    have hkrσ : (∫ τ in y₀..σ, k (σ, τ) * rσ (τ, y₀)) =
        k (σ, σ) * r (σ, y₀) - k (σ, y₀) * k (y₀, y₀) +
          (∫ τ in y₀..σ, kσ (σ, τ) * r (τ, y₀)) + (∫ τ in y₀..σ, F σ τ * r (τ, y₀)) -
          ∫ τ in y₀..σ, k (σ, τ) * ∫ ξ in y₀..τ, F τ ξ * r (ξ, y₀) := by
      have hi_in : ContinuousOn (fun τ ↦ ∫ ξ in τ..σ, k (σ, ξ) * F ξ τ) (Icc y₀ σ) :=
        (continuous_parametric_intervalIntegral_both continuous_id continuous_const
          (by fun_prop : Continuous (Function.uncurry fun τ ξ ↦
            ke (σ, ξ) * Fe (ξ, τ)))).continuousOn.congr fun τ hτ ↦
          intervalIntegral.integral_congr fun ξ hξ ↦ by
            rw [uIcc_of_le hτ.2] at hξ
            simp [ke, Fe, extTri, hret (hy₀.1.trans (hτ.1.trans hξ.1)) hξ.2 hσ.2,
              hret (hy₀.1.trans hτ.1) hξ.1 (hξ.2.trans hσ.2)]
      have hky_r : (∫ τ in y₀..σ, ky (σ, τ) * r (τ, y₀)) =
          -(∫ τ in y₀..σ, kσ (σ, τ) * r (τ, y₀)) - (∫ τ in y₀..σ, F σ τ * r (τ, y₀)) +
            ∫ τ in y₀..σ, k (σ, τ) * ∫ ξ in y₀..τ, F τ ξ * r (ξ, y₀) := by
        have h1 : (∫ τ in y₀..σ, ky (σ, τ) * r (τ, y₀)) =
            ∫ τ in y₀..σ, (-kσ (σ, τ) * r (τ, y₀) - F σ τ * r (τ, y₀) +
              (∫ ξ in τ..σ, k (σ, ξ) * F ξ τ) * r (τ, y₀)) :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le hσ.1] at hτ
            have hpde := k_partial_sum_eq_goursat hG hF (p := (σ, τ)) ⟨hy₀.1.trans hτ.1, hτ.2, hσ.2⟩
            dsimp only [kσ, ky, k]; linear_combination hpde * r (τ, y₀)
        have hcA : IntervalIntegrable (fun τ ↦ -kσ (σ, τ) * r (τ, y₀)) volume y₀ σ :=
          (uIcc_of_le hσ.1 ▸ ((hslice_c hkσ_cont).neg.mul (hslice_y₀ hr_cont))).intervalIntegrable
        have hcB : IntervalIntegrable (fun τ ↦ F σ τ * r (τ, y₀)) volume y₀ σ :=
          (uIcc_of_le hσ.1 ▸ ((hslice_c hF.continuousOn).mul
            (hslice_y₀ hr_cont))).intervalIntegrable
        have hcC : IntervalIntegrable
            (fun τ ↦ (∫ ξ in τ..σ, k (σ, ξ) * F ξ τ) * r (τ, y₀)) volume y₀ σ :=
          (uIcc_of_le hσ.1 ▸ (hi_in.mul (hslice_y₀ hr_cont))).intervalIntegrable
        rw [h1, intervalIntegral.integral_add (hcA.sub hcB) hcC,
          intervalIntegral.integral_sub hcA hcB, hfub1]
        have hneg : (∫ τ in y₀..σ, -kσ (σ, τ) * r (τ, y₀)) =
            -(∫ τ in y₀..σ, kσ (σ, τ) * r (τ, y₀)) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hneg]
      have hsp : (∫ τ in y₀..σ, ky (σ, τ) * r (τ, y₀)) + (∫ τ in y₀..σ, k (σ, τ) * rσ (τ, y₀)) =
          k (σ, σ) * r (σ, y₀) - k (σ, y₀) * r (y₀, y₀) := by
        rw [← intervalIntegral.integral_add
          (show IntervalIntegrable (fun τ ↦ ky (σ, τ) * r (τ, y₀)) volume y₀ σ from
            (uIcc_of_le hσ.1 ▸ ((hslice_c hky_cont).mul (hslice_y₀ hr_cont))).intervalIntegrable)
          (show IntervalIntegrable (fun τ ↦ k (σ, τ) * rσ (τ, y₀)) volume y₀ σ from
            (uIcc_of_le hσ.1 ▸ ((hslice_c hk_cont).mul (hslice_y₀ hrσ_cont))).intervalIntegrable)]
        simpa [Pi.add_apply, Pi.mul_apply] using hibp.symm
      rw [hryy] at hsp; linarith
    have hfub2 : (∫ τ in y₀..σ, k (σ, τ) * ∫ ξ in y₀..τ, r (τ, ξ) * ky (ξ, y₀)) =
        ∫ ξ in y₀..σ, (∫ τ in ξ..σ, k (σ, τ) * r (τ, ξ)) * ky (ξ, y₀) := by
      have hL : (∫ τ in y₀..σ, k (σ, τ) * ∫ ξ in y₀..τ, r (τ, ξ) * ky (ξ, y₀)) =
          ∫ τ in y₀..σ, ∫ ξ in y₀..τ, ke (σ, τ) * re (τ, ξ) * kye (ξ, y₀) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hσ.1] at hτ; rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
          rw [uIcc_of_le hτ.1] at hξ
          simp [ke, re, kye, extTri, mul_assoc, hret (hy₀.1.trans hτ.1) hτ.2 hσ.2,
            hret (hy₀.1.trans hξ.1) hξ.2 (hτ.2.trans hσ.2),
            hret hy₀.1 hξ.1 (hξ.2.trans (hτ.2.trans hσ.2))]
      rw [hL, intervalIntegral_tri_swap
        (g := fun τ ξ ↦ ke (σ, τ) * re (τ, ξ) * kye (ξ, y₀)) (by fun_prop) hσ.1]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hσ.1] at hξ; rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hξ.2] at hτ
      simp [ke, re, kye, extTri, hret (hy₀.1.trans (hξ.1.trans hτ.1)) hτ.2 hσ.2,
        hret (hy₀.1.trans hξ.1) hτ.1 (hτ.2.trans hσ.2), hret hy₀.1 hξ.1 (hξ.2.trans hσ.2)]
    have hkry : (∫ τ in y₀..σ, k (σ, τ) * ry (τ, y₀)) =
        -r (σ, y₀) * k (y₀, y₀) + k (σ, y₀) * k (y₀, y₀) +
          ∫ τ in y₀..σ, r (σ, τ) * ky (τ, y₀) := by
      have hi_in : ContinuousOn (fun τ ↦ ∫ ξ in y₀..τ, r (τ, ξ) * ky (ξ, y₀)) (Icc y₀ σ) :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := y₀)
          (by fun_prop : Continuous (Function.uncurry fun τ ξ ↦ re (τ, ξ) * kye (ξ, y₀)))
          continuous_id).continuousOn.congr fun τ hτ ↦
          intervalIntegral.integral_congr fun ξ hξ ↦ by
            rw [uIcc_of_le hτ.1] at hξ
            simp [re, kye, extTri, hret (hy₀.1.trans hξ.1) hξ.2 (hτ.2.trans hσ.2),
              hret hy₀.1 hξ.1 (hξ.2.trans (hτ.2.trans hσ.2))]
      have h1 : (∫ τ in y₀..σ, k (σ, τ) * ry (τ, y₀)) =
          ∫ τ in y₀..σ, (k (σ, τ) * ky (τ, y₀) - k (σ, τ) * r (τ, y₀) * k (y₀, y₀) +
            k (σ, τ) * ∫ ξ in y₀..τ, r (τ, ξ) * ky (ξ, y₀)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by rw [hry_eq]; dsimp only [k, r, ky]; ring
      have hc1 : IntervalIntegrable (fun τ ↦ k (σ, τ) * ky (τ, y₀)) volume y₀ σ :=
        (uIcc_of_le hσ.1 ▸ ((hslice_c hk_cont).mul (hslice_y₀ hky_cont))).intervalIntegrable
      have hc2 : IntervalIntegrable (fun τ ↦ k (σ, τ) * r (τ, y₀) * k (y₀, y₀)) volume y₀ σ :=
        (uIcc_of_le hσ.1 ▸
          (((hslice_c hk_cont).mul (hslice_y₀ hr_cont)).mul continuousOn_const)).intervalIntegrable
      have hc3 : IntervalIntegrable
          (fun τ ↦ k (σ, τ) * ∫ ξ in y₀..τ, r (τ, ξ) * ky (ξ, y₀)) volume y₀ σ :=
        (uIcc_of_le hσ.1 ▸ ((hslice_c hk_cont).mul hi_in)).intervalIntegrable
      have hterm2 : (∫ τ in y₀..σ, k (σ, τ) * r (τ, y₀) * k (y₀, y₀)) =
          (r (σ, y₀) - k (σ, y₀)) * k (y₀, y₀) := by
        rw [intervalIntegral.integral_mul_const,
          ← backsteppingResolventKernel_sub_eq_integral_right hG.continuousOn hF.continuousOn
            (p := (σ, y₀)) ⟨hy₀.1, hσ.1, hσ.2⟩]
      have hterm13 : (∫ ξ in y₀..σ, k (σ, ξ) * ky (ξ, y₀)) +
          ∫ ξ in y₀..σ, (∫ τ in ξ..σ, k (σ, τ) * r (τ, ξ)) * ky (ξ, y₀) =
          ∫ ξ in y₀..σ, r (σ, ξ) * ky (ξ, y₀) := by
        have hcB : ContinuousOn (fun ξ ↦ (∫ τ in ξ..σ, k (σ, τ) * r (τ, ξ)) * ky (ξ, y₀))
            (Icc y₀ σ) :=
          ((continuous_parametric_intervalIntegral_both continuous_id continuous_const
            (by fun_prop : Continuous (Function.uncurry fun ξ τ ↦
              ke (σ, τ) * re (τ, ξ)))).continuousOn.congr fun ξ hξ ↦
            intervalIntegral.integral_congr fun τ hτ ↦ by
              change τ ∈ uIcc ξ σ at hτ; rw [uIcc_of_le hξ.2] at hτ
              simp [ke, re, extTri, hret (hy₀.1.trans (hξ.1.trans hτ.1)) hτ.2 hσ.2,
                hret (hy₀.1.trans hξ.1) hτ.1 (hτ.2.trans hσ.2)]).mul (hslice_y₀ hky_cont)
        rw [← intervalIntegral.integral_add hc1 (uIcc_of_le hσ.1 ▸ hcB).intervalIntegrable]
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [uIcc_of_le hσ.1] at hξ
        have hr := backsteppingResolventKernel_sub_eq_integral_right hG.continuousOn hF.continuousOn
          (p := (σ, ξ)) ⟨hy₀.1.trans hξ.1, hξ.2, hσ.2⟩
        dsimp only [r, k] at hr ⊢
        calc k (σ, ξ) * ky (ξ, y₀) + (∫ τ in ξ..σ, k (σ, τ) * r (τ, ξ)) * ky (ξ, y₀)
            = (k (σ, ξ) + (r (σ, ξ) - k (σ, ξ))) * ky (ξ, y₀) := by rw [← hr]; ring
          _ = r (σ, ξ) * ky (ξ, y₀) := by ring
      rw [h1, intervalIntegral.integral_add (hc1.sub hc2) hc3,
        intervalIntegral.integral_sub hc1 hc2, hterm2, hfub2]; linarith
    have hi_Fr : ContinuousOn (fun τ ↦ ∫ ξ in y₀..τ, F τ ξ * r (ξ, y₀)) (Icc y₀ σ) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := y₀)
        (by fun_prop : Continuous (Function.uncurry fun τ ξ ↦ Fe (τ, ξ) * re (ξ, y₀)))
        continuous_id).continuousOn.congr fun τ hτ ↦
        intervalIntegral.integral_congr fun ξ hξ ↦ by
          rw [uIcc_of_le hτ.1] at hξ
          simp [Fe, re, extTri, hret (hy₀.1.trans hξ.1) hξ.2 (hτ.2.trans hσ.2),
            hret hy₀.1 hξ.1 (hξ.2.trans (hτ.2.trans hσ.2))]
    have hc1 : IntervalIntegrable (fun τ ↦ k (σ, τ) * rσ (τ, y₀)) volume y₀ σ :=
      (uIcc_of_le hσ.1 ▸ ((hslice_c hk_cont).mul (hslice_y₀ hrσ_cont))).intervalIntegrable
    have hc2 : IntervalIntegrable (fun τ ↦ k (σ, τ) * ry (τ, y₀)) volume y₀ σ :=
      (uIcc_of_le hσ.1 ▸ ((hslice_c hk_cont).mul (hslice_y₀ hry_cont))).intervalIntegrable
    have hc3 : IntervalIntegrable (fun τ ↦ k (σ, τ) * F τ y₀) volume y₀ σ :=
      (uIcc_of_le hσ.1 ▸ ((hslice_c hk_cont).mul (hslice_y₀ hF.continuousOn))).intervalIntegrable
    have hc4 : IntervalIntegrable
        (fun τ ↦ k (σ, τ) * ∫ ξ in y₀..τ, F τ ξ * r (ξ, y₀)) volume y₀ σ :=
      (uIcc_of_le hσ.1 ▸ ((hslice_c hk_cont).mul hi_Fr)).intervalIntegrable
    have hsplit : (∫ τ in y₀..σ, k (σ, τ) * E τ) =
        (∫ τ in y₀..σ, k (σ, τ) * rσ (τ, y₀)) + (∫ τ in y₀..σ, k (σ, τ) * ry (τ, y₀)) +
          (∫ τ in y₀..σ, k (σ, τ) * F τ y₀) +
          ∫ τ in y₀..σ, k (σ, τ) * ∫ ξ in y₀..τ, F τ ξ * r (ξ, y₀) := by
      have heq : (∫ τ in y₀..σ, k (σ, τ) * E τ) =
          ∫ τ in y₀..σ, (k (σ, τ) * rσ (τ, y₀) + k (σ, τ) * ry (τ, y₀) +
            k (σ, τ) * F τ y₀ + k (σ, τ) * ∫ ξ in y₀..τ, F τ ξ * r (ξ, y₀)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [E]; ring
      rw [heq, intervalIntegral.integral_add ((hc1.add hc2).add hc3) hc4,
        intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2]
    rw [hsplit, hkrσ, hkry, ← hk_pde_σ]
    dsimp only [E]; rw [hrσ_eq, hry_eq]; ring
  let K := volterraScalarKernel k
  have hK := continuousOn_volterraScalarKernel hk_cont
  have hK_sub : ContinuousOn (Function.uncurry K) (Icc y₀ 1 ×ˢ Icc y₀ 1) :=
    hK.mono (Set.prod_mono (Icc_subset_Icc_left hy₀.1) (Icc_subset_Icc_left hy₀.1))
  have hE_sol : MeasureTheory.IsVolterraSecondKindSolutionOn K y₀ 1 0 E := by
    refine ⟨hE_cont, fun σ hσ ↦ ?_⟩
    rw [MeasureTheory.volterraOp_apply]
    simp only [K, volterraScalarKernel, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Pi.zero_apply]
    have hin : (∫ τ in y₀..σ, extTri k (σ, τ) * E τ) = ∫ τ in y₀..σ, k (σ, τ) * E τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hσ.1] at hτ; simp [extTri, hret (hy₀.1.trans hτ.1) hτ.2 hσ.2]
    rw [hin]; linarith [hE_volterra σ hσ]
  have hE0 := hE_sol.eqOn hK_sub
    (hu₂ := (⟨continuousOn_const, fun s _ ↦ by simp [MeasureTheory.volterraOp_apply]⟩ :
      MeasureTheory.IsVolterraSecondKindSolutionOn K y₀ 1 0 0))
    (show p.1 ∈ Icc y₀ 1 from ⟨hp_int.2.1.le, hp_int.2.2.le⟩)
  simp only [Pi.zero_apply] at hE0
  have hdσ : HasDerivAt (fun σ' ↦ r (σ', y₀)) (rσ p) p.1 :=
    (hrσ_d y₀ hy₀ p.1 ⟨hp_int.2.1.le, hp_int.2.2.le⟩).hasDerivAt
      (Icc_mem_nhds hp_int.2.1 hp_int.2.2)
  have hdy : HasDerivAt (fun y' ↦ r (p.1, y')) (ry p) p.2 :=
    (hry_d p.1 ⟨hp_int.1.le.trans hp_int.2.1.le, hp_int.2.2.le⟩ p.2
      ⟨hp_int.1.le, hp_int.2.1.le⟩).hasDerivAt (Icc_mem_nhds hp_int.1 hp_int.2.1)
  dsimp only [r, y₀] at hdσ hdy hE0
  rw [hdσ.deriv, hdy.deriv]; linarith

/-! ### 4. Inverse Backstepping Transform, Mutual Inversion, and $C^1$ Preservation -/

/-- Inverse backstepping Volterra transform associated with a resolvent kernel $r$:
$$
  (\mathcal{T}_r^{-1} \bar{w})(\sigma, t)
    := \bar{w}(\sigma, t) + \int_0^\sigma r(\sigma, y)\,\bar{w}(y, t)\,\mathrm{d}y.
$$ -/
@[expose] def backsteppingInverseTransform (r : ℝ × ℝ → ℝ) (wbar : ℝ → ℝ → ℝ) (σ t : ℝ) : ℝ :=
  wbar σ t + ∫ y in (0 : ℝ)..σ, r (σ, y) * wbar y t

/-- Definitional equation for `backsteppingInverseTransform`. -/
theorem backsteppingInverseTransform_def :
    backsteppingInverseTransform = fun r wbar σ t ↦
      wbar σ t + ∫ y in (0 : ℝ)..σ, r (σ, y) * wbar y t := rfl

/-- Pointwise evaluation of `backsteppingInverseTransform`. -/
@[simp, grind =] theorem backsteppingInverseTransform_apply (r : ℝ × ℝ → ℝ) (wbar : ℝ → ℝ → ℝ)
    (σ t : ℝ) :
    backsteppingInverseTransform r wbar σ t =
      wbar σ t + ∫ y in (0 : ℝ)..σ, r (σ, y) * wbar y t := rfl

private lemma volterra_mutual_inverse_of_resolvent {k₁ k₂ : ℝ × ℝ → ℝ}
    (hk₁ : ContinuousOn k₁ backsteppingTriangle)
    (hk₂ : ContinuousOn k₂ backsteppingTriangle)
    (hres : ∀ p ∈ backsteppingTriangle, k₂ p - k₁ p = ∫ τ in p.2..p.1, k₂ (p.1, τ) * k₁ (τ, p.2))
    {v : ℝ → ℝ → ℝ} {t : ℝ} (hv : ContinuousOn (fun y ↦ v y t) (Icc 0 1))
    {σ : ℝ} (hσ : σ ∈ Icc 0 1) :
    (v σ t - ∫ y in (0 : ℝ)..σ, k₁ (σ, y) * v y t) +
      ∫ τ in (0 : ℝ)..σ, k₂ (σ, τ) * (v τ t - ∫ y in (0 : ℝ)..τ, k₁ (τ, y) * v y t) = v σ t := by
  let k₁e := extTri k₁; have hk₁e : Continuous k₁e := continuous_extTri hk₁
  let k₂e := extTri k₂; have hk₂e : Continuous k₂e := continuous_extTri hk₂
  let ve := extIcc01 (fun y ↦ v y t); have hve : Continuous ve := continuous_extIcc01 hv
  have hk₁_eq : ∀ {a b : ℝ}, (a, b) ∈ backsteppingTriangle → k₁e (a, b) = k₁ (a, b) :=
    fun hp ↦ by simp [k₁e, extTri, backsteppingTriangleRetract_of_mem hp]
  have hk₂_eq : ∀ {a b : ℝ}, (a, b) ∈ backsteppingTriangle → k₂e (a, b) = k₂ (a, b) :=
    fun hp ↦ by simp [k₂e, extTri, backsteppingTriangleRetract_of_mem hp]
  have hve_eq : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 → ve y = v y t :=
    fun hy ↦ by simp [ve, extIcc01, projIcc_of_mem zero_le_one hy]
  have h1 : IntervalIntegrable (fun τ ↦ k₂e (σ, τ) * ve τ) volume 0 σ :=
    ((hk₂e.comp (continuous_const.prodMk continuous_id)).mul hve).intervalIntegrable 0 σ
  have hc_in : Continuous fun τ : ℝ ↦ ∫ y in (0 : ℝ)..τ, k₁e (τ, y) * ve y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
      ((hk₁e.comp (continuous_fst.prodMk continuous_snd)).mul (hve.comp continuous_snd))
      continuous_id
  have h2 : IntervalIntegrable (fun τ ↦ k₂e (σ, τ) * ∫ y in (0 : ℝ)..τ, k₁e (τ, y) * ve y)
      volume 0 σ :=
    ((hk₂e.comp (continuous_const.prodMk continuous_id)).mul hc_in).intervalIntegrable 0 σ
  have h3 : IntervalIntegrable (fun y ↦ (∫ τ in y..σ, k₂e (σ, τ) * k₁e (τ, y)) * ve y)
      volume 0 σ :=
    ((continuous_parametric_intervalIntegral_both continuous_id continuous_const
      (by fun_prop : Continuous (Function.uncurry fun y τ ↦ k₂e (σ, τ) * k₁e (τ, y)))).mul
      hve).intervalIntegrable 0 σ
  have h4 : IntervalIntegrable (fun y ↦ k₁e (σ, y) * ve y) volume 0 σ :=
    ((hk₁e.comp (continuous_const.prodMk continuous_id)).mul hve).intervalIntegrable 0 σ
  have hswap := intervalIntegral_tri_swap
    (g := fun τ y ↦ k₂e (σ, τ) * k₁e (τ, y) * ve y) (by fun_prop) hσ.1
  have hL : (∫ τ in (0 : ℝ)..σ, ∫ y in (0 : ℝ)..τ, k₂e (σ, τ) * k₁e (τ, y) * ve y) =
      ∫ τ in (0 : ℝ)..σ, k₂e (σ, τ) * ∫ y in (0 : ℝ)..τ, k₁e (τ, y) * ve y :=
    intervalIntegral.integral_congr fun _ _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hR : (∫ y in (0 : ℝ)..σ, ∫ τ in y..σ, k₂e (σ, τ) * k₁e (τ, y) * ve y) =
      ∫ y in (0 : ℝ)..σ, (∫ τ in y..σ, k₂e (σ, τ) * k₁e (τ, y)) * ve y :=
    intervalIntegral.integral_congr fun _ _ ↦ by rw [← intervalIntegral.integral_mul_const]
  have heq1 : (∫ y in (0 : ℝ)..σ, k₁ (σ, y) * v y t) = ∫ y in (0 : ℝ)..σ, k₁e (σ, y) * ve y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hσ.1] at hy; rw [hk₁_eq ⟨hy.1, hy.2, hσ.2⟩, hve_eq ⟨hy.1, hy.2.trans hσ.2⟩]
  have heq2 : (∫ τ in (0 : ℝ)..σ, k₂ (σ, τ) * (v τ t - ∫ y in (0 : ℝ)..τ, k₁ (τ, y) * v y t)) =
      ∫ τ in (0 : ℝ)..σ, k₂e (σ, τ) * (ve τ - ∫ y in (0 : ℝ)..τ, k₁e (τ, y) * ve y) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hσ.1] at hτ
      rw [hk₂_eq ⟨hτ.1, hτ.2, hσ.2⟩, hve_eq ⟨hτ.1, hτ.2.trans hσ.2⟩]; congr 2
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hτ.1] at hy
      rw [hk₁_eq ⟨hy.1, hy.2, hτ.2.trans hσ.2⟩, hve_eq ⟨hy.1, hy.2.trans (hτ.2.trans hσ.2)⟩]
  have hsub_int :
      (∫ τ in (0 : ℝ)..σ, k₂e (σ, τ) * (ve τ - ∫ y in (0 : ℝ)..τ, k₁e (τ, y) * ve y)) =
      (∫ τ in (0 : ℝ)..σ, k₂e (σ, τ) * ve τ) -
        ∫ τ in (0 : ℝ)..σ, k₂e (σ, τ) * ∫ y in (0 : ℝ)..τ, k₁e (τ, y) * ve y := by
    simp_rw [mul_sub]; exact intervalIntegral.integral_sub h1 h2
  have hcomb : (∫ y in (0 : ℝ)..σ, k₂e (σ, y) * ve y) -
      (∫ y in (0 : ℝ)..σ, (∫ τ in y..σ, k₂e (σ, τ) * k₁e (τ, y)) * ve y) -
      (∫ y in (0 : ℝ)..σ, k₁e (σ, y) * ve y) = 0 := by
    rw [← intervalIntegral.integral_sub h1 h3, ← intervalIntegral.integral_sub (h1.sub h3) h4]
    have h0 : (∫ y in (0 : ℝ)..σ,
        (k₂e (σ, y) * ve y - (∫ τ in y..σ, k₂e (σ, τ) * k₁e (τ, y)) * ve y -
          k₁e (σ, y) * ve y)) = ∫ _ in (0 : ℝ)..σ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hσ.1] at hy
      have hr := hres (σ, y) ⟨hy.1, hy.2, hσ.2⟩
      have hin : (∫ τ in y..σ, k₂e (σ, τ) * k₁e (τ, y)) = ∫ τ in y..σ, k₂ (σ, τ) * k₁ (τ, y) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hy.2] at hτ
          rw [hk₂_eq ⟨hy.1.trans hτ.1, hτ.2, hσ.2⟩, hk₁_eq ⟨hy.1, hτ.1, hτ.2.trans hσ.2⟩]
      rw [hk₂_eq ⟨hy.1, hy.2, hσ.2⟩, hk₁_eq ⟨hy.1, hy.2, hσ.2⟩, hve_eq ⟨hy.1, hy.2.trans hσ.2⟩, hin]
      linear_combination hr * v y t
    rw [h0, intervalIntegral.integral_zero]
  rw [heq1, heq2, hsub_int, ← hL, hswap, hR]; linarith

/-- Left-inverse identity $\mathcal{T}_r^{-1}(\mathcal{T}_k v)(\sigma, t) = v(\sigma, t)$ on
$[0, 1]$ for $v(\cdot, t) \in C([0, 1])$. -/
theorem backsteppingInverseTransform_backsteppingTransform {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1)) (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {v : ℝ → ℝ → ℝ} {t : ℝ} (hv : ContinuousOn (fun y ↦ v y t) (Icc 0 1))
    {σ : ℝ} (hσ : σ ∈ Icc 0 1) :
    backsteppingInverseTransform (backsteppingResolventKernel G F)
      (backsteppingTransform (backsteppingKernel G F) v) σ t = v σ t :=
  volterra_mutual_inverse_of_resolvent (continuousOn_backsteppingKernel hG hF)
    (continuousOn_backsteppingResolventKernel hG hF)
    (fun _ hp ↦ backsteppingResolventKernel_sub_eq_integral_left hG hF hp) hv hσ

/-- Right-inverse identity $\mathcal{T}_k(\mathcal{T}_r^{-1} v)(\sigma, t) = v(\sigma, t)$ on
$[0, 1]$ for $v(\cdot, t) \in C([0, 1])$. -/
theorem backsteppingTransform_backsteppingInverseTransform {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1)) (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {v : ℝ → ℝ → ℝ} {t : ℝ} (hv : ContinuousOn (fun y ↦ v y t) (Icc 0 1))
    {σ : ℝ} (hσ : σ ∈ Icc 0 1) :
    backsteppingTransform (backsteppingKernel G F)
      (backsteppingInverseTransform (backsteppingResolventKernel G F) v) σ t = v σ t := by
  have h := volterra_mutual_inverse_of_resolvent
    (k₁ := fun p ↦ -backsteppingResolventKernel G F p)
    (k₂ := fun p ↦ -backsteppingKernel G F p)
    (continuousOn_backsteppingResolventKernel hG hF).neg
    (continuousOn_backsteppingKernel hG hF).neg
    (fun p hp ↦ by
      have hr := backsteppingResolventKernel_sub_eq_integral_right hG hF hp
      simp only [neg_mul, mul_neg, neg_neg, sub_neg_eq_add]; linarith) hv hσ
  simpa [backsteppingTransform_apply, backsteppingInverseTransform_apply, sub_eq_add_neg,
    intervalIntegral.integral_neg] using h

private lemma contDiffOn_backsteppingInverseTransform_rect {r : ℝ × ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) (hr : ContDiffOn ℝ 1 r backsteppingTriangle)
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (Icc 0 1 ×ˢ Icc 0 T)) :
    ContDiffOn ℝ 1 (Function.uncurry (backsteppingInverseTransform r w)) (Icc 0 1 ×ˢ Icc 0 T) := by
  let R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 T
  obtain ⟨rσ, _, hrσ_cont, _, hr_fd⟩ :=
    partial_derivs_of_contDiffOn uniqueDiffOn_backsteppingTriangle hr
  obtain ⟨_, wt, _, hwt_cont, hw_fd⟩ :=
    partial_derivs_of_contDiffOn ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hT)) hw
  have hr_dσ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc y 1,
      HasDerivWithinAt (fun σ' ↦ r (σ', y)) (rσ (σ, y)) (Icc y 1) σ := fun y hy σ hσ ↦ by
    simpa [Function.comp_def] using ((hr_fd (σ, y) ⟨hy.1, hσ.1, hσ.2⟩).comp σ
      ((hasDerivWithinAt_id σ (Icc y 1)).prodMk (hasDerivWithinAt_const σ (Icc y 1) y))
      fun s (hs : s ∈ Icc y 1) ↦
        (⟨hy.1, hs.1, hs.2⟩ : (s, y) ∈ backsteppingTriangle)).hasDerivWithinAt
  have hw_dt : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t' ↦ w y t') (wt (y, t)) (Icc 0 T) t := fun y hy t ht ↦ by
    simpa [Function.comp_def] using ((hw_fd (y, t) ⟨hy, ht⟩).comp t
      ((hasDerivWithinAt_const t (Icc 0 T) y).prodMk (hasDerivWithinAt_id t (Icc 0 T)))
      fun s (hs : s ∈ Icc 0 T) ↦ (⟨hy, hs⟩ : (y, s) ∈ R)).hasDerivWithinAt
  let I : ℝ × ℝ → ℝ := fun p ↦ ∫ y in (0 : ℝ)..p.1, r (p.1, y) * w y p.2
  let Iσ : ℝ × ℝ → ℝ := fun p ↦
    r (p.1, p.1) * w p.1 p.2 + ∫ y in (0 : ℝ)..p.1, rσ (p.1, y) * w y p.2
  let It : ℝ × ℝ → ℝ := fun p ↦ ∫ y in (0 : ℝ)..p.1, r (p.1, y) * wt (y, p.2)
  let extR : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun g p ↦
    g (projIcc 0 1 zero_le_one p.1, projIcc 0 T hT.le p.2)
  have hextR_cont : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g R → Continuous (extR g) := fun hg ↦
    hg.comp_continuous
      ((continuous_subtypeVal.comp (continuous_projIcc (h := zero_le_one))).comp continuous_fst
        |>.prodMk
        ((continuous_subtypeVal.comp (continuous_projIcc (h := hT.le))).comp continuous_snd))
      fun p ↦ ⟨(projIcc 0 1 zero_le_one p.1).property, (projIcc 0 T hT.le p.2).property⟩
  let re := extTri r; have hre : Continuous re := continuous_extTri hr.continuousOn
  let rσe := extTri rσ; have hrσe : Continuous rσe := continuous_extTri hrσ_cont
  let we := extR (Function.uncurry w); have hwe : Continuous we := hextR_cont hw.continuousOn
  let wte := extR wt; have hwte : Continuous wte := hextR_cont hwt_cont
  have hI_cont : ContinuousOn I R := by
    have hc : Continuous fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.1, re (p.1, y) * we (y, p.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
        (by fun_prop : Continuous (Function.uncurry fun p : ℝ × ℝ ↦ fun y ↦
          re (p.1, y) * we (y, p.2))) continuous_fst
    refine hc.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hp.1.1] at hy
    simp [re, we, extTri, extR, projIcc_of_mem zero_le_one ⟨hy.1, hy.2.trans hp.1.2⟩,
      projIcc_of_mem hT.le hp.2, backsteppingTriangleRetract_of_mem
        (show (p.1, y) ∈ backsteppingTriangle from ⟨hy.1, hy.2, hp.1.2⟩)]
  have hIσ_cont : ContinuousOn Iσ R := by
    have hc : Continuous fun p : ℝ × ℝ ↦
        re (p.1, p.1) * we p + ∫ y in (0 : ℝ)..p.1, rσe (p.1, y) * we (y, p.2) :=
      ((hre.comp (continuous_fst.prodMk continuous_fst)).mul hwe).add
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
          (by fun_prop : Continuous (Function.uncurry fun p : ℝ × ℝ ↦ fun y ↦
            rσe (p.1, y) * we (y, p.2))) continuous_fst)
    refine hc.continuousOn.congr fun p hp ↦ ?_
    dsimp only [Iσ]
    simp only [re, we, extTri, extR, projIcc_of_mem zero_le_one hp.1, projIcc_of_mem hT.le hp.2,
      backsteppingTriangleRetract_of_mem (show (p.1, p.1) ∈ backsteppingTriangle from
        ⟨hp.1.1, le_rfl, hp.1.2⟩)]
    congr 1; refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hp.1.1] at hy
    simp [rσe, extTri, projIcc_of_mem zero_le_one ⟨hy.1, hy.2.trans hp.1.2⟩,
      backsteppingTriangleRetract_of_mem (show (p.1, y) ∈ backsteppingTriangle from
        ⟨hy.1, hy.2, hp.1.2⟩)]
  have hIt_cont : ContinuousOn It R := by
    have hc : Continuous fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.1, re (p.1, y) * wte (y, p.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
        (by fun_prop : Continuous (Function.uncurry fun p : ℝ × ℝ ↦ fun y ↦
          re (p.1, y) * wte (y, p.2))) continuous_fst
    refine hc.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hp.1.1] at hy
    simp [re, wte, extTri, extR, projIcc_of_mem zero_le_one ⟨hy.1, hy.2.trans hp.1.2⟩,
      projIcc_of_mem hT.le hp.2, backsteppingTriangleRetract_of_mem
        (show (p.1, y) ∈ backsteppingTriangle from ⟨hy.1, hy.2, hp.1.2⟩)]
  have hI_cd : ContDiffOn ℝ 1 I R :=
    contDiffOn_rect_of_partial_derivs zero_lt_one hT hI_cont hIσ_cont hIt_cont
      (fun t ht σ hσ ↦ hasDerivWithinAt_volterra_integral_IccAB zero_lt_one
        hr.continuousOn hrσ_cont hr_dσ
        (hw.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩) hσ)
      (fun σ hσ t ht ↦ by
        have hd := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
          (F := fun y t' ↦ re (σ, y) * w y t') (Ft := fun y t' ↦ re (σ, y) * wt (y, t'))
          (((hre.comp (continuous_const.prodMk continuous_id)).continuousOn.comp continuousOn_fst
            fun _ _ ↦ mem_univ _).mul hw.continuousOn)
          (((hre.comp (continuous_const.prodMk continuous_id)).continuousOn.comp continuousOn_fst
            fun _ _ ↦ mem_univ _).mul hwt_cont)
          (fun y hy t' ht' ↦ (hw_dt y hy t' ht').const_mul (re (σ, y)))
          ⟨le_rfl, zero_le_one⟩ ht (Eventually.of_forall fun _ ↦ hσ)
          (hasDerivWithinAt_const t (Icc 0 T) σ)
        have heq_re : ∀ y ∈ uIcc (0 : ℝ) σ, re (σ, y) = r (σ, y) := fun y hy ↦ by
          rw [uIcc_of_le hσ.1] at hy
          simp [re, extTri, backsteppingTriangleRetract_of_mem
            (show (σ, y) ∈ backsteppingTriangle from ⟨hy.1, hy.2, hσ.2⟩)]
        refine (hd.congr (fun _ _ ↦ intervalIntegral.integral_congr fun y hy ↦ by rw [heq_re y hy])
          (intervalIntegral.integral_congr fun y hy ↦ by rw [heq_re y hy])).congr_deriv ?_
        dsimp only [It]; rw [mul_zero, zero_add]
        exact intervalIntegral.integral_congr fun y hy ↦ by rw [heq_re y hy])
  exact (hw.add hI_cd).congr fun _ _ ↦ rfl

/-- Space-time $C^1$ preservation of the inverse backstepping transform $\mathcal{T}_r^{-1}$ on
$[0, 1] \times [0, \infty)$ whenever $r \in C^1(\mathcal{T}, \mathbb{R})$. -/
theorem contDiffOn_backsteppingInverseTransform {r : ℝ × ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r backsteppingTriangle)
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (Icc 0 1 ×ˢ Ici 0)) :
    ContDiffOn ℝ 1 (Function.uncurry (backsteppingInverseTransform r w)) (Icc 0 1 ×ˢ Ici 0) := by
  intro p₀ hp₀
  have hp₀2 : 0 ≤ p₀.2 := Set.mem_Ici.mp hp₀.2
  have hrect := contDiffOn_backsteppingInverseTransform_rect (by linarith : 0 < p₀.2 + 1) hr
    (hw.mono (Set.prod_mono Subset.rfl fun _ ht ↦ ht.1))
  have hmem_nhds : (Icc (0 : ℝ) 1 ×ˢ Icc 0 (p₀.2 + 1)) ∈ 𝓝[Icc 0 1 ×ˢ Ici 0] p₀ := by
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod self_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (by linarith : p₀.2 < p₀.2 + 1)))
      fun _ ht ↦ ⟨ht.1, ht.2.le⟩)
  exact (hrect p₀ ⟨hp₀.1, hp₀2, by linarith⟩).mono_of_mem_nhdsWithin hmem_nhds

/-- Spatial $C^1$ preservation of the inverse backstepping transform $\mathcal{T}_r^{-1}$ on
$[0, 1]$ whenever $r \in C^1(\mathcal{T}, \mathbb{R})$. -/
theorem contDiffOn_backsteppingInverseTransform_Icc {r : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r backsteppingTriangle) (hw : ContDiffOn ℝ 1 w (Icc 0 1)) :
    ContDiffOn ℝ 1 (fun σ ↦ backsteppingInverseTransform r (fun y _ ↦ w y) σ 0) (Icc 0 1) := by
  have hW : ContDiffOn ℝ 1 (Function.uncurry fun (y _ : ℝ) ↦ w y) (Icc 0 1 ×ˢ Ici 0) :=
    (hw.comp (contDiff_fst.contDiffOn (s := Icc 0 1 ×ˢ Ici 0)) fun _ hp ↦ hp.1).congr
      fun _ _ ↦ rfl
  exact ((contDiffOn_backsteppingInverseTransform hr hW).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hσ ↦ ⟨hσ, le_rfl⟩).congr fun _ _ ↦ rfl

end ResolventAndInverse
end BacksteppingKernel
