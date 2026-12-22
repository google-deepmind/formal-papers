/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Smith Radial-Averaging Operator: Smoothness, $L^p$, and Fourier $L^2$ Gradient Estimates

Defines the Smith radial-averaging operator on $\mathbb{R}^d$,
$$
  (S_\psi f)(x) = \int_0^{1/2} \int_{\mathbb{R}^d} \psi(y)\, f((1 - t) x + t y)\, dy\, dt,
$$
establishes its basic regularity, compact support, linearity, star-shaped localization,
directional derivative formula, zero-order $L^p(\mathbb{R}^d)$ boundedness ($1 \le p < \infty$),
and the global $L^2(\mathbb{R}^d)$ Fourier--Plancherel gradient estimate for directional
derivatives of $S_\psi f$. All proofs rely only on standard Lean axioms.

## Main declarations

* `PaperLib.OperatorBV.smithAvgOp`, `PaperLib.OperatorBV.smithAvgOp_def`,
  `PaperLib.OperatorBV.smithAvgOp_apply`: the Smith radial-averaging operator and its
  definitional/pointwise equations.
* `PaperLib.OperatorBV.contDiff_smithAvgOp`, `PaperLib.OperatorBV.hasCompactSupport_smithAvgOp`,
  `PaperLib.OperatorBV.lineDeriv_smithAvgOp`: smoothness, compact support, and differentiation under
  the integral sign.
* `PaperLib.OperatorBV.smithAvgOp_eq_indicator_of_starShaped`,
  `PaperLib.OperatorBV.continuous_smithAvgOp_slice`, `PaperLib.OperatorBV.smithAvgOp_add`,
  `PaperLib.OperatorBV.smithAvgOp_smul`: star-shaped localization, slice continuity, and pointwise
  linearity.
* `PaperLib.OperatorBV.stronglyMeasurable_smithAvgOp`, `PaperLib.OperatorBV.eLpNorm_smithAvgOp_le`:
  strong measurability and zero-order $L^p(\mathbb{R}^d)$ boundedness for $1 \le p < \infty$.
* `PaperLib.OperatorBV.exists_integral_norm_sq_lineDeriv_smithAvgOp_le`: global $L^2(\mathbb{R}^d)$
  Fourier--Plancherel bound for directional derivatives of `smithAvgOp ψ f`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.OperatorBV

open Bornology Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Interval LineDeriv NNReal
  Pointwise Real RealInnerProductSpace SchwartzMap Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. The Smith radial-averaging operator and basic properties -/

section BasicProperties

variable {d : ℕ}

/-- The Smith radial-averaging operator
`(smithAvgOp ψ f) x = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ∫ y, ψ y * f ((1 - t) • x + t • y)`. -/
def smithAvgOp (ψ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
    ∫ y : EuclideanSpace ℝ (Fin d), ψ y * f ((1 - t) • x + t • y)

/-- Definitional equation for `smithAvgOp`. -/
theorem smithAvgOp_def (ψ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    smithAvgOp ψ f = fun x ↦
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        ∫ y : EuclideanSpace ℝ (Fin d), ψ y * f ((1 - t) • x + t • y) := by
  rfl

/-- Pointwise evaluation of `smithAvgOp`. -/
@[simp]
theorem smithAvgOp_apply (ψ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    smithAvgOp ψ f x =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        ∫ y : EuclideanSpace ℝ (Fin d), ψ y * f ((1 - t) • x + t • y) := by
  rfl

private lemma intervalIntegral_zero_half_eq_unit {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (H : ℝ → G) :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ), H t =
      (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..(1 : ℝ), H (s / 2) := by
  have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := (1 : ℝ)) (f := H)
    (c := (2 : ℝ)) (by norm_num)
  rw [zero_div] at h; rw [h, smul_smul]; norm_num

private lemma contDiff_smithAffine :
    ContDiff ℝ ∞ (fun p : (Euc d × ℝ) × Euc d ↦
      (1 - p.1.2 / 2) • p.1.1 + (p.1.2 / 2) • p.2) :=
  ((contDiff_const.sub ((contDiff_snd.comp contDiff_fst).div_const 2)).smul
    (contDiff_fst.comp contDiff_fst)).add
    (((contDiff_snd.comp contDiff_fst).div_const 2).smul contDiff_snd)

/-- Smoothness of `smithAvgOp ψ f` for smooth compactly supported `ψ` and smooth `f`. -/
theorem contDiff_smithAvgOp {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (smithAvgOp ψ f) := by
  have hinner : ContDiff ℝ ∞ (fun p : Euc d × ℝ ↦
      ∫ y : Euc d, ψ y • f ((1 - p.2 / 2) • p.1 + (p.2 / 2) • y)) :=
    TauCeti.PDE.contDiff_integral_compact_smul hψ.continuous hψc (hf.comp contDiff_smithAffine)
  have heq : smithAvgOp ψ f = fun x ↦ (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..(1 : ℝ),
      ∫ y : Euc d, ψ y • f ((1 - s / 2) • x + (s / 2) • y) := by
    funext x; rw [smithAvgOp_apply, intervalIntegral_zero_half_eq_unit]; simp [smul_eq_mul]
  rw [heq]
  exact (contDiff_const (c := (1 / 2 : ℝ))).smul (TauCeti.PDE.contDiff_intervalIntegral_unit hinner)

private def smithSupportJoin (K₁ K₂ : Set (Euc d)) : Set (Euc d) :=
  (fun p : (Euc d × Euc d) × ℝ ↦ (1 - p.2)⁻¹ • (p.1.1 - p.2 • p.1.2)) ''
    ((K₁ ×ˢ K₂) ×ˢ Icc (0 : ℝ) (1 / 2))

private lemma isCompact_smithSupportJoin {K₁ K₂ : Set (Euc d)}
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) : IsCompact (smithSupportJoin K₁ K₂) := by
  have hinv : ContinuousOn (fun p : (Euc d × Euc d) × ℝ ↦ (1 - p.2)⁻¹)
      ((K₁ ×ˢ K₂) ×ˢ Icc (0 : ℝ) (1 / 2)) :=
    (continuousOn_const.sub continuousOn_snd).inv₀ fun p hp ↦ by
      simp only [Pi.sub_apply]; linarith [hp.2.2]
  have hc : Continuous (fun p : (Euc d × Euc d) × ℝ ↦ p.1.1 - p.2 • p.1.2) := by fun_prop
  exact ((h₁.prod h₂).prod isCompact_Icc).image_of_continuousOn (hinv.smul hc.continuousOn)

private lemma mem_smithSupportJoin {K₁ K₂ : Set (Euc d)} {x y : Euc d} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (hw : (1 - t) • x + t • y ∈ K₁) (hy : y ∈ K₂) :
    x ∈ smithSupportJoin K₁ K₂ := by
  refine ⟨⟨⟨(1 - t) • x + t • y, y⟩, t⟩, ⟨⟨hw, hy⟩, ht⟩, ?_⟩
  dsimp only; rw [add_sub_cancel_right, inv_smul_smul₀ (by linarith [ht.2])]

private lemma support_smithAvgOp_subset (ψ f : Euc d → ℝ) :
    Function.support (smithAvgOp ψ f) ⊆ smithSupportJoin (tsupport f) (tsupport ψ) := by
  intro x hx; by_contra hnot; apply hx
  rw [smithAvgOp_apply, intervalIntegral.integral_of_le (by norm_num)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hzero (y : Euc d) : ψ y * f ((1 - t) • x + t • y) = 0 := by
    by_cases hψy : ψ y = 0
    · simp [hψy]
    · by_cases hfw : f ((1 - t) • x + t • y) = 0
      · simp [hfw]
      · exact (hnot (mem_smithSupportJoin ⟨ht.1.le, ht.2⟩ (subset_tsupport f hfw)
          (subset_tsupport ψ hψy))).elim
  simp [hzero]

/-- Compact support of `smithAvgOp ψ f` when both `ψ` and `f` have compact support. -/
theorem hasCompactSupport_smithAvgOp {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψc : HasCompactSupport ψ) (hfc : HasCompactSupport f) :
    HasCompactSupport (smithAvgOp ψ f) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_smithSupportJoin hfc hψc)
    (support_smithAvgOp_subset ψ f)

/-- Directional derivative formula for `smithAvgOp ψ f` under the integral sign. -/
theorem lineDeriv_smithAvgOp {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hf : ContDiff ℝ ∞ f)
    (x v : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ (smithAvgOp ψ f) x v =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t) *
        ∫ y : EuclideanSpace ℝ (Fin d),
          ψ y * lineDeriv ℝ f ((1 - t) • x + t • y) v := by
  let F : (Euc d × ℝ) × Euc d → ℝ :=
    fun p ↦ f ((1 - p.1.2 / 2) • p.1.1 + (p.1.2 / 2) • p.2)
  have hF : ContDiff ℝ ∞ F := hf.comp contDiff_smithAffine
  let G : Euc d × ℝ → ℝ := fun p ↦ ∫ y : Euc d, ψ y • F (p, y)
  have hG : ContDiff ℝ ∞ G := TauCeti.PDE.contDiff_integral_compact_smul hψ.continuous hψc hF
  have heq : smithAvgOp ψ f =
      fun x' ↦ (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..(1 : ℝ), G (x', s) := by
    funext x'; rw [smithAvgOp_apply, intervalIntegral_zero_half_eq_unit]; simp [G, F, smul_eq_mul]
  have hfd : HasFDerivAt (smithAvgOp ψ f)
      ((1 / 2 : ℝ) • ∫ s in (0 : ℝ)..(1 : ℝ), fderiv ℝ (fun x' ↦ G (x', s)) x) x := by
    rw [heq]; exact (TauCeti.PDE.hasFDerivAt_intervalIntegral_unit hG x).const_smul (1 / 2 : ℝ)
  have hfd_slice (s : ℝ) :
      fderiv ℝ (fun x' ↦ G (x', s)) x =
        ∫ y : Euc d, ψ y • fderiv ℝ (fun x' ↦ F ((x', s), y)) x :=
    (TauCeti.PDE.hasFDerivAt_integral_compact_smul hψ.continuous hψc
      (hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)) x).fderiv
  have hfd_pt (s : ℝ) (y : Euc d) :
      fderiv ℝ (fun x' ↦ F ((x', s), y)) x v =
        (1 - s / 2) * lineDeriv ℝ f ((1 - s / 2) • x + (s / 2) • y) v := by
    have hφ : HasFDerivAt (fun x' : Euc d ↦ (1 - s / 2) • x' + (s / 2) • y)
        ((1 - s / 2) • ContinuousLinearMap.id ℝ (Euc d)) x := by
      simpa using ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (1 - s / 2)).add_const ((s / 2) • y)
    have hcomp : HasFDerivAt (fun x' : Euc d ↦ F ((x', s), y))
        ((fderiv ℝ f ((1 - s / 2) • x + (s / 2) • y)).comp
          ((1 - s / 2) • ContinuousLinearMap.id ℝ (Euc d))) x :=
      ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x hφ
    rw [hcomp.fderiv]
    simp [smul_eq_mul, (hf.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  have hcont_left {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {H : Euc d × P → ℝ}
      (hH : ContDiff ℝ ∞ H) : Continuous (fun p : P ↦ fderiv ℝ (fun x' ↦ H (x', p)) x) := by
    have hH1 : ContDiff ℝ 1 H := hH.of_le (by simp)
    have h1 : (fun p : P ↦ fderiv ℝ (fun x' ↦ H (x', p)) x) =
        fun p ↦ (fderiv ℝ H (x, p)).comp (ContinuousLinearMap.inl ℝ (Euc d) P) := by
      funext p
      have hc : HasFDerivAt (fun x' : Euc d ↦ H (x', p))
          ((fderiv ℝ H (x, p)).comp ((ContinuousLinearMap.id ℝ (Euc d)).prod 0)) x :=
        (hH1.differentiable one_ne_zero (x, p)).hasFDerivAt.comp x
          ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const p x))
      rw [hc.fderiv]; ext w; simp [ContinuousLinearMap.inl]
    rw [h1]
    exact ((ContinuousLinearMap.compL ℝ (Euc d) (Euc d × P) ℝ).flip
      (ContinuousLinearMap.inl ℝ (Euc d) P)).continuous.comp
      ((hH1.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
  have hint_s : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ (fun x' ↦ G (x', s)) x) volume 0 1 :=
    (hcont_left hG).intervalIntegrable 0 1
  have hint_y (s : ℝ) :
      Integrable (fun y : Euc d ↦ ψ y • fderiv ℝ (fun x' ↦ F ((x', s), y)) x) :=
    (hψ.continuous.smul (hcont_left
      (hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))))
      |>.integrable_of_hasCompactSupport hψc.smul_right
  rw [hfd.differentiableAt.lineDeriv_eq_fderiv, hfd.fderiv, FunLike.coe_smul,
    Pi.smul_apply, intervalIntegral_zero_half_eq_unit]
  congr 1; rw [ContinuousLinearMap.intervalIntegral_apply hint_s v]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hfd_slice s, ContinuousLinearMap.integral_apply (hint_y s) v]
  simp_rw [FunLike.coe_smul, Pi.smul_apply, hfd_pt s, smul_eq_mul,
    show ∀ y : Euc d, ψ y * ((1 - s / 2) * lineDeriv ℝ f ((1 - s / 2) • x + (s / 2) • y) v) =
      (1 - s / 2) * (ψ y * lineDeriv ℝ f ((1 - s / 2) • x + (s / 2) • y) v) from fun _ ↦ by ring]
  rw [integral_const_mul]

/-- On a set `U` star-shaped with respect to an open ball containing `tsupport ψ`,
`smithAvgOp ψ f` agrees on `U` with `smithAvgOp ψ (U.indicator f)`. -/
theorem smithAvgOp_eq_indicator_of_starShaped
    {U : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : TauCeti.PDE.IsStarShapedWrtBall U x₀ r₀)
    {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψsupp : tsupport ψ ⊆ Metric.ball x₀ r₀) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    smithAvgOp ψ f x = smithAvgOp ψ (U.indicator f) x := by
  rw [smithAvgOp_apply, smithAvgOp_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at ht
  congr 1 with y
  by_cases hy : y ∈ tsupport ψ
  · rw [Set.indicator_of_mem (hstar.seg_mem hx (hψsupp hy) ⟨ht.1, ht.2.trans (by norm_num)⟩)]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- Continuity in the radial parameter `t` of the inner spatial integral of `smithAvgOp`. -/
theorem continuous_smithAvgOp_slice {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ ↦
      ∫ y : EuclideanSpace ℝ (Fin d), ψ y * f ((1 - t) • x + t • y)) := by
  have heq : (fun t : ℝ ↦ ∫ y : Euc d, ψ y * f ((1 - t) • x + t • y)) =
      fun t : ℝ ↦ ∫ y : tsupport ψ, ψ y * f ((1 - t) • x + t • (y : Euc d))
        ∂(Measure.comap (Subtype.val : tsupport ψ → Euc d) volume) := funext fun t ↦
    TauCeti.PDE.integral_eq_subtype_comap hψc volume fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  rw [heq]
  have : CompactSpace (tsupport ψ) := isCompact_iff_compactSpace.mp hψc
  have : IsFiniteMeasure (Measure.comap (Subtype.val : tsupport ψ → Euc d) volume) :=
    TauCeti.PDE.isFiniteMeasure_comap_compact hψc volume
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  have hc : Continuous (fun p : ℝ × tsupport ψ ↦
      ψ p.2 * f ((1 - p.1) • x + p.1 • (p.2 : Euc d))) :=
    (hψ.comp (continuous_subtypeVal.comp continuous_snd)).mul
      (hf.comp (((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ 1).prod isCompact_univ).exists_bound_of_continuousOn
    hc.continuousOn
  exact continuousAt_of_dominated (bound := fun _ : tsupport ψ ↦ M)
    (Eventually.of_forall fun t ↦
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem (closedBall_mem_nhds t₀ zero_lt_one) fun t ht ↦
      Eventually.of_forall fun y ↦ hM (t, y) ⟨ht, mem_univ _⟩)
    (integrable_const M)
    (Eventually.of_forall fun y ↦ (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- Pointwise additivity of `smithAvgOp ψ` on continuous functions. -/
theorem smithAvgOp_add {ψ g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (x : EuclideanSpace ℝ (Fin d)) :
    smithAvgOp ψ (fun y ↦ g₁ y + g₂ y) x = smithAvgOp ψ g₁ x + smithAvgOp ψ g₂ x := by
  rw [smithAvgOp_apply, smithAvgOp_apply, smithAvgOp_apply,
    ← intervalIntegral.integral_add
      ((continuous_smithAvgOp_slice hψ hψc hg₁ x).intervalIntegrable _ _)
      ((continuous_smithAvgOp_slice hψ hψc hg₂ x).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h1 : Integrable (fun y : Euc d ↦ ψ y * g₁ ((1 - t) • x + t • y)) :=
    (hψ.mul (hg₁.comp (by fun_prop))).integrable_of_hasCompactSupport hψc.mul_right
  have h2 : Integrable (fun y : Euc d ↦ ψ y * g₂ ((1 - t) • x + t • y)) :=
    (hψ.mul (hg₂.comp (by fun_prop))).integrable_of_hasCompactSupport hψc.mul_right
  rw [← integral_add h1 h2]
  congr 1 with y; ring

/-- Pointwise scalar homogeneity of `smithAvgOp ψ`. -/
theorem smithAvgOp_smul {ψ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smithAvgOp ψ (fun y ↦ c * g y) x = c * smithAvgOp ψ g x := by
  rw [smithAvgOp_apply, smithAvgOp_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← integral_const_mul]; congr 1 with y; ring

end BasicProperties

/-! ### 2. Zero-order `L^p` (`1 ≤ p < ∞`) estimate for `smithAvgOp` -/

section ZeroOrderLp

variable {d : ℕ}

/-- Strong measurability of `smithAvgOp ψ g` for continuous `ψ` and strongly measurable `g`. -/
theorem stronglyMeasurable_smithAvgOp {ψ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) (hg : StronglyMeasurable g) :
    StronglyMeasurable (smithAvgOp ψ g) := by
  have heq : smithAvgOp ψ g = fun x ↦
      ∫ t in Ioc (0 : ℝ) (1 / 2), ∫ y : Euc d, ψ y * g ((1 - t) • x + t • y) :=
    funext fun x ↦ by rw [smithAvgOp_apply, intervalIntegral.integral_of_le (by norm_num)]
  rw [heq]
  have haff : Continuous (fun p : (Euc d × ℝ) × Euc d ↦
      (1 - p.1.2) • p.1.1 + p.1.2 • p.2) := by
    fun_prop
  exact ((hψ.comp continuous_snd).stronglyMeasurable.mul
    (hg.comp_measurable haff.measurable)).integral_prod_right'.integral_prod_right'

/-- Zero-order $L^p(\mathbb{R}^d)$ boundedness of `smithAvgOp ψ` for $1 \le p < \infty$. -/
theorem eLpNorm_smithAvgOp_le {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ (∞ : ℝ≥0∞))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : StronglyMeasurable g) :
    eLpNorm (smithAvgOp ψ g) p (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p.toReal - 1) *
          ∫ y : EuclideanSpace ℝ (Fin d), ‖ψ y‖) *
        eLpNorm g p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set p₀ : ℝ := p.toReal
  have hp₀_ge1 : 1 ≤ p₀ := by simpa [p₀] using ENNReal.toReal_mono hptop hp1
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀_ge1
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
  let μψ : Measure (Euc d) := volume.withDensity (fun y ↦ ‖ψ y‖ₑ)
  let ν : Measure (ℝ × Euc d) := μI.prod μψ
  have hμψ_univ : μψ Set.univ = ENNReal.ofReal (∫ y, ‖ψ y‖) := by
    dsimp only [μψ]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hψ.integrable_of_hasCompactSupport hψc)]
  have hμI_univ : μI Set.univ = ENNReal.ofReal (1 / 2 : ℝ) := by
    dsimp only [μI]; rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hν_univ : ν Set.univ = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ y, ‖ψ y‖) := by
    dsimp only [ν]; rw [← Set.univ_prod_univ, Measure.prod_prod, hμI_univ, hμψ_univ,
      ← ENNReal.ofReal_mul (by norm_num)]
  have : IsFiniteMeasure μI := ⟨by rw [hμI_univ]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μψ := ⟨by rw [hμψ_univ]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  have haff_x (x : Euc d) : Continuous (fun q : ℝ × Euc d ↦ (1 - q.1) • x + q.1 • q.2) := by
    fun_prop
  have hpt (x : Euc d) :
      ‖smithAvgOp ψ g x‖ₑ ≤ ∫⁻ q : ℝ × Euc d, ‖g ((1 - q.1) • x + q.1 • q.2)‖ₑ ∂ν := by
    rw [smithAvgOp_apply, intervalIntegral.integral_of_le (by norm_num)]
    calc ‖∫ t in Ioc (0 : ℝ) (1 / 2), ∫ y, ψ y * g ((1 - t) • x + t • y)‖ₑ
        ≤ ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ∫⁻ y, ‖ψ y * g ((1 - t) • x + t • y)‖ₑ :=
          (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _)
      _ = ∫⁻ t, ∫⁻ y, ‖g ((1 - t) • x + t • y)‖ₑ ∂μψ ∂μI := by
          refine lintegral_congr fun t ↦ ?_
          dsimp only [μψ]
          have hc_y : Continuous (fun y : Euc d ↦ (1 - t) • x + t • y) := by fun_prop
          have hgm : AEMeasurable (fun y : Euc d ↦ ‖g ((1 - t) • x + t • y)‖ₑ) volume :=
            (hg.eNorm.comp hc_y.measurable).aemeasurable
          rw [lintegral_withDensity_eq_lintegral_mul₀ hψ.eNorm.aemeasurable hgm]
          exact lintegral_congr fun y ↦ by rw [Pi.mul_apply, eNorm_mul]
      _ = ∫⁻ q : ℝ × Euc d, ‖g ((1 - q.1) • x + q.1 • q.2)‖ₑ ∂ν :=
          (lintegral_prod _ (hg.eNorm.comp (haff_x x).measurable).aemeasurable).symm
  have hholder (x : Euc d) :
      (∫⁻ q : ℝ × Euc d, ‖g ((1 - q.1) • x + q.1 • q.2)‖ₑ ∂ν) ^ p₀ ≤
        (ν Set.univ) ^ (p₀ - 1) * ∫⁻ q : ℝ × Euc d, ‖g ((1 - q.1) • x + q.1 • q.2)‖ₑ ^ p₀ ∂ν := by
    by_cases hp1_eq : p₀ = 1
    · simp [hp1_eq]
    · have hp₀_gt1 : 1 < p₀ := lt_of_le_of_ne hp₀_ge1 (Ne.symm hp1_eq)
      have hconj : (p₀ / (p₀ - 1)).HolderConjugate p₀ :=
        (Real.holderConjugate_iff.2 ⟨hp₀_gt1, by
          have : p₀ - 1 ≠ 0 := by linarith
          field_simp; ring⟩).symm
      have hgm : AEMeasurable (fun q : ℝ × Euc d ↦ ‖g ((1 - q.1) • x + q.1 • q.2)‖ₑ) ν :=
        (hg.eNorm.comp (haff_x x).measurable).aemeasurable
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
        (aemeasurable_const (b := (1 : ℝ≥0∞))) hgm
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at h1
      have hpow := ENNReal.rpow_le_rpow h1 hp₀_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one] at hpow
      have hexp : 1 / (p₀ / (p₀ - 1)) * p₀ = p₀ - 1 := by
        have : p₀ - 1 ≠ 0 := by linarith
        field_simp [hp₀_pos.ne']
      rwa [hexp] at hpow
  have haff_all : Continuous (fun p : Euc d × (ℝ × Euc d) ↦
      (1 - p.2.1) • p.1 + p.2.1 • p.2.2) := by
    fun_prop
  have hjoint : AEMeasurable
      (Function.uncurry fun (x : Euc d) (q : ℝ × Euc d) ↦
        ‖g ((1 - q.1) • x + q.1 • q.2)‖ₑ ^ p₀)
      ((volume : Measure (Euc d)).prod ν) :=
    ((hg.eNorm.comp haff_all.measurable).pow_const p₀).aemeasurable
  have hmem : ∀ᵐ q ∂ν, q.1 ∈ Ioc (0 : ℝ) (1 / 2) := by
    dsimp only [ν, μI]
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Eventually.of_forall fun _ ↦ ht
  have hlint : (∫⁻ x : Euc d, ‖smithAvgOp ψ g x‖ₑ ^ p₀) ≤
      (ν Set.univ) ^ p₀ * ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ w : Euc d, ‖g w‖ₑ ^ p₀ := by
    calc ∫⁻ x, ‖smithAvgOp ψ g x‖ₑ ^ p₀
        ≤ ∫⁻ x, (ν Set.univ) ^ (p₀ - 1) *
            ∫⁻ q, ‖g ((1 - q.1) • x + q.1 • q.2)‖ₑ ^ p₀ ∂ν :=
          lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (hpt x) hp₀_pos.le).trans (hholder x)
      _ = (ν Set.univ) ^ (p₀ - 1) *
            ∫⁻ q, ∫⁻ x, ‖g ((1 - q.1) • x + q.1 • q.2)‖ₑ ^ p₀ ∂volume ∂ν := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            (measure_ne_top ν _)), lintegral_lintegral_swap hjoint]
      _ ≤ (ν Set.univ) ^ (p₀ - 1) *
            ∫⁻ _q, ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ w, ‖g w‖ₑ ^ p₀ ∂volume ∂ν := by
          refine mul_le_mul_of_nonneg_left
            (lintegral_mono_ae (hmem.mono fun q hq ↦ ?_)) zero_le
          have h1t_pos : 0 < 1 - q.1 := by linarith [hq.2]
          have hdil := Measure.lintegral_comp_inv_smul (volume : Measure (Euc d))
            (fun w ↦ ‖g (w + q.1 • q.2)‖ₑ ^ p₀) (inv_ne_zero h1t_pos.ne')
          simp only [inv_inv, finrank_euclideanSpace_fin, inv_pow,
            abs_of_pos (inv_pos.mpr (pow_pos h1t_pos d))] at hdil
          rw [hdil, lintegral_add_right_eq_self (fun w : Euc d ↦ ‖g w‖ₑ ^ p₀) (q.1 • q.2)]
          gcongr
          simpa [inv_pow] using inv_anti₀ (by positivity)
            (pow_le_pow_left₀ (by norm_num) (by linarith [hq.2] : (1 / 2 : ℝ) ≤ 1 - q.1) d)
      _ = (ν Set.univ) ^ p₀ * ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ w, ‖g w‖ₑ ^ p₀ := by
          rw [lintegral_const, mul_comm _ (ν Set.univ), ← mul_assoc, ← mul_assoc]
          congr 2; nth_rw 2 [← ENNReal.rpow_one (ν Set.univ)]
          rw [← ENNReal.rpow_add_of_nonneg (p₀ - 1) 1 (by linarith) zero_le_one, sub_add_cancel]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (stronglyMeasurable_smithAvgOp hψ hg).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg.aestronglyMeasurable]
  calc (∫⁻ x, ‖smithAvgOp ψ g x‖ₑ ^ p₀) ^ (1 / p₀)
      ≤ ((ν Set.univ) ^ p₀ * ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ w, ‖g w‖ₑ ^ p₀) ^ (1 / p₀) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p₀ - 1) * ∫ y, ‖ψ y‖) *
          (∫⁻ w, ‖g w‖ₑ ^ p₀) ^ (1 / p₀) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        congr 1
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_one, hν_univ,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_one_div, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring

end ZeroOrderLp

/-! ### 3. Fourier transform and `L²(ℝ^d)` bound for `lineDeriv (smithAvgOp ψ f)` -/

section L2FourierBound

variable {d : ℕ}

private def toSchwartzC {f : Euc d → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    𝓢(Euc d, ℂ) :=
  (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)

private lemma toSchwartzC_apply {f : Euc d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x : Euc d) : toSchwartzC hf hfc x = (f x : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

private lemma fourier_smithAvgOp {ψ f : Euc d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (ξ : Euc d) :
    𝓕 (toSchwartzC (contDiff_smithAvgOp hψ hψc hf)
        (hasCompactSupport_smithAvgOp hψc hfc)) ξ =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ((((1 - t) ^ d)⁻¹ : ℝ) : ℂ) *
        𝓕 (toSchwartzC hψ hψc) (-(t / (1 - t)) • ξ) *
        𝓕 (toSchwartzC hf hfc) ((1 - t)⁻¹ • ξ) := by
  let J : Set (Euc d) := smithSupportJoin (tsupport f) (tsupport ψ)
  have hJ : IsCompact J := isCompact_smithSupportJoin hfc hψc
  let K : Set (Euc d) := tsupport ψ
  have hK : IsCompact K := hψc
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hcoe : (fun x : Euc d ↦ 𝐞 (-⟪x, ξ⟫_ℝ) •
      (toSchwartzC (contDiff_smithAvgOp hψ hψc hf)
        (hasCompactSupport_smithAvgOp hψc hfc) x : ℂ)) =
      fun x : Euc d ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (smithAvgOp ψ f x : ℂ) :=
    funext fun x ↦ by rw [toSchwartzC_apply]
  rw [hcoe, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (fun x hx ↦ by
    have h0 : smithAvgOp ψ f x = 0 := by
      by_contra hne; exact hx (support_smithAvgOp_subset ψ f hne)
    rw [h0]; simp)]
  have hinner_C (x : Euc d) : 𝐞 (-⟪x, ξ⟫_ℝ) • (smithAvgOp ψ f x : ℂ) =
      ∫ t in Ioc (0 : ℝ) (1 / 2),
        ∫ y in K, 𝐞 (-⟪x, ξ⟫_ℝ) • (((ψ y * f ((1 - t) • x + t • y)) : ℝ) : ℂ) := by
    rw [smithAvgOp_apply, intervalIntegral.integral_of_le (by norm_num)]
    change 𝐞 (-⟪x, ξ⟫_ℝ) • Complex.ofRealCLM (∫ t in Ioc (0 : ℝ) (1 / 2), _) = _
    rw [← Complex.ofRealCLM.integral_comp_comm
      ((continuous_smithAvgOp_slice hψ.continuous hψc hf.continuous
        x).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    simp only [Circle.smul_def, smul_eq_mul]; rw [← integral_const_mul]; congr 1 with t
    have hint_y : Integrable (fun y : Euc d ↦ ψ y * f ((1 - t) • x + t • y)) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) hψc.mul_right
    rw [← Complex.ofRealCLM.integral_comp_comm hint_y, ← integral_const_mul,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy])]
    rfl
  simp_rw [hinner_C]
  let G : Euc d × ℝ × Euc d → ℂ := fun p ↦
    𝐞 (-⟪p.1, ξ⟫_ℝ) • (((ψ p.2.2 * f ((1 - p.2.1) • p.1 + p.2.1 • p.2.2)) : ℝ) : ℂ)
  have hG_cont : Continuous G :=
    (by fun_prop : Continuous fun p : Euc d × ℝ × Euc d ↦ 𝐞 (-⟪p.1, ξ⟫_ℝ)).smul
      (Complex.continuous_ofReal.comp (by fun_prop))
  have hswap1 : (∫ x in J, ∫ t in Ioc (0 : ℝ) (1 / 2), ∫ y in K, G (x, t, y)) =
      ∫ t in Ioc (0 : ℝ) (1 / 2), ∫ x in J, ∫ y in K, G (x, t, y) := by
    have hint_xt : Integrable (fun p : Euc d × ℝ ↦ ∫ y in K, G (p.1, p.2, y))
        ((volume.restrict J).prod (volume.restrict (Ioc (0 : ℝ) (1 / 2)))) := by
      have hG_int' : Integrable (fun p : (Euc d × ℝ) × Euc d ↦ G (p.1.1, p.1.2, p.2))
          (((volume.restrict J).prod (volume.restrict (Ioc (0 : ℝ) (1 / 2)))).prod
            (volume.restrict K)) := by
        rw [Measure.prod_restrict, Measure.prod_restrict,
          ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
        exact ((hG_cont.comp (by fun_prop)).continuousOn.integrableOn_compact
          ((hJ.prod isCompact_Icc).prod hK)).mono_set
          (Set.prod_mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self) Subset.rfl)
      exact hG_int'.integral_prod_left
    exact integral_integral_swap hint_xt
  rw [hswap1, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at ht
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hint_xy : Integrable (fun p : Euc d × Euc d ↦ G (p.1, t, p.2))
      ((volume.restrict J).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hG_cont.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      |>.continuousOn.integrableOn_compact (hJ.prod hK)
  rw [integral_integral_swap hint_xy]
  have hinner_x (y : Euc d) (hy : y ∈ K) : (∫ x in J, G (x, t, y)) =
      ((((1 - t) ^ d)⁻¹ : ℝ) : ℂ) * (𝐞 (-⟪y, -(t / (1 - t)) • ξ⟫_ℝ) • (ψ y : ℂ)) *
        𝓕 (toSchwartzC hf hfc) ((1 - t)⁻¹ • ξ) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      have hf0 : f ((1 - t) • x + t • y) = 0 := by
        by_contra hne; exact hx (mem_smithSupportJoin ht (subset_tsupport f hne) hy)
      simp [G, hf0])]
    have hfactor : (fun x : Euc d ↦ G (x, t, y)) =
        fun x : Euc d ↦ (ψ y : ℂ) * (𝐞 (-⟪x, ξ⟫_ℝ) • (f ((1 - t) • x + t • y) : ℂ)) :=
      funext fun x ↦ by simp only [G, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]; ring
    rw [hfactor, integral_const_mul, ← integral_add_right_eq_self
      (fun x : Euc d ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (f ((1 - t) • x + t • y) : ℂ)) (-(t / (1 - t)) • y)]
    have hshift : (fun x : Euc d ↦ 𝐞 (-⟪x + -(t / (1 - t)) • y, ξ⟫_ℝ) •
        (f ((1 - t) • (x + -(t / (1 - t)) • y) + t • y) : ℂ)) =
        fun x : Euc d ↦ (𝐞 (-⟪y, -(t / (1 - t)) • ξ⟫_ℝ) : ℂ) *
          (𝐞 (-⟪x, ξ⟫_ℝ) • (f ((1 - t) • x) : ℂ)) := by
      funext x
      have harg : (1 - t) • (x + -(t / (1 - t)) • y) + t • y = (1 - t) • x := by
        rw [smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ h1t.ne', neg_smul,
          add_assoc, neg_add_cancel, add_zero]
      have hchar : 𝐞 (-⟪x + -(t / (1 - t)) • y, ξ⟫_ℝ) =
          𝐞 (-⟪y, -(t / (1 - t)) • ξ⟫_ℝ) * 𝐞 (-⟪x, ξ⟫_ℝ) := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_right,
          show -(⟪x, ξ⟫_ℝ + -(t / (1 - t)) * ⟪y, ξ⟫_ℝ) =
            -(-(t / (1 - t)) * ⟪y, ξ⟫_ℝ) + (-⟪x, ξ⟫_ℝ) by ring, AddChar.map_add_eq_mul]
      rw [harg, hchar, mul_smul, Circle.smul_def, smul_eq_mul]
    rw [hshift, integral_const_mul]
    have hfour_dil : (∫ x : Euc d, 𝐞 (-⟪x, ξ⟫_ℝ) • (f ((1 - t) • x) : ℂ)) =
        (((1 - t) ^ d)⁻¹ : ℝ) • 𝓕 (toSchwartzC hf hfc) ((1 - t)⁻¹ • ξ) := by
      change 𝓕 (fun x : Euc d ↦ (f ((1 - t) • x) : ℂ)) ξ = _
      rw [TauCeti.fourier_comp_smul (fun x : Euc d ↦ (f x : ℂ)) (1 - t) ξ,
        finrank_euclideanSpace_fin, abs_of_pos (pow_pos h1t d)]; congr 1
    rw [hfour_dil]; simp only [Complex.real_smul, Circle.smul_def, smul_eq_mul]; ring
  rw [setIntegral_congr_fun hK.measurableSet hinner_x,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport hy]), integral_mul_const, integral_const_mul]
  congr 2

private lemma lintegral_smithWeight_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (r / (1 + c * t * r) ^ 2) ≤
      ENNReal.ofReal c⁻¹ := by
  have hden (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : 0 < 1 + c * t * r := by
    have : 0 ≤ t := ht.1; positivity
  have hc_on : ContinuousOn (fun t : ℝ ↦ r / (1 + c * t * r) ^ 2) (Icc 0 (1 / 2)) :=
    continuousOn_const.div
      ((continuousOn_const.add
        ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).pow 2)
      fun t ht ↦ (pow_pos (hden t ht) 2).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hc_on.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ by
      have : 0 ≤ t := ht.1.le; positivity)), ← intervalIntegral.integral_of_le (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ ↦ s * r / (1 + c * s * r)) (r / (1 + c * t * r) ^ 2) t := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * r) r t := by simpa using (hasDerivAt_id t).mul_const r
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + c * s * r) (c * r) t :=
      ((((hasDerivAt_id t).const_mul c).mul_const r).const_add 1).congr_deriv (by ring)
    exact (hd1.div hd2 (hden t ht).ne').congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc_on.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable)]
  simp only [zero_mul, zero_div, sub_zero]
  rw [div_le_iff₀ (by positivity)]
  have h1 : c⁻¹ * (1 + c * (1 / 2) * r) = c⁻¹ + 1 / 2 * r := by field_simp [hc.ne']
  rw [h1]; linarith [inv_pos.mpr hc]

private lemma integral_norm_sq_fourier_eq (φ : 𝓢(Euc d, ℂ)) :
    ∫ ξ : Euc d, ‖𝓕 φ ξ‖ ^ 2 = ∫ x : Euc d, ‖φ x‖ ^ 2 := by
  have h1 : ‖(𝓕 φ).toLp 2 (volume : Measure (Euc d))‖ ^ 2 =
      ‖φ.toLp 2 (volume : Measure (Euc d))‖ ^ 2 := by rw [SchwartzMap.norm_fourier_toL2_eq]
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq] at h1
  refine (integral_congr_ae ?_).symm.trans (h1.trans (integral_congr_ae ?_))
  · filter_upwards [(𝓕 φ).coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ; rw [hξ]
  · filter_upwards [φ.coeFn_toLp (p := 2) (by norm_num) volume] with x hx; rw [hx]

/-- Global $L^2(\mathbb{R}^d)$ Fourier--Plancherel bound for directional derivatives of
`smithAvgOp ψ f`. -/
theorem exists_integral_norm_sq_lineDeriv_smithAvgOp_le {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 →
          ∫ x : EuclideanSpace ℝ (Fin d), ‖lineDeriv ℝ (smithAvgOp ψ f) x v‖ ^ 2 ≤
            C * ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 := by
  let ψS : 𝓢(Euc d, ℂ) := toSchwartzC hψ hψc
  obtain ⟨C₀, hC₀⟩ := (𝓕 ψS).decay' 0 0
  obtain ⟨C₂, hC₂⟩ := (𝓕 ψS).decay' 2 0
  let M : ℝ := 2 * (max C₀ 0 + max C₂ 0)
  have hM_nn : 0 ≤ M := by positivity
  have hψ_decay (η : Euc d) : (1 + ‖η‖) ^ 2 * ‖𝓕 ψS η‖ ≤ M := by
    have h0 : ‖𝓕 ψS η‖ ≤ max C₀ 0 := by
      have := hC₀ η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have h2 : ‖η‖ ^ 2 * ‖𝓕 ψS η‖ ≤ max C₂ 0 := by
      have := hC₂ η; simp only [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hsq : (1 + ‖η‖) ^ 2 ≤ 2 * (1 + ‖η‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖η‖)]
    exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans (by linarith)
  refine ⟨(2 * π) ^ 2 * (2 * ((2 : ℝ) ^ d * M) ^ 2), by positivity, fun {f} hf hfc v hv ↦ ?_⟩
  let fS : 𝓢(Euc d, ℂ) := toSchwartzC hf hfc
  let SS : 𝓢(Euc d, ℂ) :=
    toSchwartzC (contDiff_smithAvgOp hψ hψc hf) (hasCompactSupport_smithAvgOp hψc hfc)
  have hplanch : ∫ x : Euc d, ‖lineDeriv ℝ (smithAvgOp ψ f) x v‖ ^ 2 ≤
      (2 * π) ^ 2 * ∫ ξ : Euc d, ‖ξ‖ ^ 2 * ‖𝓕 SS ξ‖ ^ 2 := by
    have hpt (x : Euc d) :
        ‖(∂_{v} SS : 𝓢(Euc d, ℂ)) x‖ ^ 2 = ‖lineDeriv ℝ (smithAvgOp ψ f) x v‖ ^ 2 := by
      have hcoe : (SS : Euc d → ℂ) = Complex.ofRealCLM ∘ smithAvgOp ψ f :=
        funext fun y ↦ toSchwartzC_apply _ _ y
      have hd1 := ((contDiff_smithAvgOp hψ hψc hf).differentiable (by simp) x)
      have hfd : fderiv ℝ (SS : Euc d → ℂ) x =
          Complex.ofRealCLM.comp (fderiv ℝ (smithAvgOp ψ f) x) := by
        rw [hcoe]; exact (Complex.ofRealCLM.hasFDerivAt.comp x hd1.hasFDerivAt).fderiv
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfd, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, Complex.norm_real, hd1.lineDeriv_eq_fderiv]
    have hfour (ξ : Euc d) : ‖𝓕 (∂_{v} SS : 𝓢(Euc d, ℂ)) ξ‖ ^ 2 ≤
        (2 * π) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 SS ξ‖ ^ 2) := by
      rw [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, mul_pow, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_real, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow, sq_abs]
      have hinner : ⟪ξ, v⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        have h1 : |⟪ξ, v⟫_ℝ| ≤ ‖ξ‖ := by
          simpa using (abs_real_inner_le_norm ξ v).trans
            (mul_le_mul_of_nonneg_left hv (norm_nonneg ξ))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [mul_assoc]; gcongr
    calc ∫ x, ‖lineDeriv ℝ (smithAvgOp ψ f) x v‖ ^ 2
        = ∫ ξ, ‖𝓕 (∂_{v} SS : 𝓢(Euc d, ℂ)) ξ‖ ^ 2 := by
          rw [integral_norm_sq_fourier_eq (∂_{v} SS)]; congr 1 with x; exact (hpt x).symm
      _ ≤ (2 * π) ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 SS ξ‖ ^ 2 := by
          rw [← integral_const_mul]
          refine integral_mono ?_
            (((𝓕 SS).integrable_norm_pow_mul_norm_sq 2).const_mul _) hfour
          exact ((𝓕 (∂_{v} SS : 𝓢(Euc d, ℂ))).integrable_norm_pow_mul_norm_sq
            (μ := volume) 0).congr (Eventually.of_forall fun _ ↦ by simp)
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
  let w : Euc d → ℝ → ℝ := fun ξ t ↦ ‖ξ‖ / (1 + 1 * t * ‖ξ‖) ^ 2
  let w2 : Euc d → ℝ → ℝ := fun ζ t ↦ ‖ζ‖ / (1 + (1 / 2) * t * ‖ζ‖) ^ 2
  let Φ : Euc d → ℝ → ℝ≥0∞ :=
    fun ξ t ↦ ENNReal.ofReal (w ξ t * ‖𝓕 fS ((1 - t)⁻¹ • ξ)‖ ^ 2)
  have hpt_enorm (ξ : Euc d) : ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 SS ξ‖ ^ 2) ≤
      ENNReal.ofReal (((2 : ℝ) ^ d * M) ^ 2) * ∫⁻ t, Φ ξ t ∂μI := by
    have hnorm : ENNReal.ofReal (‖ξ‖ * ‖𝓕 SS ξ‖) ≤ ENNReal.ofReal ((2 : ℝ) ^ d * M) *
        ∫⁻ t, ENNReal.ofReal (w ξ t) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (w ξ t) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal ‖𝓕 fS ((1 - t)⁻¹ • ξ)‖) ∂μI := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, fourier_smithAvgOp hψ hψc hf hfc ξ,
        intervalIntegral.integral_of_le (by norm_num), ENNReal.ofReal_mul (norm_nonneg ξ),
        ofReal_norm, ofReal_norm]
      have hint_le :
          ‖∫ t in Ioc (0 : ℝ) (1 / 2), ((((1 - t) ^ d)⁻¹ : ℝ) : ℂ) *
            𝓕 ψS (-(t / (1 - t)) • ξ) * 𝓕 fS ((1 - t)⁻¹ • ξ)‖ₑ ≤
          ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ‖((((1 - t) ^ d)⁻¹ : ℝ) : ℂ) *
            𝓕 ψS (-(t / (1 - t)) • ξ) * 𝓕 fS ((1 - t)⁻¹ • ξ)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
      refine (mul_le_mul_of_nonneg_left hint_le zero_le).trans ?_
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
      have h1t_pos : 0 < 1 - t := by linarith [ht.2]
      have hinv_le : ((1 - t) ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
        simpa [inv_pow] using inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (by norm_num) (by linarith [ht.2] : (1 / 2 : ℝ) ≤ 1 - t) d)
      have hden_pos : 0 < 1 + 1 * t * ‖ξ‖ := by have : 0 ≤ t := ht.1.le; positivity
      have hden_le : 1 + 1 * t * ‖ξ‖ ≤ 1 + ‖-(t / (1 - t)) • ξ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (div_nonneg ht.1.le h1t_pos.le), one_mul]
        have : t ≤ t / (1 - t) := (le_div_iff₀ h1t_pos).2 (by nlinarith [ht.1, ht.2])
        gcongr
      have hψ_bd : ‖𝓕 ψS (-(t / (1 - t)) • ξ)‖ ≤ M / (1 + 1 * t * ‖ξ‖) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hden_pos 2), mul_comm]
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hden_pos.le hden_le 2) (norm_nonneg _)).trans (hψ_decay _)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg ξ),
        ← mul_assoc (ENNReal.ofReal (w ξ t) ^ (1 / 2 : ℝ)),
        ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
        add_halves, ENNReal.rpow_one, ← ENNReal.ofReal_mul (by dsimp only [w]; positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg h1t_pos.le d))]
      calc ‖ξ‖ * (((1 - t) ^ d)⁻¹ * ‖𝓕 ψS (-(t / (1 - t)) • ξ)‖ * ‖𝓕 fS ((1 - t)⁻¹ • ξ)‖)
          ≤ ‖ξ‖ * ((2 : ℝ) ^ d * (M / (1 + 1 * t * ‖ξ‖) ^ 2) *
              ‖𝓕 fS ((1 - t)⁻¹ • ξ)‖) := by gcongr
        _ = (2 : ℝ) ^ d * M * (w ξ t * ‖𝓕 fS ((1 - t)⁻¹ • ξ)‖) := by dsimp only [w]; ring
    have hcs : (∫⁻ t, ENNReal.ofReal (w ξ t) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (w ξ t) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ‖𝓕 fS ((1 - t)⁻¹ • ξ)‖) ∂μI) ^ (2 : ℝ) ≤
        (∫⁻ t, ENNReal.ofReal (w ξ t) ∂μI) * ∫⁻ t, Φ ξ t ∂μI := by
      have hmw : Measurable (fun t : ℝ ↦ ENNReal.ofReal (w ξ t) ^ (1 / 2 : ℝ)) := by
        dsimp only [w]; fun_prop
      have hmf : Measurable (fun t : ℝ ↦ ENNReal.ofReal ‖𝓕 fS ((1 - t)⁻¹ • ξ)‖) :=
        ((𝓕 fS).continuous.measurable.comp
          (by fun_prop : Measurable fun t : ℝ ↦ (1 - t)⁻¹ • ξ)).norm.ennreal_ofReal
      have hsq := ENNReal.rpow_le_rpow
        (ENNReal.lintegral_mul_le_Lp_mul_Lq μI Real.HolderConjugate.two_two
          hmw.aemeasurable (hmw.mul hmf).aemeasurable) (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      refine hsq.trans_eq ?_
      congr 1
      · exact lintegral_congr fun t ↦ by rw [← ENNReal.rpow_mul]; norm_num
      · exact lintegral_congr fun t ↦ by
          rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
          dsimp only [Φ]; rw [ENNReal.ofReal_mul (by dsimp only [w]; positivity)]
    have hsq := ENNReal.rpow_le_rpow hnorm (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at hsq
    refine hsq.trans (mul_le_mul_of_nonneg_left (hcs.trans ?_) zero_le)
    calc (∫⁻ t, ENNReal.ofReal (w ξ t) ∂μI) * ∫⁻ t, Φ ξ t ∂μI
        ≤ ENNReal.ofReal (1 : ℝ)⁻¹ * ∫⁻ t, Φ ξ t ∂μI :=
          mul_le_mul_of_nonneg_right (lintegral_smithWeight_le zero_lt_one (norm_nonneg ξ)) zero_le
      _ = ∫⁻ t, Φ ξ t ∂μI := by simp
  have hfour_bound : ∫ ξ : Euc d, ‖ξ‖ ^ 2 * ‖𝓕 SS ξ‖ ^ 2 ≤
      2 * ((2 : ℝ) ^ d * M) ^ 2 * ∫ ζ : Euc d, ‖𝓕 fS ζ‖ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal ((𝓕 SS).integrable_norm_pow_mul_norm_sq 2)
        (Eventually.of_forall fun _ ↦ by positivity), ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal
        (((𝓕 fS).integrable_norm_pow_mul_norm_sq 0).congr (Eventually.of_forall fun _ ↦ by simp))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hΦ_meas : AEMeasurable (Function.uncurry Φ) (volume.prod μI) := by
      change AEMeasurable (fun p : Euc d × ℝ ↦
        ENNReal.ofReal (w p.1 p.2 * ‖𝓕 fS ((1 - p.2)⁻¹ • p.1)‖ ^ 2)) _
      fun_prop
    have hΨ_meas : AEMeasurable (fun p : ℝ × Euc d ↦
        ENNReal.ofReal (w2 p.2 p.1 * ‖𝓕 fS p.2‖ ^ 2)) (μI.prod volume) := by fun_prop
    calc ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 SS ξ‖ ^ 2)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ d * M) ^ 2) * ∫⁻ ξ, ∫⁻ t, Φ ξ t ∂μI := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_mono hpt_enorm
      _ = ENNReal.ofReal (((2 : ℝ) ^ d * M) ^ 2) * ∫⁻ t, ∫⁻ ξ, Φ ξ t ∂volume ∂μI := by
          rw [lintegral_lintegral_swap hΦ_meas]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ d * M) ^ 2) *
            ∫⁻ t, ∫⁻ ζ, ENNReal.ofReal (w2 ζ t * ‖𝓕 fS ζ‖ ^ 2) ∂volume ∂μI := by
          refine mul_le_mul_of_nonneg_left
            (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_) zero_le
          have h1t_pos : 0 < 1 - t := by linarith [ht.2]
          let g : Euc d → ℝ≥0∞ :=
            fun ζ ↦ ENNReal.ofReal (w ((1 - t) • ζ) t * ‖𝓕 fS ζ‖ ^ 2)
          have hΦ_eq (ξ : Euc d) : Φ ξ t = g ((1 - t)⁻¹ • ξ) := by
            dsimp only [Φ, g]; rw [smul_inv_smul₀ h1t_pos.ne']
          simp_rw [hΦ_eq]
          rw [Measure.lintegral_comp_inv_smul volume g h1t_pos.ne', finrank_euclideanSpace_fin,
            abs_of_pos (pow_pos h1t_pos d)]
          refine (mul_le_mul' (by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (pow_le_one₀ h1t_pos.le (by linarith [ht.1])))
            (lintegral_mono fun ζ ↦ ENNReal.ofReal_le_ofReal ?_)).trans_eq (one_mul _)
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          dsimp only [w, w2]; rw [norm_smul, Real.norm_of_nonneg h1t_pos.le]
          have hden_pos : 0 < 1 + (1 / 2) * t * ‖ζ‖ := by have : 0 ≤ t := ht.1.le; positivity
          have hden_le : 1 + (1 / 2) * t * ‖ζ‖ ≤ 1 + 1 * t * ((1 - t) * ‖ζ‖) := by
            have := mul_le_mul_of_nonneg_right (by linarith [ht.2] : (1 / 2 : ℝ) ≤ 1 - t)
              (mul_nonneg ht.1.le (norm_nonneg ζ)); linarith
          exact div_le_div₀ (norm_nonneg ζ) (by nlinarith [ht.1, norm_nonneg ζ])
            (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)
      _ ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ d * M) ^ 2) *
            ∫⁻ ζ, ENNReal.ofReal (‖𝓕 fS ζ‖ ^ 2) ∂volume := by
          rw [lintegral_lintegral_swap hΨ_meas, mul_comm (2 : ℝ),
            ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun ζ ↦ ?_
          rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
            ENNReal.ofReal_mul (by dsimp only [w2]; have : 0 ≤ t := ht.1.le; positivity),
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          have h2 : ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (w2 ζ t) ≤ ENNReal.ofReal 2 := by
            simpa [w2] using
              lintegral_smithWeight_le (c := (1 / 2 : ℝ)) (by norm_num) (norm_nonneg ζ)
          exact mul_le_mul_of_nonneg_right h2 zero_le
  have hf_planch : ∫ ζ : Euc d, ‖𝓕 fS ζ‖ ^ 2 = ∫ x : Euc d, ‖f x‖ ^ 2 := by
    rw [integral_norm_sq_fourier_eq fS]; congr 1 with x; simp [fS, toSchwartzC_apply]
  calc ∫ x, ‖lineDeriv ℝ (smithAvgOp ψ f) x v‖ ^ 2
      ≤ (2 * π) ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 SS ξ‖ ^ 2 := hplanch
    _ ≤ (2 * π) ^ 2 * (2 * ((2 : ℝ) ^ d * M) ^ 2 * ∫ ζ, ‖𝓕 fS ζ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hfour_bound (sq_nonneg _)
    _ = (2 * π) ^ 2 * (2 * ((2 : ℝ) ^ d * M) ^ 2) * ∫ x, ‖f x‖ ^ 2 := by rw [hf_planch]; ring

end L2FourierBound

end PaperLib.OperatorBV
