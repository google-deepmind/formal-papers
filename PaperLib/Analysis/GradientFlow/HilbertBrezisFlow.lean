/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.EffectiveDomain.Basic
public import TauCeti.Analysis.GradientFlow.EVI.Basic

import PaperLib.Analysis.GradientFlow.EVIFunctional.Basic
import PaperLib.Analysis.GradientFlow.EVIGeneration.Converse
import PaperLib.Analysis.GradientFlow.EVIGeneration.Semigroup
import PaperLib.Analysis.GradientFlow.EVIRegularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.GradientFlow.EVI.MaximalSlope
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

/-!
# Brezis Generation and Regularity for Hilbert Subgradient Flows

On a real Hilbert space `H`, every proper, lower semicontinuous, convex functional `φ : H → EReal`
generates a unique strong subgradient flow `-u'(t) ∈ ∂φ(u(t))` starting from any initial datum in
the subdifferential domain `D(∂φ)`. Combining metric `EVI(0)` gradient-flow regularity with the
minimal-norm subgradient selection `∂⁰ φ` yields Brezis's global Lipschitz regularity, invariance
of `D(∂φ)`, almost-everywhere minimal-selection differential equation `u'(t) = -∂⁰ φ(u(t))`,
convexity and dissipation of `t ↦ (φ (u t)).toReal`, and uniqueness among locally absolutely
continuous strong subgradient flows.

## Main declarations

* `GradientFlow.lipschitzOnWith_of_isEVISolution_zero`: global `‖∂⁰ φ(u 0)‖`-Lipschitz regularity
  on `[0, ∞)` of an `EVI(0)` solution starting in `D(∂φ)`.
* `GradientFlow.subdifferential_nonempty_and_norm_minimalSubgradient_le_of_isEVISolution_zero`:
  invariance of `D(∂φ)` and norm bound `‖∂⁰ φ(u t)‖ ≤ ‖∂⁰ φ(u 0)‖` for all `t ≥ 0`.
* `GradientFlow.antitoneOn_norm_minimalSubgradient`: antitonicity of `t ↦ ‖∂⁰ φ(u t)‖` on
  `[0, ∞)`.
* `GradientFlow.ae_hasDerivAt_neg_minimalSubgradient_of_isEVISolution_zero`: almost-everywhere
  minimal-selection differential equation `u'(t) = -∂⁰ φ(u t)` on `(0, ∞)`.
* `GradientFlow.energy_regularity_of_isEVISolution_zero`: convexity, antitonicity, local absolute
  continuity, and a.e. energy dissipation `(φ ∘ u)'(t) = -‖∂⁰ φ(u t)‖²` on `[0, ∞)`.
* `GradientFlow.brezis_subgradientFlow_unique`: uniqueness of locally absolutely continuous
  subgradient flows on `[0, ∞)`.
* `GradientFlow.existsUnique_brezis_subgradientFlow`: combined Brezis existence, regularity,
  energy dissipation, and uniqueness theorem.

## References

* Vassilis Apidopoulos, Cesare Molinari, Lorenzo Rosasco, Silvia Villa, *Regularization
  properties of dual subgradient flow*, arXiv:2305.06682 (2023) (source licensed under CC0 1.0).
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

universe u

namespace GradientFlow

public section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Global Lipschitz regularity and subdifferential invariance -/

/-- An `EVI(0)` gradient flow of a proper lower semicontinuous convex functional on a real Hilbert
space starting in the subdifferential domain is globally Lipschitz on `[0, ∞)` with constant
`‖∂⁰ φ(u 0)‖`. -/
theorem lipschitzOnWith_of_isEVISolution_zero [CompleteSpace H] {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hu : TauCeti.IsEVISolution 0 φ u)
    (h₀ : (TauCeti.subdifferential (innerₗ H) φ (u 0)).Nonempty) :
    LipschitzOnWith ‖TauCeti.minimalSubgradient 0 φ (u 0)‖₊ u (Ici (0 : ℝ)) := by
  have h₀' : (TauCeti.strongSubdifferential 0 φ (u 0)).Nonempty := by
    rwa [TauCeti.strongSubdifferential_zero]
  have hgc := TauCeti.geodesicallyConvex_zero_of_convex_epigraph (TauCeti.isProper_iff.1 hφ).1 hconv
  have hu0_top := TauCeti.ne_top_of_mem_strongSubdifferential (TauCeti.minimalSubgradient_mem h₀')
  have hslope0 := TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hφ hlsc hgc h₀'
  have hstep : ∀ {h : ℝ}, 0 ≤ h →
      dist (u 0) (u h) ≤ ‖TauCeti.minimalSubgradient 0 φ (u 0)‖ * h := by
    intro h hh
    rcases eq_or_lt_of_le hh with rfl | hhpos
    · simp
    · simpa [hslope0, ENNReal.toReal_ofReal (norm_nonneg _)] using
        hgc.dist_add_le_of_isEVISolution hlsc hu le_rfl hhpos hu0_top
          (by rw [hslope0]; exact ENNReal.ofReal_ne_top) (by norm_num)
  have hle : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      dist (u a) (u b) ≤ ‖TauCeti.minimalSubgradient 0 φ (u 0)‖ * (b - a) := by
    intro a b ha hab
    have hdiff := hu.dist_le (hu.comp_add_const (sub_nonneg.2 hab)) hlsc ha
    rw [show a + (b - a) = b by ring, zero_add] at hdiff
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at hdiff
    exact hdiff.trans (hstep (sub_nonneg.2 hab))
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact (hle hs hst).trans_eq <| by
      rw [coe_nnNorm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  · rw [dist_comm (u s) (u t)]
    exact (hle ht hts).trans_eq <| by
      rw [coe_nnNorm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hts)]

/-- Along an `EVI(0)` gradient flow starting in `D(∂φ)`, the subdifferential remains nonempty at
every time `t ≥ 0` and the minimal-norm subgradient has norm bounded by `‖∂⁰ φ(u 0)‖`. -/
theorem subdifferential_nonempty_and_norm_minimalSubgradient_le_of_isEVISolution_zero
    [CompleteSpace H] {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hu : TauCeti.IsEVISolution 0 φ u)
    (h₀ : (TauCeti.subdifferential (innerₗ H) φ (u 0)).Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty ∧
      ‖TauCeti.minimalSubgradient 0 φ (u t)‖ ≤ ‖TauCeti.minimalSubgradient 0 φ (u 0)‖ := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · exact ⟨h₀, le_rfl⟩
  · have hgc := TauCeti.geodesicallyConvex_zero_of_convex_epigraph
      (TauCeti.isProper_iff.1 hφ).1 hconv
    have hlip := lipschitzOnWith_of_isEVISolution_zero hφ hconv hlsc hu h₀
    set L : ℝ≥0 := ‖TauCeti.minimalSubgradient 0 φ (u 0)‖₊
    have hlim : limsup (fun s : ℝ ↦ edist (u (t + s)) (u t) / ENNReal.ofReal s) (𝓝[>] 0) ≤
        (L : ℝ≥0∞) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hed := hlip (mem_Ici.2 (add_nonneg htpos.le hs.le)) (mem_Ici.2 htpos.le)
      have hdist : edist (t + s) t = ENNReal.ofReal s := by
        rw [edist_dist, Real.dist_eq, add_sub_cancel_left, abs_of_pos hs]
      rw [hdist] at hed
      exact ENNReal.div_le_of_le_mul hed
    have hslope_le := (hu.descendingSlope_le_limsup_edist_div htpos).trans hlim
    have hne' : (TauCeti.strongSubdifferential 0 φ (u t)).Nonempty :=
      (TauCeti.descendingSlope_ne_top_iff_strongSubdifferential_nonempty hφ hlsc hgc
        (hu.apply_ne_top htpos)).1 (ne_top_of_le_ne_top ENNReal.coe_ne_top hslope_le)
    have heq := TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hφ hlsc hgc hne'
    refine ⟨by rwa [← TauCeti.strongSubdifferential_zero],
      (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg L)).1 ?_⟩
    rwa [← heq, ENNReal.ofReal_coe_nnreal]

/-- Along an `EVI(0)` gradient flow starting in `D(∂φ)`, the minimal-norm subgradient norm
`t ↦ ‖∂⁰ φ(u t)‖` is antitone on `[0, ∞)`. -/
theorem antitoneOn_norm_minimalSubgradient [CompleteSpace H] {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hu : TauCeti.IsEVISolution 0 φ u)
    (h₀ : (TauCeti.subdifferential (innerₗ H) φ (u 0)).Nonempty) :
    AntitoneOn (fun t ↦ ‖TauCeti.minimalSubgradient 0 φ (u t)‖) (Ici (0 : ℝ)) := by
  have hgc := TauCeti.geodesicallyConvex_zero_of_convex_epigraph (TauCeti.isProper_iff.1 hφ).1 hconv
  have hanti := hgc.antitoneOn_descendingSlope_of_isEVISolution_zero hlsc hu
  intro s hs t ht hst
  rcases eq_or_lt_of_le hs with rfl | hspos
  · exact (subdifferential_nonempty_and_norm_minimalSubgradient_le_of_isEVISolution_zero
      hφ hconv hlsc hu h₀ ht).2
  · have hne : ∀ {r : ℝ}, 0 ≤ r → (TauCeti.strongSubdifferential 0 φ (u r)).Nonempty := fun hr ↦ by
      rw [TauCeti.strongSubdifferential_zero]
      exact (subdifferential_nonempty_and_norm_minimalSubgradient_le_of_isEVISolution_zero
        hφ hconv hlsc hu h₀ hr).1
    have h1 := hanti hspos (lt_of_lt_of_le hspos hst) hst
    dsimp only at h1 ⊢
    rw [TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hφ hlsc hgc (hne hs),
      TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hφ hlsc hgc (hne ht)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h1

/-! ### Private helpers for almost-everywhere minimal-selection differentiability -/

private lemma norm_slope_eq_toReal_edist_div {u : ℝ → H} {t s : ℝ} (hst : s ≠ t) :
    ‖slope u t s‖ = (edist (u s) (u t) / edist s t).toReal := by
  have hdist_pos : 0 < dist s t := dist_pos.2 hst
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_div_of_pos hdist_pos,
    ENNReal.toReal_ofReal (div_nonneg dist_nonneg hdist_pos.le),
    slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm,
    ← Real.dist_eq, div_eq_inv_mul]

private lemma tendsto_norm_add_zero_of_subdiff {u : ℝ → H} {E : ℝ → ℝ} {w : ℝ → H} {t : ℝ}
    {l : Filter ℝ} (hnorm_slope : Tendsto (fun s ↦ ‖slope u t s‖) l (𝓝 ‖w t‖))
    (hE_slope : Tendsto (slope E t) l (𝓝 (-(‖w t‖ ^ 2))))
    (hnorm_w : Tendsto (fun s ↦ ‖w s‖) l (𝓝 ‖w t‖))
    (hineq : ∀ᶠ s in l, ⟪slope u t s, w s⟫ ≤ slope E t s) :
    Tendsto (fun s ↦ ‖slope u t s + w s‖) l (𝓝 0) := by
  have hsq : Tendsto (fun s ↦ ‖slope u t s + w s‖ ^ 2) l (𝓝 0) := by
    have hrhs : Tendsto (fun s ↦ ‖slope u t s‖ ^ 2 + 2 * slope E t s + ‖w s‖ ^ 2) l (𝓝 0) := by
      rw [show (0 : ℝ) = ‖w t‖ ^ 2 + 2 * (-(‖w t‖ ^ 2)) + ‖w t‖ ^ 2 by ring]
      exact ((hnorm_slope.pow 2).add (hE_slope.const_mul 2)).add (hnorm_w.pow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hineq] with s hs
    rw [norm_add_sq_real]; linarith
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma hasDerivAt_at_good_point {φ : H → EReal} {u : ℝ → H} {t : ℝ}
    (ht : 0 < t) (hcont : ContinuousAt u t) (htop : ∀ {s : ℝ}, 0 < s → φ (u s) ≠ ⊤)
    (hmem : ∀ {s : ℝ}, 0 < s →
      TauCeti.minimalSubgradient 0 φ (u s) ∈ TauCeti.strongSubdifferential 0 φ (u s))
    (hbound : ∀ {s : ℝ}, 0 < s →
      ‖TauCeti.minimalSubgradient 0 φ (u s)‖ ≤ ‖TauCeti.minimalSubgradient 0 φ (u 0)‖)
    (hE : HasDerivAt (fun s ↦ (φ (u s)).toReal)
      (-(‖TauCeti.minimalSubgradient 0 φ (u t)‖ ^ 2)) t)
    (hnorm_slope : Tendsto (fun s ↦ ‖slope u t s‖) (𝓝[≠] t)
      (𝓝 ‖TauCeti.minimalSubgradient 0 φ (u t)‖))
    (hcont_norm : ContinuousAt (fun s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖) t) :
    HasDerivAt u (-(TauCeti.minimalSubgradient 0 φ (u t))) t := by
  set E : ℝ → ℝ := fun s ↦ (φ (u s)).toReal
  set w : ℝ → H := fun s ↦ TauCeti.minimalSubgradient 0 φ (u s)
  set L : ℝ := ‖w 0‖
  have hE_slope : Tendsto (slope E t) (𝓝[≠] t) (𝓝 (-(‖w t‖ ^ 2))) :=
    hasDerivAt_iff_tendsto_slope.1 hE
  have hgt : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ h ↦ ne_of_gt h
  have hlt : 𝓝[<] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ h ↦ ne_of_lt h
  -- Step 1: right derivative `slope u t s → -w t` as `s → t⁺`
  have hright_norm : Tendsto (fun s ↦ ‖slope u t s + w t‖) (𝓝[>] t) (𝓝 0) := by
    refine tendsto_norm_add_zero_of_subdiff (w := fun _ ↦ w t)
      (hnorm_slope.mono_left hgt) (hE_slope.mono_left hgt) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential (hmem ht)
      (htop (ht.trans hs))
    simp only [zero_div, zero_mul, add_zero] at hsub
    rw [slope_def_module, slope_def_field, real_inner_smul_left, real_inner_comm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 (sub_pos.2 hs)).le
  have hright : Tendsto (slope u t) (𝓝[>] t) (𝓝 (-w t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [sub_neg_eq_add] using hright_norm
  -- Step 2: left comparison `‖slope u t s + w s‖ → 0` as `s → t⁻`
  have hleft_diff : Tendsto (fun s ↦ ‖slope u t s + w s‖) (𝓝[<] t) (𝓝 0) := by
    refine tendsto_norm_add_zero_of_subdiff (hnorm_slope.mono_left hlt) (hE_slope.mono_left hlt)
      (hcont_norm.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential (hmem hs.1) (htop ht)
    simp only [zero_div, zero_mul, add_zero] at hsub
    have hsl : slope u t s = (t - s)⁻¹ • (u t - u s) := by
      rw [slope_def_module, ← neg_sub t s, inv_neg, neg_smul, ← smul_neg, neg_sub]
    have hslE : slope E t s = (t - s)⁻¹ * (E t - E s) := by
      rw [slope_def_field, div_eq_inv_mul, ← neg_sub t s, inv_neg, neg_mul, ← mul_neg, neg_sub]
    rw [hsl, hslE, real_inner_smul_left, real_inner_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 (sub_pos.2 hs.2)).le
  -- Step 3: strong left continuity `w s → w t` as `s → t⁻`
  have hleft_w : Tendsto (fun s ↦ ‖w s - w t‖) (𝓝[<] t) (𝓝 0) := by
    have hsq : Tendsto (fun s ↦ ‖w s - w t‖ ^ 2) (𝓝[<] t) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 : ∀ᶠ r in 𝓝[>] t, slope E t r < -(‖w t‖ ^ 2) + ε / 16 :=
        (hE_slope.mono_left hgt).eventually (gt_mem_nhds (by linarith))
      have h2 : ∀ᶠ r in 𝓝[>] t, L * ‖slope u t r + w t‖ < ε / 16 :=
        (by simpa using hright_norm.const_mul L :
          Tendsto (fun r ↦ L * ‖slope u t r + w t‖) (𝓝[>] t) (𝓝 0)).eventually
          (gt_mem_nhds (by linarith))
      have h3 : ∀ᶠ r in 𝓝[>] t, t < r := self_mem_nhdsWithin
      obtain ⟨r, hr_gt, hrE, hrU⟩ := (h3.and (h1.and h2)).exists
      set h : ℝ := r - t
      have hh : 0 < h := sub_pos.2 hr_gt
      set Φ : ℝ → ℝ := fun s ↦
        ‖w s‖ ^ 2 + ‖w t‖ ^ 2 +
          2 * ((E r - E s) / h + L * ‖u t - u s‖ / h + L * ‖slope u t r + w t‖)
      have hΦ_lim : Tendsto Φ (𝓝[<] t)
          (𝓝 (‖w t‖ ^ 2 + ‖w t‖ ^ 2 +
            2 * ((E r - E t) / h + L * ‖u t - u t‖ / h + L * ‖slope u t r + w t‖))) := by
        have hE' := hE.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
        have hu' := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
        exact (((hcont_norm.tendsto.mono_left nhdsWithin_le_nhds).pow 2).add
          tendsto_const_nhds).add <|
          ((((tendsto_const_nhds.sub hE').div_const h).add
            ((((tendsto_const_nhds.sub hu').norm).const_mul L).div_const h)).add
            tendsto_const_nhds).const_mul 2
      have hlim_lt : ‖w t‖ ^ 2 + ‖w t‖ ^ 2 +
          2 * ((E r - E t) / h + L * ‖u t - u t‖ / h + L * ‖slope u t r + w t‖) < ε := by
        rw [sub_self, norm_zero, mul_zero, zero_div, add_zero, ← slope_def_field]; linarith
      filter_upwards [Ioo_mem_nhdsLT ht, hΦ_lim.eventually (gt_mem_nhds hlim_lt)] with s hs hΦs
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential (hmem hs.1)
        (htop (ht.trans hr_gt))
      simp only [zero_div, zero_mul, add_zero] at hsub
      rw [show u r - u s = (u r - u t) + (u t - u s) by abel, inner_add_right] at hsub
      have hcs1 : |⟪w s, u t - u s⟫| ≤ L * ‖u t - u s‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound hs.1) (norm_nonneg _))
      have h2' : ⟪w s, slope u t r⟫ ≤ (E r - E s) / h + L * ‖u t - u s‖ / h := by
        rw [slope_def_module, real_inner_smul_right, ← div_eq_inv_mul, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith [neg_abs_le ⟪w s, u t - u s⟫]) hh.le
      have hcs2 : |⟪w s, slope u t r + w t⟫| ≤ L * ‖slope u t r + w t‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound hs.1) (norm_nonneg _))
      have hdecomp : ⟪w s, -w t⟫ = ⟪w s, slope u t r⟫ - ⟪w s, slope u t r + w t⟫ := by
        rw [inner_add_right, inner_neg_right]; ring
      have hnorm_le : ‖w s - w t‖ ^ 2 ≤ Φ s := by
        rw [norm_sub_sq_real]
        have hneg : ⟪w s, -w t⟫ = -⟪w s, w t⟫ := inner_neg_right _ _
        linarith [neg_abs_le ⟪w s, slope u t r + w t⟫]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact hnorm_le.trans_lt hΦs
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  -- Step 4: combine left and right slopes into `HasDerivAt u (-w t) t`
  have hleft : Tendsto (slope u t) (𝓝[<] t) (𝓝 (-w t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hleft_diff.add hleft_w) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun s ↦ ?_)
    rw [show slope u t s - -w t = (slope u t s + w s) - (w s - w t) by abel]
    exact norm_sub_le _ _
  rw [hasDerivAt_iff_tendsto_slope, ← Iio_union_Ioi, nhdsWithin_union]
  exact hleft.sup hright

/-- Along an `EVI(0)` gradient flow starting in `D(∂φ)`, the trajectory is differentiable almost
everywhere on `(0, ∞)` with derivative equal to minus the minimal-norm subgradient `∂⁰ φ(u t)`. -/
theorem ae_hasDerivAt_neg_minimalSubgradient_of_isEVISolution_zero
    [CompleteSpace H] {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hu : TauCeti.IsEVISolution 0 φ u)
    (h₀ : (TauCeti.subdifferential (innerₗ H) φ (u 0)).Nonempty) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt u (-(TauCeti.minimalSubgradient 0 φ (u t))) t := by
  have hgc := TauCeti.geodesicallyConvex_zero_of_convex_epigraph (TauCeti.isProper_iff.1 hφ).1 hconv
  have hlip := lipschitzOnWith_of_isEVISolution_zero hφ hconv hlsc hu h₀
  have hanti := antitoneOn_norm_minimalSubgradient hφ hconv hlsc hu h₀
  have hae_md : ∀ᵐ t : ℝ, 0 < t →
      Tendsto (fun s ↦ edist (u s) (u t) / edist s t) (𝓝[≠] t)
        (𝓝 (TauCeti.metricDerivative u t)) := by
    have hall : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ uIcc (0 : ℝ) (n + 1 : ℝ) →
        Tendsto (fun s ↦ edist (u s) (u t) / edist s t) (𝓝[≠] t)
          (𝓝 (TauCeti.metricDerivative u t)) := fun n ↦
      (hlip.mono (by
        rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ n + 1)]
        exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval.ae_tendsto_metricDerivative
    filter_upwards [ae_all_iff.2 hall] with t ht htpos
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ht n (by rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ n + 1)]; exact ⟨htpos.le, by linarith⟩)
  let g : ℝ → ℝ := fun s ↦ if 0 < s then ‖TauCeti.minimalSubgradient 0 φ (u s)‖
    else ‖TauCeti.minimalSubgradient 0 φ (u 0)‖
  have hg_anti : Antitone g := by
    intro a b hab
    dsimp only [g]
    split_ifs with hb ha ha
    · exact hanti ha.le hb.le hab
    · exact hanti le_rfl hb.le hb.le
    · linarith
    · exact le_rfl
  have hae_cont : ∀ᵐ t : ℝ, ContinuousAt g t := by
    rw [ae_iff]; exact hg_anti.countable_not_continuousAt.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hu.ae_hasDerivAt_toReal hlsc, hae_md,
    hu.ae_descendingSlope_eq_metricDerivative hlsc, hae_cont] with t hEt hmdt heqt hcont_gt
    (ht : 0 < t)
  have hmem : ∀ {s : ℝ}, 0 < s →
      TauCeti.minimalSubgradient 0 φ (u s) ∈ TauCeti.strongSubdifferential 0 φ (u s) := fun hs ↦
    TauCeti.minimalSubgradient_mem (by
      rw [TauCeti.strongSubdifferential_zero]
      exact (subdifferential_nonempty_and_norm_minimalSubgradient_le_of_isEVISolution_zero
        hφ hconv hlsc hu h₀ hs.le).1)
  have hslope_eq := TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hφ hlsc hgc
    ⟨_, hmem ht⟩
  have hEt' : HasDerivAt (fun s ↦ (φ (u s)).toReal)
      (-(‖TauCeti.minimalSubgradient 0 φ (u t)‖ ^ 2)) t := by
    have h := hEt ht; rwa [hslope_eq, ENNReal.toReal_ofReal (norm_nonneg _)] at h
  have hnorm_slope : Tendsto (fun s ↦ ‖slope u t s‖) (𝓝[≠] t)
      (𝓝 ‖TauCeti.minimalSubgradient 0 φ (u t)‖) := by
    have h1 := hmdt ht
    rw [← heqt ht, hslope_eq] at h1
    have h2 := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp h1
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ t)
    exact (norm_slope_eq_toReal_edist_div hs).symm
  have hcont_norm : ContinuousAt (fun s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖) t :=
    hcont_gt.congr (by filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s); simp [g, hs])
  exact hasDerivAt_at_good_point ht (hu.continuousOn.continuousAt (Ici_mem_nhds ht))
    (fun hs ↦ hu.apply_ne_top hs) hmem
    (fun hs ↦ (subdifferential_nonempty_and_norm_minimalSubgradient_le_of_isEVISolution_zero
      hφ hconv hlsc hu h₀ hs.le).2) hEt' hnorm_slope hcont_norm

/-! ### Energy regularity and dissipation -/

/-- Along an `EVI(0)` gradient flow starting in `D(∂φ)`, the energy `t ↦ (φ (u t)).toReal` is
convex and antitone on `[0, ∞)`, absolutely continuous on every `[0, T]`, and satisfies the energy
dissipation identity `(φ ∘ u)'(t) = -‖∂⁰ φ(u t)‖²` almost everywhere on `(0, ∞)`. -/
theorem energy_regularity_of_isEVISolution_zero [CompleteSpace H] {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hu : TauCeti.IsEVISolution 0 φ u)
    (h₀ : (TauCeti.subdifferential (innerₗ H) φ (u 0)).Nonempty) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t ↦ (φ (u t)).toReal) ∧
      AntitoneOn (fun t ↦ (φ (u t)).toReal) (Ici (0 : ℝ)) ∧
      (∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt (fun s ↦ (φ (u s)).toReal)
          (-(‖TauCeti.minimalSubgradient 0 φ (u t)‖ ^ 2)) t) := by
  set E : ℝ → ℝ := fun t ↦ (φ (u t)).toReal
  set w : ℝ → H := fun t ↦ TauCeti.minimalSubgradient 0 φ (u t)
  set f : ℝ → ℝ := fun t ↦ -(‖w t‖ ^ 2)
  have hgc := TauCeti.geodesicallyConvex_zero_of_convex_epigraph (TauCeti.isProper_iff.1 hφ).1 hconv
  have hlip_u := lipschitzOnWith_of_isEVISolution_zero hφ hconv hlsc hu h₀
  have hanti_w := antitoneOn_norm_minimalSubgradient hφ hconv hlsc hu h₀
  have hsub_all : ∀ {t : ℝ}, 0 ≤ t → w t ∈ TauCeti.strongSubdifferential 0 φ (u t) := fun ht ↦
    TauCeti.minimalSubgradient_mem (by
      rw [TauCeti.strongSubdifferential_zero]
      exact (subdifferential_nonempty_and_norm_minimalSubgradient_le_of_isEVISolution_zero
        hφ hconv hlsc hu h₀ ht).1)
  have hlip_E : LipschitzOnWith (‖w 0‖₊ ^ 2) E (Ici (0 : ℝ)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have hstep : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → E a - E b ≤ ‖w 0‖ ^ 2 * dist a b := by
      intro a b ha hb
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential (hsub_all ha)
        (TauCeti.ne_top_of_mem_strongSubdifferential (hsub_all hb))
      simp only [zero_div, zero_mul, add_zero] at hsub
      have hu_le : ‖u b - u a‖ ≤ ‖w 0‖ * dist a b := by
        rw [← dist_eq_norm, dist_comm (u b) (u a)]
        exact (lipschitzOnWith_iff_dist_le_mul.1 hlip_u) a ha b hb
      calc
        E a - E b ≤ -⟪w a, u b - u a⟫ := by linarith
        _ ≤ |⟪w a, u b - u a⟫| := neg_le_abs _
        _ ≤ ‖w a‖ * ‖u b - u a‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖w 0‖ * (‖w 0‖ * dist a b) :=
          mul_le_mul (hanti_w le_rfl ha ha) hu_le (norm_nonneg _) (norm_nonneg _)
        _ = ‖w 0‖ ^ 2 * dist a b := by ring
    have h1 := hstep hs ht
    have h2 := hstep ht hs
    rw [dist_comm t s] at h2
    rw [Real.dist_eq, abs_le]
    push_cast
    exact ⟨by linarith, h1⟩
  have hAC_E : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval E a b := fun ha hab ↦
    (hlip_E.mono (by
      rw [uIcc_of_le hab]; exact fun x hx ↦ ha.trans hx.1)).absolutelyContinuousOnInterval
  have hderiv_E : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt E (f t) t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hu.ae_hasDerivAt_toReal hlsc] with t ht (htpos : 0 < t)
    have hslope_eq := TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hφ hlsc hgc
      ⟨_, hsub_all htpos.le⟩
    have h := ht htpos; rwa [hslope_eq, ENNReal.toReal_ofReal (norm_nonneg _)] at h
  have hf_mono : MonotoneOn f (Ici (0 : ℝ)) := by
    intro a ha b hb hab
    have hle := hanti_w ha hb hab
    have hsq : ‖w b‖ ^ 2 ≤ ‖w a‖ ^ 2 := by nlinarith [norm_nonneg (w b), norm_nonneg (w a)]
    linarith
  have hf_int : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun ha hab ↦
    (hf_mono.mono (by rw [uIcc_of_le hab]; exact fun x hx ↦ ha.trans hx.1)).intervalIntegrable
  have hftc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → E b - E a = ∫ s in a..b, f s := by
    intro a b ha hab
    rw [← (hAC_E ha hab).integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume, 0 < s → HasDerivAt E (f s) s := by
      rwa [ae_restrict_iff' measurableSet_Ioi] at hderiv_E
    filter_upwards [hae] with s hs hsI
    rw [uIoc_of_le hab] at hsI
    exact (hs (lt_of_le_of_lt ha hsI.1)).deriv
  have hanti_E : AntitoneOn E (Ici (0 : ℝ)) := by
    intro a ha b hb hab
    have hsub : E b - E a ≤ 0 := by
      rw [hftc ha hab, intervalIntegral.integral_of_le hab]
      exact integral_nonpos_of_ae (Eventually.of_forall fun _ ↦ neg_nonpos.2 (sq_nonneg _))
    linarith
  have hconv_E : ConvexOn ℝ (Ici (0 : ℝ)) E := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcase : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        E (a * x + b * y) ≤ a * E x + b * E y := by
      intro x y hx hxy a b ha hb hab
      set z : ℝ := a * x + b * y
      have hxz : x ≤ z := by nlinarith
      have hzy : z ≤ y := by nlinarith
      have hz0 : 0 ≤ z := hx.trans hxz
      have hzx_eq : z - x = b * (y - x) := by
        have : a = 1 - b := by linarith
        subst this; ring
      have hyz_eq : y - z = a * (y - x) := by
        have : b = 1 - a := by linarith
        subst this; ring
      have h1 : E z - E x ≤ f z * (z - x) := by
        rw [hftc hx hxz]
        exact (intervalIntegral.integral_mono_on hxz (hf_int hx hxz) intervalIntegrable_const
          fun s hs ↦ hf_mono (hx.trans hs.1) hz0 hs.2).trans_eq (by simp [mul_comm])
      have h2 : f z * (y - z) ≤ E y - E z := by
        rw [hftc hz0 hzy]
        exact (by simp [mul_comm] : f z * (y - z) = ∫ _ in z..y, f z).trans_le
          (intervalIntegral.integral_mono_on hzy intervalIntegrable_const (hf_int hz0 hzy)
            fun s hs ↦ hf_mono hz0 (hz0.trans hs.1) hs.1)
      have h3 : a * (E z - E x) ≤ b * (E y - E z) :=
        (mul_le_mul_of_nonneg_left h1 ha).trans <|
          (by rw [hzx_eq, hyz_eq]; ring : a * (f z * (z - x)) = b * (f z * (y - z))).trans_le
            (mul_le_mul_of_nonneg_left h2 hb)
      have h4 : (a + b) * E z ≤ a * E x + b * E y := by linarith
      rwa [hab, one_mul] at h4
    rcases le_total x y with hxy | hyx
    · simpa [smul_eq_mul] using hcase hx hxy ha hb hab
    · simpa [smul_eq_mul, add_comm] using hcase hy hyx hb ha (by linarith)
  exact ⟨hconv_E, hanti_E, fun T hT ↦ hAC_E le_rfl hT, hderiv_E⟩

/-! ### Uniqueness and main Brezis generation theorem -/

/-- Uniqueness of strong subgradient flows: any two locally absolutely continuous solutions of
`-y'(t) ∈ ∂φ(y(t))` a.e. on `(0, ∞)` sharing the same initial value coincide on `[0, ∞)`. -/
theorem brezis_subgradientFlow_unique {φ : H → EReal} {y₁ y₂ : ℝ → H}
    (h₀ : y₁ 0 = y₂ 0)
    (hy₁ : ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval y₁ 0 T)
    (hy₂ : ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval y₂ 0 T)
    (hderiv₁ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∃ v ∈ TauCeti.subdifferential (innerₗ H) φ (y₁ t), HasDerivAt y₁ (-v) t)
    (hderiv₂ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∃ v ∈ TauCeti.subdifferential (innerₗ H) φ (y₂ t), HasDerivAt y₂ (-v) t) :
    ∀ t : ℝ, 0 ≤ t → y₁ t = y₂ t := by
  intro T hT
  let d : ℝ → H := fun t ↦ y₁ t - y₂ t
  let g : ℝ → ℝ := fun t ↦ ‖d t‖ ^ 2
  have hnorm_ac : AbsolutelyContinuousOnInterval (fun t ↦ ‖d t‖) 0 T :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval ((hy₁ T hT).sub (hy₂ T hT))
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T :=
    (hnorm_ac.mul hnorm_ac).congr fun _ _ ↦ (sq _).symm
  have hae : ∀ᵐ t ∂volume, 0 < t → deriv g t ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi] at hderiv₁ hderiv₂
    filter_upwards [hderiv₁, hderiv₂] with t h1 h2 ht
    obtain ⟨v₁, hv₁, hd₁⟩ := h1 ht
    obtain ⟨v₂, hv₂, hd₂⟩ := h2 ht
    have hsub : HasDerivAt d ((-v₁) - (-v₂)) t := hd₁.sub hd₂
    have hdg : HasDerivAt g (⟪d t, (-v₁) - (-v₂)⟫ + ⟪(-v₁) - (-v₂), d t⟫) t :=
      (hsub.inner ℝ hsub).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (d s)).symm)
    rw [hdg.deriv]
    rw [← TauCeti.strongSubdifferential_zero] at hv₁ hv₂
    have hmon : 0 ≤ ⟪v₁ - v₂, d t⟫ := by
      simpa [d] using TauCeti.lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential hv₁ hv₂
    rw [show (-v₁) - (-v₂) = -(v₁ - v₂) by abel, inner_neg_left, inner_neg_right,
      real_inner_comm (v₁ - v₂) (d t)]
    linarith
  have hint_nonpos : ∫ t in (0 : ℝ)..T, deriv g t ≤ 0 := by
    rw [intervalIntegral.integral_of_le hT]
    refine integral_nonpos_of_ae ?_
    change ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv g t ≤ 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with t ht htI
    exact ht htI.1
  have hsq_le : ‖y₁ T - y₂ T‖ ^ 2 ≤ 0 := by
    have hftc := hg_ac.integral_deriv_eq_sub
    have hg0 : g 0 = 0 := by simp [g, d, h₀]
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (y₁ T - y₂ T)]))

/-- Brezis's generation, regularity, energy dissipation, and uniqueness theorem for Hilbert
subgradient flows: for every proper, lower semicontinuous, convex functional `φ : H → EReal` on a
real Hilbert space and every initial datum `y₀ ∈ D(∂φ)`, there exists a unique locally absolutely
continuous curve `y : ℝ → H` on `[0, ∞)` with `y 0 = y₀` solving `-y'(t) ∈ ∂φ(y(t))` a.e. on
`(0, ∞)`. Moreover, `y` is an `EVI(0)` flow, is globally `‖∂⁰ φ(y₀)‖`-Lipschitz on `[0, ∞)`,
remains in `D(∂φ)` with `‖∂⁰ φ(y t)‖ ≤ ‖∂⁰ φ(y₀)‖`, satisfies `y'(t) = -∂⁰ φ(y t)` a.e. on
`(0, ∞)`, and has convex, antitone, locally absolutely continuous energy `t ↦ (φ (y t)).toReal`
with `(φ ∘ y)'(t) = -‖∂⁰ φ(y t)‖²` a.e. on `(0, ∞)`. -/
theorem existsUnique_brezis_subgradientFlow [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ)
    {y₀ : H} (hy₀ : (TauCeti.subdifferential (innerₗ H) φ y₀).Nonempty) :
    ∃ y : ℝ → H,
      y 0 = y₀ ∧
      TauCeti.IsEVISolution 0 φ y ∧
      LipschitzOnWith ‖TauCeti.minimalSubgradient 0 φ y₀‖₊ y (Ici (0 : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t →
        (TauCeti.subdifferential (innerₗ H) φ (y t)).Nonempty ∧
          ‖TauCeti.minimalSubgradient 0 φ (y t)‖ ≤ ‖TauCeti.minimalSubgradient 0 φ y₀‖) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt y (-(TauCeti.minimalSubgradient 0 φ (y t))) t) ∧
      ConvexOn ℝ (Ici (0 : ℝ)) (fun t ↦ (φ (y t)).toReal) ∧
      AntitoneOn (fun t ↦ (φ (y t)).toReal) (Ici (0 : ℝ)) ∧
      (∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval (fun t ↦ (φ (y t)).toReal) 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt (fun s ↦ (φ (y s)).toReal)
          (-(‖TauCeti.minimalSubgradient 0 φ (y t)‖ ^ 2)) t) ∧
      (∀ z : ℝ → H,
        z 0 = y₀ →
        (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval z 0 T) →
        (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
          ∃ v ∈ TauCeti.subdifferential (innerₗ H) φ (z t), HasDerivAt z (-v) t) →
        ∀ t : ℝ, 0 ≤ t → z t = y t) := by
  have hres := TauCeti.hasUniformPenalizedResolvent_zero_of_convex_epigraph
    (by positivity : (0 : ℝ≥0) < 1) hφ hconv hlsc
  have hy₀_top : φ y₀ ≠ ⊤ := by
    rw [← TauCeti.strongSubdifferential_zero] at hy₀
    exact TauCeti.ne_top_of_mem_strongSubdifferential hy₀.some_mem
  obtain ⟨y, hy_evi, hy0, _⟩ := hres.exists_isEVISolution_and_eqOn (subset_closure hy₀_top)
  have hy0_ne : (TauCeti.subdifferential (innerₗ H) φ (y 0)).Nonempty := by rwa [hy0]
  have hlip := lipschitzOnWith_of_isEVISolution_zero hφ hconv hlsc hy_evi hy0_ne
  have hsub : ∀ t : ℝ, 0 ≤ t →
      (TauCeti.subdifferential (innerₗ H) φ (y t)).Nonempty ∧
        ‖TauCeti.minimalSubgradient 0 φ (y t)‖ ≤ ‖TauCeti.minimalSubgradient 0 φ (y 0)‖ :=
    fun t ht ↦ subdifferential_nonempty_and_norm_minimalSubgradient_le_of_isEVISolution_zero
      hφ hconv hlsc hy_evi hy0_ne ht
  have hderiv := ae_hasDerivAt_neg_minimalSubgradient_of_isEVISolution_zero
    hφ hconv hlsc hy_evi hy0_ne
  obtain ⟨hE_conv, hE_anti, hE_ac, hE_deriv⟩ :=
    energy_regularity_of_isEVISolution_zero hφ hconv hlsc hy_evi hy0_ne
  have hy_ac : ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval y 0 T := fun T hT ↦
    (hlip.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval
  have hy_incl : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∃ v ∈ TauCeti.subdifferential (innerₗ H) φ (y t), HasDerivAt y (-v) t := by
    rw [ae_restrict_iff' measurableSet_Ioi] at hderiv ⊢
    filter_upwards [hderiv] with t ht (htpos : 0 < t)
    refine ⟨TauCeti.minimalSubgradient 0 φ (y t), ?_, ht htpos⟩
    rw [← TauCeti.strongSubdifferential_zero]
    exact TauCeti.minimalSubgradient_mem (by
      rw [TauCeti.strongSubdifferential_zero]; exact (hsub t htpos.le).1)
  refine ⟨y, hy0, hy_evi, by rwa [hy0] at hlip, fun t ht ↦ by simpa [hy0] using hsub t ht,
    hderiv, hE_conv, hE_anti, hE_ac, hE_deriv, fun z hz0 hz_ac hz_incl ↦
      brezis_subgradientFlow_unique (hz0.trans hy0.symm) hz_ac hy_ac hz_incl hy_incl⟩

end

end GradientFlow
