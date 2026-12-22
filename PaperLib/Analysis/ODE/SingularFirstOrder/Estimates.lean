/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SingularFirstOrder.Threshold
public import PaperLib.Analysis.Real.DiniDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Threshold Estimates and Near-Endpoint Asymptotics for Singular First-Order ODEs

Explicit lower/upper bounds on `c^*(q; h; σ₁, σ₂)` and near-endpoint slope asymptotics at `σ₁⁺`
for negative solutions of $z'(\varphi) = h(\varphi) - c - q(\varphi)/z(\varphi)$ on
$(\sigma_1, \sigma_2)$: average-slope and Dini-derivative lower bounds, pointwise-slope and
Marcelli–Papalini integral-slope upper bounds, characteristic roots `charSlopePlus` /
`charSlopeMinus`, endpoint slope asymptotics for `rightZeroSol` and `rightNegSol`, and sharp
polynomial benchmarks.

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Diffusion-convection reaction equations with
  sign-changing diffusivity and bistable reaction term*, arXiv:2107.10530 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace ODE

/-! ## 1. Shared Integral, Ratio-ODE, and Barrier Helpers -/

section Helpers

private lemma mem_Ioo_int {a b t : ℝ} (ht : t ∈ interior (Icc a b)) : t ∈ Ioo a b :=
  interior_Icc (α := ℝ) ▸ ht

private lemma cont_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun φ ↦ ∫ t in a..φ, f t) (Icc a b) := by
  simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval'
    (hf.intervalIntegrable_of_Icc hab) left_mem_uIcc

private lemma deriv_int {f : ℝ → ℝ} {a b t : ℝ} (hf : ContinuousOn f (Icc a b))
    (ht : t ∈ Ioo a b) : HasDerivAt (fun φ ↦ ∫ s in a..φ, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ⟨Ioo a b, Ioo_mem_nhds ht.1 ht.2, (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo⟩ (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma integral_sub_const_nonpos {f : ℝ → ℝ} {σ₁ φ S : ℝ} (hφ : σ₁ < φ)
    (hf : ContinuousOn f (Icc σ₁ φ)) (havg : (∫ t in σ₁..φ, f t) / (φ - σ₁) ≤ S) :
    ∫ t in σ₁..φ, (f t - S) ≤ 0 := by
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hφ.le) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith [(div_le_iff₀ (sub_pos.mpr hφ)).mp havg]

private lemma tendsto_nhdsGT_of_cont {f : ℝ → ℝ} {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂)
    (hf : ContinuousOn f (Icc σ₁ σ₂)) : Tendsto f (𝓝[>] σ₁) (𝓝 (f σ₁)) :=
  (hf σ₁ (left_mem_Icc.mpr hσ.le)).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hσ) Ioc_subset_Icc_self))

private lemma tendsto_abs_sub_zero_nhdsGT {f : ℝ → ℝ} {σ₁ L : ℝ}
    (hf : Tendsto f (𝓝[>] σ₁) (𝓝 L)) : Tendsto (fun φ ↦ |L - f φ|) (𝓝[>] σ₁) (𝓝 0) := by
  simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := L)).sub hf).abs

private lemma exists_Ioo_Ioc_of_nhdsGT {σ₁ σ₂ : ℝ} {P : ℝ → Prop} (hσ : σ₁ < σ₂)
    (hev : ∀ᶠ φ in 𝓝[>] σ₁, P φ) : ∃ b ∈ Ioo σ₁ σ₂, ∀ φ ∈ Ioc σ₁ b, P φ := by
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨min (σ₁ + δ / 2) ((σ₁ + σ₂) / 2), ⟨lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith)⟩, fun φ hφ ↦ hδ_sub ⟨?_, hφ.1⟩⟩
  rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hφ.1)]
  linarith [hφ.2, min_le_left (σ₁ + δ / 2) ((σ₁ + σ₂) / 2)]

private lemma exists_upper_bound_neg_div_sub {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z : ℝ → ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq_nn : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ)
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (hz_left : z σ₁ = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ φ ∈ Ioc σ₁ σ₂, -z φ / (φ - σ₁) ≤ H := by
  obtain ⟨H₀, hH₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh; let H := max H₀ 0 + |c|
  have hg_mono : MonotoneOn (fun φ ↦ z φ + H * φ) (Icc σ₁ σ₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun φ ↦ h φ - c - q φ / z φ + H)
      (convex_Icc σ₁ σ₂) (hz.continuousOn.add (continuousOn_const.mul continuousOn_id))
      (fun φ hφ ↦ ((hz.hasDerivAt (mem_Ioo_int hφ)).add
        ((hasDerivAt_id' φ).const_mul H)).congr_deriv (by ring) |>.hasDerivWithinAt)
      fun φ hφ ↦ by
        have hφo := mem_Ioo_int hφ
        have := div_nonpos_of_nonneg_of_nonpos (hq_nn φ hφo) (hz.neg_on_Ioo hφo).le
        have := (Real.norm_eq_abs (h φ) ▸ hH₀ φ (Ioo_subset_Icc_self hφo)).trans (le_max_left H₀ 0)
        linarith [(abs_le.mp this).1, le_abs_self c]
  refine ⟨H, by positivity, fun φ hφ ↦ (div_le_iff₀ (sub_pos.mpr hφ.1)).mpr ?_⟩
  linarith [hg_mono (left_mem_Icc.mpr hz.lt.le) (Ioc_subset_Icc_self hφ) hφ.1.le]

private lemma cont_neg_div_sub {q h : ℝ → ℝ} {σ₁ σ₂ c b : ℝ} {z : ℝ → ℝ}
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (hb : b ≤ σ₂) :
    ContinuousOn (fun φ ↦ -z φ / (φ - σ₁)) (Ioc σ₁ b) :=
  (hz.continuousOn.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hb))).neg.div
    (continuousOn_id.sub continuousOn_const) fun _ hφ ↦ (sub_pos.mpr hφ.1).ne'

private def ratioDeriv (q h : ℝ → ℝ) (σ₁ c : ℝ) (z : ℝ → ℝ) (φ : ℝ) : ℝ :=
  (-((-z φ / (φ - σ₁)) ^ 2 - (c - h φ) * (-z φ / (φ - σ₁)) + q φ / (φ - σ₁))) /
    ((φ - σ₁) * (-z φ / (φ - σ₁)))

private lemma hasDerivAt_neg_div_sub {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z : ℝ → ℝ}
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) {φ : ℝ} (hφ : φ ∈ Ioo σ₁ σ₂) :
    HasDerivAt (fun t ↦ -z t / (t - σ₁)) (ratioDeriv q h σ₁ c z φ) φ ∧
      (φ - σ₁) * ((-z φ / (φ - σ₁)) * ratioDeriv q h σ₁ c z φ) =
        -((-z φ / (φ - σ₁)) ^ 2 - (c - h φ) * (-z φ / (φ - σ₁)) + q φ / (φ - σ₁)) := by
  have hs := (sub_pos.mpr hφ.1).ne'; have hn := (hz.neg_on_Ioo hφ).ne
  refine ⟨((hz.hasDerivAt hφ).neg.div ((hasDerivAt_id' φ).sub_const σ₁) hs).congr_deriv ?_, ?_⟩
    <;> dsimp only [ratioDeriv]
  · simp only [Pi.neg_apply]; field_simp [hs, hn]; ring
  · field_simp [hs, hn]

private lemma false_of_sign_mul_deriv_le_neg_div {σ₁ b η s C : ℝ} {u u' : ℝ → ℝ}
    (hσb : σ₁ < b) (hη : 0 < η) (hu_cont : ContinuousOn u (Ioc σ₁ b))
    (hu_deriv : ∀ t ∈ Ioo σ₁ b, HasDerivAt u (u' t) t)
    (hbd : ∀ t ∈ Ioc σ₁ b, s * (u t ^ 2 / 2) ≤ C)
    (hu_ineq : ∀ t ∈ Ioo σ₁ b, s * (u t * u' t) ≤ -η / (t - σ₁)) : False := by
  let w : ℝ → ℝ := fun t ↦ s * (u t ^ 2 / 2) + η * Real.log (t - σ₁)
  have hw_anti : ∀ a₁ ∈ Ioo σ₁ b, w b ≤ w a₁ := fun a₁ ha₁ ↦
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ s * (u t * u' t) + η / (t - σ₁))
      (convex_Icc a₁ b) ((continuousOn_const.mul ((hu_cont.mono fun (_ : ℝ)
        (ht : _ ∈ Icc a₁ b) ↦ ⟨ha₁.1.trans_le ht.1, ht.2⟩).pow 2 |>.div_const 2)).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).log
          fun _ (ht : _ ∈ Icc a₁ b) ↦ (sub_pos.mpr (ha₁.1.trans_le ht.1)).ne')))
      (fun t ht ↦ (((((hu_deriv t ⟨lt_trans ha₁.1 (mem_Ioo_int ht).1, (mem_Ioo_int ht).2⟩).pow
        2).div_const 2).const_mul s).add ((((hasDerivAt_id' t).sub_const σ₁).log (sub_pos.mpr
        (lt_trans ha₁.1 (mem_Ioo_int ht).1)).ne').const_mul η)).congr_deriv (by ring)
        |>.hasDerivWithinAt)
      (fun t ht ↦ by
        have := hu_ineq t ⟨lt_trans ha₁.1 (mem_Ioo_int ht).1, (mem_Ioo_int ht).2⟩
        rw [neg_div] at this; linarith)
      (left_mem_Icc.mpr ha₁.2.le) (right_mem_Icc.mpr ha₁.2.le) ha₁.2.le
  let L := -((C - w b + 1) / η); let d := min ((b - σ₁) / 2) (Real.exp L)
  have hd_pos : 0 < d := lt_min (half_pos (sub_pos.mpr hσb)) (Real.exp_pos _)
  have ha₁ : σ₁ + d ∈ Ioo σ₁ b :=
    ⟨by linarith, by linarith [min_le_left ((b - σ₁) / 2) (Real.exp L)]⟩
  have hη_log := mul_le_mul_of_nonneg_left
    ((Real.log_le_log hd_pos (min_le_right _ _)).trans (Real.log_exp L).le) hη.le
  rw [show η * L = w b - C - 1 by dsimp [L]; field_simp [hη.ne']; ring] at hη_log
  have hw_le := hw_anti (σ₁ + d) ha₁; have hC := hbd (σ₁ + d) (Ioo_subset_Ioc_self ha₁)
  dsimp only [w] at hw_le hη_log; rw [show σ₁ + d - σ₁ = d by ring] at hw_le; linarith

private lemma false_of_neg_div_sub_mul_deriv_le {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z : ℝ → ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ)
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (hz_left : z σ₁ = 0)
    {b η : ℝ} (hb : b ∈ Ioo σ₁ σ₂) (hη : 0 < η)
    (hineq : ∀ φ ∈ Ioo σ₁ b, (φ - σ₁) * ((-z φ / (φ - σ₁)) * ratioDeriv q h σ₁ c z φ) ≤ -η) :
    False := by
  obtain ⟨H, _, hH_bd⟩ :=
    exists_upper_bound_neg_div_sub hh (fun φ hφ ↦ (hq_pos φ hφ).le) hz hz_left
  refine false_of_sign_mul_deriv_le_neg_div (s := 1) (C := H ^ 2 / 2) hb.1 hη
    (cont_neg_div_sub hz hb.2.le) (fun φ hφ ↦ (hasDerivAt_neg_div_sub hz ⟨hφ.1, hφ.2.trans hb.2⟩).1)
    (fun φ hφ ↦ ?_) fun φ hφ ↦ by
      rw [one_mul]
      exact (le_div_iff₀' (sub_pos.mpr hφ.1)).mpr (hineq φ hφ)
  have := div_nonneg (neg_nonneg.mpr (hz.nonpos_on_Icc ⟨hφ.1.le, hφ.2.trans hb.2.le⟩))
    (sub_pos.mpr hφ.1).le
  have : (-z φ / (φ - σ₁)) ^ 2 ≤ H ^ 2 := by nlinarith [hH_bd φ ⟨hφ.1, hφ.2.trans hb.2.le⟩]
  linarith

private lemma tendsto_slope_zero {q : ℝ → ℝ} {σ₁ a : ℝ} (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁) :
    Tendsto (fun φ ↦ q φ / (φ - σ₁)) (𝓝[>] σ₁) (𝓝 a) :=
  ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl σ₁)).mp
    (hq_deriv.mono Ioi_subset_Ici_self)).congr'
    (eventually_mem_nhdsWithin.mono fun φ _ ↦ by simp [slope_def_field, hq0])

private lemma nonneg_of_hasDerivWithinAt_pos {q : ℝ → ℝ} {σ₁ σ₂ a : ℝ} (hσ : σ₁ < σ₂)
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁) : 0 ≤ a :=
  ge_of_tendsto (tendsto_slope_zero hq0 hq_deriv) (eventually_of_mem (Ioo_mem_nhdsGT hσ)
    fun _ hφ ↦ (div_pos (hq_pos _ hφ) (sub_pos.mpr hφ.1)).le)

private lemma cont_slope_ext {q : ℝ → ℝ} {σ₁ σ₂ a : ℝ} (hσ : σ₁ < σ₂)
    (hq : ContinuousOn q (Icc σ₁ σ₂)) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁) :
    ContinuousOn (fun t ↦ if t = σ₁ then a else q t / (t - σ₁)) (Icc σ₁ σ₂) := by
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · have hIcc_ins : Icc σ₁ σ₂ = insert σ₁ (Ioc σ₁ σ₂) := by
      ext s; simp only [mem_Icc, mem_insert_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm (fun h ↦ ⟨h, h2⟩),
        by rintro (rfl | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩⟩
    have hp := tendsto_pure_nhds (fun s ↦ if s = σ₁ then a else q s / (s - σ₁)) σ₁
    rw [ite_eq_left rfl] at hp
    rw [ContinuousWithinAt, hIcc_ins, nhdsWithin_insert, ite_eq_left rfl]
    exact hp.sup (((tendsto_slope_zero hq0 hq_deriv).mono_left
      (nhdsWithin_mono σ₁ (Ioc_subset_Ioi_self : Ioc σ₁ σ₂ ⊆ Ioi σ₁))).congr'
      (eventually_of_mem self_mem_nhdsWithin fun s (hs : s ∈ Ioc σ₁ σ₂) ↦
        (ite_eq_right hs.1.ne').symm))
  · exact ((hq t ht).div (continuous_id.sub continuous_const).continuousWithinAt
      (sub_ne_zero.mpr ht_gt.ne')).congr_of_eventuallyEq (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Icc σ₁ σ₂) (Ioi_mem_nhds ht_gt)) fun s hs ↦ ite_eq_right hs.2.ne')
      (ite_eq_right ht_gt.ne')

private lemma int_slope_ite_eq {q : ℝ → ℝ} {σ₁ a φ : ℝ} (hle : σ₁ ≤ φ) :
    ∫ σ in σ₁..φ, (if σ = σ₁ then a else q σ / (σ - σ₁)) = ∫ σ in σ₁..φ, q σ / (σ - σ₁) :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
    rw [uIoc_of_le hle] at ht; exact ite_eq_right ht.1.ne')

private lemma not_exists_ge_of_lt_left_of_deriv_neg {a b K : ℝ} {u u' : ℝ → ℝ} (hab : a < b)
    (hu_cont : ContinuousOn u (Icc a b)) (hu_deriv : ∀ t ∈ Ioc a b, HasDerivAt u (u' t) t)
    (ha : u a < K) (hb : K ≤ u b) (hneg : ∀ t ∈ Ioc a b, u t = K → u' t < 0) : False := by
  let S := Icc a b ∩ u ⁻¹' Ici K; have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  let tstar := sInf S
  have ht_mem : tstar ∈ S := (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici).csInf_mem ⟨b, right_mem_Icc.mpr hab.le, hb⟩ hS_bdd
  have ht_gt : a < tstar := lt_of_le_of_ne ht_mem.1.1 fun h ↦ by
    have : K ≤ u a := h ▸ ht_mem.2; linarith
  have hlt : ∀ t ∈ Ico a tstar, u t < K := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht_mem.1.2⟩, hge⟩)
  have hne : (𝓝[Ico a tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht_gt]; infer_instance
  have ht_eq : u tstar = K := le_antisymm (le_of_tendsto ((hu_cont tstar ht_mem.1).mono_left
    (nhdsWithin_mono tstar (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.1.2))))
    (eventually_mem_nhdsWithin.mono fun t ht ↦ (hlt t ht).le)) ht_mem.2
  have hev := ((hasDerivAt_iff_tendsto_slope.mp (hu_deriv tstar ⟨ht_gt, ht_mem.1.2⟩)).mono_left
    (nhdsWithin_mono tstar fun _ (ht : _ ∈ Ico a tstar) ↦ ht.2.ne)).eventually
    (Iio_mem_nhds (hneg tstar ⟨ht_gt, ht_mem.1.2⟩ ht_eq))
  obtain ⟨t, ht_sl, ht_m⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr ht_m.2), zero_mul] at ht_sl
  linarith [hlt t ht_m]

private lemma not_exists_ge_of_lt_right_of_deriv_pos {a b K : ℝ} {u u' : ℝ → ℝ} (hab : a < b)
    (hu_cont : ContinuousOn u (Icc a b)) (hu_deriv : ∀ t ∈ Ico a b, HasDerivAt u (u' t) t)
    (ha : K ≤ u a) (hb : u b < K) (hpos : ∀ t ∈ Ico a b, u t = K → 0 < u' t) : False :=
  not_exists_ge_of_lt_left_of_deriv_neg (u' := fun t ↦ -u' (a + b - t)) hab
    (hu_cont.comp (by continuity : Continuous fun x : ℝ ↦ a + b - x).continuousOn
      fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ ((hu_deriv (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
      ((hasDerivAt_id' t).const_sub (a + b))).congr_deriv (by ring))
    (by simpa using hb) (by simpa using ha) fun t ht huv ↦
      by linarith [hpos (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ huv]

end Helpers

/-! ## 2. Average-Slope and Dini-Derivative Lower Bounds on `shootingThreshold` -/

section LowerBounds

variable {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}

private lemma integral_div_lt_of_left_zero {c φ : ℝ} {z : ℝ → ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq_pos : ∀ t ∈ Ioo σ₁ σ₂, 0 < q t)
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (hz_left : z σ₁ = 0)
    (hφ : φ ∈ Ioc σ₁ σ₂) : (∫ t in σ₁..φ, h t) / (φ - σ₁) < c := by
  let F : ℝ → ℝ := fun t ↦ z t - ∫ s in σ₁..t, (h s - c)
  have hhc : ContinuousOn (fun s ↦ h s - c) (Icc σ₁ σ₂) := hh.sub continuousOn_const
  have hF_mono : StrictMonoOn F (Icc σ₁ σ₂) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ -q t / z t) (convex_Icc σ₁ σ₂)
      (hz.continuousOn.sub (cont_int hz.lt.le hhc))
      (fun t ht ↦ ((hz.hasDerivAt (mem_Ioo_int ht)).sub
        (deriv_int hhc (mem_Ioo_int ht))).congr_deriv (by ring) |>.hasDerivWithinAt)
      fun t ht ↦ by rw [neg_div]; exact neg_pos.mpr (div_neg_of_pos_of_neg
        (hq_pos t (mem_Ioo_int ht)) (hz.neg_on_Ioo (mem_Ioo_int ht)))
  have hF_lt := hF_mono (left_mem_Icc.mpr hz.lt.le) (Ioc_subset_Icc_self hφ) hφ.1
  have hint_neg : ∫ s in σ₁..φ, (h s - c) < 0 := by
    have : F σ₁ = 0 := by simp [F, hz_left]
    have := hz.nonpos_on_Icc (Ioc_subset_Icc_self hφ); dsimp only [F] at hF_lt; linarith
  rw [intervalIntegral.integral_sub ((hh.mono (Icc_subset_Icc_right
    hφ.2)).intervalIntegrable_of_Icc hφ.1.le) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hint_neg
  exact (div_lt_iff₀ (sub_pos.mpr hφ.1)).mpr (by linarith)

/-- **Strict interior average-slope lower bound**: for `φ ∈ (σ₁, σ₂]`,
`(∫ t in σ₁..φ, h t) / (φ - σ₁) < shootingThreshold q h σ₁ σ₂`. -/
theorem integral_div_lt_shootingThreshold {φ : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ t ∈ Ioo σ₁ σ₂, 0 < q t) (hφ : φ ∈ Ioc σ₁ σ₂) :
    (((∫ t in σ₁..φ, h t) / (φ - σ₁) : ℝ) : EReal) < shootingThreshold q h σ₁ σ₂ := by
  by_cases htop : shootingThreshold q h σ₁ σ₂ = ⊤; · rw [htop]; exact EReal.coe_lt_top _
  lift shootingThreshold q h σ₁ σ₂ to ℝ using
    ⟨htop, shootingThreshold_ne_bot hσ hh hq hq_pos⟩ with c₀ hc₀
  exact EReal.coe_lt_coe_iff.mpr (integral_div_lt_of_left_zero hh hq_pos
    (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c₀)
    ((rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos).mpr hc₀.ge) hφ)

/-- **Average-slope lower bound**: for every `φ ∈ (σ₁, σ₂]`,
`((∫ t in σ₁..φ, h t) / (φ - σ₁) : EReal) ≤ shootingThreshold q h σ₁ σ₂`. -/
theorem integral_div_le_shootingThreshold {φ : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ t ∈ Ioo σ₁ σ₂, 0 < q t) (hφ : φ ∈ Ioc σ₁ σ₂) :
    (((∫ t in σ₁..φ, h t) / (φ - σ₁) : ℝ) : EReal) ≤ shootingThreshold q h σ₁ σ₂ :=
  (integral_div_lt_shootingThreshold hσ hh hq hq_pos hφ).le

/-- **Strict left-endpoint bound**: if `h σ₁ ≤ h φ` on some open right neighborhood
`(σ₁, σ₁ + δ)`, then `(h σ₁ : EReal) < shootingThreshold q h σ₁ σ₂`. -/
theorem coe_apply_left_lt_shootingThreshold_of_ge (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hge : ∃ δ > 0, ∀ φ ∈ Ioo σ₁ (σ₁ + δ), h σ₁ ≤ h φ) :
    (h σ₁ : EReal) < shootingThreshold q h σ₁ σ₂ := by
  obtain ⟨δ, hδ, hδ_ge⟩ := hge; let φ := min (σ₁ + δ / 2) ((σ₁ + σ₂) / 2)
  have hφ_gt : σ₁ < φ := lt_min (by linarith) (by linarith)
  have hφ_lt : φ < σ₂ := (min_le_right _ _).trans_lt (by linarith)
  have hle_int := intervalIntegral.integral_mono_on hφ_gt.le
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ h σ₁) volume σ₁ φ)
    ((hh.mono (Icc_subset_Icc_right hφ_lt.le)).intervalIntegrable_of_Icc hφ_gt.le) fun t ht ↦
      (eq_or_lt_of_le ht.1).elim (fun e ↦ e ▸ le_rfl) fun htl ↦
        hδ_ge t ⟨htl, ht.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
  exact (EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (sub_pos.mpr hφ_gt)).mpr (by linarith))).trans_lt
    (integral_div_lt_shootingThreshold hσ hh hq hq_pos ⟨hφ_gt, hφ_lt.le⟩)

/-- **Dini-derivative lower bound on `c^*`**: if `q σ₁ = 0` and `0 ≤ a` satisfies
`(a : EReal) ≤ Real.lowerRightDini q σ₁`, then
`((h σ₁ + 2 * Real.sqrt a : ℝ) : EReal) ≤ shootingThreshold q h σ₁ σ₂`. -/
theorem dini_lower_bound_le_shootingThreshold {a : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (ha_nn : 0 ≤ a) (ha_dini : (a : EReal) ≤ Real.lowerRightDini q σ₁) :
    ((h σ₁ + 2 * Real.sqrt a : ℝ) : EReal) ≤ shootingThreshold q h σ₁ σ₂ := by
  rcases eq_or_lt_of_le ha_nn with rfl | ha_pos
  · simpa using coe_apply_left_le_shootingThreshold hσ hh hq hq_pos
  by_contra hnot; push Not at hnot
  lift shootingThreshold q h σ₁ σ₂ to ℝ using
    ⟨(hnot.trans_le le_top).ne, shootingThreshold_ne_bot hσ hh hq hq_pos⟩ with c hc
  have hc_lt := EReal.coe_lt_coe_iff.mp hnot
  have hc_ge := EReal.coe_le_coe_iff.mp (hc ▸ coe_apply_left_le_shootingThreshold hσ hh hq hq_pos)
  have hsq_lt : (c - h σ₁) ^ 2 < 4 * a := by
    have : (c - h σ₁) ^ 2 < (2 * Real.sqrt a) ^ 2 := by nlinarith [Real.sqrt_nonneg a]
    rwa [mul_pow, Real.sq_sqrt ha_pos.le, show (2 : ℝ) ^ 2 * a = 4 * a by ring] at this
  let η := (4 * a - (c - h σ₁) ^ 2) / 8; have hη : 0 < η := by dsimp [η]; linarith
  have hev_h : ∀ᶠ φ in 𝓝[>] σ₁, (c - h φ) ^ 2 / 4 ≤ (c - h σ₁) ^ 2 / 4 + η / 2 :=
    (((tendsto_const_nhds.sub (tendsto_nhdsGT_of_cont hσ hh)).pow 2).div_const 4
      |>.eventually (Iio_mem_nhds (by linarith))).mono fun _ hlt ↦ hlt.le
  have hev_q : ∀ᶠ φ in 𝓝[>] σ₁, a - η / 2 < q φ / (φ - σ₁) := by
    have hlt := (EReal.coe_lt_coe_iff.mpr (by linarith : a - η / 2 < a)).trans_le ha_dini
    rw [Real.lowerRightDini_def] at hlt
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt, self_mem_nhdsWithin] with φ hφ _
    rwa [EReal.coe_lt_coe_iff, slope_def_field, hq0, sub_zero] at hφ
  obtain ⟨b, hb_oo, hb_prop⟩ := exists_Ioo_Ioc_of_nhdsGT hσ (hev_h.and hev_q)
  let z := rightZeroSol q h σ₁ σ₂ c
  have hz_sol := isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c
  have hz_left := (rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos).mpr hc.ge
  refine false_of_neg_div_sub_mul_deriv_le hh hq_pos hz_sol hz_left hb_oo hη fun φ hφ ↦ ?_
  have hprod := (hasDerivAt_neg_div_sub hz_sol ⟨hφ.1, hφ.2.trans hb_oo.2⟩).2
  obtain ⟨hh_le, hq_gt⟩ := hb_prop φ (Ioo_subset_Ioc_self hφ)
  have hsq : 0 ≤ (-z φ / (φ - σ₁) - (c - h φ) / 2) ^ 2 := sq_nonneg _
  have : (c - h φ) ^ 2 / 4 - q φ / (φ - σ₁) ≤ -η := by dsimp [η] at hh_le hq_gt ⊢; linarith
  linarith

/-- **Infinite threshold from infinite lower right Dini derivative**: if `q σ₁ = 0` and
`Real.lowerRightDini q σ₁ = ⊤`, then `shootingThreshold q h σ₁ σ₂ = ⊤`. -/
theorem shootingThreshold_eq_top_of_lowerRightDini_eq_top (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hdini : Real.lowerRightDini q σ₁ = ⊤) : shootingThreshold q h σ₁ σ₂ = ⊤ := by
  by_contra hne_top
  lift shootingThreshold q h σ₁ σ₂ to ℝ using
    ⟨hne_top, shootingThreshold_ne_bot hσ hh hq hq_pos⟩ with c₀ hc₀
  have hle := dini_lower_bound_le_shootingThreshold hσ hh hq hq_pos hq0
    (sq_nonneg (max (c₀ - h σ₁) 0 + 1)) (hdini ▸ le_top)
  rw [← hc₀] at hle; norm_cast at hle; rw [Real.sqrt_sq (by positivity)] at hle
  linarith [le_max_left (c₀ - h σ₁) 0, le_max_right (c₀ - h σ₁) 0]

/-- **Right-derivative lower bound on `c^*`**: if `q σ₁ = 0` and
`HasDerivWithinAt q a (Ici σ₁) σ₁`, then
`((h σ₁ + 2 * Real.sqrt a : ℝ) : EReal) ≤ shootingThreshold q h σ₁ σ₂`. -/
theorem hasDerivWithinAt_lower_bound_le_shootingThreshold {a : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁) :
    ((h σ₁ + 2 * Real.sqrt a : ℝ) : EReal) ≤ shootingThreshold q h σ₁ σ₂ :=
  dini_lower_bound_le_shootingThreshold hσ hh hq hq_pos hq0
    (nonneg_of_hasDerivWithinAt_pos hσ hq_pos hq0 hq_deriv)
    (Real.hasDerivWithinAt_Ioi_iff_dini.mp (hq_deriv.mono Ioi_subset_Ici_self)).2.ge

end LowerBounds

/-! ## 3. Pointwise-Slope and Integral-Slope Upper Bounds -/

section UpperBounds

variable {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}

private lemma exists_avg_bound_of_cont (hh : ContinuousOn h (Icc σ₁ σ₂)) :
    ∃ S_f : ℝ, ∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ S_f := by
  obtain ⟨S_f, hS_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine ⟨S_f, fun φ hφ ↦ (div_le_iff₀ (sub_pos.mpr hφ.1)).mpr ?_⟩
  have hint := intervalIntegral.integral_mono_on hφ.1.le
    ((hh.mono (Icc_subset_Icc_right hφ.2)).intervalIntegrable_of_Icc hφ.1.le)
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ S_f) volume σ₁ φ) fun t ht ↦
      (le_abs_self _).trans (Real.norm_eq_abs (h t) ▸ hS_f t ⟨ht.1, ht.2.trans hφ.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint; linarith

private lemma integral_div_lt_of_le_of_le_lt {f : ℝ → ℝ} {φ a₁ b₁ m M : ℝ}
    (hf : ContinuousOn f (Icc σ₁ φ)) (hsub : σ₁ ≤ a₁) (hab : a₁ < b₁) (hb : b₁ ≤ φ)
    (hM : ∀ t ∈ Icc σ₁ φ, f t ≤ M) (hm : m < M) (hsub_m : ∀ t ∈ Icc a₁ b₁, f t ≤ m) :
    (∫ t in σ₁..φ, f t) / (φ - σ₁) < M := by
  have hi : ∀ {u v}, u ≤ v → σ₁ ≤ u → v ≤ φ →
      IntervalIntegrable (fun x ↦ M - f x) volume u v :=
    fun huv h1 h2 ↦
      ((continuousOn_const.sub hf).mono (Icc_subset_Icc h1 h2)).intervalIntegrable_of_Icc huv
  have hi1 := hi hsub le_rfl (hab.le.trans hb); have hi2 := hi hab.le hsub hb
  have hnn1 : 0 ≤ ∫ t in σ₁..a₁, (M - f t) := intervalIntegral.integral_nonneg hsub fun t ht ↦
    sub_nonneg.mpr (hM t ⟨ht.1, ht.2.trans (hab.le.trans hb)⟩)
  have hpos2 : 0 < ∫ t in a₁..b₁, (M - f t) := by
    have h1 := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const :
      IntervalIntegrable (fun _ ↦ M - m) volume a₁ b₁) hi2 fun t ht ↦
        sub_le_sub_left (hsub_m t ht) M
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hm)]
  have hnn3 : 0 ≤ ∫ t in b₁..φ, (M - f t) := intervalIntegral.integral_nonneg hb fun t ht ↦
    sub_nonneg.mpr (hM t ⟨(hsub.trans hab.le).trans ht.1, ht.2⟩)
  have htot : 0 < ∫ t in σ₁..φ, (M - f t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2)
      (hi hb (hsub.trans hab.le) le_rfl), ← intervalIntegral.integral_add_adjacent_intervals
      hi1 hi2]
    linarith
  rw [intervalIntegral.integral_sub (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ M)
    volume σ₁ φ) (hf.intervalIntegrable_of_Icc (hsub.trans (hab.le.trans hb))),
    intervalIntegral.integral_const, smul_eq_mul] at htot
  exact (div_lt_iff₀ (sub_pos.mpr (hsub.trans_lt (hab.trans_le hb)))).mpr (by linarith)

private lemma exists_integral_avg_lt_of_left_lt {f : ℝ → ℝ} {M : ℝ} (hσ : σ₁ < σ₂)
    (hf : ContinuousOn f (Icc σ₁ σ₂)) (hf_le : ∀ t ∈ Icc σ₁ σ₂, f t ≤ M) (hf_left : f σ₁ < M) :
    ∃ S < M, (∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, f t) / (φ - σ₁) ≤ S) ∧
      ((∀ t ∈ Icc σ₁ σ₂, 0 ≤ f t) → 0 ≤ S) := by
  let m₀ := (f σ₁ + M) / 2; have hm₀ : f σ₁ < m₀ := by dsimp [m₀]; linarith
  have hm_lt : m₀ < M := by dsimp [m₀]; linarith
  obtain ⟨b, hb_oo, hb_sub⟩ := exists_Ioo_Ioc_of_nhdsGT hσ
    (((tendsto_nhdsGT_of_cont hσ hf).eventually (Iio_mem_nhds hm₀)) :
      ∀ᶠ φ in 𝓝[>] σ₁, f φ < m₀)
  let A : ℝ → ℝ := fun φ ↦ (∫ t in σ₁..φ, f t) / (φ - σ₁)
  obtain ⟨φ₀, hφ₀_mem, hφ₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨b, left_mem_Icc.mpr hb_oo.2.le⟩
    (((cont_int hσ.le hf).mono (Icc_subset_Icc_left hb_oo.1.le)).div
      (continuousOn_id.sub continuousOn_const) fun φ hφ ↦ (sub_pos.mpr (hb_oo.1.trans_le hφ.1)).ne')
  have hA_lt : A φ₀ < M := integral_div_lt_of_le_of_le_lt (hf.mono (Icc_subset_Icc_right
    hφ₀_mem.2)) le_rfl hb_oo.1 hφ₀_mem.1 (fun t ht ↦ hf_le t ⟨ht.1, ht.2.trans hφ₀_mem.2⟩) hm_lt
    fun t ht ↦ (eq_or_lt_of_le ht.1).elim (fun e ↦ e ▸ hm₀.le) fun htl ↦ (hb_sub t ⟨htl, ht.2⟩).le
  refine ⟨max m₀ (A φ₀), max_lt hm_lt hA_lt, fun φ hφ ↦ ?_, fun hnn ↦
    (show 0 ≤ m₀ by dsimp [m₀]; linarith [hnn σ₁ (left_mem_Icc.mpr hσ.le)]).trans (le_max_left _ _)⟩
  rcases le_or_gt φ b with hle | hgt
  · have hint := intervalIntegral.integral_mono_on hφ.1.le
      ((hf.mono (Icc_subset_Icc_right (hle.trans hb_oo.2.le))).intervalIntegrable_of_Icc hφ.1.le)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ m₀) volume σ₁ φ) fun s hs ↦
        (eq_or_lt_of_le hs.1).elim (fun e ↦ e ▸ hm₀.le) fun hsl ↦
          (hb_sub s ⟨hsl, hs.2.trans hle⟩).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    exact ((div_le_iff₀ (sub_pos.mpr hφ.1)).mpr (by linarith)).trans (le_max_left _ _)
  · exact (hφ₀_max ⟨hgt.le, hφ.2⟩).trans (le_max_right _ _)

private lemma shootingThreshold_le_of_majorant {g : ℝ → ℝ} {S_f S_q : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hg_cont : ContinuousOn g (Icc σ₁ σ₂))
    (hf_le : ∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ S_f) (hq_nn : 0 ≤ S_q)
    (hq_le_g : ∀ φ ∈ Ioo σ₁ σ₂, q φ / (φ - σ₁) ≤ g φ)
    (hg_le : ∀ φ ∈ Ioc σ₁ σ₂, (∫ σ in σ₁..φ, g σ) / (φ - σ₁) ≤ S_q) :
    shootingThreshold q h σ₁ σ₂ ≤ ((S_f + 2 * Real.sqrt S_q : ℝ) : EReal) := by
  have hmain : ∀ ε : ℝ, 0 < ε →
      shootingThreshold q h σ₁ σ₂ ≤ ((S_f + 2 * Real.sqrt S_q + ε : ℝ) : EReal) := by
    intro ε hε; let m := Real.sqrt S_q + ε; have hm_pos : 0 < m := by positivity
    let c := S_f + 2 * Real.sqrt S_q + ε
    let y : ℝ → ℝ := fun φ ↦
      (∫ t in σ₁..φ, (h t - S_f)) + (1 / m) * (∫ σ in σ₁..φ, (g σ - S_q)) - m * (φ - σ₁)
    have hhc : ContinuousOn (fun t ↦ h t - S_f) (Icc σ₁ σ₂) := hh.sub continuousOn_const
    have hgc : ContinuousOn (fun t ↦ g t - S_q) (Icc σ₁ σ₂) := hg_cont.sub continuousOn_const
    have hy_cont : ContinuousOn y (Icc σ₁ σ₂) := ((cont_int hσ.le hhc).add (continuousOn_const.mul
      (cont_int hσ.le hgc))).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hy_le : ∀ φ ∈ Ioc σ₁ σ₂, y φ ≤ -m * (φ - σ₁) := fun φ hφ ↦ by
      have := integral_sub_const_nonpos hφ.1 (hh.mono (Icc_subset_Icc_right hφ.2)) (hf_le φ hφ)
      have := mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hm_pos.le)
        (integral_sub_const_nonpos hφ.1 (hg_cont.mono (Icc_subset_Icc_right hφ.2)) (hg_le φ hφ))
      dsimp only [y]; linarith
    have hm_bd : m + S_q / m ≤ c - S_f := by
      have hdiv : S_q / m ≤ Real.sqrt S_q := by
        rcases eq_or_lt_of_le hq_nn with rfl | hS_pos; · simp
        have hsq := Real.sqrt_pos.mpr hS_pos
        exact (div_le_div_of_nonneg_left hq_nn hsq (by dsimp [m]; linarith)).trans_eq
          (by rw [div_eq_iff hsq.ne', Real.mul_self_sqrt hq_nn])
      dsimp only [c, m]; linarith
    have hy_ge : ∀ φ ∈ Ioo σ₁ σ₂,
        h φ - c - q φ / y φ ≤ h φ - S_f + (1 / m) * (g φ - S_q) - m := fun φ hφ ↦ by
      have hq_div : -q φ / y φ ≤ (1 / m) * g φ := by
        rw [neg_div, ← div_neg]
        calc q φ / (-y φ) ≤ q φ / (m * (φ - σ₁)) := div_le_div_of_nonneg_left (hq_pos φ hφ).le
              (mul_pos hm_pos (sub_pos.mpr hφ.1)) (by linarith [hy_le φ (Ioo_subset_Ioc_self hφ)])
          _ = (1 / m) * (q φ / (φ - σ₁)) := by field_simp
          _ ≤ (1 / m) * g φ :=
            mul_le_mul_of_nonneg_left (hq_le_g φ hφ) (one_div_nonneg.mpr hm_pos.le)
      rw [show h φ - c - q φ / y φ = h φ - c + (-q φ / y φ) by ring,
        show (1 / m) * (g φ - S_q) = (1 / m) * g φ - S_q / m by ring]; linarith
    have hy_r : y σ₂ ≤ rightZeroSol q h σ₁ σ₂ c σ₂ := by
      rw [rightZeroSol_right]; exact le_trans (hy_le σ₂ (right_mem_Ioc.mpr hσ))
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm_pos.le) (sub_nonneg.mpr hσ.le))
    have hbar :=
      (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c).le_on_Icc_of_barrier_right
        hy_cont (fun φ hφ ↦ (hy_le φ (Ioo_subset_Ioc_self hφ)).trans_lt
          (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm_pos) (sub_pos.mpr hφ.1)))
        (fun φ hφ ↦ (((deriv_int hhc hφ).add ((deriv_int hgc hφ).const_mul (1 / m))).sub
          (((hasDerivAt_id' φ).sub_const σ₁).const_mul m)).congr_deriv (by ring))
        (fun φ hφ ↦ (hq_pos φ hφ).le) hy_ge hy_r σ₁ (left_mem_Icc.mpr hσ.le)
    exact (rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos).mp
      (le_antisymm (rightZeroSol_left_nonpos q h σ₁ σ₂ c) ((show y σ₁ = 0 by simp [y]) ▸ hbar))
  induction hT : shootingThreshold q h σ₁ σ₂ with
  | bot => exact bot_le
  | coe a => exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦
      EReal.coe_le_coe_iff.mp (hT ▸ hmain ε hε)
  | top => exact (EReal.coe_ne_top _ (top_le_iff.mp (hT ▸ hmain 1 zero_lt_one))).elim

/-- **Pointwise-slope upper bound on `c^*`**: if `(∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ S_f` and
`q φ / (φ - σ₁) ≤ S_q` (`0 ≤ S_q`) on `(σ₁, σ₂]`, then
`shootingThreshold q h σ₁ σ₂ ≤ ((S_f + 2 * Real.sqrt S_q : ℝ) : EReal)`. -/
theorem shootingThreshold_le_of_slope_le {S_f S_q : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ)
    (hf_le : ∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ S_f)
    (hq_nn : 0 ≤ S_q) (hq_le : ∀ φ ∈ Ioc σ₁ σ₂, q φ / (φ - σ₁) ≤ S_q) :
    shootingThreshold q h σ₁ σ₂ ≤ ((S_f + 2 * Real.sqrt S_q : ℝ) : EReal) :=
  shootingThreshold_le_of_majorant hσ hh hq hq_pos continuousOn_const hf_le hq_nn
    (fun φ hφ ↦ hq_le φ (Ioo_subset_Ioc_self hφ)) fun φ hφ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        mul_div_cancel_left₀ _ (sub_pos.mpr hφ.1).ne']

/-- **Finiteness under bounded right-endpoint slope**: if `φ ↦ q φ / (φ - σ₁)` is bounded above
on `(σ₁, σ₂]`, then `shootingThreshold q h σ₁ σ₂ ≠ ⊤`. -/
theorem shootingThreshold_ne_top_of_slope_bddAbove (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ)
    (hq_bdd : BddAbove ((fun φ ↦ q φ / (φ - σ₁)) '' Ioc σ₁ σ₂)) :
    shootingThreshold q h σ₁ σ₂ ≠ ⊤ := by
  obtain ⟨S_f, hf_le⟩ := exists_avg_bound_of_cont hh; obtain ⟨S₀, hS₀⟩ := hq_bdd
  exact ((shootingThreshold_le_of_slope_le hσ hh hq hq_pos hf_le (le_max_right S₀ 0)
    fun φ hφ ↦ (hS₀ (mem_image_of_mem _ hφ)).trans (le_max_left S₀ 0)).trans_lt
    (EReal.coe_lt_top _)).ne

private lemma iSup_Ioc_coe_ne_bot (hσ : σ₁ < σ₂) (f : ℝ → ℝ) :
    (⨆ φ : Ioc σ₁ σ₂, (f φ : EReal)) ≠ ⊥ := fun hbot ↦ EReal.coe_ne_bot _ <| le_bot_iff.mp <|
  (le_iSup (fun φ : Ioc σ₁ σ₂ ↦ (f φ : EReal)) ⟨σ₂, right_mem_Ioc.mpr hσ⟩).trans_eq hbot

/-- **Extended-real supremum form of the pointwise-slope upper bound**. -/
theorem shootingThreshold_le_iSup_slope (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂))
    (hq : ContinuousOn q (Icc σ₁ σ₂)) (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    shootingThreshold q h σ₁ σ₂ ≤
      (⨆ φ : Ioc σ₁ σ₂, (((∫ t in σ₁..φ, h t) / ((φ : ℝ) - σ₁) : ℝ) : EReal)) +
        if (⨆ φ : Ioc σ₁ σ₂, ((q φ / ((φ : ℝ) - σ₁) : ℝ) : EReal)) = ⊤ then ⊤
        else ((2 * Real.sqrt ((⨆ φ : Ioc σ₁ σ₂,
          ((q φ / ((φ : ℝ) - σ₁) : ℝ) : EReal)).toReal) : ℝ) : EReal) := by
  let S_fE : EReal := ⨆ φ : Ioc σ₁ σ₂, (((∫ t in σ₁..φ, h t) / ((φ : ℝ) - σ₁) : ℝ) : EReal)
  let S_qE : EReal := ⨆ φ : Ioc σ₁ σ₂, ((q φ / ((φ : ℝ) - σ₁) : ℝ) : EReal)
  have hSf_ne_bot : S_fE ≠ ⊥ := iSup_Ioc_coe_ne_bot hσ (fun φ ↦ (∫ t in σ₁..φ, h t) / (φ - σ₁))
  have hSf_ne_top : S_fE ≠ ⊤ := by
    obtain ⟨H₀, hH₀⟩ := exists_avg_bound_of_cont hh
    exact ((iSup_le fun ⟨φ, hφ⟩ ↦ EReal.coe_le_coe_iff.mpr (hH₀ φ hφ)).trans_lt
      (EReal.coe_lt_top H₀)).ne
  by_cases htop : S_qE = ⊤
  · change shootingThreshold q h σ₁ σ₂ ≤ S_fE + if S_qE = ⊤ then ⊤ else _
    rw [ite_eq_left htop, EReal.add_top_of_ne_bot hSf_ne_bot]; exact le_top
  · change shootingThreshold q h σ₁ σ₂ ≤ S_fE + if S_qE = ⊤ then ⊤ else _
    rw [ite_eq_right htop]
    have hSq_ne_bot : S_qE ≠ ⊥ := iSup_Ioc_coe_ne_bot hσ (fun φ ↦ q φ / (φ - σ₁))
    lift S_fE to ℝ using ⟨hSf_ne_top, hSf_ne_bot⟩ with s_f hs_f
    lift S_qE to ℝ using ⟨htop, hSq_ne_bot⟩ with s_q hs_q
    have hf_le : ∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ s_f := fun φ hφ ↦
      EReal.coe_le_coe_iff.mp (hs_f ▸ le_iSup (fun ψ : Ioc σ₁ σ₂ ↦
        (((∫ t in σ₁..ψ, h t) / ((ψ : ℝ) - σ₁) : ℝ) : EReal)) ⟨φ, hφ⟩)
    have hq_le : ∀ φ ∈ Ioc σ₁ σ₂, q φ / (φ - σ₁) ≤ s_q := fun φ hφ ↦
      EReal.coe_le_coe_iff.mp (hs_q ▸ le_iSup (fun ψ : Ioc σ₁ σ₂ ↦
        ((q ψ / ((ψ : ℝ) - σ₁) : ℝ) : EReal)) ⟨φ, hφ⟩)
    have hmid : (σ₁ + σ₂) / 2 ∈ Ioc σ₁ σ₂ := ⟨by linarith, by linarith⟩
    change shootingThreshold q h σ₁ σ₂ ≤ ↑s_f + ((2 * Real.sqrt S_qE.toReal : ℝ) : EReal)
    rw [← hs_q, EReal.toReal_coe, ← EReal.coe_add]
    exact shootingThreshold_le_of_slope_le hσ hh hq hq_pos hf_le ((div_pos
      (hq_pos _ ⟨hmid.1, by linarith⟩) (sub_pos.mpr hmid.1)).le.trans (hq_le _ hmid)) hq_le

/-- **Marcelli–Papalini integral-slope upper bound**: when `q σ₁ = 0` and
`HasDerivWithinAt q a (Ici σ₁) σ₁`, if `(∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ S_f` and
`(∫ σ in σ₁..φ, q σ / (σ - σ₁)) / (φ - σ₁) ≤ S_q` (`0 ≤ S_q`) on `(σ₁, σ₂]`, then
`shootingThreshold q h σ₁ σ₂ ≤ ((S_f + 2 * Real.sqrt S_q : ℝ) : EReal)`. -/
theorem shootingThreshold_le_of_integral_slope_le {a S_f S_q : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hf_le : ∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ S_f) (hq_nn : 0 ≤ S_q)
    (hq_le : ∀ φ ∈ Ioc σ₁ σ₂, (∫ σ in σ₁..φ, q σ / (σ - σ₁)) / (φ - σ₁) ≤ S_q) :
    shootingThreshold q h σ₁ σ₂ ≤ ((S_f + 2 * Real.sqrt S_q : ℝ) : EReal) :=
  shootingThreshold_le_of_majorant hσ hh hq hq_pos (cont_slope_ext hσ hq hq0 hq_deriv)
    hf_le hq_nn (fun φ hφ ↦ (ite_eq_right hφ.1.ne').ge)
    fun φ hφ ↦ by rw [int_slope_ite_eq hφ.1.le]; exact hq_le φ hφ

/-- **Finiteness under right differentiability of `q` at `σ₁`**: when `q σ₁ = 0` and
`HasDerivWithinAt q a (Ici σ₁) σ₁`, `shootingThreshold q h σ₁ σ₂ ≠ ⊤`. -/
theorem shootingThreshold_ne_top_of_hasDerivWithinAt {a : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁) : shootingThreshold q h σ₁ σ₂ ≠ ⊤ := by
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (cont_slope_ext hσ hq hq0 hq_deriv)
  refine shootingThreshold_ne_top_of_slope_bddAbove hσ hh hq hq_pos ⟨Q₀, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have h1 := Real.norm_eq_abs _ ▸ hQ₀ φ (Ioc_subset_Icc_self hφ)
  rw [ite_eq_right hφ.1.ne'] at h1; exact (le_abs_self _).trans h1

/-- **Strict integral-slope upper bound below `sup q(σ)/(σ - σ₁)`**: when `q σ₁ = 0`,
`HasDerivWithinAt q a (Ici σ₁) σ₁`, and `a` is strictly below `sSup (qext '' [σ₁, σ₂])`,
integral averages are uniformly bounded by some `S_q < sSup (qext '' [σ₁, σ₂])`. -/
theorem exists_integral_slope_le_lt_sSup {a : ℝ} (hσ : σ₁ < σ₂)
    (hq : ContinuousOn q (Icc σ₁ σ₂)) (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (ha_lt : a < sSup ((fun t ↦ if t = σ₁ then a else q t / (t - σ₁)) '' Icc σ₁ σ₂)) :
    ∃ S_q : ℝ, 0 ≤ S_q ∧
      S_q < sSup ((fun t ↦ if t = σ₁ then a else q t / (t - σ₁)) '' Icc σ₁ σ₂) ∧
      ∀ φ ∈ Ioc σ₁ σ₂, (∫ σ in σ₁..φ, q σ / (σ - σ₁)) / (φ - σ₁) ≤ S_q := by
  let qext : ℝ → ℝ := fun t ↦ if t = σ₁ then a else q t / (t - σ₁)
  have hqext_cont := cont_slope_ext hσ hq hq0 hq_deriv
  have hbdd := (isCompact_Icc.image_of_continuousOn hqext_cont).bddAbove
  have hq_nn : ∀ t ∈ Icc σ₁ σ₂, 0 ≤ qext t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · simpa [qext] using nonneg_of_hasDerivWithinAt_pos hσ hq_pos hq0 hq_deriv
    · rw [show qext t = q t / (t - σ₁) from ite_eq_right ht_gt.ne']
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · have : (𝓝[Ioo σ₁ t] t).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hσ.ne])
        exact div_nonneg (ge_of_tendsto ((hq t ht).mono_left
          (nhdsWithin_mono t Ioo_subset_Icc_self)) (eventually_mem_nhdsWithin.mono
            fun s hs ↦ (hq_pos s hs).le)) (sub_pos.mpr ht_gt).le
      · exact (div_pos (hq_pos t ⟨ht_gt, ht_lt⟩) (sub_pos.mpr ht_gt)).le
  obtain ⟨S_q, hSq_lt, hSq_bd, hSq_nn⟩ := exists_integral_avg_lt_of_left_lt hσ hqext_cont
    (fun t ht ↦ le_csSup hbdd (mem_image_of_mem _ ht)) (by simpa [qext] using ha_lt)
  refine ⟨S_q, hSq_nn hq_nn, hSq_lt, fun φ hφ ↦ ?_⟩
  rw [← int_slope_ite_eq hφ.1.le]; exact hSq_bd φ hφ

/-- **Strict threshold bound below `S_f + 2√M`**: under the hypotheses of
`ODE.exists_integral_slope_le_lt_sSup`, `c^* < ((S_f + 2 * √M : ℝ) : EReal)`. -/
theorem shootingThreshold_lt_of_left_slope_lt_sSup {a S_f : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hf_le : ∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ S_f)
    (ha_lt : a < sSup ((fun t ↦ if t = σ₁ then a else q t / (t - σ₁)) '' Icc σ₁ σ₂)) :
    shootingThreshold q h σ₁ σ₂ < ((S_f + 2 * Real.sqrt
        (sSup ((fun t ↦ if t = σ₁ then a else q t / (t - σ₁)) '' Icc σ₁ σ₂)) : ℝ) : EReal) := by
  obtain ⟨S_q, hSq_nn, hSq_lt, hSq_bd⟩ :=
    exists_integral_slope_le_lt_sSup hσ hq hq_pos hq0 hq_deriv ha_lt
  exact (shootingThreshold_le_of_integral_slope_le hσ hh hq hq_pos hq0 hq_deriv hf_le hSq_nn
    hSq_bd).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith [Real.sqrt_lt_sqrt hSq_nn hSq_lt]))

/-- **Strict right-endpoint integral-slope inequality for vanishing slope** (`q σ₂ = 0`). -/
theorem integral_slope_right_lt_sSup {a : ℝ} (hσ : σ₁ < σ₂) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁) (hq2 : q σ₂ = 0) :
    (∫ σ in σ₁..σ₂, q σ / (σ - σ₁)) / (σ₂ - σ₁) <
      sSup ((fun t ↦ if t = σ₁ then a else q t / (t - σ₁)) '' Icc σ₁ σ₂) := by
  let qext : ℝ → ℝ := fun t ↦ if t = σ₁ then a else q t / (t - σ₁)
  have hqext_cont := cont_slope_ext hσ hq hq0 hq_deriv
  have hbdd := (isCompact_Icc.image_of_continuousOn hqext_cont).bddAbove
  let M := sSup (qext '' Icc σ₁ σ₂)
  have hmid : (σ₁ + σ₂) / 2 ∈ Ioo σ₁ σ₂ := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < qext ((σ₁ + σ₂) / 2) := by
    rw [show qext ((σ₁ + σ₂) / 2) = q ((σ₁ + σ₂) / 2) / ((σ₁ + σ₂) / 2 - σ₁) from
      ite_eq_right hmid.1.ne']; exact div_pos (hq_pos _ hmid) (sub_pos.mpr hmid.1)
  have hM_pos : 0 < M :=
    hmid_pos.trans_le (le_csSup hbdd (mem_image_of_mem _ (Ioo_subset_Icc_self hmid)))
  have hqext_σ₂ : qext σ₂ = 0 := by simp [qext, hσ.ne', hq2]
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp ((hqext_cont σ₂
    (right_mem_Icc.mpr hσ.le)).eventually
    (Iio_mem_nhds (by linarith [hqext_σ₂] : qext σ₂ < M / 2)))
  let t₀ := max ((σ₁ + σ₂) / 2) (σ₂ - δ / 2)
  have ht₀_gt : σ₁ < t₀ := lt_max_of_lt_left (by linarith)
  have ht₀_lt : t₀ < σ₂ := max_lt (by linarith) (by linarith)
  rw [← int_slope_ite_eq hσ.le]
  refine integral_div_lt_of_le_of_le_lt hqext_cont ht₀_gt.le ht₀_lt le_rfl
    (fun t ht ↦ le_csSup hbdd (mem_image_of_mem _ ht)) (half_lt_self hM_pos) fun t ht ↦ ?_
  have ht_ball : t ∈ ball σ₂ δ := by
    rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1, le_max_right ((σ₁ + σ₂) / 2) (σ₂ - δ / 2)]
  exact (hδ_sub ⟨ht_ball, ⟨ht₀_gt.le.trans ht.1, ht.2⟩⟩).le

end UpperBounds

/-! ## 4. Characteristic Slopes and Near-Endpoint Asymptotics at `σ₁⁺` -/

section Asymptotics

/-- Larger characteristic root `((c - h₀) + √((c - h₀)^2 - 4a)) / 2`. -/
def charSlopePlus (h₀ a c : ℝ) : ℝ := ((c - h₀) + Real.sqrt ((c - h₀) ^ 2 - 4 * a)) / 2

/-- Defining equality for `ODE.charSlopePlus`. -/
theorem charSlopePlus_def :
    charSlopePlus = fun h₀ a c ↦ ((c - h₀) + Real.sqrt ((c - h₀) ^ 2 - 4 * a)) / 2 := rfl

/-- Evaluation rule for `ODE.charSlopePlus`. -/
@[simp, grind =] theorem charSlopePlus_apply (h₀ a c : ℝ) :
    charSlopePlus h₀ a c = ((c - h₀) + Real.sqrt ((c - h₀) ^ 2 - 4 * a)) / 2 := rfl

/-- Smaller characteristic root `((c - h₀) - √((c - h₀)^2 - 4a)) / 2`. -/
def charSlopeMinus (h₀ a c : ℝ) : ℝ := ((c - h₀) - Real.sqrt ((c - h₀) ^ 2 - 4 * a)) / 2

/-- Defining equality for `ODE.charSlopeMinus`. -/
theorem charSlopeMinus_def :
    charSlopeMinus = fun h₀ a c ↦ ((c - h₀) - Real.sqrt ((c - h₀) ^ 2 - 4 * a)) / 2 := rfl

/-- Evaluation rule for `ODE.charSlopeMinus`. -/
@[simp, grind =] theorem charSlopeMinus_apply (h₀ a c : ℝ) :
    charSlopeMinus h₀ a c = ((c - h₀) - Real.sqrt ((c - h₀) ^ 2 - 4 * a)) / 2 := rfl

/-- Vieta sum identity `charSlopePlus h₀ a c + charSlopeMinus h₀ a c = c - h₀`. -/
theorem charSlopePlus_add_charSlopeMinus (h₀ a c : ℝ) :
    charSlopePlus h₀ a c + charSlopeMinus h₀ a c = c - h₀ := by
  rw [charSlopePlus_apply, charSlopeMinus_apply]; ring

/-- Vieta product identity `charSlopePlus h₀ a c * charSlopeMinus h₀ a c = a`. -/
theorem charSlopePlus_mul_charSlopeMinus {h₀ a c : ℝ} (hdisc : 4 * a ≤ (c - h₀) ^ 2) :
    charSlopePlus h₀ a c * charSlopeMinus h₀ a c = a := by
  rw [charSlopePlus_apply, charSlopeMinus_apply]
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hdisc); nlinarith

/-- Ordering `charSlopeMinus h₀ a c ≤ charSlopePlus h₀ a c`. -/
theorem charSlopeMinus_le_charSlopePlus (h₀ a c : ℝ) :
    charSlopeMinus h₀ a c ≤ charSlopePlus h₀ a c := by
  rw [charSlopeMinus_apply, charSlopePlus_apply]; linarith [Real.sqrt_nonneg ((c - h₀) ^ 2 - 4 * a)]

/-- Strict root separation `charSlopeMinus h₀ a c < charSlopePlus h₀ a c`. -/
theorem charSlopeMinus_lt_charSlopePlus_of_lt {h₀ a c : ℝ} (hdisc : 4 * a < (c - h₀) ^ 2) :
    charSlopeMinus h₀ a c < charSlopePlus h₀ a c := by
  rw [charSlopeMinus_apply, charSlopePlus_apply]; linarith [Real.sqrt_pos.mpr (sub_pos.mpr hdisc)]

/-- Nonnegativity `0 ≤ charSlopeMinus h₀ a c` when `0 ≤ a` and `2 * Real.sqrt a ≤ c - h₀`. -/
theorem charSlopeMinus_nonneg {h₀ a c : ℝ} (ha : 0 ≤ a) (hc : 2 * Real.sqrt a ≤ c - h₀) :
    0 ≤ charSlopeMinus h₀ a c := by
  rw [charSlopeMinus_apply]
  have hsq : Real.sqrt ((c - h₀) ^ 2 - 4 * a) ≤ c - h₀ := Real.sqrt_le_iff.mpr
    ⟨(mul_nonneg zero_le_two (Real.sqrt_nonneg a)).trans hc, by linarith⟩
  linarith

/-- Strict positivity `0 < charSlopePlus h₀ a c` when `0 ≤ c - h₀` and `4 * a < (c - h₀)^2`. -/
theorem charSlopePlus_pos {h₀ a c : ℝ} (hc : 0 ≤ c - h₀) (hdisc : 4 * a < (c - h₀) ^ 2) :
    0 < charSlopePlus h₀ a c := by
  rw [charSlopePlus_apply]; linarith [Real.sqrt_pos.mpr (sub_pos.mpr hdisc)]

private lemma sub_charSlopeMinus_mul_sub_charSlopePlus {h₀ a c : ℝ}
    (hdisc : 4 * a ≤ (c - h₀) ^ 2) (u : ℝ) :
    (u - charSlopeMinus h₀ a c) * (u - charSlopePlus h₀ a c) = u ^ 2 - (c - h₀) * u + a := by
  rw [show (u - charSlopeMinus h₀ a c) * (u - charSlopePlus h₀ a c) =
    u ^ 2 - (charSlopePlus h₀ a c + charSlopeMinus h₀ a c) * u +
      charSlopePlus h₀ a c * charSlopeMinus h₀ a c by ring,
    charSlopePlus_add_charSlopeMinus, charSlopePlus_mul_charSlopeMinus hdisc]

/-- **Uniform left-sided convergence of `z_{c, s}` as `s → s₀⁻`** (`s₀ < 0`). -/
theorem tendstoUniformlyOn_rightNegSol_nhdsLT {q h : ℝ → ℝ} {σ₁ σ₂ c s₀ : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hs₀ : s₀ < 0) :
    TendstoUniformlyOn (fun s ↦ rightNegSol q h σ₁ σ₂ c s)
      (rightNegSol q h σ₁ σ₂ c s₀) (𝓝[<] s₀) (Icc σ₁ σ₂) := by
  let sSeq : ℕ → ℝ := fun n ↦ s₀ - 1 / ((n : ℝ) + 1)
  have hs_lt : ∀ n, sSeq n < s₀ := fun n ↦ sub_lt_self s₀ (by positivity)
  have hs_neg : ∀ n, sSeq n < 0 := fun n ↦ (hs_lt n).trans hs₀
  have hz_mono : ∀ φ ∈ Icc σ₁ σ₂, Monotone (fun n ↦ rightNegSol q h σ₁ σ₂ c (sSeq n) φ) :=
    fun φ hφ _ _ hmn ↦ rightNegSol_mono hσ hh hq hq_pos le_rfl (by dsimp [sSeq]; gcongr)
      (hs_neg _) φ hφ
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (isSingularFirstOrderNegSol_rightNegSol (c := c) hσ hh hq hq_pos
      (by linarith : s₀ - 1 < 0)).continuousOn
  have hz_bdd : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, -M₀ ≤ rightNegSol q h σ₁ σ₂ c (sSeq n) φ := fun n φ hφ ↦ by
    have : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact (abs_le.mp (Real.norm_eq_abs _ ▸ hM₀ φ hφ)).1.trans
      (rightNegSol_mono hσ hh hq hq_pos le_rfl (by dsimp [sSeq]; linarith) (hs_neg n) φ hφ)
  let zLim : ℝ → ℝ := fun φ ↦ ⨆ n : ℕ, rightNegSol q h σ₁ σ₂ c (sSeq n) φ
  have hz_lim : ∀ φ ∈ Icc σ₁ σ₂,
      Tendsto (fun n ↦ rightNegSol q h σ₁ σ₂ c (sSeq n) φ) atTop (𝓝 (zLim φ)) := fun φ hφ ↦
    tendsto_atTop_ciSup (hz_mono φ hφ) ⟨0, by rintro _ ⟨n, rfl⟩; exact
      (isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos (hs_neg n)).nonpos_on_Icc hφ⟩
  have hzs₀ := isSingularFirstOrderNegSol_rightNegSol (c := c) hσ hh hq hq_pos hs₀
  obtain ⟨hz_sol, hz_unif⟩ := tendstoUniformlyOn_Icc_of_monotone_negSol hσ hh hq
    tendsto_const_nhds (fun n ↦ isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos (hs_neg n))
    (Or.inl hz_mono) hz_bdd hz_lim fun φ hφ ↦ (ciSup_le fun n ↦ rightNegSol_mono hσ hh hq hq_pos
      le_rfl (hs_lt n).le hs₀ φ (Ioo_subset_Icc_self hφ)).trans_lt (hzs₀.neg_on_Ioo hφ)
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz_right : zLim σ₂ = s₀ := tendsto_nhds_unique
    ((hz_lim σ₂ (right_mem_Icc.mpr hσ.le)).congr fun n ↦ rightNegSol_right q h σ₁ σ₂ c (sSeq n))
    (by simpa [sSeq] using (tendsto_const_nhds (x := s₀)).sub hinv)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hz_unif.congr_right (eqOn_rightNegSol_of_right_eq hh hq hq_pos hs₀ hz_sol hz_right)) ε hε)
  refine Filter.mem_of_superset (Ioo_mem_nhdsLT (hs_lt N)) fun s hs φ hφ ↦ ?_
  have hdN : |rightNegSol q h σ₁ σ₂ c s₀ φ - rightNegSol q h σ₁ σ₂ c (sSeq N) φ| < ε := by
    simpa only [Real.dist_eq] using hN N le_rfl φ hφ
  have := rightNegSol_mono (c₁ := c) (c₂ := c) hσ hh hq hq_pos le_rfl hs.1.le (hs.2.trans hs₀) φ hφ
  have hle₂ := rightNegSol_mono (c₁ := c) (c₂ := c) hσ hh hq hq_pos le_rfl hs.2.le hs₀ φ hφ
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle₂)]; linarith [(abs_lt.mp hdN).2]

variable {q h : ℝ → ℝ} {σ₁ σ₂ a c : ℝ}

/-- Linear discriminant lower bound `2 * Real.sqrt a ≤ c - h σ₁`. -/
theorem two_mul_sqrt_le_sub_of_shootingThreshold_le (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hc : shootingThreshold q h σ₁ σ₂ ≤ (c : EReal)) : 2 * Real.sqrt a ≤ c - h σ₁ := by
  have hle :=
    (hasDerivWithinAt_lower_bound_le_shootingThreshold hσ hh hq hq_pos hq0 hq_deriv).trans hc
  norm_cast at hle; linarith

/-- Quadratic discriminant nonnegativity `4 * a ≤ (c - h σ₁) ^ 2`. -/
theorem four_mul_le_sq_sub_of_shootingThreshold_le (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hc : shootingThreshold q h σ₁ σ₂ ≤ (c : EReal)) : 4 * a ≤ (c - h σ₁) ^ 2 := by
  have h2 := two_mul_sqrt_le_sub_of_shootingThreshold_le hσ hh hq hq_pos hq0 hq_deriv hc
  have hsq : (2 * Real.sqrt a) ^ 2 ≤ (c - h σ₁) ^ 2 := by nlinarith [Real.sqrt_nonneg a]
  rwa [mul_pow, Real.sq_sqrt (nonneg_of_hasDerivWithinAt_pos hσ hq_pos hq0 hq_deriv),
    show (2 : ℝ) ^ 2 * a = 4 * a by ring] at hsq

private lemma four_mul_lt_sq_sub_of_shootingThreshold_lt (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) : 4 * a < (c - h σ₁) ^ 2 := by
  have hlt := EReal.coe_lt_coe_iff.mp
    ((hasDerivWithinAt_lower_bound_le_shootingThreshold hσ hh hq hq_pos hq0 hq_deriv).trans_lt hc)
  have hsq : (2 * Real.sqrt a) ^ 2 < (c - h σ₁) ^ 2 := by nlinarith [Real.sqrt_nonneg a]
  rwa [mul_pow, Real.sq_sqrt (nonneg_of_hasDerivWithinAt_pos hσ hq_pos hq0 hq_deriv),
    show (2 : ℝ) ^ 2 * a = 4 * a by ring] at hsq

section AsympQuad

variable {z : ℝ → ℝ} (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂))
  (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
  (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
  (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (hz_left : z σ₁ = 0)
include hσ hh hq_pos hq0 hq_deriv hz hz_left

private lemma eventually_neg_div_sub_err_bound {η : ℝ} (hη : 0 < η) :
    ∀ᶠ φ in 𝓝[>] σ₁, |((h σ₁ - h φ) * (-z φ / (φ - σ₁))) + (a - q φ / (φ - σ₁))| ≤ η := by
  obtain ⟨H, _, hH_bd⟩ := exists_upper_bound_neg_div_sub hh (fun φ hφ ↦ (hq_pos φ hφ).le) hz hz_left
  filter_upwards [(tendsto_abs_sub_zero_nhdsGT (tendsto_nhdsGT_of_cont hσ hh)).eventually
      (Iio_mem_nhds (show 0 < η / (2 * (H + 1)) by positivity)),
    (tendsto_abs_sub_zero_nhdsGT (tendsto_slope_zero hq0 hq_deriv)).eventually
      (Iio_mem_nhds (half_pos hη)), Ioc_mem_nhdsGT hσ] with φ hφ_h hφ_q hφ_oc
  have hu_nn := div_nonneg (neg_nonneg.mpr (hz.nonpos_on_Icc (Ioc_subset_Icc_self hφ_oc)))
    (sub_pos.mpr hφ_oc.1).le
  have := mul_le_mul hφ_h.le (hH_bd φ hφ_oc) hu_nn (by positivity)
  have : H / (H + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have : (η / (2 * (H + 1))) * H = (η / 2) * (H / (H + 1)) := by field_simp
  calc |((h σ₁ - h φ) * (-z φ / (φ - σ₁))) + (a - q φ / (φ - σ₁))|
      ≤ |h σ₁ - h φ| * (-z φ / (φ - σ₁)) + |a - q φ / (φ - σ₁)| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hu_nn])
    _ ≤ η := by nlinarith

private lemma eventually_outside_quad_trap {η : ℝ} (hη : 0 < η) (S : Set ℝ)
    (hS : ∀ u ∈ S, 2 * η ≤ u ^ 2 - (c - h σ₁) * u + a) :
    ∃ b ∈ Ioo σ₁ σ₂, ContinuousOn (fun φ ↦ -z φ / (φ - σ₁)) (Ioc σ₁ b) ∧
      ∀ φ ∈ Ioc σ₁ b, -z φ / (φ - σ₁) ∈ S →
        (φ - σ₁) * ((-z φ / (φ - σ₁)) * ratioDeriv q h σ₁ c z φ) ≤ -η ∧
        ratioDeriv q h σ₁ c z φ < 0 := by
  obtain ⟨b, hb_oo, hb_err⟩ := exists_Ioo_Ioc_of_nhdsGT hσ
    (eventually_neg_div_sub_err_bound hσ hh hq_pos hq0 hq_deriv hz hz_left hη)
  refine ⟨b, hb_oo, cont_neg_div_sub hz hb_oo.2.le, fun φ hφ hmem ↦ ?_⟩
  have hprod := (hasDerivAt_neg_div_sub hz ⟨hφ.1, hφ.2.trans_lt hb_oo.2⟩).2
  have herr_hi := (abs_le.mp (hb_err φ hφ)).2; have hP := hS _ hmem
  have hineq : (φ - σ₁) * ((-z φ / (φ - σ₁)) * ratioDeriv q h σ₁ c z φ) ≤ -η := by
    have : (-z φ / (φ - σ₁)) ^ 2 - (c - h φ) * (-z φ / (φ - σ₁)) + q φ / (φ - σ₁) =
        ((-z φ / (φ - σ₁)) ^ 2 - (c - h σ₁) * (-z φ / (φ - σ₁)) + a) -
          ((h σ₁ - h φ) * (-z φ / (φ - σ₁)) + (a - q φ / (φ - σ₁))) := by ring
    linarith
  have hu_pos :=
    div_pos (neg_pos.mpr (hz.neg_on_Ioo ⟨hφ.1, hφ.2.trans_lt hb_oo.2⟩)) (sub_pos.mpr hφ.1)
  have hneg_prod : (-z φ / (φ - σ₁)) * ratioDeriv q h σ₁ c z φ < 0 := by
    have := (le_div_iff₀' (sub_pos.mpr hφ.1)).mpr hineq
    have : -η / (φ - σ₁) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hη) (sub_pos.mpr hφ.1)
    linarith
  exact ⟨hineq, neg_of_mul_neg_right hneg_prod hu_pos.le⟩

private lemma eventually_neg_div_sub_lt_charSlopePlus_add {ε : ℝ}
    (hdisc : 4 * a ≤ (c - h σ₁) ^ 2) (hε : 0 < ε) :
    ∀ᶠ φ in 𝓝[>] σ₁, -z φ / (φ - σ₁) < charSlopePlus (h σ₁) a c + ε := by
  let L₂ := charSlopePlus (h σ₁) a c; let K := L₂ + ε / 2; let η := (ε / 2) ^ 2 / 2
  obtain ⟨b, hb_oo, hu_cont, hu_trap⟩ := eventually_outside_quad_trap hσ hh hq_pos hq0 hq_deriv
    hz hz_left (by positivity : 0 < η) (Ici K) fun u hu ↦ by
      rw [mem_Ici] at hu; rw [← sub_charSlopeMinus_mul_sub_charSlopePlus hdisc u]
      have := charSlopeMinus_le_charSlopePlus (h σ₁) a c; dsimp only [K, L₂] at hu
      have := mul_le_mul (show ε / 2 ≤ u - charSlopeMinus (h σ₁) a c by linarith)
        (show ε / 2 ≤ u - charSlopePlus (h σ₁) a c by linarith) (by linarith) (by linarith)
      dsimp only [η]; linarith
  by_contra hnot
  have hfreq : ∃ᶠ φ in 𝓝[>] σ₁, L₂ + ε ≤ -z φ / (φ - σ₁) := by
    simpa only [not_eventually, not_lt] using hnot
  obtain ⟨φ₀, hφ₀_ge, hφ₀_oo⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hb_oo.1)).exists
  have hge_all : ∀ φ ∈ Ioo σ₁ φ₀, K ≤ -z φ / (φ - σ₁) := fun φ hφ ↦ by
    by_contra hlt; push Not at hlt
    exact not_exists_ge_of_lt_left_of_deriv_neg hφ.2
      (hu_cont.mono fun _ ht ↦ ⟨hφ.1.trans_le ht.1, ht.2.trans hφ₀_oo.2.le⟩)
      (fun t ht ↦ (hasDerivAt_neg_div_sub hz ⟨lt_trans hφ.1 ht.1,
        (ht.2.trans_lt hφ₀_oo.2).trans hb_oo.2⟩).1) hlt (by dsimp only [K] at hφ₀_ge ⊢; linarith)
      fun t ht hut ↦ (hu_trap t ⟨lt_trans hφ.1 ht.1, ht.2.trans hφ₀_oo.2.le⟩ hut.ge).2
  exact false_of_neg_div_sub_mul_deriv_le hh hq_pos hz hz_left ⟨hφ₀_oo.1, hφ₀_oo.2.trans hb_oo.2⟩
    (by positivity : 0 < η) fun φ hφ ↦
      (hu_trap φ ⟨hφ.1, hφ.2.le.trans hφ₀_oo.2.le⟩ (hge_all φ hφ)).1

private lemma eventually_charSlopeMinus_sub_lt_neg_div_sub {ε : ℝ}
    (h2 : 2 * Real.sqrt a ≤ c - h σ₁) (hdisc : 4 * a ≤ (c - h σ₁) ^ 2) (hε : 0 < ε) :
    ∀ᶠ φ in 𝓝[>] σ₁, charSlopeMinus (h σ₁) a c - ε < -z φ / (φ - σ₁) := by
  let L₁ := charSlopeMinus (h σ₁) a c
  have hL₁_nn := charSlopeMinus_nonneg (nonneg_of_hasDerivWithinAt_pos hσ hq_pos hq0 hq_deriv) h2
  rcases le_or_gt (L₁ - ε) 0 with hle0 | hpos
  · filter_upwards [Ioo_mem_nhdsGT hσ] with φ hφ
    linarith [div_pos (neg_pos.mpr (hz.neg_on_Ioo hφ)) (sub_pos.mpr hφ.1)]
  let K := L₁ - ε / 2; let η := (ε / 2) ^ 2 / 2
  obtain ⟨b, hb_oo, hu_cont, hu_trap⟩ := eventually_outside_quad_trap hσ hh hq_pos hq0 hq_deriv
    hz hz_left (by positivity : 0 < η) (Iic K) fun u hu ↦ by
      rw [mem_Iic] at hu; rw [← sub_charSlopeMinus_mul_sub_charSlopePlus hdisc u]
      have := charSlopeMinus_le_charSlopePlus (h σ₁) a c; dsimp only [K, L₁] at hu
      have := mul_le_mul (show ε / 2 ≤ charSlopeMinus (h σ₁) a c - u by linarith)
        (show ε / 2 ≤ charSlopePlus (h σ₁) a c - u by linarith) (by linarith) (by linarith)
      dsimp only [η]; linarith
  by_contra hnot
  have hfreq : ∃ᶠ φ in 𝓝[>] σ₁, -z φ / (φ - σ₁) ≤ L₁ - ε := by
    simpa only [not_eventually, not_lt] using hnot
  have hle_all : ∀ φ ∈ Ioo σ₁ b, -z φ / (φ - σ₁) < K := fun φ hφ ↦ by
    obtain ⟨φ₀, hφ₀_le, hφ₀_oo⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hφ.1)).exists
    by_contra hge; push Not at hge
    exact not_exists_ge_of_lt_left_of_deriv_neg hφ₀_oo.2
      (hu_cont.mono fun _ ht ↦ ⟨hφ₀_oo.1.trans_le ht.1, ht.2.trans hφ.2.le⟩)
      (fun t ht ↦ (hasDerivAt_neg_div_sub hz ⟨hφ₀_oo.1.trans ht.1,
        (ht.2.trans_lt hφ.2).trans hb_oo.2⟩).1) (by dsimp only [K] at hφ₀_le ⊢; linarith) hge
      fun t ht hut ↦ (hu_trap t ⟨hφ₀_oo.1.trans ht.1, ht.2.trans hφ.2.le⟩ hut.le).2
  exact false_of_neg_div_sub_mul_deriv_le hh hq_pos hz hz_left hb_oo (by positivity : 0 < η)
    fun φ hφ ↦ (hu_trap φ (Ioo_subset_Ioc_self hφ) (hle_all φ hφ).le).1

private lemma tendsto_neg_div_sub_of_sq_eq (h2 : 2 * Real.sqrt a ≤ c - h σ₁)
    (hdisc : (c - h σ₁) ^ 2 = 4 * a) :
    Tendsto (fun φ ↦ -z φ / (φ - σ₁)) (𝓝[>] σ₁) (𝓝 (charSlopePlus (h σ₁) a c)) := by
  have hroot : charSlopeMinus (h σ₁) a c = charSlopePlus (h σ₁) a c := by
    rw [charSlopePlus_apply, charSlopeMinus_apply, hdisc, sub_self, Real.sqrt_zero]; ring
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
  · have := eventually_charSlopeMinus_sub_lt_neg_div_sub hσ hh hq_pos hq0 hq_deriv hz hz_left
      h2 hdisc.ge (sub_pos.mpr hl)
    rw [hroot] at this; exact this.mono fun _ hφ ↦ by linarith
  · exact (eventually_neg_div_sub_lt_charSlopePlus_add hσ hh hq_pos hq0 hq_deriv hz hz_left
      hdisc.ge (sub_pos.mpr hr)).mono fun _ hφ ↦ by linarith

private lemma tendsto_neg_div_sub_dichotomy (h2 : 2 * Real.sqrt a ≤ c - h σ₁)
    (hdisc : 4 * a < (c - h σ₁) ^ 2) :
    Tendsto (fun φ ↦ -z φ / (φ - σ₁)) (𝓝[>] σ₁) (𝓝 (charSlopePlus (h σ₁) a c)) ∨
      Tendsto (fun φ ↦ -z φ / (φ - σ₁)) (𝓝[>] σ₁) (𝓝 (charSlopeMinus (h σ₁) a c)) := by
  let L₁ := charSlopeMinus (h σ₁) a c; let L₂ := charSlopePlus (h σ₁) a c
  let u : ℝ → ℝ := fun φ ↦ -z φ / (φ - σ₁)
  by_cases htop : Tendsto u (𝓝[>] σ₁) (𝓝 L₂); · exact Or.inl htop
  right; have hsep : L₁ < L₂ := charSlopeMinus_lt_charSlopePlus_of_lt hdisc
  have ⟨ε₀, hε₀, hfreq⟩ : ∃ ε₀ > 0, ∃ᶠ φ in 𝓝[>] σ₁, u φ < L₂ - ε₀ := by
    rw [tendsto_order, not_and_or] at htop; rcases htop with hlow | hhi <;> push Not at *
    · obtain ⟨l, hl, hfl⟩ := hlow
      exact ⟨(L₂ - l) / 2, half_pos (sub_pos.mpr hl), hfl.mono fun _ hφ ↦ by linarith⟩
    · obtain ⟨r, hr, hfr⟩ := hhi
      obtain ⟨φ, h1, h2⟩ := (hfr.and_eventually (eventually_neg_div_sub_lt_charSlopePlus_add
        hσ hh hq_pos hq0 hq_deriv hz hz_left hdisc.le (sub_pos.mpr hr))).exists
      exact absurd (by linarith : u φ < r) h1.not_gt
  refine tendsto_order.2 ⟨fun l hl ↦ (eventually_charSlopeMinus_sub_lt_neg_div_sub hσ hh hq_pos
    hq0 hq_deriv hz hz_left h2 hdisc.le (sub_pos.mpr hl)).mono fun _ hφ ↦ by linarith,
    fun r hr ↦ ?_⟩
  let ε := min ε₀ (min ((r - L₁) / 2) ((L₂ - L₁) / 4))
  have hε : 0 < ε := lt_min hε₀ (lt_min (half_pos (sub_pos.mpr hr)) (by linarith))
  have hM₁₂ : L₁ + ε < L₂ - ε := by
    have : ε ≤ (L₂ - L₁) / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith
  let η := ε ^ 2 / 2; have hη : 0 < η := by positivity
  obtain ⟨b, hb_oo, hb_err⟩ := exists_Ioo_Ioc_of_nhdsGT hσ
    (eventually_neg_div_sub_err_bound hσ hh hq_pos hq0 hq_deriv hz hz_left hη)
  obtain ⟨φ₀, hφ₀_lt, hφ₀_oo⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hb_oo.1)).exists
  have hu_cont : ContinuousOn u (Ioc σ₁ b) := cont_neg_div_sub hz hb_oo.2.le
  have hu_ineq : ∀ φ ∈ Ioc σ₁ b, L₁ + ε ≤ u φ → u φ ≤ L₂ - ε →
      η ≤ (φ - σ₁) * (u φ * ratioDeriv q h σ₁ c z φ) := fun φ hφ hlo hhi ↦ by
    have hprod := (hasDerivAt_neg_div_sub hz ⟨hφ.1, hφ.2.trans_lt hb_oo.2⟩).2
    have hP : u φ ^ 2 - (c - h σ₁) * u φ + a ≤ -(2 * η) := by
      rw [← sub_charSlopeMinus_mul_sub_charSlopePlus hdisc.le (u φ)]
      have := mul_le_mul (show ε ≤ u φ - L₁ by linarith) (show ε ≤ L₂ - u φ by linarith)
        (by linarith) (by linarith); dsimp only [η]; linarith
    have herr := (abs_le.mp (hb_err φ hφ)).1
    have : u φ ^ 2 - (c - h φ) * u φ + q φ / (φ - σ₁) = (u φ ^ 2 - (c - h σ₁) * u φ + a) -
      ((h σ₁ - h φ) * u φ + (a - q φ / (φ - σ₁))) := by ring
    dsimp only [u] at hprod ⊢; linarith
  have htrap : ∀ {K φ_hi : ℝ}, φ_hi ∈ Ioc σ₁ b → L₁ + ε ≤ K → K ≤ L₂ - ε →
      u φ_hi < K → ∀ φ ∈ Ioc σ₁ φ_hi, u φ < K := fun {K φ_hi} hhi_m hK₁ hK₂ hhi_lt φ hφ ↦
    (eq_or_lt_of_le hφ.2).elim (fun e ↦ e ▸ hhi_lt) fun hφ_lt ↦ by
      by_contra hge; push Not at hge
      refine not_exists_ge_of_lt_right_of_deriv_pos hφ_lt (hu_cont.mono fun _ ht ↦
        ⟨hφ.1.trans_le ht.1, ht.2.trans hhi_m.2⟩) (fun t ht ↦ (hasDerivAt_neg_div_sub hz
        ⟨hφ.1.trans_le ht.1, (ht.2.trans_le hhi_m.2).trans hb_oo.2⟩).1) hge hhi_lt fun t ht hut ↦ ?_
      have hto : t ∈ Ioc σ₁ b := ⟨hφ.1.trans_le ht.1, ht.2.le.trans hhi_m.2⟩
      have hu_pos := div_pos (neg_pos.mpr (hz.neg_on_Ioo ⟨hto.1, hto.2.trans_lt hb_oo.2⟩))
        (sub_pos.mpr hto.1)
      exact pos_of_mul_pos_right ((div_pos hη (sub_pos.mpr hto.1)).trans_le ((div_le_iff₀'
        (sub_pos.mpr hto.1)).mpr (hu_ineq t hto (hut ▸ hK₁) (hut ▸ hK₂)))) hu_pos.le
  have hbelow_M₂ : ∀ φ ∈ Ioc σ₁ φ₀, u φ < L₂ - ε := htrap (Ioo_subset_Ioc_self hφ₀_oo) hM₁₂.le
    le_rfl (by have : ε ≤ ε₀ := min_le_left _ _; linarith)
  obtain ⟨φ₁, hφ₁_mem, hφ₁_lt⟩ : ∃ φ₁ ∈ Ioo σ₁ φ₀, u φ₁ < L₁ + ε := by
    by_contra hnone; push Not at hnone
    refine false_of_sign_mul_deriv_le_neg_div (s := -1) (C := 0) hφ₀_oo.1 hη
      (hu_cont.mono (Ioc_subset_Ioc_right hφ₀_oo.2.le))
      (fun φ hφ ↦ (hasDerivAt_neg_div_sub hz ⟨hφ.1, (hφ.2.trans hφ₀_oo.2).trans hb_oo.2⟩).1)
      (fun t _ ↦ by linarith [sq_nonneg (u t)]) fun φ hφ ↦ by
        have := (div_le_iff₀' (sub_pos.mpr hφ.1)).mpr (hu_ineq φ ⟨hφ.1, hφ.2.le.trans hφ₀_oo.2.le⟩
          (hnone φ hφ) (hbelow_M₂ φ (Ioo_subset_Ioc_self hφ)).le)
        rw [neg_div]; linarith
  have hbelow_M₁ := htrap ⟨hφ₁_mem.1, hφ₁_mem.2.le.trans hφ₀_oo.2.le⟩ le_rfl hM₁₂.le hφ₁_lt
  filter_upwards [Ioc_mem_nhdsGT hφ₁_mem.1] with φ hφ
  have : ε ≤ (r - L₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  linarith [hbelow_M₁ φ hφ]

end AsympQuad

private lemma eqOn_of_tendsto_div_sub_charSlopePlus {z₁ z₂ : ℝ → ℝ} (hσ : σ₁ < σ₂)
    (hq : ContinuousOn q (Icc σ₁ σ₂)) (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hz₁ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z₁)
    (hz₂ : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z₂)
    (h2 : 2 * Real.sqrt a ≤ c - h σ₁) (hdisc : 4 * a < (c - h σ₁) ^ 2)
    (hlim₁ : Tendsto (fun φ ↦ -z₁ φ / (φ - σ₁)) (𝓝[>] σ₁) (𝓝 (charSlopePlus (h σ₁) a c)))
    (hlim₂ : Tendsto (fun φ ↦ -z₂ φ / (φ - σ₁)) (𝓝[>] σ₁) (𝓝 (charSlopePlus (h σ₁) a c))) :
    z₁ σ₂ = z₂ σ₂ := by
  by_contra hne; wlog hlt : z₁ σ₂ < z₂ σ₂ generalizing z₁ z₂
  · exact this hz₂ hz₁ hlim₂ hlim₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hlt_oc := lt_on_Ioc_of_right_lt hz₁ hz₂ le_rfl (fun φ hφ ↦ (hq_pos φ hφ).le)
    (hq.mono Ioo_subset_Icc_self) hlt
  let L₁ := charSlopeMinus (h σ₁) a c; let L₂ := charSlopePlus (h σ₁) a c
  have hL₂_pos := charSlopePlus_pos ((mul_nonneg zero_le_two (Real.sqrt_nonneg a)).trans h2) hdisc
  let θ := (1 + L₁ / L₂) / 2
  have hdiv_1 : L₁ / L₂ < 1 :=
    (div_lt_one hL₂_pos).mpr (charSlopeMinus_lt_charSlopePlus_of_lt hdisc)
  have hdiv_lt : L₁ / L₂ < θ := by dsimp [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hratio_tend : Tendsto (fun φ ↦ (q φ / (φ - σ₁)) / ((-z₁ φ / (φ - σ₁)) *
      (-z₂ φ / (φ - σ₁)))) (𝓝[>] σ₁) (𝓝 (L₁ / L₂)) := by
    have heq_a : a / (L₂ * L₂) = L₁ / L₂ := by
      rw [← charSlopePlus_mul_charSlopeMinus hdisc.le]; change (L₂ * L₁) / (L₂ * L₂) = L₁ / L₂
      field_simp [hL₂_pos.ne']
    exact heq_a ▸ (tendsto_slope_zero hq0 hq_deriv).div (hlim₁.mul hlim₂)
      (mul_pos hL₂_pos hL₂_pos).ne'
  obtain ⟨b, hb_oo, hb_le⟩ :=
    exists_Ioo_Ioc_of_nhdsGT hσ (hratio_tend.eventually (Iio_mem_nhds hdiv_lt))
  let d : ℝ → ℝ := fun φ ↦ z₂ φ - z₁ φ
  have hd_pos : ∀ φ ∈ Ioc σ₁ σ₂, 0 < d φ := fun φ hφ ↦ sub_pos.mpr (hlt_oc φ hφ)
  let g : ℝ → ℝ := fun φ ↦ Real.log (d φ) - θ * Real.log (φ - σ₁)
  have hg_anti : ∀ φ ∈ Ioo σ₁ b, g b ≤ g φ := fun φ hφ ↦
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ q t / (z₁ t * z₂ t) - θ / (t - σ₁))
      (convex_Icc φ b) ((((hz₂.continuousOn.sub hz₁.continuousOn).mono
        (Icc_subset_Icc hφ.1.le hb_oo.2.le)).log fun t (ht : _ ∈ Icc φ b) ↦
        (hd_pos t ⟨hφ.1.trans_le ht.1, ht.2.trans hb_oo.2.le⟩).ne').sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).log
          fun t (ht : _ ∈ Icc φ b) ↦ (sub_pos.mpr (hφ.1.trans_le ht.1)).ne')))
      (fun t ht ↦ by
        have hto : t ∈ Ioo σ₁ σ₂ :=
          ⟨lt_trans hφ.1 (mem_Ioo_int ht).1, (mem_Ioo_int ht).2.trans hb_oo.2⟩
        have hdt := hd_pos t (Ioo_subset_Ioc_self hto)
        have hd_d : HasDerivAt d (q t * d t / (z₁ t * z₂ t)) t := by
          refine ((hz₂.hasDerivAt hto).sub (hz₁.hasDerivAt hto)).congr_deriv ?_
          dsimp only [d]; field_simp [hz₁.ne_zero_on_Ioo hto, hz₂.ne_zero_on_Ioo hto]; ring
        exact (((hd_d.log hdt.ne').congr_deriv (by field_simp [hdt.ne'])).sub
          ((((hasDerivAt_id' t).sub_const σ₁).log (sub_pos.mpr hto.1).ne').const_mul
            θ |>.congr_deriv (by ring))).hasDerivWithinAt)
      (fun t ht ↦ by
        have htoc : t ∈ Ioc σ₁ b := ⟨lt_trans hφ.1 (mem_Ioo_int ht).1, (mem_Ioo_int ht).2.le⟩
        have hto : t ∈ Ioo σ₁ σ₂ := ⟨htoc.1, htoc.2.trans_lt hb_oo.2⟩
        have hs := sub_pos.mpr htoc.1
        have hm := mul_pos_of_neg_of_neg (hz₁.neg_on_Ioo hto) (hz₂.neg_on_Ioo hto)
        have hreq : (q t / (t - σ₁)) / ((-z₁ t / (t - σ₁)) * (-z₂ t / (t - σ₁))) =
            (t - σ₁) * (q t / (z₁ t * z₂ t)) := by field_simp [hs.ne', hm.ne']
        linarith [(le_div_iff₀' hs).mpr (hreq ▸ (hb_le t htoc).le)])
      (left_mem_Icc.mpr hφ.2.le) (right_mem_Icc.mpr hφ.2.le) hφ.2.le
  have hd_tend : Tendsto (fun φ ↦ d φ / (φ - σ₁)) (𝓝[>] σ₁) (𝓝 0) := by
    have heq : (fun φ ↦ d φ / (φ - σ₁)) = fun φ ↦ (-z₁ φ / (φ - σ₁)) - (-z₂ φ / (φ - σ₁)) := by
      ext φ; dsimp only [d]; ring
    rw [heq]; simpa only [sub_self] using hlim₁.sub hlim₂
  have hsub_tend : Tendsto (fun φ : ℝ ↦ φ - σ₁) (𝓝[>] σ₁) (𝓝 0) := by
    simpa only [sub_self] using
      ((hasDerivAt_id' σ₁).sub_const σ₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨φ, ⟨hφ_lt1, hφ_exp⟩, hφ_oo⟩ := ((hd_tend.eventually (Iio_mem_nhds zero_lt_one)).and
    (hsub_tend.eventually (Iio_mem_nhds (Real.exp_pos (-((|g b| + 1) / (1 - θ))))))).and
    (Ioo_mem_nhdsGT hb_oo.1) |>.exists
  have hsub_pos := sub_pos.mpr hφ_oo.1
  have hφ_oc : φ ∈ Ioc σ₁ σ₂ := ⟨hφ_oo.1, hφ_oo.2.le.trans hb_oo.2.le⟩
  have hlog_neg := Real.log_neg (div_pos (hd_pos φ hφ_oc) hsub_pos) hφ_lt1
  have hlog_sub : Real.log (d φ / (φ - σ₁)) = g φ + (θ - 1) * Real.log (φ - σ₁) := by
    rw [Real.log_div (hd_pos φ hφ_oc).ne' hsub_pos.ne']; dsimp only [g]; ring
  have hlog_exp : Real.log (φ - σ₁) < -((|g b| + 1) / (1 - θ)) :=
    (Real.log_lt_log hsub_pos hφ_exp).trans_eq (Real.log_exp _)
  have hθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hmul := mul_lt_mul_of_pos_left hlog_exp hθ_pos
  rw [show (1 - θ) * -((|g b| + 1) / (1 - θ)) = -(|g b| + 1) by field_simp [hθ_pos.ne']] at hmul
  linarith [hg_anti φ hφ_oo, neg_le_abs (g b)]

private lemma exists_mid_barrier_left_zero {z : ℝ → ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁) (h2 : 2 * Real.sqrt a ≤ c - h σ₁)
    (hdisc : 4 * a < (c - h σ₁) ^ 2)
    (hz_tend : Tendsto (fun φ ↦ -z φ / (φ - σ₁)) (𝓝[>] σ₁) (𝓝 (charSlopeMinus (h σ₁) a c))) :
    ∃ b ∈ Ioo σ₁ σ₂, ∃ M > 0, ∃ η > 0, -M * (b - σ₁) < z b ∧
      ∀ {c' : ℝ} {z' : ℝ → ℝ}, (c - c') * M ≤ η →
        IsSingularFirstOrderNegSol q h σ₁ σ₂ c' z' → -M * (b - σ₁) ≤ z' b → z' σ₁ = 0 := by
  let L₁ := charSlopeMinus (h σ₁) a c; let L₂ := charSlopePlus (h σ₁) a c
  let M := (L₁ + L₂) / 2; let η := (L₂ - L₁) ^ 2 / 16
  have ha_nn := nonneg_of_hasDerivWithinAt_pos hσ hq_pos hq0 hq_deriv
  have hL_lt := charSlopeMinus_lt_charSlopePlus_of_lt hdisc
  have hM_pos : 0 < M := by
    have := charSlopeMinus_nonneg ha_nn h2; dsimp [M, L₁, L₂] at *; linarith
  have hη : 0 < η := by positivity
  obtain ⟨b, hb_oo, hb_sub⟩ := exists_Ioo_Ioc_of_nhdsGT hσ ((hz_tend.eventually
    (Iio_mem_nhds (show L₁ < M by dsimp [M]; linarith))).and
    (((tendsto_abs_sub_zero_nhdsGT (tendsto_nhdsGT_of_cont hσ hh)).eventually
      (Iio_mem_nhds (div_pos hη hM_pos))).and
      ((tendsto_abs_sub_zero_nhdsGT (tendsto_slope_zero hq0 hq_deriv)).eventually
        (Iio_mem_nhds hη))))
  have hy_lt : -M * (b - σ₁) < z b := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hb_oo.1)).mp (hb_sub b (right_mem_Ioc.mpr hb_oo.1)).1]
  refine ⟨b, hb_oo, M, hM_pos, η, hη, hy_lt, fun {c' z'} hc' hz' hz'_right ↦ ?_⟩
  let y : ℝ → ℝ := fun φ ↦ -M * (φ - σ₁)
  have hP_eq : M ^ 2 - (c - h σ₁) * M + a = -(4 * η) := by
    have h1 := sub_charSlopeMinus_mul_sub_charSlopePlus hdisc.le M
    rw [show M - L₁ = (L₂ - L₁) / 2 by dsimp [M]; ring,
      show M - L₂ = -(L₂ - L₁) / 2 by dsimp [M]; ring] at h1
    dsimp only [η]; linarith
  have hy_ge : ∀ φ ∈ Ioo σ₁ b, h φ - c' - q φ / y φ ≤ -M := fun φ hφ ↦ by
    obtain ⟨hh_abs, hq_abs⟩ := (hb_sub φ (Ioo_subset_Ioc_self hφ)).2
    have hy_eq : -q φ / y φ = (q φ / (φ - σ₁)) / M := by
      dsimp only [y]; field_simp [hM_pos.ne', (sub_pos.mpr hφ.1).ne']
    have hh_bd : (h φ - h σ₁) * M ≤ η :=
      ((lt_div_iff₀ hM_pos).mp (by linarith [(abs_lt.mp hh_abs).1] : h φ - h σ₁ < η / M)).le
    have hq_bd : q φ / (φ - σ₁) - a ≤ η := (abs_le.mp (abs_sub_comm a _ ▸ hq_abs.le)).2
    have hmul : (h φ - c' - q φ / y φ) * M ≤ (-M) * M := by
      rw [show (h φ - c' - q φ / y φ) * M = (h φ - c') * M + (-q φ / y φ) * M by ring, hy_eq,
        div_mul_cancel₀ _ hM_pos.ne']; linarith
    exact le_of_mul_le_mul_right hmul hM_pos
  have hbar := hz'.le_of_barrier_right le_rfl hb_oo.2.le
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    (fun φ hφ ↦ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hM_pos) (sub_pos.mpr hφ.1))
    (fun φ _ ↦ (((hasDerivAt_id' φ).sub_const σ₁).const_mul (-M)).congr_deriv (by ring))
    (fun φ hφ ↦ (hq_pos φ ⟨hφ.1, hφ.2.trans hb_oo.2⟩).le) hy_ge hz'_right σ₁
    (left_mem_Icc.mpr hb_oo.1.le)
  exact le_antisymm hz'.left_nonpos ((show y σ₁ = 0 by simp [y]) ▸ hbar)

/-- **Subcritical slope asymptotics for `rightZeroSol` (`c > c^*`)**. -/
theorem tendsto_rightZeroSol_div_sub_of_shootingThreshold_lt (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    Tendsto (fun φ ↦ rightZeroSol q h σ₁ σ₂ c φ / (φ - σ₁)) (𝓝[>] σ₁)
      (𝓝 (-charSlopeMinus (h σ₁) a c)) := by
  lift shootingThreshold q h σ₁ σ₂ to ℝ using
    ⟨(hc.trans_le le_top).ne, shootingThreshold_ne_bot hσ hh hq hq_pos⟩ with c₀ hc₀
  have hc₀_lt := EReal.coe_lt_coe_iff.mp hc; let c₁ := (c₀ + c) / 2
  have hc₁_gt : shootingThreshold q h σ₁ σ₂ < (c₁ : EReal) :=
    hc₀ ▸ EReal.coe_lt_coe_iff.mpr (by dsimp [c₁]; linarith)
  have hc₁_lt : c₁ < c := by dsimp [c₁]; linarith
  have hdisc_c₁ :=
    four_mul_le_sq_sub_of_shootingThreshold_le hσ hh hq hq_pos hq0 hq_deriv hc₁_gt.le
  have h2_c :=
    two_mul_sqrt_le_sub_of_shootingThreshold_le hσ hh hq hq_pos hq0 hq_deriv (hc₀ ▸ hc.le)
  have hdisc_c := four_mul_lt_sq_sub_of_shootingThreshold_lt hσ hh hq hq_pos hq0 hq_deriv
    (hc₁_gt.trans (EReal.coe_lt_coe_iff.mpr hc₁_lt))
  have hL₂_lt : charSlopePlus (h σ₁) a c₁ < charSlopePlus (h σ₁) a c := by
    rw [charSlopePlus_apply, charSlopePlus_apply]
    have hsqrt_lt :
        Real.sqrt ((c₁ - h σ₁) ^ 2 - 4 * a) < Real.sqrt ((c - h σ₁) ^ 2 - 4 * a) := by
      refine Real.sqrt_lt_sqrt (sub_nonneg.mpr hdisc_c₁) ?_
      have := two_mul_sqrt_le_sub_of_shootingThreshold_le hσ hh hq hq_pos hq0 hq_deriv hc₁_gt.le
      have := mul_nonneg zero_le_two (Real.sqrt_nonneg a); nlinarith
    linarith
  have hz_c := isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c
  have hz_c₁ := isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c₁
  have hz_c_left := (rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos).mpr
    (hc₀ ▸ hc.le)
  have hz_c₁_left := (rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos).mpr
    hc₁_gt.le
  rcases tendsto_neg_div_sub_dichotomy hσ hh hq_pos hq0 hq_deriv hz_c hz_c_left h2_c hdisc_c with
    hbad | hgood
  · exfalso; let ε := (charSlopePlus (h σ₁) a c - charSlopePlus (h σ₁) a c₁) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hL₂_lt)
    have hev₁ := eventually_neg_div_sub_lt_charSlopePlus_add hσ hh hq_pos hq0 hq_deriv
      hz_c₁ hz_c₁_left hdisc_c₁ hε
    have hev₂ := hbad.eventually (Ioi_mem_nhds (show charSlopePlus (h σ₁) a c - ε <
      charSlopePlus (h σ₁) a c by linarith))
    obtain ⟨φ, ⟨h1, h2⟩, hφ⟩ := (hev₁.and hev₂).and (Ioo_mem_nhdsGT hσ) |>.exists
    have := div_lt_div_of_pos_right
      (neg_lt_neg (rightZeroSol_lt_of_lt hσ hh hq hq_pos hc₁_lt φ hφ)) (sub_pos.mpr hφ.1)
    dsimp [ε] at h1 h2; linarith
  · simpa only [neg_div, neg_neg] using hgood.neg

/-- **Critical slope asymptotics for `rightZeroSol` (`c = c^*`)**. -/
theorem tendsto_rightZeroSol_div_sub_of_eq_shootingThreshold (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hc : (c : EReal) = shootingThreshold q h σ₁ σ₂) :
    Tendsto (fun φ ↦ rightZeroSol q h σ₁ σ₂ c φ / (φ - σ₁)) (𝓝[>] σ₁)
      (𝓝 (-charSlopePlus (h σ₁) a c)) := by
  have hz := isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c
  have hz_left := (rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos).mpr hc.ge
  have h2 := two_mul_sqrt_le_sub_of_shootingThreshold_le hσ hh hq hq_pos hq0 hq_deriv hc.ge
  have hdisc := four_mul_le_sq_sub_of_shootingThreshold_le hσ hh hq hq_pos hq0 hq_deriv hc.ge
  rcases eq_or_lt_of_le hdisc with heq | hlt
  · simpa only [neg_div, neg_neg] using
      (tendsto_neg_div_sub_of_sq_eq hσ hh hq_pos hq0 hq_deriv hz hz_left h2 heq.symm).neg
  rcases tendsto_neg_div_sub_dichotomy hσ hh hq_pos hq0 hq_deriv hz hz_left h2 hlt with
    hgood | hbad
  · simpa only [neg_div, neg_neg] using hgood.neg
  · exfalso
    obtain ⟨b, hb_oo, M, hM_pos, η, hη, hy_lt, hbar⟩ :=
      exists_mid_barrier_left_zero hσ hh hq_pos hq0 hq_deriv h2 hlt hbad
    have htend_c := (tendstoUniformlyOn_rightZeroSol_nhds (c := c) hσ hh hq hq_pos).tendsto_at
      (Ioo_subset_Icc_self hb_oo)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (htend_c.eventually (Ioi_mem_nhds hy_lt))
    let t := min (δ / 2) (η / M); have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos hη hM_pos)
    let c' := c - t
    have hc'_gt : -M * (b - σ₁) < rightZeroSol q h σ₁ σ₂ c' b := hδ_sub (by
      rw [mem_ball, Real.dist_eq, show c' - c = -t by dsimp [c']; ring,
        abs_neg, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have hc'_bd : (c - c') * M ≤ η := by
      rw [show c - c' = t by dsimp [c']; ring]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq
        (div_mul_cancel₀ _ hM_pos.ne')
    have hz'0 := hbar hc'_bd (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c') hc'_gt.le
    have hlt_bad := (rightZeroSol_left_neg_iff_lt_shootingThreshold (c := c') hσ hh hq hq_pos).mpr
      (hc ▸ EReal.coe_lt_coe_iff.mpr (by dsimp [c']; linarith))
    linarith

/-- **Extremal supercritical slope asymptotics for `rightNegSol` (`s = β(c)`)**. -/
theorem tendsto_rightNegSol_div_sub_at_lowerRightNegThreshold (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    Tendsto (fun φ ↦ rightNegSol q h σ₁ σ₂ c
        (lowerRightNegThreshold q h σ₁ σ₂ c) φ / (φ - σ₁))
      (𝓝[>] σ₁) (𝓝 (-charSlopePlus (h σ₁) a c)) := by
  let β := lowerRightNegThreshold q h σ₁ σ₂ c
  have hβ_neg := lowerRightNegThreshold_neg hσ hh hq hq_pos hc
  have hz := isSingularFirstOrderNegSol_rightNegSol_lowerRightNegThreshold hσ hh hq hq_pos hc
  have hz_left := rightNegSol_lowerRightNegThreshold_left hσ hh hq hq_pos hc
  have h2 := two_mul_sqrt_le_sub_of_shootingThreshold_le hσ hh hq hq_pos hq0 hq_deriv hc.le
  have hdisc := four_mul_lt_sq_sub_of_shootingThreshold_lt hσ hh hq hq_pos hq0 hq_deriv hc
  rcases tendsto_neg_div_sub_dichotomy hσ hh hq_pos hq0 hq_deriv hz hz_left h2 hdisc with
    hgood | hbad
  · simpa only [neg_div, neg_neg] using hgood.neg
  · exfalso
    obtain ⟨b, hb_oo, _, _, η, hη, hy_lt, hbar⟩ :=
      exists_mid_barrier_left_zero hσ hh hq_pos hq0 hq_deriv h2 hdisc hbad
    have htend_s := (tendstoUniformlyOn_rightNegSol_nhdsLT (c := c) hσ hh hq hq_pos
      hβ_neg).tendsto_at (Ioo_subset_Icc_self hb_oo)
    obtain ⟨s, hs_gt, hs_lt⟩ := ((htend_s.eventually (Ioi_mem_nhds hy_lt)).and
      self_mem_nhdsWithin).exists
    have hs_neg : s < 0 := hs_lt.trans hβ_neg
    have hzs_left := hbar (by rw [sub_self, zero_mul]; exact hη.le)
      (isSingularFirstOrderNegSol_rightNegSol (c := c) hσ hh hq hq_pos hs_neg) hs_gt.le
    have hs_mem :=
      (mem_admissibleRightNegSet_iff_rightNegSol hσ hh hq hq_pos).mpr ⟨hs_neg, hzs_left⟩
    rw [admissibleRightNegSet_eq_Ico hσ hh hq hq_pos hc] at hs_mem
    exact absurd hs_mem.1 (not_le_of_gt hs_lt)

/-- **Non-extremal supercritical slope asymptotics for `rightNegSol` (`s ∈ (β(c), 0)`)**. -/
theorem tendsto_rightNegSol_div_sub_of_gt_lowerRightNegThreshold {s : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁) (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal))
    (hs : s ∈ Ioo (lowerRightNegThreshold q h σ₁ σ₂ c) 0) :
    Tendsto (fun φ ↦ rightNegSol q h σ₁ σ₂ c s φ / (φ - σ₁)) (𝓝[>] σ₁)
      (𝓝 (-charSlopeMinus (h σ₁) a c)) := by
  have hs_mem : s ∈ admissibleRightNegSet q h σ₁ σ₂ c := by
    rw [admissibleRightNegSet_eq_Ico hσ hh hq hq_pos hc]; exact ⟨hs.1.le, hs.2⟩
  have hzs := isSingularFirstOrderNegSol_rightNegSol (c := c) hσ hh hq hq_pos hs.2
  have hzs_left := ((mem_admissibleRightNegSet_iff_rightNegSol hσ hh hq hq_pos).mp hs_mem).2
  have h2 := two_mul_sqrt_le_sub_of_shootingThreshold_le hσ hh hq hq_pos hq0 hq_deriv hc.le
  have hdisc := four_mul_lt_sq_sub_of_shootingThreshold_lt hσ hh hq hq_pos hq0 hq_deriv hc
  rcases tendsto_neg_div_sub_dichotomy hσ hh hq_pos hq0 hq_deriv hzs hzs_left h2 hdisc with
    hbad | hgood
  · exfalso
    have hβ_lim : Tendsto (fun φ ↦ -rightNegSol q h σ₁ σ₂ c
        (lowerRightNegThreshold q h σ₁ σ₂ c) φ / (φ - σ₁)) (𝓝[>] σ₁)
        (𝓝 (charSlopePlus (h σ₁) a c)) := by
      simpa only [neg_div, neg_neg] using (tendsto_rightNegSol_div_sub_at_lowerRightNegThreshold
        hσ hh hq hq_pos hq0 hq_deriv hc).neg
    have heq := eqOn_of_tendsto_div_sub_charSlopePlus hσ hq hq_pos hq0 hq_deriv hzs
      (isSingularFirstOrderNegSol_rightNegSol_lowerRightNegThreshold hσ hh hq hq_pos hc)
      h2 hdisc hbad hβ_lim
    rw [rightNegSol_right, rightNegSol_right] at heq; exact hs.1.ne' heq
  · simpa only [neg_div, neg_neg] using hgood.neg

end Asymptotics

/-! ## 5. Concrete Benchmarks, Marcelli–Papalini Sharpening, and Slope Limits -/

section Witnesses

private lemma poly_hh : ContinuousOn (fun φ : ℝ ↦ 2 * φ) (Icc 0 1) :=
  (by continuity : Continuous fun φ : ℝ ↦ 2 * φ).continuousOn

private lemma poly_hq : ContinuousOn (fun φ : ℝ ↦ φ * (1 - φ)) (Icc 0 1) :=
  (by continuity : Continuous fun φ : ℝ ↦ φ * (1 - φ)).continuousOn

private lemma poly_hq_pos : ∀ φ ∈ Ioo (0 : ℝ) 1, 0 < φ * (1 - φ) :=
  fun _ hφ ↦ mul_pos hφ.1 (sub_pos.mpr hφ.2)

private lemma hasDerivWithinAt_poly_q :
    HasDerivWithinAt (fun φ : ℝ ↦ φ * (1 - φ)) 1 (Ici 0) 0 :=
  (((hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (hasDerivAt_id' (0 : ℝ)))).congr_deriv (by norm_num)).hasDerivWithinAt

private lemma cubic_hh : ContinuousOn (fun φ : ℝ ↦ 3 * φ ^ 2 - 3 * φ) (Icc 0 1) :=
  (by continuity : Continuous fun φ : ℝ ↦ 3 * φ ^ 2 - 3 * φ).continuousOn

private lemma cubic_hq : ContinuousOn (fun φ : ℝ ↦ φ ^ 3 * (1 - φ)) (Icc 0 1) :=
  (by continuity : Continuous fun φ : ℝ ↦ φ ^ 3 * (1 - φ)).continuousOn

private lemma cubic_hq_pos : ∀ φ ∈ Ioo (0 : ℝ) 1, 0 < φ ^ 3 * (1 - φ) :=
  fun _ hφ ↦ mul_pos (pow_pos hφ.1 3) (sub_pos.mpr hφ.2)

private lemma hasDerivWithinAt_cubic_q :
    HasDerivWithinAt (fun φ : ℝ ↦ φ ^ 3 * (1 - φ)) 0 (Ici 0) 0 :=
  ((((hasDerivAt_id' (0 : ℝ)).pow 3).mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (hasDerivAt_id' (0 : ℝ)))).congr_deriv (by norm_num)).hasDerivWithinAt

private lemma integral_zero_eq {F f : ℝ → ℝ} {φ : ℝ} (h0 : F 0 = 0) (hf : Continuous f)
    (hd : ∀ t, HasDerivAt F (f t) t) : ∫ t in (0 : ℝ)..φ, f t = F φ := by
  simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hf.intervalIntegrable 0 φ)

/-- **Exact quadratic-linear threshold benchmark**: `shootingThreshold (φ(1-φ)) (2φ) 0 1 = 2`. -/
theorem shootingThreshold_poly_witness :
    shootingThreshold (fun φ ↦ φ * (1 - φ)) (fun φ ↦ 2 * φ) 0 1 = 2 := by
  have hge :
      ((2 : ℝ) : EReal) ≤ shootingThreshold (fun φ ↦ φ * (1 - φ)) (fun φ ↦ 2 * φ) 0 1 := by
    simpa [Real.sqrt_one] using hasDerivWithinAt_lower_bound_le_shootingThreshold zero_lt_one
      poly_hh poly_hq poly_hq_pos (by norm_num) hasDerivWithinAt_poly_q
  exact le_antisymm ((exists_negSol_left_zero_right_zero_iff (c := 2) zero_lt_one poly_hh poly_hq
    poly_hq_pos).mp ⟨fun φ ↦ -(φ * (1 - φ)), isSingularFirstOrderNegSol_poly_witness,
      by norm_num, by norm_num⟩) hge

/-- **Strict Marcelli–Papalini sharpening on `q(φ) = φ³(1 - φ)`, `h(φ) = 3φ² - 3φ`**. -/
theorem cubic_integral_slope_lt_pointwise_slope :
    (∀ φ ∈ Ioc (0 : ℝ) 1, (∫ t in (0 : ℝ)..φ, (3 * t ^ 2 - 3 * t)) / φ ≤ 0) ∧
    (∀ φ ∈ Ioc (0 : ℝ) 1, (φ ^ 3 * (1 - φ)) / φ ≤ 4 / 27) ∧
    (∀ φ ∈ Ioc (0 : ℝ) 1, (∫ σ in (0 : ℝ)..φ, (σ ^ 3 * (1 - σ)) / σ) / φ ≤ 64 / 729) ∧
    (64 : ℝ) / 729 < 4 / 27 ∧ 2 * Real.sqrt (64 / 729) < 2 * Real.sqrt (4 / 27) ∧
    shootingThreshold (fun φ ↦ φ ^ 3 * (1 - φ)) (fun φ ↦ 3 * φ ^ 2 - 3 * φ) 0 1 ≤
      ((2 * Real.sqrt (64 / 729) : ℝ) : EReal) := by
  have hf_le : ∀ φ ∈ Ioc (0 : ℝ) 1, (∫ t in (0 : ℝ)..φ, (3 * t ^ 2 - 3 * t)) / φ ≤ 0 := by
    intro φ hφ
    rw [integral_zero_eq (F := fun s ↦ s ^ 3 - 3 / 2 * s ^ 2) (by norm_num) (by continuity)
      fun t ↦ (((hasDerivAt_id' t).pow 3).sub (((hasDerivAt_id' t).pow 2).const_mul
        (3 / 2))).congr_deriv (by ring), div_le_iff₀ hφ.1, zero_mul]
    nlinarith [hφ.1, hφ.2, sq_nonneg φ]
  have hpt_le : ∀ φ ∈ Ioc (0 : ℝ) 1, (φ ^ 3 * (1 - φ)) / φ ≤ 4 / 27 := fun φ hφ ↦ by
    rw [show (φ ^ 3 * (1 - φ)) / φ = φ ^ 2 * (1 - φ) by field_simp [hφ.1.ne']]
    nlinarith [sq_nonneg (3 * φ - 2), hφ.1, hφ.2]
  have hint_le :
      ∀ φ ∈ Ioc (0 : ℝ) 1, (∫ σ in (0 : ℝ)..φ, (σ ^ 3 * (1 - σ)) / σ) / φ ≤ 64 / 729 := by
    intro φ hφ
    have hcongr :
        ∫ σ in (0 : ℝ)..φ, (σ ^ 3 * (1 - σ)) / σ = ∫ σ in (0 : ℝ)..φ, σ ^ 2 * (1 - σ) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
        rw [uIoc_of_le hφ.1.le] at ht; field_simp [ht.1.ne'])
    rw [hcongr, integral_zero_eq (F := fun s ↦ s ^ 3 / 3 - s ^ 4 / 4) (by norm_num) (by continuity)
      fun t ↦ ((((hasDerivAt_id' t).pow 3).div_const 3).sub
        (((hasDerivAt_id' t).pow 4).div_const 4)).congr_deriv (by ring), div_le_iff₀ hφ.1]
    linarith [mul_nonneg hφ.1.le
      (mul_nonneg (sq_nonneg (9 * φ - 8)) (by linarith [hφ.1] : 0 ≤ 9 * φ + 4))]
  have hupp := shootingThreshold_le_of_integral_slope_le (S_f := 0) (S_q := 64 / 729) zero_lt_one
    cubic_hh cubic_hq cubic_hq_pos (by norm_num) hasDerivWithinAt_cubic_q
    (fun φ hφ ↦ by simpa only [sub_zero] using hf_le φ hφ) (by norm_num)
    (fun φ hφ ↦ by simpa only [sub_zero] using hint_le φ hφ)
  refine ⟨hf_le, hpt_le, hint_le, by norm_num,
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) zero_lt_two,
    by simpa only [zero_add] using hupp⟩

/-- **Right-endpoint integral-slope sharpening on `q(φ) = φ(1 - φ)`, `h(φ) = 2φ`**. -/
theorem poly_integral_slope_right_lt_pointwise_slope :
    (∀ φ ∈ Ioc (0 : ℝ) 1, (∫ t in (0 : ℝ)..φ, (2 * t)) / φ ≤ 1) ∧
    (∀ φ ∈ Ioc (0 : ℝ) 1, (φ * (1 - φ)) / φ ≤ 1) ∧
    (∫ σ in (0 : ℝ)..1, (σ * (1 - σ)) / σ) / (1 - 0) = 1 / 2 ∧
    shootingThreshold (fun φ ↦ φ * (1 - φ)) (fun φ ↦ 2 * φ) 0 1 = 2 := by
  refine ⟨fun φ hφ ↦ by
    rw [integral_zero_eq (F := fun s ↦ s ^ 2) (by norm_num) (by continuity)
      fun t ↦ ((hasDerivAt_id' t).pow 2).congr_deriv (by ring), div_le_iff₀ hφ.1, one_mul]
    nlinarith [hφ.1, hφ.2],
    fun φ hφ ↦ by rw [mul_div_cancel_left₀ _ hφ.1.ne']; linarith [hφ.1], ?_,
    shootingThreshold_poly_witness⟩
  have hcongr : ∫ σ in (0 : ℝ)..1, (σ * (1 - σ)) / σ = ∫ σ in (0 : ℝ)..1, (1 - σ) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht; exact mul_div_cancel_left₀ _ ht.1.ne')
  rw [hcongr, integral_zero_eq (F := fun s ↦ s - s ^ 2 / 2) (by norm_num) (by continuity)
    fun t ↦ ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv
      (by ring)]; norm_num

/-- **Characteristic slope limits for `q(φ) = φ³(1 - φ)`, `h(φ) = 3φ² - 3φ` (`a = 0`)**. -/
theorem cubic_charSlope_limits :
    Tendsto (fun φ ↦ rightZeroSol (fun t ↦ t ^ 3 * (1 - t)) (fun t ↦ 3 * t ^ 2 - 3 * t) 0 1 0 φ /
        (φ - 0)) (𝓝[>] 0) (𝓝 (-charSlopePlus 0 0 0)) ∧
    Tendsto (fun φ ↦ rightZeroSol (fun t ↦ t ^ 3 * (1 - t)) (fun t ↦ 3 * t ^ 2 - 3 * t) 0 1 5 φ /
        (φ - 0)) (𝓝[>] 0) (𝓝 (-charSlopeMinus 0 0 5)) ∧
    Tendsto (fun φ ↦ rightNegSol (fun t ↦ t ^ 3 * (1 - t)) (fun t ↦ 3 * t ^ 2 - 3 * t) 0 1 5
        (lowerRightNegThreshold (fun t ↦ t ^ 3 * (1 - t)) (fun t ↦ 3 * t ^ 2 - 3 * t) 0 1 5) φ /
        (φ - 0)) (𝓝[>] 0) (𝓝 (-charSlopePlus 0 0 5)) := by
  have hlt5 : shootingThreshold (fun φ ↦ φ ^ 3 * (1 - φ)) (fun φ ↦ 3 * φ ^ 2 - 3 * φ) 0 1 <
      ((5 : ℝ) : EReal) := by
    rw [shootingThreshold_cubic_witness]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have h0_eq : (fun φ : ℝ ↦ 3 * φ ^ 2 - 3 * φ) 0 = 0 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h0_eq] using tendsto_rightZeroSol_div_sub_of_eq_shootingThreshold
      zero_lt_one cubic_hh cubic_hq cubic_hq_pos (by norm_num) hasDerivWithinAt_cubic_q
      shootingThreshold_cubic_witness.symm
  · simpa only [h0_eq] using tendsto_rightZeroSol_div_sub_of_shootingThreshold_lt
      zero_lt_one cubic_hh cubic_hq cubic_hq_pos (by norm_num) hasDerivWithinAt_cubic_q hlt5
  · simpa only [h0_eq] using tendsto_rightNegSol_div_sub_at_lowerRightNegThreshold
      zero_lt_one cubic_hh cubic_hq cubic_hq_pos (by norm_num) hasDerivWithinAt_cubic_q hlt5

/-- **Characteristic slope limits for `q(φ) = φ(1 - φ)`, `h(φ) = 2φ` (`a = 1`)**. -/
theorem poly_charSlope_limits :
    Tendsto (fun φ ↦ rightZeroSol (fun t ↦ t * (1 - t)) (fun t ↦ 2 * t) 0 1 2 φ / (φ - 0))
      (𝓝[>] 0) (𝓝 (-charSlopePlus 0 1 2)) ∧
    Tendsto (fun φ ↦ rightZeroSol (fun t ↦ t * (1 - t)) (fun t ↦ 2 * t) 0 1 4 φ / (φ - 0))
      (𝓝[>] 0) (𝓝 (-charSlopeMinus 0 1 4)) ∧
    Tendsto (fun φ ↦ rightNegSol (fun t ↦ t * (1 - t)) (fun t ↦ 2 * t) 0 1 4
        (lowerRightNegThreshold (fun t ↦ t * (1 - t)) (fun t ↦ 2 * t) 0 1 4) φ / (φ - 0))
      (𝓝[>] 0) (𝓝 (-charSlopePlus 0 1 4)) := by
  have hlt4 :
      shootingThreshold (fun φ ↦ φ * (1 - φ)) (fun φ ↦ 2 * φ) 0 1 < ((4 : ℝ) : EReal) := by
    rw [shootingThreshold_poly_witness]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have h0_eq : (fun φ : ℝ ↦ 2 * φ) 0 = 0 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h0_eq] using tendsto_rightZeroSol_div_sub_of_eq_shootingThreshold
      zero_lt_one poly_hh poly_hq poly_hq_pos (by norm_num) hasDerivWithinAt_poly_q
      (by rw [shootingThreshold_poly_witness]; norm_cast)
  · simpa only [h0_eq] using tendsto_rightZeroSol_div_sub_of_shootingThreshold_lt
      zero_lt_one poly_hh poly_hq poly_hq_pos (by norm_num) hasDerivWithinAt_poly_q hlt4
  · simpa only [h0_eq] using tendsto_rightNegSol_div_sub_at_lowerRightNegThreshold
      zero_lt_one poly_hh poly_hq poly_hq_pos (by norm_num) hasDerivWithinAt_poly_q hlt4

end Witnesses

end ODE

end
