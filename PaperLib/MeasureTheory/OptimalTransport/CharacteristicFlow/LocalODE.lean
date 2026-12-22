/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.CharacteristicFlow.GlobalFlow
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Local Carathéodory ODEs, Escape Dichotomy, and Spatial Differentiability

This module builds on `PaperLib.MeasureTheory.OptimalTransport.CharacteristicFlow.GlobalFlow`
to establish local Carathéodory ordinary differential equation theory and spatial Fréchet
differentiability:

1. **Local Carathéodory vector fields and `edist` Lipschitz-quotient bridge**:
   `ODE.IsLocalCaratheodoryField`, `ODE.IsLocalCaratheodoryField.lintegral_eLip_lt_top`,
   `ODE.IsLocalCaratheodoryField.of_lintegral_eLip`, and clamped globalization via
   `TauCeti.radialRetraction` (`ODE.IsLocalCaratheodoryField.isGlobalCaratheodoryField_clamp`).
2. **Local uniqueness, maximal forward interval, and escape dichotomy**:
   `ODE.caraLocal_eqOn`, `ODE.caraLocal_eqOn_Ico`, `ODE.caraExistenceSet`,
   `ODE.caraRightTime`, `ODE.caraRightTime_mem_Ioc`, `ODE.caraMaxSol`,
   `ODE.caraMaxSol_init`, `ODE.continuousOn_caraMaxSol`, `ODE.caraMaxSol_eq_integral`,
   `ODE.absolutelyContinuousOnInterval_caraMaxSol`, `ODE.ae_hasDerivAt_caraMaxSol`,
   `ODE.eqOn_caraMaxSol_of_integral`, `ODE.caraMaxSol_extends_of_bounded`,
   `ODE.caraMaxSol_extends_of_lintegral_lt_top`, `ODE.caraMaxSol_escape_of_lt`, and
   `ODE.caraMaxSol_dichotomy`.
3. **Spatial Fréchet differentiability of global Carathéodory flows**:
   variational equation solvability on `ODE.nonautFlow` (`ODE.variational_nonautFlow_spec`), and
   `ODE.IsGlobalCaratheodoryField.hasFDerivAt_nonautFlow`.

## Main declarations

* `ODE.IsLocalCaratheodoryField`, `ODE.isLocalCaratheodoryField_def`,
  `ODE.isLocalCaratheodoryField_iff`, `ODE.IsLocalCaratheodoryField.lintegral_eLip_lt_top`,
  `ODE.IsLocalCaratheodoryField.of_lintegral_eLip`,
  `ODE.IsLocalCaratheodoryField.isGlobalCaratheodoryField_clamp`.
* `ODE.caraLocal_eqOn`, `ODE.caraLocal_eqOn_Ico`, `ODE.caraExistenceSet`,
  `ODE.caraRightTime`, `ODE.caraRightTime_mem_Ioc`, `ODE.caraMaxSol`, `ODE.caraMaxSol_init`,
  `ODE.continuousOn_caraMaxSol`, `ODE.caraMaxSol_eq_integral`,
  `ODE.absolutelyContinuousOnInterval_caraMaxSol`, `ODE.ae_hasDerivAt_caraMaxSol`,
  `ODE.eqOn_caraMaxSol_of_integral`, `ODE.caraMaxSol_extends_of_bounded`,
  `ODE.caraMaxSol_extends_of_lintegral_lt_top`, `ODE.caraMaxSol_escape_of_lt`,
  `ODE.caraMaxSol_dichotomy`.
* `ODE.variational_nonautFlow_spec`,
  `ODE.IsGlobalCaratheodoryField.hasFDerivAt_nonautFlow`.

## References

* Nicholas Karris, Evangelos A. Nikitopoulos, Ioannis G. Kevrekidis, Seungjoon Lee, Alexander
  Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
  Systems*, arXiv:2408.01857 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace ODE

/-! ### 1. Local Carathéodory Vector Fields & `edist` Lipschitz Bridge -/

section LocalCaratheodoryDef

/-- A vector field `v : ℝ → E → E` on a normed Borel space is a **local Carathéodory field** on
`[a, b]` if `(t, x) ↦ v t x` is jointly measurable and for every compact `B : Set E`,
`∫⁻ t in Ioo a b, ⨆ x ∈ B, ‖v t x‖ₑ < ∞` and there exists `L_B ∈ L¹([a, b])` such that
`‖v t x - v t y‖ ≤ L_B t * ‖x - y‖` for all `x, y ∈ B` and a.e. `t ∈ (a, b)`. -/
def IsLocalCaratheodoryField {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (v : ℝ → E → E) (a b : ℝ) : Prop :=
  Measurable (uncurry v) ∧
  ∀ B : Set E, IsCompact B →
    (∫⁻ t in Ioo a b, ⨆ x ∈ B, ‖v t x‖ₑ) < ∞ ∧
    ∃ L : ℝ → ℝ, IntegrableOn L (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x ∈ B, ∀ y ∈ B, ‖v t x - v t y‖ ≤ L t * ‖x - y‖

/-- Definitional unfolding of `ODE.IsLocalCaratheodoryField`. -/
theorem isLocalCaratheodoryField_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (v : ℝ → E → E) (a b : ℝ) :
    IsLocalCaratheodoryField v a b =
      (Measurable (uncurry v) ∧
      ∀ B : Set E, IsCompact B →
        (∫⁻ t in Ioo a b, ⨆ x ∈ B, ‖v t x‖ₑ) < ∞ ∧
        ∃ L : ℝ → ℝ, IntegrableOn L (Icc a b) ∧
          ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x ∈ B, ∀ y ∈ B, ‖v t x - v t y‖ ≤ L t * ‖x - y‖) := by
  unfold IsLocalCaratheodoryField; rfl

/-- Characterization of `ODE.IsLocalCaratheodoryField`. -/
@[simp, grind =]
theorem isLocalCaratheodoryField_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (v : ℝ → E → E) (a b : ℝ) :
    IsLocalCaratheodoryField v a b ↔
      Measurable (uncurry v) ∧
      ∀ B : Set E, IsCompact B →
        (∫⁻ t in Ioo a b, ⨆ x ∈ B, ‖v t x‖ₑ) < ∞ ∧
        ∃ L : ℝ → ℝ, IntegrableOn L (Icc a b) ∧
          ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x ∈ B, ∀ y ∈ B, ‖v t x - v t y‖ ≤ L t * ‖x - y‖ :=
  Iff.rfl

end LocalCaratheodoryDef

namespace IsLocalCaratheodoryField

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

theorem measurable {v : ℝ → E → E} {a b : ℝ} (hv : IsLocalCaratheodoryField v a b) :
    Measurable (uncurry v) := hv.1

theorem lintegral_sup_enorm_lt_top {v : ℝ → E → E} {a b : ℝ}
    (hv : IsLocalCaratheodoryField v a b) {B : Set E} (hB : IsCompact B) :
    (∫⁻ t in Ioo a b, ⨆ x ∈ B, ‖v t x‖ₑ) < ∞ := (hv.2 B hB).1

theorem exists_ae_lipschitzOn {v : ℝ → E → E} {a b : ℝ}
    (hv : IsLocalCaratheodoryField v a b) {B : Set E} (hB : IsCompact B) :
    ∃ L : ℝ → ℝ, IntegrableOn L (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x ∈ B, ∀ y ∈ B, ‖v t x - v t y‖ ≤ L t * ‖x - y‖ :=
  (hv.2 B hB).2

/-- Bridge from `ODE.IsLocalCaratheodoryField` to integrability of the `ℝ≥0∞`-valued
Lipschitz quotient `⨆ x ∈ B, ⨆ y ∈ B, edist (v t x) (v t y) / edist x y` on `(a, b)`. -/
theorem lintegral_eLip_lt_top {v : ℝ → E → E} {a b : ℝ}
    (hv : IsLocalCaratheodoryField v a b) {B : Set E} (hB : IsCompact B) :
    (∫⁻ t in Ioo a b, ⨆ x ∈ B, ⨆ y ∈ B, edist (v t x) (v t y) / edist x y) < ∞ := by
  obtain ⟨L, hL, hLip⟩ := hv.exists_ae_lipschitzOn hB
  have hL_nn : ∫⁻ t in Ioo a b, ENNReal.ofReal ‖L t‖ < ∞ := by
    refine (lintegral_mono fun t ↦ (Real.eNorm_of_nonneg (norm_nonneg (L t))).ge).trans_lt ?_
    exact (hL.mono_set Ioo_subset_Icc_self).norm.hasFiniteIntegral
  refine (lintegral_mono_ae ?_).trans_lt hL_nn
  filter_upwards [hLip] with t ht
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hne0 : edist x y ≠ 0 := mt edist_eq_zero.mp hxy
    have hnetop : edist x y ≠ ⊤ := edist_ne_top x y
    rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop), edist_dist, edist_dist,
      dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      ((ht x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))

/-- Construct `ODE.IsLocalCaratheodoryField` from joint measurability, integrable `sup ‖v t x‖ₑ`,
integrable `ℝ≥0∞`-valued Lipschitz quotient on compact sets `B`, and `AEMeasurable` of that
quotient. -/
theorem of_lintegral_eLip_aemeasurable {v : ℝ → E → E} {a b : ℝ}
    (hm : Measurable (uncurry v))
    (hsup : ∀ B : Set E, IsCompact B → (∫⁻ t in Ioo a b, ⨆ x ∈ B, ‖v t x‖ₑ) < ∞)
    (hlip : ∀ B : Set E, IsCompact B →
      (∫⁻ t in Ioo a b, ⨆ x ∈ B, ⨆ y ∈ B, edist (v t x) (v t y) / edist x y) < ∞)
    (hlip_am : ∀ B : Set E, IsCompact B →
      AEMeasurable (fun t ↦ ⨆ x ∈ B, ⨆ y ∈ B, edist (v t x) (v t y) / edist x y)
        (volume.restrict (Ioo a b))) :
    IsLocalCaratheodoryField v a b := by
  refine ⟨hm, fun B hB ↦ ⟨hsup B hB, ?_⟩⟩
  let g : ℝ → ℝ≥0∞ := fun t ↦ ⨆ x ∈ B, ⨆ y ∈ B, edist (v t x) (v t y) / edist x y
  have hg_lt : ∫⁻ t in Ioo a b, g t < ∞ := hlip B hB
  have hg_am := hlip_am B hB
  have hg_ae_lt : ∀ᵐ t ∂volume.restrict (Ioo a b), g t < ∞ := ae_lt_top' hg_am hg_lt.ne
  have hg_int : IntegrableOn (fun t ↦ (g t).toReal) (Icc a b) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Icc.symm).mpr
      (integrable_toReal_of_lintegral_ne_top hg_am hg_lt.ne)
  refine ⟨fun t ↦ (g t).toReal, hg_int, ?_⟩
  filter_upwards [hg_ae_lt] with t ht_fin x hx y hy
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hq : edist (v t x) (v t y) / edist x y ≤ g t :=
      le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
    have hq_mul : edist (v t x) (v t y) ≤ ENNReal.ofReal (g t).toReal * edist x y := by
      rw [ENNReal.ofReal_toReal ht_fin.ne]
      exact (ENNReal.div_le_iff_le_mul (Or.inl (mt edist_eq_zero.mp hxy))
        (Or.inl (edist_ne_top x y))).mp hq
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hq_mul
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mp
      hq_mul

/-- Construct `ODE.IsLocalCaratheodoryField` from joint measurability, integrable `sup ‖v t x‖ₑ`,
integrable `ℝ≥0∞`-valued Lipschitz quotient on compact sets `B`, and a.e. continuity on `B`. -/
theorem of_lintegral_eLip [BorelSpace E] [SecondCountableTopology E] {v : ℝ → E → E} {a b : ℝ}
    (hm : Measurable (uncurry v))
    (hsup : ∀ B : Set E, IsCompact B → (∫⁻ t in Ioo a b, ⨆ x ∈ B, ‖v t x‖ₑ) < ∞)
    (hlip : ∀ B : Set E, IsCompact B →
      (∫⁻ t in Ioo a b, ⨆ x ∈ B, ⨆ y ∈ B, edist (v t x) (v t y) / edist x y) < ∞)
    (hcont : ∀ B : Set E, IsCompact B →
      ∀ᵐ t ∂volume.restrict (Ioo a b), ContinuousOn (v t) B) :
    IsLocalCaratheodoryField v a b := by
  refine of_lintegral_eLip_aemeasurable hm hsup hlip fun B hB ↦ ?_
  obtain ⟨D, hD_cnt, hD_sub, hB_cl⟩ := TopologicalSpace.exists_countable_dense_subset B
  let rhs : ℝ → ℝ≥0∞ := fun t ↦ ⨆ x ∈ D, ⨆ y ∈ D, edist (v t x) (v t y) / edist x y
  have hrhs_meas : Measurable rhs := by
    refine Measurable.biSup D hD_cnt fun x _ ↦ Measurable.biSup D hD_cnt fun y _ ↦ ?_
    have hvx : Measurable fun t ↦ v t x := hm.comp (measurable_id.prodMk measurable_const)
    have hvy : Measurable fun t ↦ v t y := hm.comp (measurable_id.prodMk measurable_const)
    exact (hvx.edist hvy).div_const (edist x y)
  refine hrhs_meas.aemeasurable.congr ?_
  filter_upwards [hcont B hB] with t ht_cont
  dsimp only [rhs]
  refine le_antisymm
    (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
      le_iSup₂_of_le x (hD_sub hx) (le_iSup₂_of_le y (hD_sub hy) le_rfl))
    (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hne : (𝓝[D] x ×ˢ 𝓝[D] y).NeBot :=
      (mem_closure_iff_nhdsWithin_neBot.mp (hB_cl hx)).prod
        (mem_closure_iff_nhdsWithin_neBot.mp (hB_cl hy))
    have hlim_px : Tendsto (fun p : E × E ↦ p.1) (𝓝[D] x ×ˢ 𝓝[D] y) (𝓝 x) :=
      tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
    have hlim_py : Tendsto (fun p : E × E ↦ p.2) (𝓝[D] x ×ˢ 𝓝[D] y) (𝓝 y) :=
      tendsto_snd.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
    have hlim_x : Tendsto (fun p : E × E ↦ v t p.1) (𝓝[D] x ×ˢ 𝓝[D] y) (𝓝 (v t x)) :=
      (ht_cont x hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_px
          (Filter.eventually_of_mem (prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin)
            fun p hp ↦ hD_sub hp.1))
    have hlim_y : Tendsto (fun p : E × E ↦ v t p.2) (𝓝[D] x ×ˢ 𝓝[D] y) (𝓝 (v t y)) :=
      (ht_cont y hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_py
          (Filter.eventually_of_mem (prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin)
            fun p hp ↦ hD_sub hp.2))
    have hlim_q : Tendsto (fun p : E × E ↦ edist (v t p.1) (v t p.2) / edist p.1 p.2)
        (𝓝[D] x ×ˢ 𝓝[D] y) (𝓝 (edist (v t x) (v t y) / edist x y)) :=
      ENNReal.Tendsto.div (hlim_x.edist hlim_y) (Or.inr (mt edist_eq_zero.mp hxy))
        (hlim_px.edist hlim_py) (Or.inr (edist_ne_top (v t x) (v t y)))
    refine le_of_tendsto hlim_q ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    exact le_iSup₂_of_le p.1 hp.1 (le_iSup₂_of_le p.2 hp.2 le_rfl)

/-- Restriction of a local Carathéodory field to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem mono {v : ℝ → E → E} {a b c d : ℝ} (hv : IsLocalCaratheodoryField v a b)
    (hsub : Icc c d ⊆ Icc a b) : IsLocalCaratheodoryField v c d := by
  refine ⟨hv.measurable, fun B hB ↦ ?_⟩
  have hsub' : Ioo c d ⊆ Ioo a b := fun t ht ↦ by
    rcases lt_or_ge c d with hcd | hdc
    · exact ⟨(hsub ⟨le_rfl, hcd.le⟩).1.trans_lt ht.1, ht.2.trans_le (hsub ⟨hcd.le, le_rfl⟩).2⟩
    · exact False.elim (not_lt_of_ge hdc (ht.1.trans ht.2))
  obtain ⟨L, hL, hLip⟩ := hv.exists_ae_lipschitzOn hB
  exact ⟨(lintegral_mono_set hsub').trans_lt (hv.lintegral_sup_enorm_lt_top hB),
    L, hL.mono_set hsub, ae_restrict_of_ae_restrict_of_subset hsub' hLip⟩

/-- Composing a local Carathéodory field with `TauCeti.radialRetraction R` produces a global
Carathéodory field on `[a, b]`. -/
theorem isGlobalCaratheodoryField_clamp [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
    {v : ℝ → E → E} {a b R : ℝ} (hv : IsLocalCaratheodoryField v a b) (hR : 0 ≤ R) :
    IsGlobalCaratheodoryField (fun t x ↦ v t (TauCeti.radialRetraction R x)) a b := by
  have hB : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨L_B, hL_B, hLip_B⟩ := hv.exists_ae_lipschitzOn hB
  have hv0_meas : Measurable fun t ↦ v t 0 :=
    hv.measurable.comp (measurable_id.prodMk measurable_const)
  have hv0_fin : ∫⁻ t in Ioo a b, ‖v t 0‖ₑ < ∞ :=
    (lintegral_mono fun _ ↦ le_iSup₂_of_le (0 : E) (mem_closedBall_self hR) le_rfl).trans_lt
      (hv.lintegral_sup_enorm_lt_top hB)
  have hv0_int : IntegrableOn (fun t ↦ v t 0) (Icc a b) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Icc.symm).mpr ⟨hv0_meas.aestronglyMeasurable, hv0_fin⟩
  let L : ℝ → ℝ := fun t ↦ 2 * ‖L_B t‖
  let M : ℝ → ℝ := fun t ↦ ‖v t 0‖ + ‖L_B t‖ * R
  refine IsGlobalCaratheodoryField.of_ae
    (fun _ ↦ (hv.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (hv0_int.norm.add (hL_B.norm.mul_const R)) (hL_B.norm.const_mul 2) ?_ ?_
  · filter_upwards [hLip_B] with t ht x
    have hcx : TauCeti.radialRetraction R x ∈ closedBall (0 : E) R :=
      TauCeti.radialRetraction_mem_closedBall hR x
    have hnx : ‖TauCeti.radialRetraction R x‖ ≤ R := mem_closedBall_zero_iff.mp hcx
    calc ‖v t (TauCeti.radialRetraction R x)‖
      _ ≤ ‖v t (TauCeti.radialRetraction R x) - v t 0‖ + ‖v t 0‖ := norm_le_norm_sub_add _ _
      _ ≤ L_B t * ‖TauCeti.radialRetraction R x - 0‖ + ‖v t 0‖ := by
          gcongr; exact ht _ hcx _ (mem_closedBall_self hR)
      _ ≤ ‖L_B t‖ * R + ‖v t 0‖ := by
          rw [sub_zero]
          exact add_le_add
            (mul_le_mul (le_abs_self _) hnx (norm_nonneg _) (norm_nonneg _)) le_rfl
      _ = M t := add_comm _ _
  · filter_upwards [hLip_B] with t ht x y
    have hcx : TauCeti.radialRetraction R x ∈ closedBall (0 : E) R :=
      TauCeti.radialRetraction_mem_closedBall hR x
    have hcy : TauCeti.radialRetraction R y ∈ closedBall (0 : E) R :=
      TauCeti.radialRetraction_mem_closedBall hR y
    have hlip_c : ‖TauCeti.radialRetraction R x - TauCeti.radialRetraction R y‖ ≤ 2 * ‖x - y‖ := by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using
        (TauCeti.lipschitzWith_radialRetraction hR).dist_le_mul x y
    calc ‖v t (TauCeti.radialRetraction R x) - v t (TauCeti.radialRetraction R y)‖
      _ ≤ L_B t * ‖TauCeti.radialRetraction R x - TauCeti.radialRetraction R y‖ := ht _ hcx _ hcy
      _ ≤ ‖L_B t‖ * (2 * ‖x - y‖) :=
          mul_le_mul (le_abs_self _) hlip_c (norm_nonneg _) (norm_nonneg _)
      _ = L t * ‖x - y‖ := by simp only [L]; ring

end Bridge

end IsLocalCaratheodoryField

/-! ### 2. Local Uniqueness, Maximal Forward Interval, and Escape Dichotomy -/

section LocalMaximalDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Set of right endpoints `T ∈ [t₀, b]` admitting a continuous Carathéodory solution of `v` on
`[t₀, T]` starting at `x₀` at time `t₀`. -/
def caraExistenceSet (v : ℝ → E → E) (_a b t₀ : ℝ) (x₀ : E) : Set ℝ :=
  {T ∈ Icc t₀ b | ∃ γ : ℝ → E, ContinuousOn γ (Icc t₀ T) ∧
    ∀ t ∈ Icc t₀ T, γ t = x₀ + ∫ s in t₀..t, v s (γ s)}

/-- Definitional unfolding of `ODE.caraExistenceSet`. -/
theorem caraExistenceSet_def (v : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) :
    caraExistenceSet v a b t₀ x₀ =
      {T ∈ Icc t₀ b | ∃ γ : ℝ → E, ContinuousOn γ (Icc t₀ T) ∧
        ∀ t ∈ Icc t₀ T, γ t = x₀ + ∫ s in t₀..t, v s (γ s)} := by
  unfold caraExistenceSet; rfl

@[simp, grind =]
theorem mem_caraExistenceSet_iff {v : ℝ → E → E} {a b t₀ T : ℝ} {x₀ : E} :
    T ∈ caraExistenceSet v a b t₀ x₀ ↔
      T ∈ Icc t₀ b ∧ ∃ γ : ℝ → E, ContinuousOn γ (Icc t₀ T) ∧
        ∀ t ∈ Icc t₀ T, γ t = x₀ + ∫ s in t₀..t, v s (γ s) := Iff.rfl

/-- Maximal forward existence time `sup (caraExistenceSet v a b t₀ x₀)` on `[t₀, b]`. -/
noncomputable def caraRightTime (v : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) : ℝ :=
  sSup (caraExistenceSet v a b t₀ x₀)

/-- Definitional unfolding of `ODE.caraRightTime`. -/
theorem caraRightTime_def (v : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) :
    caraRightTime v a b t₀ x₀ = sSup (caraExistenceSet v a b t₀ x₀) := by
  unfold caraRightTime; rfl

/-- Maximal forward Carathéodory solution `ODE.caraMaxSol v a b t₀ x₀` defined on
`Ico t₀ (caraRightTime v a b t₀ x₀)`. -/
noncomputable def caraMaxSol (v : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) (t : ℝ) : E :=
  @dite _ (∃ T ∈ caraExistenceSet v a b t₀ x₀, t < T) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (mem_caraExistenceSet_iff.mp (Classical.choose_spec h).1).2 t)
    (fun _ ↦ x₀)

/-- Definitional unfolding of `ODE.caraMaxSol`. -/
theorem caraMaxSol_def (v : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) (t : ℝ) :
    caraMaxSol v a b t₀ x₀ t =
      @dite _ (∃ T ∈ caraExistenceSet v a b t₀ x₀, t < T) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (mem_caraExistenceSet_iff.mp (Classical.choose_spec h).1).2 t)
        (fun _ ↦ x₀) := by
  unfold caraMaxSol; rfl

/-- Initial condition for `ODE.caraMaxSol`. -/
@[simp, grind =]
theorem caraMaxSol_init (v : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) :
    caraMaxSol v a b t₀ x₀ t₀ = x₀ := by
  rw [caraMaxSol_def]
  by_cases h : ∃ T ∈ caraExistenceSet v a b t₀ x₀, t₀ < T
  · rw [dite_eq_left h]
    have hT := mem_caraExistenceSet_iff.mp (Classical.choose_spec h).1
    have hspec := (Classical.choose_spec hT.2).2 t₀ ⟨le_rfl, hT.1.1⟩
    simpa only [intervalIntegral.integral_same, add_zero] using hspec
  · rw [dite_eq_right h]

end LocalMaximalDefs

section LocalMaximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private lemma integrableOn_local_comp {v : ℝ → E → E} {a b c d : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (hsub : Icc c d ⊆ Icc a b) {γ : ℝ → E}
    (hγ : ContinuousOn γ (Icc c d)) :
    IntegrableOn (fun s ↦ v s (γ s)) (Icc c d) := by
  rcases lt_or_ge d c with hdc | hcd
  · simp [IntegrableOn, Icc_eq_empty (not_le_of_gt hdc)]
  obtain ⟨R, hR_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  let R' := max R 0
  have hc : IsGlobalCaratheodoryField (fun t x ↦ v t (TauCeti.radialRetraction R' x)) c d :=
    (hv.isGlobalCaratheodoryField_clamp (le_max_right R 0)).mono hsub
  refine (hc.integrableOn_comp hcd hγ).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
  change v s (TauCeti.radialRetraction R' (γ s)) = v s (γ s)
  rw [TauCeti.radialRetraction_of_norm_le ((hR_bd s hs).trans (le_max_left _ _))]

/-- **Local Carathéodory uniqueness on closed subintervals `[c, d] ⊆ [a, b]`.** -/
theorem caraLocal_eqOn {v : ℝ → E → E} {a b c d t₀ : ℝ} (hv : IsLocalCaratheodoryField v a b)
    (hsub : Icc c d ⊆ Icc a b) (ht₀ : t₀ ∈ Icc c d) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ContinuousOn γ₁ (Icc c d)) (hγ₂ : ContinuousOn γ₂ (Icc c d))
    (h₁ : ∀ t ∈ Icc c d, γ₁ t = γ₁ t₀ + ∫ s in t₀..t, v s (γ₁ s))
    (h₂ : ∀ t ∈ Icc c d, γ₂ t = γ₂ t₀ + ∫ s in t₀..t, v s (γ₂ s))
    (hinit : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Icc c d) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ₁
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ₂
  let R := max (max R₁ R₂) 0
  obtain ⟨L_B, hL_B, hLip_B⟩ := (hv.mono hsub).exists_ae_lipschitzOn (isCompact_closedBall 0 R)
  refine eqOn_of_integral_of_ae_lipschitz ht₀ hγ₁ hγ₂
    (integrableOn_local_comp hv hsub hγ₁) (integrableOn_local_comp hv hsub hγ₂)
    hL_B.norm (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h₁ h₂ hinit
  have hLip_icc : ∀ᵐ s ∂volume.restrict (Icc c d),
      ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
        ‖v s x - v s y‖ ≤ L_B s * ‖x - y‖ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [hLip_icc, ae_restrict_mem measurableSet_Icc] with s hs hsm
  have h1m : γ₁ s ∈ closedBall (0 : E) R :=
    mem_closedBall_zero_iff.mpr ((hR₁ s hsm).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have h2m : γ₂ s ∈ closedBall (0 : E) R :=
    mem_closedBall_zero_iff.mpr ((hR₂ s hsm).trans ((le_max_right _ _).trans (le_max_left _ _)))
  exact (hs _ h1m _ h2m).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

/-- **Local Carathéodory uniqueness on half-open intervals `[t₀, T) ⊆ [a, b]`.** -/
theorem caraLocal_eqOn_Ico {v : ℝ → E → E} {a b t₀ T : ℝ} (hv : IsLocalCaratheodoryField v a b)
    (hsub : Ico t₀ T ⊆ Icc a b) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ContinuousOn γ₁ (Ico t₀ T)) (hγ₂ : ContinuousOn γ₂ (Ico t₀ T))
    (h₁ : ∀ t ∈ Ico t₀ T, γ₁ t = γ₁ t₀ + ∫ s in t₀..t, v s (γ₁ s))
    (h₂ : ∀ t ∈ Ico t₀ T, γ₂ t = γ₂ t₀ + ∫ s in t₀..t, v s (γ₂ s))
    (hinit : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Ico t₀ T) := fun t ht ↦
  let hsub_t : Icc t₀ t ⊆ Ico t₀ T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  caraLocal_eqOn hv (hsub_t.trans hsub) ⟨le_rfl, ht.1⟩ (hγ₁.mono hsub_t) (hγ₂.mono hsub_t)
    (fun s hs ↦ h₁ s (hsub_t hs)) (fun s hs ↦ h₂ s (hsub_t hs)) hinit ⟨ht.1, le_rfl⟩

private lemma exists_local_extension {v : ℝ → E → E} {a b t₁ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₁ : t₁ ∈ Ico a b) (x₁ : E) :
    ∃ T ∈ Ioc t₁ b, ∃ γ : ℝ → E, ContinuousOn γ (Icc t₁ T) ∧
      ∀ t ∈ Icc t₁ T, γ t = x₁ + ∫ s in t₁..t, v s (γ s) := by
  let R : ℝ := ‖x₁‖ + 1
  have hR : 0 < R := by positivity
  let vc : ℝ → E → E := fun t x ↦ v t (TauCeti.radialRetraction R x)
  have hcl : IsGlobalCaratheodoryField vc a b :=
    hv.isGlobalCaratheodoryField_clamp hR.le
  let γ := nonautFlow vc a b t₁ x₁
  have ht₁_Icc : t₁ ∈ Icc a b := Ico_subset_Icc_self ht₁
  have hγ_cont : ContinuousOn γ (Icc a b) := hcl.continuousOn_nonautFlow ht₁_Icc x₁
  have hγ_init : γ t₁ = x₁ := nonautFlow_init vc ht₁_Icc x₁
  have hball_mem : ball (0 : E) R ∈ 𝓝 (γ t₁) := by
    rw [hγ_init]; exact isOpen_ball.mem_nhds (by simp [R])
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hγ_cont t₁ ht₁_Icc).tendsto hball_mem)
  let T : ℝ := min b (t₁ + δ / 2)
  have hT_gt : t₁ < T := lt_min ht₁.2 (by linarith)
  have hT_le : T ≤ b := min_le_left _ _
  refine ⟨T, ⟨hT_gt, hT_le⟩, γ, hγ_cont.mono (Icc_subset_Icc ht₁.1 hT_le), fun t ht ↦ ?_⟩
  dsimp only [γ]
  rw [hcl.nonautFlow_eq_integral ht₁_Icc x₁ t (Icc_subset_Icc ht₁.1 hT_le ht)]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hs_dist : dist s t₁ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2, ht.2, min_le_right b (t₁ + δ / 2)]
  have hs_ball : γ s ∈ ball (0 : E) R :=
    hδ_ball ⟨hs_dist, Icc_subset_Icc ht₁.1 hT_le ⟨hs.1, hs.2.trans ht.2⟩⟩
  dsimp only [γ, vc] at hs_ball ⊢
  rw [TauCeti.radialRetraction_of_norm_le (mem_ball_zero_iff.mp hs_ball).le]

private lemma caraExistenceSet_glue {v : ℝ → E → E} {a b t₀ T₁ T₂ : ℝ} {x₀ : E}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : a ≤ t₀) (ht₀T₁ : t₀ ≤ T₁)
    (hT₁₂ : T₁ ≤ T₂) (hT₂b : T₂ ≤ b) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ContinuousOn γ₁ (Icc t₀ T₁)) (hγ₂ : ContinuousOn γ₂ (Icc T₁ T₂))
    (hγ₁_int : ∀ t ∈ Icc t₀ T₁, γ₁ t = x₀ + ∫ s in t₀..t, v s (γ₁ s))
    (hγ₂_int : ∀ t ∈ Icc T₁ T₂, γ₂ t = γ₁ T₁ + ∫ s in T₁..t, v s (γ₂ s)) :
    T₂ ∈ caraExistenceSet v a b t₀ x₀ := by
  let γ : ℝ → E := fun t ↦ if t ≤ T₁ then γ₁ t else γ₂ t
  have hγ_junc : γ₁ T₁ = γ₂ T₁ := by
    simpa only [intervalIntegral.integral_same, add_zero] using (hγ₂_int T₁ ⟨le_rfl, hT₁₂⟩).symm
  have hγ_eq₁ : EqOn γ γ₁ (Icc t₀ T₁) := fun t ht ↦ by
    dsimp only [γ]; split_ifs with h
    · rfl
    · exact absurd ht.2 h
  have hγ_eq₂ : EqOn γ γ₂ (Icc T₁ T₂) := fun t ht ↦ by
    dsimp only [γ]; split_ifs with h
    · rw [le_antisymm h ht.1, hγ_junc]
    · rfl
  have hγ_cont : ContinuousOn γ (Icc t₀ T₂) := by
    have h1 := (hγ₁.congr fun t ht ↦ hγ_eq₁ ht).union_of_isClosed
      (hγ₂.congr fun t ht ↦ hγ_eq₂ ht) isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc ht₀T₁ hT₁₂] at h1
  refine ⟨⟨ht₀T₁.trans hT₁₂, hT₂b⟩, γ, hγ_cont, fun t ht ↦ ?_⟩
  rcases le_total t T₁ with ht1 | ht1
  · rw [hγ_eq₁ ⟨ht.1, ht1⟩, hγ₁_int t ⟨ht.1, ht1⟩]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; rw [hγ_eq₁ ⟨hs.1, hs.2.trans ht1⟩]
  · have hi_all := integrableOn_local_comp hv (Icc_subset_Icc ht₀ hT₂b) hγ_cont
    have hi1 : IntervalIntegrable (fun s ↦ v s (γ s)) volume t₀ T₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T₁).mpr
        (hi_all.mono_set (Icc_subset_Icc_right hT₁₂))
    have hi2 : IntervalIntegrable (fun s ↦ v s (γ s)) volume T₁ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht1).mpr
        (hi_all.mono_set (Icc_subset_Icc ht₀T₁ ht.2))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsub₁ : (∫ s in t₀..T₁, v s (γ s)) = ∫ s in t₀..T₁, v s (γ₁ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht₀T₁] at hs; rw [hγ_eq₁ hs]
    have hsub₂ : (∫ s in T₁..t, v s (γ s)) = ∫ s in T₁..t, v s (γ₂ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht1] at hs; rw [hγ_eq₂ ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hγ_eq₂ ⟨ht1, ht.2⟩, hγ₂_int t ⟨ht1, ht.2⟩, hγ₁_int T₁ ⟨ht₀T₁, le_rfl⟩, ← hsub₁, ← hsub₂,
      add_assoc, hadj]

/-- When `t₀ ∈ [a, b)` and `v` is a local Carathéodory field on `[a, b]`, the maximal forward
existence time satisfies `t₀ < caraRightTime v a b t₀ x₀ ≤ b`. -/
theorem caraRightTime_mem_Ioc {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E) :
    caraRightTime v a b t₀ x₀ ∈ Ioc t₀ b := by
  obtain ⟨T₁, hT₁, γ, hγ_c, hγ_i⟩ := exists_local_extension hv ht₀ x₀
  have hT₁_mem : T₁ ∈ caraExistenceSet v a b t₀ x₀ := ⟨⟨hT₁.1.le, hT₁.2⟩, γ, hγ_c, hγ_i⟩
  have hbdd : BddAbove (caraExistenceSet v a b t₀ x₀) := ⟨b, fun _ hT ↦ hT.1.2⟩
  exact ⟨hT₁.1.trans_le (le_csSup hbdd hT₁_mem), csSup_le ⟨T₁, hT₁_mem⟩ fun _ hT ↦ hT.1.2⟩

private lemma caraExistenceSet_nonempty {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E) :
    (caraExistenceSet v a b t₀ x₀).Nonempty := by
  obtain ⟨T₁, hT₁, γ, hγ_c, hγ_i⟩ := exists_local_extension hv ht₀ x₀
  exact ⟨T₁, ⟨hT₁.1.le, hT₁.2⟩, γ, hγ_c, hγ_i⟩

private lemma caraMaxSol_eqOn_of_mem {v : ℝ → E → E} {a b t₀ T : ℝ} {x₀ : E}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : a ≤ t₀) (hTb : T ≤ b)
    {γ : ℝ → E} (hγ_cont : ContinuousOn γ (Icc t₀ T))
    (hγ_int : ∀ t ∈ Icc t₀ T, γ t = x₀ + ∫ s in t₀..t, v s (γ s)) :
    EqOn (caraMaxSol v a b t₀ x₀) γ (Ico t₀ T) := by
  intro t ht
  have hT_mem : T ∈ caraExistenceSet v a b t₀ x₀ := ⟨⟨ht.1.trans ht.2.le, hTb⟩, γ, hγ_cont, hγ_int⟩
  have hEx : ∃ T' ∈ caraExistenceSet v a b t₀ x₀, t < T' := ⟨T, hT_mem, ht.2⟩
  rw [caraMaxSol_def, dite_eq_left hEx]
  set T' := Classical.choose hEx
  have hT' := mem_caraExistenceSet_iff.mp (Classical.choose_spec hEx).1
  set γ' := Classical.choose hT'.2
  have hγ'_cont : ContinuousOn γ' (Icc t₀ T') := (Classical.choose_spec hT'.2).1
  have hγ'_int : ∀ r ∈ Icc t₀ T', γ' r = x₀ + ∫ s in t₀..r, v s (γ' s) :=
    (Classical.choose_spec hT'.2).2
  have hsub : Icc t₀ (min T T') ⊆ Icc t₀ T := Icc_subset_Icc_right (min_le_left _ _)
  have hsub' : Icc t₀ (min T T') ⊆ Icc t₀ T' := Icc_subset_Icc_right (min_le_right _ _)
  have hγ₀ : γ t₀ = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hγ_int t₀ ⟨le_rfl, hT_mem.1.1⟩
  have hγ'₀ : γ' t₀ = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hγ'_int t₀ ⟨le_rfl, hT'.1.1⟩
  exact (caraLocal_eqOn hv (Icc_subset_Icc ht₀ (min_le_left _ _ |>.trans hTb))
    ⟨le_rfl, le_min (ht.1.trans ht.2.le) (ht.1.trans (Classical.choose_spec hEx).2.le)⟩
    (hγ_cont.mono hsub) (hγ'_cont.mono hsub')
    (fun r hr ↦ by rw [hγ₀]; exact hγ_int r (hsub hr))
    (fun r hr ↦ by rw [hγ'₀]; exact hγ'_int r (hsub' hr)) (by rw [hγ₀, hγ'₀])
    ⟨ht.1, le_min ht.2.le (Classical.choose_spec hEx).2.le⟩).symm

/-- Continuity of `ODE.caraMaxSol v a b t₀ x₀` on `[t₀, caraRightTime v a b t₀ x₀)`. -/
theorem continuousOn_caraMaxSol {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E) :
    ContinuousOn (caraMaxSol v a b t₀ x₀) (Ico t₀ (caraRightTime v a b t₀ x₀)) := by
  intro t ht
  obtain ⟨T, hT, htT⟩ := exists_lt_of_lt_csSup (caraExistenceSet_nonempty hv ht₀ x₀) ht.2
  have hγ_c := (Classical.choose_spec hT.2).1
  have hγ_i := (Classical.choose_spec hT.2).2
  have heq := caraMaxSol_eqOn_of_mem hv ht₀.1 hT.1.2 hγ_c hγ_i
  have hmem : Ico t₀ T ∈ 𝓝[Ico t₀ (caraRightTime v a b t₀ x₀)] t :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htT)) fun _ hs ↦ ⟨hs.1.1, hs.2⟩
  have hmem_Icc : Icc t₀ T ∈ 𝓝[Ico t₀ (caraRightTime v a b t₀ x₀)] t :=
    mem_of_superset hmem Ico_subset_Icc_self
  exact ((hγ_c t ⟨ht.1, htT.le⟩).mono_of_mem_nhdsWithin hmem_Icc).congr_of_eventuallyEq
    (Filter.eventually_of_mem hmem fun _ hs ↦ heq hs) (heq ⟨ht.1, htT⟩)

/-- Integral equation satisfied by `ODE.caraMaxSol v a b t₀ x₀` on
`[t₀, caraRightTime v a b t₀ x₀)`. -/
theorem caraMaxSol_eq_integral {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E) :
    ∀ t ∈ Ico t₀ (caraRightTime v a b t₀ x₀),
      caraMaxSol v a b t₀ x₀ t = x₀ + ∫ s in t₀..t, v s (caraMaxSol v a b t₀ x₀ s) := by
  intro t ht
  obtain ⟨T, hT, htT⟩ := exists_lt_of_lt_csSup (caraExistenceSet_nonempty hv ht₀ x₀) ht.2
  have hγ_c := (Classical.choose_spec hT.2).1
  have hγ_i := (Classical.choose_spec hT.2).2
  have heq := caraMaxSol_eqOn_of_mem hv ht₀.1 hT.1.2 hγ_c hγ_i
  rw [heq ⟨ht.1, htT⟩, hγ_i t ⟨ht.1, htT.le⟩]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    rw [heq ⟨hs.1, hs.2.trans_lt htT⟩]

/-- Absolute continuity of `ODE.caraMaxSol` on `[t₀, t]` for every
`t ∈ [t₀, caraRightTime v a b t₀ x₀)`. -/
theorem absolutelyContinuousOnInterval_caraMaxSol {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E)
    {t : ℝ} (ht : t ∈ Ico t₀ (caraRightTime v a b t₀ x₀)) :
    AbsolutelyContinuousOnInterval (caraMaxSol v a b t₀ x₀) t₀ t := by
  have hsub : Icc t₀ t ⊆ Ico t₀ (caraRightTime v a b t₀ x₀) := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hc := (continuousOn_caraMaxSol hv ht₀ x₀).mono hsub
  have hi := integrableOn_local_comp hv
    (Icc_subset_Icc ht₀.1 (ht.2.le.trans (caraRightTime_mem_Ioc hv ht₀ x₀).2)) hc
  exact ((ac_ae_hasDerivAt_iff_eq_add_integral_mem ⟨le_rfl, ht.1⟩ hi).mpr fun s hs ↦ by
    rw [caraMaxSol_init]; exact caraMaxSol_eq_integral hv ht₀ x₀ s (hsub hs)).1

/-- Almost-everywhere differential equation satisfied by `ODE.caraMaxSol` on
`(t₀, caraRightTime v a b t₀ x₀)`. -/
theorem ae_hasDerivAt_caraMaxSol {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E) :
    ∀ᵐ t, t ∈ Ioo t₀ (caraRightTime v a b t₀ x₀) →
      HasDerivAt (caraMaxSol v a b t₀ x₀) (v t (caraMaxSol v a b t₀ x₀ t)) t := by
  let T_max := caraRightTime v a b t₀ x₀
  have hT_mem := caraRightTime_mem_Ioc hv ht₀ x₀
  have hne := caraExistenceSet_nonempty hv ht₀ x₀
  have hsub_seq : ∀ n : ℕ, ∃ T ∈ caraExistenceSet v a b t₀ x₀,
      T_max - (T_max - t₀) / ((n : ℝ) + 2) < T := fun n ↦
    exists_lt_of_lt_csSup hne (by
      have hpos : 0 < (T_max - t₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hT_mem.1) (by positivity)
      change T_max - (T_max - t₀) / ((n : ℝ) + 2) < T_max
      linarith)
  choose Tn hTn hTn_gt using hsub_seq
  have hderiv_n : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioo t₀ (Tn n) →
      HasDerivAt (caraMaxSol v a b t₀ x₀) (v t (caraMaxSol v a b t₀ x₀ t)) t := fun n ↦ by
    have hTn_icc : Tn n ∈ Icc t₀ b := (hTn n).1
    obtain ⟨γn, hγ_c, hγ_i⟩ := (hTn n).2
    have hi := integrableOn_local_comp hv (Icc_subset_Icc ht₀.1 hTn_icc.2) hγ_c
    have h0 : γn t₀ = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hγ_i t₀ ⟨le_rfl, hTn_icc.1⟩
    have hd := ((ac_ae_hasDerivAt_iff_eq_add_integral_mem ⟨le_rfl, hTn_icc.1⟩ hi).mpr
      fun s hs ↦ show γn s = γn t₀ + ∫ r in t₀..s, v r (γn r) by
        rw [h0]; exact hγ_i s hs).2
    have heq := caraMaxSol_eqOn_of_mem hv ht₀.1 hTn_icc.2 hγ_c hγ_i
    filter_upwards [hd] with t hdt ht
    have hev : caraMaxSol v a b t₀ x₀ =ᶠ[𝓝 t] γn :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ heq ⟨hs.1.le, hs.2⟩
    rw [heq ⟨ht.1.le, ht.2⟩]
    exact (hdt ht).congr_of_eventuallyEq hev
  rw [← ae_all_iff] at hderiv_n
  filter_upwards [hderiv_n] with t hdt ht
  obtain ⟨n, hn⟩ := exists_nat_gt ((T_max - t₀) / (T_max - t))
  have hlt_Tn : t < Tn n := by
    have hpos : 0 < T_max - t := sub_pos.mpr ht.2
    have h1 : (T_max - t₀) / ((n : ℝ) + 2) < T_max - t :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hpos).mp hn])
    linarith [hTn_gt n]
  exact hdt n ⟨ht.1, hlt_Tn⟩

/-- Uniqueness for `ODE.caraMaxSol` on any subinterval `[t₀, T) ⊆ [t₀, caraRightTime ...]`. -/
theorem eqOn_caraMaxSol_of_integral {v : ℝ → E → E} {a b t₀ T : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (hTb : T ≤ b)
    (x₀ : E) {γ : ℝ → E} (hγ_cont : ContinuousOn γ (Ico t₀ T))
    (hγ_int : ∀ t ∈ Ico t₀ T, γ t = x₀ + ∫ s in t₀..t, v s (γ s)) :
    T ≤ caraRightTime v a b t₀ x₀ ∧ EqOn γ (caraMaxSol v a b t₀ x₀) (Ico t₀ T) := by
  rcases le_or_gt T t₀ with hTt₀ | ht₀T
  · exact ⟨hTt₀.trans (caraRightTime_mem_Ioc hv ht₀ x₀).1.le, fun t ht ↦
      False.elim (not_lt_of_ge hTt₀ (ht.1.trans_lt ht.2))⟩
  have hbdd : BddAbove (caraExistenceSet v a b t₀ x₀) := ⟨b, fun _ hS ↦ hS.1.2⟩
  have hsub_le : ∀ r ∈ Ico t₀ T, r ≤ caraRightTime v a b t₀ x₀ := fun r hr ↦ by
    refine le_csSup hbdd ⟨⟨hr.1, hr.2.le.trans hTb⟩, γ,
      hγ_cont.mono (fun s hs ↦ ⟨hs.1, hs.2.trans_lt hr.2⟩),
      fun s hs ↦ hγ_int s ⟨hs.1, hs.2.trans_lt hr.2⟩⟩
  have hT_le : T ≤ caraRightTime v a b t₀ x₀ := by
    by_contra hlt
    rw [not_le] at hlt
    let m := max t₀ ((caraRightTime v a b t₀ x₀ + T) / 2)
    have hm_mem : m ∈ Ico t₀ T := ⟨le_max_left _ _, max_lt ht₀T (by linarith)⟩
    have hm_gt : caraRightTime v a b t₀ x₀ < m :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact absurd (hsub_le m hm_mem) (not_le_of_gt hm_gt)
  refine ⟨hT_le, ?_⟩
  exact caraLocal_eqOn_Ico hv (fun _ ht ↦ ⟨ht₀.1.trans ht.1, ht.2.le.trans hTb⟩) hγ_cont
    ((continuousOn_caraMaxSol hv ht₀ x₀).mono (Ico_subset_Ico_right hT_le))
    (fun t ht ↦ by
      have h0 := hγ_int t₀ ⟨le_rfl, ht₀T⟩
      simp only [intervalIntegral.integral_same, add_zero] at h0
      rw [h0]; exact hγ_int t ht)
    (fun t ht ↦ by
      rw [caraMaxSol_init]
      exact caraMaxSol_eq_integral hv ht₀ x₀ t ⟨ht.1, ht.2.trans_le hT_le⟩)
    (by
      have h0 := hγ_int t₀ ⟨le_rfl, ht₀T⟩
      simp only [intervalIntegral.integral_same, add_zero] at h0
      rw [h0, caraMaxSol_init])

/-- If `caraMaxSol v a b t₀ x₀` remains bounded in norm on `[t₀, caraRightTime v a b t₀ x₀)`,
then it extends continuously to `[t₀, b]` and `caraRightTime v a b t₀ x₀ = b`. -/
theorem caraMaxSol_extends_of_bounded {v : ℝ → E → E} {a b t₀ R : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E) (hR : 0 ≤ R)
    (hbd : ∀ t ∈ Ico t₀ (caraRightTime v a b t₀ x₀), ‖caraMaxSol v a b t₀ x₀ t‖ ≤ R) :
    caraRightTime v a b t₀ x₀ = b ∧
      ∃ γ : ℝ → E, ContinuousOn γ (Icc t₀ b) ∧ EqOn γ (caraMaxSol v a b t₀ x₀) (Ico t₀ b) ∧
        ∀ t ∈ Icc t₀ b, γ t = x₀ + ∫ s in t₀..t, v s (γ s) := by
  let T_max := caraRightTime v a b t₀ x₀
  have hT_mem := caraRightTime_mem_Ioc hv ht₀ x₀
  let vc := fun t x ↦ v t (TauCeti.radialRetraction R x)
  have hvc : IsGlobalCaratheodoryField vc a b := hv.isGlobalCaratheodoryField_clamp hR
  let γ := nonautFlow vc a b t₀ x₀
  have ht₀_Icc : t₀ ∈ Icc a b := Ico_subset_Icc_self ht₀
  have hγ_cont : ContinuousOn γ (Icc a b) := hvc.continuousOn_nonautFlow ht₀_Icc x₀
  have hγ_int : ∀ t ∈ Icc a b, γ t = x₀ + ∫ s in t₀..t, vc s (γ s) :=
    hvc.nonautFlow_eq_integral ht₀_Icc x₀
  have hγ_eq_max : EqOn γ (caraMaxSol v a b t₀ x₀) (Ico t₀ T_max) := by
    intro t ht
    have hsub_t : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ht₀.1 (ht.2.le.trans hT_mem.2)
    have hvc_t : IsGlobalCaratheodoryField vc t₀ t := hvc.mono hsub_t
    have hmax_c : ContinuousOn (caraMaxSol v a b t₀ x₀) (Icc t₀ t) :=
      (continuousOn_caraMaxSol hv ht₀ x₀).mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hmax_eq : EqOn (caraMaxSol v a b t₀ x₀) (nonautFlow vc t₀ t t₀ x₀) (Icc t₀ t) := by
      refine hvc_t.eqOn_nonautFlow_of_integral ⟨le_rfl, ht.1⟩ hmax_c (fun r hr ↦ ?_)
      have hr_ico : r ∈ Ico t₀ T_max := ⟨hr.1, hr.2.trans_lt ht.2⟩
      rw [caraMaxSol_eq_integral hv ht₀ x₀ r hr_ico]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      change v s (caraMaxSol v a b t₀ x₀ s) =
        v s (TauCeti.radialRetraction R (caraMaxSol v a b t₀ x₀ s))
      rw [TauCeti.radialRetraction_of_norm_le (hbd s ⟨hs.1, hs.2.trans_lt hr_ico.2⟩)]
    have hγ_res : EqOn γ (nonautFlow vc t₀ t t₀ x₀) (Icc t₀ t) :=
      hvc_t.eqOn_nonautFlow_of_integral ⟨le_rfl, ht.1⟩ (hγ_cont.mono hsub_t)
        fun r hr ↦ hγ_int r (hsub_t hr)
    exact (hγ_res ⟨ht.1, le_rfl⟩).trans (hmax_eq ⟨ht.1, le_rfl⟩).symm
  have hγ_bd : ∀ t ∈ Icc t₀ T_max, ‖γ t‖ ≤ R := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | ht_lt
    · have hT_Icc : T_max ∈ Icc a b := ⟨ht₀.1.trans hT_mem.1.le, hT_mem.2⟩
      have hlim : Tendsto (fun s ↦ ‖γ s‖) (𝓝[Ioo t₀ T_max] T_max) (𝓝 ‖γ T_max‖) :=
        ((hγ_cont T_max hT_Icc).mono_left (nhdsWithin_mono T_max fun s (hs : s ∈ Ioo t₀ T_max) ↦
          ⟨ht₀.1.trans hs.1.le, hs.2.le.trans hT_mem.2⟩)).norm
      have hne : (𝓝[Ioo t₀ T_max] T_max).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT_mem.1.ne]
        exact right_mem_Icc.mpr hT_mem.1.le
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hγ_eq_max ⟨hs.1.le, hs.2⟩]
      exact hbd s ⟨hs.1.le, hs.2⟩
    · rw [hγ_eq_max ⟨ht.1, ht_lt⟩]; exact hbd t ⟨ht.1, ht_lt⟩
  have hγ_sol_T : ∀ t ∈ Icc t₀ T_max, γ t = x₀ + ∫ s in t₀..t, v s (γ s) := fun t ht ↦ by
    rw [hγ_int t ⟨ht₀.1.trans ht.1, ht.2.trans hT_mem.2⟩]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    change v s (TauCeti.radialRetraction R (γ s)) = v s (γ s)
    rw [TauCeti.radialRetraction_of_norm_le (hγ_bd s ⟨hs.1, hs.2.trans ht.2⟩)]
  have hT_eq : T_max = b := by
    by_contra hne
    have hT_lt : T_max < b := lt_of_le_of_ne hT_mem.2 hne
    obtain ⟨T₂, hT₂, γ₂, hγ₂_c, hγ₂_i⟩ :=
      exists_local_extension hv ⟨ht₀.1.trans hT_mem.1.le, hT_lt⟩ (γ T_max)
    have hmem₂ : T₂ ∈ caraExistenceSet v a b t₀ x₀ :=
      caraExistenceSet_glue hv ht₀.1 hT_mem.1.le hT₂.1.le hT₂.2
        (hγ_cont.mono (Icc_subset_Icc ht₀.1 hT_mem.2)) hγ₂_c hγ_sol_T hγ₂_i
    have hbdd : BddAbove (caraExistenceSet v a b t₀ x₀) := ⟨b, fun _ hT ↦ hT.1.2⟩
    exact absurd (le_csSup hbdd hmem₂) (not_le_of_gt hT₂.1)
  have hγ_sol_b : ∀ t ∈ Icc t₀ b, γ t = x₀ + ∫ s in t₀..t, v s (γ s) := hT_eq ▸ hγ_sol_T
  refine ⟨hT_eq, γ, hγ_cont.mono (Icc_subset_Icc_left ht₀.1), ?_, hγ_sol_b⟩
  simpa only [hT_eq] using hγ_eq_max

private lemma integrableOn_maxSol_of_lt_top {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E)
    (hfin : ∫⁻ s in Ioo t₀ (caraRightTime v a b t₀ x₀), ‖v s (caraMaxSol v a b t₀ x₀ s)‖ₑ < ∞) :
    IntegrableOn (fun s ↦ v s (caraMaxSol v a b t₀ x₀ s))
      (Ioo t₀ (caraRightTime v a b t₀ x₀)) := by
  have hcont := (continuousOn_caraMaxSol hv ht₀ x₀).mono Ioo_subset_Ico_self
  have hm_pair : AEMeasurable (fun s ↦ (s, caraMaxSol v a b t₀ x₀ s))
      (volume.restrict (Ioo t₀ (caraRightTime v a b t₀ x₀))) :=
    measurable_id.aemeasurable.prodMk (hcont.aestronglyMeasurable measurableSet_Ioo).aemeasurable
  exact ⟨(hv.measurable.comp_aemeasurable hm_pair).aestronglyMeasurable, hfin⟩

/-- If `∫⁻ s in Ioo t₀ (caraRightTime v a b t₀ x₀), ‖v s (caraMaxSol v a b t₀ x₀ s)‖ₑ < ∞`, then
`caraRightTime v a b t₀ x₀ = b` and the solution extends continuously to `[t₀, b]`. -/
theorem caraMaxSol_extends_of_lintegral_lt_top {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E)
    (hfin : ∫⁻ s in Ioo t₀ (caraRightTime v a b t₀ x₀),
      ‖v s (caraMaxSol v a b t₀ x₀ s)‖ₑ < ∞) :
    caraRightTime v a b t₀ x₀ = b ∧
      ∃ γ : ℝ → E, ContinuousOn γ (Icc t₀ b) ∧ EqOn γ (caraMaxSol v a b t₀ x₀) (Ico t₀ b) ∧
        ∀ t ∈ Icc t₀ b, γ t = x₀ + ∫ s in t₀..t, v s (γ s) := by
  have hint := integrableOn_maxSol_of_lt_top hv ht₀ x₀ hfin
  let R : ℝ :=
    ‖x₀‖ + ∫ s in Ioo t₀ (caraRightTime v a b t₀ x₀), ‖v s (caraMaxSol v a b t₀ x₀ s)‖
  have hR : 0 ≤ R :=
    add_nonneg (norm_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
  refine caraMaxSol_extends_of_bounded hv ht₀ x₀ hR fun t ht ↦ ?_
  rw [caraMaxSol_eq_integral hv ht₀ x₀ t ht]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  calc ‖∫ s in t₀..t, v s (caraMaxSol v a b t₀ x₀ s)‖
    _ ≤ ∫ s in t₀..t, ‖v s (caraMaxSol v a b t₀ x₀ s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
    _ = ∫ s in Ioo t₀ t, ‖v s (caraMaxSol v a b t₀ x₀ s)‖ := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ s in Ioo t₀ (caraRightTime v a b t₀ x₀), ‖v s (caraMaxSol v a b t₀ x₀ s)‖ :=
        setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Ioo_subset_Ioo_right ht.2.le).eventuallySubset

/-- If `caraRightTime v a b t₀ x₀ < b`, then `caraMaxSol v a b t₀ x₀` escapes every bounded ball
on `[t₀, caraRightTime v a b t₀ x₀)` and its speed integral on `(t₀, caraRightTime)` is `∞`. -/
theorem caraMaxSol_escape_of_lt {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E)
    (hlt : caraRightTime v a b t₀ x₀ < b) :
    (∀ R : ℝ, ∃ t ∈ Ico t₀ (caraRightTime v a b t₀ x₀), R < ‖caraMaxSol v a b t₀ x₀ t‖) ∧
      ∫⁻ s in Ioo t₀ (caraRightTime v a b t₀ x₀), ‖v s (caraMaxSol v a b t₀ x₀ s)‖ₑ = ∞ := by
  have hesc : ∀ R : ℝ, ∃ t ∈ Ico t₀ (caraRightTime v a b t₀ x₀),
      R < ‖caraMaxSol v a b t₀ x₀ t‖ := by
    intro R
    by_contra hnot
    push Not at hnot
    let R' := max R 0
    have hbd : ∀ t ∈ Ico t₀ (caraRightTime v a b t₀ x₀), ‖caraMaxSol v a b t₀ x₀ t‖ ≤ R' :=
      fun t ht ↦ (hnot t ht).trans (le_max_left _ _)
    exact hlt.ne (caraMaxSol_extends_of_bounded hv ht₀ x₀ (le_max_right _ _) hbd).1
  refine ⟨hesc, ?_⟩
  by_contra hfin
  exact hlt.ne (caraMaxSol_extends_of_lintegral_lt_top hv ht₀ x₀ (lt_top_iff_ne_top.mpr hfin)).1

/-- **Escape dichotomy for local Carathéodory ODEs (`AGS08 Lemma 8.1.4`)**: for `t₀ ∈ [a, b)`,
either `caraRightTime = b` (and any bounded trajectory on `[t₀, b)` extends continuously to
`[t₀, b]`), or `caraRightTime < b` and `caraMaxSol` escapes every ball in norm and has infinite
`L¹` speed integral on `(t₀, caraRightTime)`. -/
theorem caraMaxSol_dichotomy {v : ℝ → E → E} {a b t₀ : ℝ}
    (hv : IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (x₀ : E) :
    (caraRightTime v a b t₀ x₀ = b ∧
      (∀ R : ℝ, (∀ t ∈ Ico t₀ b, ‖caraMaxSol v a b t₀ x₀ t‖ ≤ R) →
        ∃ γ : ℝ → E, ContinuousOn γ (Icc t₀ b) ∧ EqOn γ (caraMaxSol v a b t₀ x₀) (Ico t₀ b) ∧
          ∀ t ∈ Icc t₀ b, γ t = x₀ + ∫ s in t₀..t, v s (γ s))) ∨
    (caraRightTime v a b t₀ x₀ < b ∧
      (∀ R : ℝ, ∃ t ∈ Ico t₀ (caraRightTime v a b t₀ x₀), R < ‖caraMaxSol v a b t₀ x₀ t‖) ∧
      ∫⁻ s in Ioo t₀ (caraRightTime v a b t₀ x₀), ‖v s (caraMaxSol v a b t₀ x₀ s)‖ₑ = ∞) := by
  have hT_mem := caraRightTime_mem_Ioc hv ht₀ x₀
  rcases hT_mem.2.eq_or_lt with hEq | hlt
  · left
    refine ⟨hEq, fun R hbd ↦ ?_⟩
    by_cases hR0 : 0 ≤ R
    · exact (caraMaxSol_extends_of_bounded hv ht₀ x₀ hR0 (by simpa only [hEq] using hbd)).2
    · have h0 := hbd t₀ ⟨le_rfl, ht₀.2⟩
      exact absurd (norm_nonneg _ |>.trans h0) hR0
  · exact Or.inr ⟨hlt, caraMaxSol_escape_of_lt hv ht₀ x₀ hlt⟩

end LocalMaximal

/-! ### 3. Spatial Fréchet Differentiability of Global Carathéodory Flows -/

section SpatialDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Linear variational ODE solvability for `ODE.nonautFlow`**: when
`s ↦ fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s)` is a.e. strongly measurable on `(a, b)` with
norm integrable on `(a, b)`, `ODE.nonautFlow` solves the operator-valued linear variational
equation `J t = id + ∫ s in t₀..t, (fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s)).comp (J s)` on
`[a, b]`. -/
theorem variational_nonautFlow_spec [CompleteSpace E] {v : ℝ → E → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E)
    (hDf_meas : AEStronglyMeasurable
      (fun s ↦ fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s)) (volume.restrict (Ioo a b)))
    (hDf_int : IntegrableOn
      (fun s ↦ ‖fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s)‖) (Ioo a b)) :
    let F : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) :=
      fun s J ↦ (fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s)).comp J
    ContinuousOn (nonautFlow F a b t₀ (ContinuousLinearMap.id ℝ E)) (Icc a b) ∧
      nonautFlow F a b t₀ (ContinuousLinearMap.id ℝ E) t₀ = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc a b, nonautFlow F a b t₀ (ContinuousLinearMap.id ℝ E) t =
        ContinuousLinearMap.id ℝ E +
          ∫ s in t₀..t, F s (nonautFlow F a b t₀ (ContinuousLinearMap.id ℝ E) s) := by
  let F : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) :=
    fun s J ↦ (fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s)).comp J
  let A : ℝ → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    fun s ↦ ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s))
  have hF_eq : (fun s J ↦ A s J + (0 : E →L[ℝ] E)) = F := by
    ext s J x; simp [A, F]
  have hA_meas_icc : AEStronglyMeasurable A (volume.restrict (Icc a b)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact (ContinuousLinearMap.compL ℝ E E E).continuous.comp_aestronglyMeasurable hDf_meas
  have hDf_int_icc : IntegrableOn (fun s ↦ ‖fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s)‖)
      (Icc a b) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Icc.symm).mpr hDf_int
  have hA_norm_icc : IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) := by
    refine hDf_int_icc.mono' hA_meas_icc.norm (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun B ↦
      ContinuousLinearMap.opNorm_comp_le _ B
  have hLinR : IsCaratheodoryLipschitzOn F t₀ b (fun s ↦ ‖A s‖) := by
    rw [← hF_eq]
    exact isCaratheodoryLipschitzOn_linear ht₀.2
      (hA_meas_icc.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left ht₀.1) le_rfl))
      (hA_norm_icc.mono_set (Icc_subset_Icc_left ht₀.1)) integrableOn_zero
  have hLinL : IsCaratheodoryLipschitzOn F a t₀ (fun s ↦ ‖A s‖) := by
    rw [← hF_eq]
    exact isCaratheodoryLipschitzOn_linear ht₀.1
      (hA_meas_icc.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht₀.2) le_rfl))
      (hA_norm_icc.mono_set (Icc_subset_Icc_right ht₀.2)) integrableOn_zero
  let JR := hLinR.forwardSol (ContinuousLinearMap.id ℝ E)
  let JL := hLinL.backwardSol (ContinuousLinearMap.id ℝ E)
  let J : ℝ → (E →L[ℝ] E) := fun t ↦ if t ≤ t₀ then JL t else JR t
  have hJL_int : ∀ t ∈ Icc a t₀,
      JL t = ContinuousLinearMap.id ℝ E + ∫ s in t₀..t, F s (JL s) := fun t ht ↦ by
    dsimp only [JL]
    rw [hLinL.backwardSol_eq_sub_intervalIntegral (ContinuousLinearMap.id ℝ E) t ht,
      sub_eq_add_neg, ← intervalIntegral.integral_symm]
  have hJ_junc : JL t₀ = JR t₀ := by
    dsimp only [JL, JR]
    rw [hLinL.backwardSol_terminal, hLinR.forwardSol_initial]
  have hJ_eq_l : EqOn J JL (Icc a t₀) := fun t ht ↦ by
    dsimp only [J]; split_ifs with h
    · rfl
    · exact absurd ht.2 h
  have hJ_eq_r : EqOn J JR (Icc t₀ b) := fun t ht ↦ by
    dsimp only [J]; split_ifs with h
    · rw [le_antisymm h ht.1, hJ_junc]
    · rfl
  have hJ_cont : ContinuousOn J (Icc a b) := by
    have hu := ((hLinL.continuousOn_backwardSol _).congr fun t ht ↦ hJ_eq_l ht).union_of_isClosed
      ((hLinR.continuousOn_forwardSol _).congr fun t ht ↦ hJ_eq_r ht) isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc ht₀.1 ht₀.2] at hu
  have hex : ∃ φ : ℝ → (E →L[ℝ] E), ContinuousOn φ (Icc a b) ∧
      ∀ t ∈ Icc a b, φ t = ContinuousLinearMap.id ℝ E + ∫ s in t₀..t, F s (φ s) := by
    refine ⟨J, hJ_cont, fun t ht ↦ ?_⟩
    rcases le_total t t₀ with htt₀ | ht₀t
    · rw [hJ_eq_l ⟨ht.1, htt₀⟩, hJL_int t ⟨ht.1, htt₀⟩]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_ge htt₀] at hs; rw [hJ_eq_l ⟨ht.1.trans hs.1, hs.2⟩]
    · rw [hJ_eq_r ⟨ht₀t, ht.2⟩]
      dsimp only [JR]
      rw [hLinR.forwardSol_eq_add_intervalIntegral _ t ⟨ht₀t, ht.2⟩]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht₀t] at hs; rw [hJ_eq_r ⟨hs.1, hs.2.trans ht.2⟩]
  have hcont : ContinuousOn (nonautFlow F a b t₀ (ContinuousLinearMap.id ℝ E)) (Icc a b) := by
    rw [nonautFlow_def, dite_eq_left hex]; exact (Classical.choose_spec hex).1
  have heq : ∀ t ∈ Icc a b, nonautFlow F a b t₀ (ContinuousLinearMap.id ℝ E) t =
      ContinuousLinearMap.id ℝ E +
        ∫ s in t₀..t, F s (nonautFlow F a b t₀ (ContinuousLinearMap.id ℝ E) s) := by
    rw [nonautFlow_def, dite_eq_left hex]; exact (Classical.choose_spec hex).2
  exact ⟨hcont, nonautFlow_init F ht₀ (ContinuousLinearMap.id ℝ E), heq⟩

/-- **Spatial Fréchet differentiability of global Carathéodory flows** on a real Banach space `E`:
if `v` is a global Carathéodory field on `[a, b]`, `v t` is differentiable for a.e. `t ∈ (a, b)`
with `‖fderiv ℝ (v t) x‖ ≤ L t` (for `L` integrable), `t ↦ fderiv ℝ (v t) (γ₀ t)` is
a.e. strongly measurable on `(a, b)`, and `J : ℝ → E →L[ℝ] E` solves the linear variational
equation `J t = id + ∫ s in t₀..t, (fderiv ℝ (v s) (γ₀ s)).comp (J s)` on `[a, b]`
(where `γ₀ = nonautFlow v a b t₀ x₀`), then for every `t ∈ [a, b]`,
`HasFDerivAt (fun x ↦ nonautFlow v a b t₀ x t) (J t) x₀`. -/
theorem IsGlobalCaratheodoryField.hasFDerivAt_nonautFlow [CompleteSpace E] {v : ℝ → E → E}
    {L : ℝ → ℝ} {a b t₀ : ℝ} (hv : IsGlobalCaratheodoryField v a b) (ht₀ : t₀ ∈ Icc a b)
    (x₀ : E) (hL : IntegrableOn L (Icc a b))
    (hLip : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v s x - v s y‖ ≤ L s * ‖x - y‖)
    (hdiff : ∀ᵐ s ∂volume.restrict (Ioo a b), Differentiable ℝ (v s))
    (hDf_le : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x : E, ‖fderiv ℝ (v s) x‖ ≤ L s)
    (hDf_meas : AEStronglyMeasurable
      (fun s ↦ fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s)) (volume.restrict (Ioo a b)))
    {J : ℝ → E →L[ℝ] E} (hJ_cont : ContinuousOn J (Icc a b))
    (hJ_int : ∀ t ∈ Icc a b, J t = ContinuousLinearMap.id ℝ E +
      ∫ s in t₀..t, (fderiv ℝ (v s) (nonautFlow v a b t₀ x₀ s)).comp (J s)) :
    ∀ t ∈ Icc a b, HasFDerivAt (fun x ↦ nonautFlow v a b t₀ x t) (J t) x₀ := by
  have hab := ht₀.1.trans ht₀.2
  let L' : ℝ → ℝ := fun s ↦ ‖L s‖
  have hL' : IntegrableOn L' (Icc a b) := hL.norm
  have hL'₀ : ∀ s, 0 ≤ L' s := fun s ↦ norm_nonneg _
  have hLip' : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v s x - v s y‖ ≤ L' s * ‖x - y‖ :=
    hLip.mono fun s hs x y ↦ (hs x y).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (norm_nonneg _))
  have h_abs_int : ∀ {f : ℝ → ℝ}, IntegrableOn f (Icc a b) → (∀ s, 0 ≤ f s) →
      ∀ t ∈ Icc a b, |∫ s in t₀..t, f s| ≤ ∫ s in a..b, f s := fun hf hf₀ t ht ↦ by
    have hfi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ hf₀ _)]
      exact intervalIntegral.integral_mono_interval ht₀.1 hle ht.2 (Eventually.of_forall hf₀) hfi
    · rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ hf₀ _)]
      exact intervalIntegral.integral_mono_interval ht.1 hle ht₀.2 (Eventually.of_forall hf₀) hfi
  let K_L : ℝ := Real.exp (∫ s in a..b, L' s)
  let γ₀ := nonautFlow v a b t₀ x₀
  have hγ₀_cont := hv.continuousOn_nonautFlow ht₀ x₀
  have hγ₀_int := hv.nonautFlow_eq_integral ht₀ x₀
  have hDf_meas_icc : AEStronglyMeasurable (fun s ↦ fderiv ℝ (v s) (γ₀ s))
      (volume.restrict (Icc a b)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hDf_le_icc : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ x : E, ‖fderiv ℝ (v s) x‖ ≤ L s := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hLip_icc : ∀ᵐ s ∂volume.restrict (Icc a b),
      ∀ x y : E, ‖v s x - v s y‖ ≤ L' s * ‖x - y‖ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hdiff_icc : ∀ᵐ s ∂volume.restrict (Icc a b), Differentiable ℝ (v s) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hLip_flow : ∀ x : E, ∀ s ∈ Icc a b, ‖nonautFlow v a b t₀ x s - γ₀ s‖ ≤
      ‖x - x₀‖ * K_L := fun x s hs ↦ by
    refine (hv.norm_nonautFlow_sub_le ht₀ hs hL' (Eventually.of_forall hL'₀) hLip' x x₀).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h_abs_int hL' hL'₀ s hs)) (norm_nonneg _))
  let R (x : E) (s : ℝ) : E :=
    v s (nonautFlow v a b t₀ x s) - v s (γ₀ s) -
      fderiv ℝ (v s) (γ₀ s) (nonautFlow v a b t₀ x s - γ₀ s)
  have hR_int : ∀ x : E, IntegrableOn (fun s ↦ R x s) (Icc a b) := fun x ↦ by
    have hi1 := hv.integrableOn_comp hab (hv.continuousOn_nonautFlow ht₀ x)
    have hi2 := hv.integrableOn_comp hab hγ₀_cont
    have hΔ_cont : ContinuousOn (fun s ↦ nonautFlow v a b t₀ x s - γ₀ s) (Icc a b) :=
      (hv.continuousOn_nonautFlow ht₀ x).sub hγ₀_cont
    have h3_meas : AEStronglyMeasurable
        (fun s ↦ fderiv ℝ (v s) (γ₀ s) (nonautFlow v a b t₀ x s - γ₀ s))
        (volume.restrict (Icc a b)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable₂
        hDf_meas_icc (hΔ_cont.aestronglyMeasurable measurableSet_Icc)
    have h3_int : IntegrableOn
        (fun s ↦ fderiv ℝ (v s) (γ₀ s) (nonautFlow v a b t₀ x s - γ₀ s)) (Icc a b) := by
      refine (hL'.mul_const (‖x - x₀‖ * K_L)).mono' h3_meas ?_
      filter_upwards [hDf_le_icc, ae_restrict_mem measurableSet_Icc] with s hs_df hs_icc
      exact ((fderiv ℝ (v s) (γ₀ s)).le_opNorm _).trans
        (mul_le_mul ((hs_df (γ₀ s)).trans (le_abs_self _)) (hLip_flow x s hs_icc)
          (norm_nonneg _) (hL'₀ s))
    exact (hi1.sub hi2).sub h3_int
  have hR_bound : ∀ x : E, ∀ᵐ s ∂volume.restrict (Icc a b),
      ‖R x s‖ ≤ 2 * K_L * L' s * ‖x - x₀‖ := fun x ↦ by
    filter_upwards [hLip_icc, hDf_le_icc, ae_restrict_mem measurableSet_Icc]
      with s hs_lip hs_df hs_icc
    have hdx : ‖nonautFlow v a b t₀ x s - γ₀ s‖ ≤ ‖x - x₀‖ * K_L := hLip_flow x s hs_icc
    have h1 : ‖v s (nonautFlow v a b t₀ x s) - v s (γ₀ s)‖ ≤ L' s * (‖x - x₀‖ * K_L) :=
      (hs_lip _ _).trans (mul_le_mul_of_nonneg_left hdx (hL'₀ s))
    have h2 : ‖fderiv ℝ (v s) (γ₀ s) (nonautFlow v a b t₀ x s - γ₀ s)‖ ≤
        L' s * (‖x - x₀‖ * K_L) :=
      ((fderiv ℝ (v s) (γ₀ s)).le_opNorm _).trans
        (mul_le_mul ((hs_df (γ₀ s)).trans (le_abs_self _)) hdx (norm_nonneg _) (hL'₀ s))
    calc ‖R x s‖ ≤ ‖v s (nonautFlow v a b t₀ x s) - v s (γ₀ s)‖ +
          ‖fderiv ℝ (v s) (γ₀ s) (nonautFlow v a b t₀ x s - γ₀ s)‖ := norm_sub_le _ _
      _ ≤ L' s * (‖x - x₀‖ * K_L) + L' s * (‖x - x₀‖ * K_L) := add_le_add h1 h2
      _ = 2 * K_L * L' s * ‖x - x₀‖ := by ring
  have hDfJ_int : IntegrableOn (fun s ↦ (fderiv ℝ (v s) (γ₀ s)).comp (J s)) (Icc a b) := by
    obtain ⟨C_J, hC_J⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_cont
    have h_meas : AEStronglyMeasurable (fun s ↦ (fderiv ℝ (v s) (γ₀ s)).comp (J s))
        (volume.restrict (Icc a b)) :=
      (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_aestronglyMeasurable₂ hDf_meas_icc
        (hJ_cont.aestronglyMeasurable measurableSet_Icc)
    refine (hL'.mul_const (max C_J 0)).mono' h_meas ?_
    filter_upwards [hDf_le_icc, ae_restrict_mem measurableSet_Icc] with s hs_df hs_icc
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ((hs_df (γ₀ s)).trans (le_abs_self _))
      ((hC_J s hs_icc).trans (le_max_left _ _)) (norm_nonneg _) (hL'₀ s)
  have h_inv_tend : ∀ h : ℕ → E, Tendsto h atTop (𝓝 0) → (∀ n, h n ≠ 0) →
      Tendsto (fun n ↦ ∫ s in a..b, ‖R (x₀ + h n) s‖ / ‖h n‖) atTop (𝓝 0) := by
    intro h hh_tend hh_ne
    have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (l := (atTop : Filter ℕ)) (μ := volume) (a := a) (b := b) (f := fun _ ↦ (0 : ℝ))
      (F := fun n s ↦ ‖R (x₀ + h n) s‖ / ‖h n‖) (fun s ↦ 2 * K_L * L' s) ?_ ?_
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hL').const_mul _) ?_
    · simpa only [intervalIntegral.integral_zero] using hdom
    · exact Eventually.of_forall fun n ↦
        ((hR_int (x₀ + h n)).norm.div_const ‖h n‖).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_of_le hab).subset) le_rfl)
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hR_bound (x₀ + h n))]
        with s hs hsu
      have hs_icc : s ∈ Icc a b := (uIcc_of_le hab) ▸ uIoc_subset_uIcc hsu
      have hpos : 0 < ‖h n‖ := norm_pos_iff.mpr (hh_ne n)
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hpos.le), div_le_iff₀ hpos]
      simpa only [add_sub_cancel_left] using hs hs_icc
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdiff_icc] with s hs_diff hsu
      have hs_icc : s ∈ Icc a b := (uIcc_of_le hab) ▸ uIoc_subset_uIcc hsu
      have h_lim_Δ : Tendsto (fun n ↦ nonautFlow v a b t₀ (x₀ + h n) s - γ₀ s) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa only [add_sub_cancel_left] using hLip_flow (x₀ + h n) s hs_icc) ?_)
        simpa only [norm_zero, zero_mul] using hh_tend.norm.mul_const K_L
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h_o := Asymptotics.isLittleO_iff.mp
        (hs_diff hs_icc (γ₀ s)).hasFDerivAt.isLittleO (div_pos hε (by positivity : 0 < K_L + 1))
      obtain ⟨r, hr_pos, hr_bd⟩ := Metric.eventually_nhds_iff.mp h_o
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_lim_Δ r hr_pos
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos : 0 < ‖h n‖ := norm_pos_iff.mpr (hh_ne n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
      have hdist : dist (nonautFlow v a b t₀ (x₀ + h n) s) (γ₀ s) < r := by
        simpa only [dist_eq_norm, sub_zero] using hN n hn
      have hR_le : ‖R (x₀ + h n) s‖ ≤
          ε / (K_L + 1) * ‖nonautFlow v a b t₀ (x₀ + h n) s - γ₀ s‖ := by
        simpa only [R, add_sub_cancel] using
          hr_bd (y := nonautFlow v a b t₀ (x₀ + h n) s) hdist
      have hΔ_le : ‖nonautFlow v a b t₀ (x₀ + h n) s - γ₀ s‖ ≤ ‖h n‖ * K_L := by
        simpa only [add_sub_cancel_left] using hLip_flow (x₀ + h n) s hs_icc
      have hK1 : 0 < K_L + 1 := by positivity
      calc ‖R (x₀ + h n) s‖ / ‖h n‖
        _ ≤ (ε / (K_L + 1) * (‖h n‖ * K_L)) / ‖h n‖ := by
            gcongr; exact hR_le.trans (mul_le_mul_of_nonneg_left hΔ_le (by positivity))
        _ = ε * (K_L / (K_L + 1)) := by field_simp [hpos.ne']
        _ < ε := by
            nlinarith [div_lt_one hK1 |>.mpr (by linarith)]
  have h_sub_le : ∀ x : E, ∀ t ∈ Icc a b,
      ‖nonautFlow v a b t₀ x t - γ₀ t - J t (x - x₀)‖ ≤
        (∫ s in a..b, ‖R x s‖) * Real.exp (∫ s in a..b, L' s) := by
    intro x t ht
    have hγx_cont := hv.continuousOn_nonautFlow ht₀ x
    have hJx_cont : ContinuousOn (fun s ↦ J s (x - x₀)) (Icc a b) :=
      (ContinuousLinearMap.apply ℝ E (x - x₀)).continuous.comp_continuousOn hJ_cont
    have hf1 : IntegrableOn (fun s ↦ v s (nonautFlow v a b t₀ x s)) (Icc a b) :=
      hv.integrableOn_comp hab hγx_cont
    have hf2 : IntegrableOn (fun s ↦ v s (γ₀ s) + ((fderiv ℝ (v s) (γ₀ s)).comp (J s)) (x - x₀))
        (Icc a b) :=
      (hv.integrableOn_comp hab hγ₀_cont).add
        ((ContinuousLinearMap.apply ℝ E (x - x₀)).integrable_comp hDfJ_int)
    have h1_eq : ∀ r ∈ Icc a b, nonautFlow v a b t₀ x r =
        x + ∫ s in t₀..r, v s (nonautFlow v a b t₀ x s) :=
      hv.nonautFlow_eq_integral ht₀ x
    have h2_eq : ∀ r ∈ Icc a b, γ₀ r + J r (x - x₀) = (x₀ + (x - x₀)) +
        ∫ s in t₀..r, (v s (γ₀ s) + ((fderiv ℝ (v s) (γ₀ s)).comp (J s)) (x - x₀)) := by
      intro r hr
      have hi_γ₀ : IntervalIntegrable (fun s ↦ v s (γ₀ s)) volume t₀ r :=
        intervalIntegrable_iff.mpr (((hv.integrableOn_comp hab hγ₀_cont).mono_set
          (uIcc_subset_Icc ht₀ hr)).mono_set uIoc_subset_uIcc)
      have hi_J : IntervalIntegrable (fun s ↦ (fderiv ℝ (v s) (γ₀ s)).comp (J s)) volume t₀ r :=
        intervalIntegrable_iff.mpr
          ((hDfJ_int.mono_set (uIcc_subset_Icc ht₀ hr)).mono_set uIoc_subset_uIcc)
      have hi_Jx : IntervalIntegrable
          (fun s ↦ ((fderiv ℝ (v s) (γ₀ s)).comp (J s)) (x - x₀)) volume t₀ r := by
        have hi_app : IntegrableOn
            (fun s ↦ ((fderiv ℝ (v s) (γ₀ s)).comp (J s)) (x - x₀)) (Icc a b) :=
          (ContinuousLinearMap.apply ℝ E (x - x₀)).integrable_comp hDfJ_int
        exact intervalIntegrable_iff.mpr
          ((hi_app.mono_set (uIcc_subset_Icc ht₀ hr)).mono_set uIoc_subset_uIcc)
      change nonautFlow v a b t₀ x₀ r + J r (x - x₀) = _
      rw [hγ₀_int r hr, hJ_int r hr, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.intervalIntegral_apply hi_J (x - x₀)]
      rw [add_add_add_comm, intervalIntegral.integral_add hi_γ₀ hi_Jx]
    have hbound : ∀ᵐ s ∂volume.restrict (Icc a b),
        ‖v s (nonautFlow v a b t₀ x s) -
          (v s (γ₀ s) + ((fderiv ℝ (v s) (γ₀ s)).comp (J s)) (x - x₀))‖ ≤
          L' s * ‖nonautFlow v a b t₀ x s - (γ₀ s + J s (x - x₀))‖ + ‖R x s‖ := by
      filter_upwards [hDf_le_icc] with s hs_df
      have hid : v s (nonautFlow v a b t₀ x s) -
          (v s (γ₀ s) + ((fderiv ℝ (v s) (γ₀ s)).comp (J s)) (x - x₀)) =
          fderiv ℝ (v s) (γ₀ s) (nonautFlow v a b t₀ x s - (γ₀ s + J s (x - x₀))) + R x s := by
        simp only [R, ContinuousLinearMap.comp_apply, map_sub, map_add]
        abel
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add (((fderiv ℝ (v s) (γ₀ s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hs_df (γ₀ s)).trans (le_abs_self _))
          (norm_nonneg _))) le_rfl
    have hJt₀ : J t₀ = ContinuousLinearMap.id ℝ E := by
      simpa only [intervalIntegral.integral_same, add_zero] using hJ_int t₀ ht₀
    have hgr := norm_sub_le_exp_integral_of_integral_add ht₀ hγx_cont
      (hγ₀_cont.add hJx_cont) hf1 hf2 hL' (Eventually.of_forall hL'₀) (hR_int x).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (fun r hr ↦ by rw [nonautFlow_init v ht₀ x]; exact h1_eq r hr)
      (fun r hr ↦ by
        change γ₀ r + J r (x - x₀) = (γ₀ t₀ + J t₀ (x - x₀)) + _
        have hγ₀_t₀ : γ₀ t₀ = x₀ := nonautFlow_init v ht₀ x₀
        rw [hγ₀_t₀, hJt₀, ContinuousLinearMap.id_apply]
        exact h2_eq r hr) t ht
    have hinit0 : nonautFlow v a b t₀ x t₀ - (γ₀ t₀ + J t₀ (x - x₀)) = 0 := by
      have hγ₀_t₀ : γ₀ t₀ = x₀ := nonautFlow_init v ht₀ x₀
      rw [nonautFlow_init v ht₀ x, hγ₀_t₀, hJt₀, ContinuousLinearMap.id_apply]
      abel
    have h_R_ab : |∫ s in t₀..t, ‖R x s‖| ≤ ∫ s in a..b, ‖R x s‖ :=
      h_abs_int (hR_int x).norm (fun _ ↦ norm_nonneg _) t ht
    have h_L_ab : |∫ s in t₀..t, L' s| ≤ ∫ s in a..b, L' s :=
      h_abs_int hL' hL'₀ t ht
    calc ‖nonautFlow v a b t₀ x t - γ₀ t - J t (x - x₀)‖
      _ = ‖nonautFlow v a b t₀ x t - (γ₀ t + J t (x - x₀))‖ := by rw [sub_sub]
      _ ≤ (‖nonautFlow v a b t₀ x t₀ - (γ₀ t₀ + J t₀ (x - x₀))‖ +
            |∫ s in t₀..t, ‖R x s‖|) * Real.exp |∫ s in t₀..t, L' s| := hgr
      _ ≤ (∫ s in a..b, ‖R x s‖) * Real.exp (∫ s in a..b, L' s) := by
          rw [hinit0, norm_zero, zero_add]
          exact mul_le_mul h_R_ab (Real.exp_le_exp.mpr h_L_ab) (Real.exp_pos _).le
            (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
  intro t ht
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ h : E, ‖h‖ < (1 / ((n : ℝ) + 1)) ∧
      c * ‖h‖ < ‖nonautFlow v a b t₀ (x₀ + h) t - γ₀ t - J t h‖ := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [Metric.eventually_nhds_iff] at hnot
    push Not at hnot
    obtain ⟨y, hy_dist, hy_gt⟩ := hnot (1 / ((n : ℝ) + 1)) hpos
    refine ⟨y - x₀, ?_, ?_⟩
    · simpa only [dist_eq_norm] using hy_dist
    · simpa only [add_sub_cancel] using hy_gt
  choose hn hh_lt hc_lt using hseq
  have hh_ne : ∀ n, hn n ≠ 0 := fun n h0 ↦ by
    have := hc_lt n; simp [h0, γ₀] at this
  have hh_tend : Tendsto hn atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hh_lt n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have h_ratio_tend := ((h_inv_tend hn hh_tend hh_ne).const_mul (Real.exp (∫ s in a..b, L' s)))
  rw [mul_zero] at h_ratio_tend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_ratio_tend) c hc
  have hle_N := h_sub_le (x₀ + hn N) t ht
  have hpos_N : 0 < ‖hn N‖ := norm_pos_iff.mpr (hh_ne N)
  have hlt_N : (∫ s in a..b, ‖R (x₀ + hn N) s‖ / ‖hn N‖) * Real.exp (∫ s in a..b, L' s) < c := by
    have h1 := hN N le_rfl
    have hnn : 0 ≤ Real.exp (∫ s in a..b, L' s) * ∫ s in a..b, ‖R (x₀ + hn N) s‖ / ‖hn N‖ :=
      mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg hab fun _ _ ↦ div_nonneg (norm_nonneg _) hpos_N.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    linarith
  have hdiv_eq : (∫ s in a..b, ‖R (x₀ + hn N) s‖ / ‖hn N‖) =
      (∫ s in a..b, ‖R (x₀ + hn N) s‖) / ‖hn N‖ :=
    intervalIntegral.integral_div ‖hn N‖ _
  rw [hdiv_eq, div_mul_eq_mul_div, div_lt_iff₀ hpos_N] at hlt_N
  simp only [add_sub_cancel_left] at hle_N
  linarith [hc_lt N]

end SpatialDerivative

end ODE
