/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.BiLipschitzReparam
public import PaperLib.Optimization.Control.BolzaProblem

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Time-Reparametrization Admissibility, Integrability, and $W^{1,1}$ Stability for Bolza Problems

Reusable time-reparametrization infrastructure for controlled-linear Bolza optimal control problems
under Cesari--Clarke time-Lipschitz Condition `(S)`:
1. Almost-everywhere nonnegativity of the Condition `(S)` weight and full $L^1$ integrability
   extracted from Bolza admissibility.
2. Null-set and a.e.-property pushforward under bi-Lipschitz `TauCeti.reparamInv`, preservation
   of `OptimalControl.IsBolzaAdmissible`, and exact cost formula under time reparametrizations
   fixing $[t, T]$.
3. Quantitative $W^{1,1}$ continuity of $y_* \circ \psi$ as the variation mass tends to zero.

## Main declarations

* `OptimalControl.conditionSWitness_nonneg_bound`: a.e. nonnegativity of
  $\kappa \Lambda(s, y, u) + A \|u\| + \gamma(s)$ under `ConditionSWitness` when $t_0 < T$.
* `OptimalControl.bolza_optimal_integrability_of_admissible`: measurability, a.e. finiteness,
  and $L^1$ integrability of $\Lambda(s, y_*, u_*)$, $\|u_*\|$, and the Condition `(S)` weight.
* `OptimalControl.ae_comp_reparamInv_of_ae`,
  `OptimalControl.ae_not_mem_null_of_comp_reparamMap`: null-set transport under `reparamMap` and
  `reparamInv`.
* `OptimalControl.isBolzaAdmissible_reparamInv`, `OptimalControl.bolzaCost_reparamInv`:
  admissibility and change-of-variables cost formula for time-reparametrized pairs.
* `OptimalControl.exists_mass_threshold_w11_reparamInv`: $W^{1,1}$ neighborhood stability under
  small-mass bi-Lipschitz reparametrizations.

## Literature references

* L. Cesari, *Optimization---Theory and Applications*, Springer, 1983.
* F. H. Clarke, *An indirect method in the calculus of variations*, Trans. Amer. Math. Soc. 336
  (1993), 655--673.
* P. Bettiol and C. Mariconda, *Regularity and necessary conditions for a Bolza optimal control
  problem*, J. Math. Anal. Appl. 489 (2020), no. 1, 124123.

## References

* Piernicola Bettiol, Carlo Mariconda, *Uniform boundedness for the optimal controls of a
  discontinuous, non-convex Bolza problem*, arXiv:2201.06158 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimalControl

section ConditionSIntegrability

/-- When $t_0 < T$, `ConditionSWitness` implies almost everywhere on $[t_0, T]$ that
$0 \le \kappa \Lambda(s, y, u) + A \|u\| + \gamma(s)$ whenever $\Lambda(s, y, u) < +\infty$. -/
theorem conditionSWitness_nonneg_bound {E F : Type*} [NormedAddCommGroup F]
    {t₀ T κ A ε_star : ℝ} {γ : ℝ → ℝ} {Λ : ℝ → E → F → EReal}
    (ht₀T : t₀ < T) (hS : ConditionSWitness t₀ T Λ κ A γ ε_star) :
    ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      ∀ (y : E) (u : F), Λ s y u < ⊤ → 0 ≤ κ * (Λ s y u).toReal + A * ‖u‖ + γ s := by
  rcases (conditionSWitness_iff t₀ T Λ κ A γ ε_star).mp hS with ⟨_, _, hε, _, hS_ae⟩
  let δ : ℝ := min (ε_star / 2) ((T - t₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr ht₀T))
  have hδ_le_ε : δ ≤ ε_star := (min_le_left _ _).trans (by linarith)
  have hδ2_le : 2 * δ ≤ T - t₀ := by linarith [min_le_right (ε_star / 2) ((T - t₀) / 2)]
  rw [ae_restrict_iff' measurableSet_Icc] at hS_ae ⊢
  filter_upwards [hS_ae] with s hs hs_mem y u hfin
  have hs_func := hs hs_mem
  rcases le_or_gt (s + δ) T with hleT | hgtT
  · have hs₁ : s ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T :=
      ⟨⟨by linarith, by linarith⟩, hs_mem⟩
    have hs₂ : s + δ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hs_mem.1], hleT⟩⟩
    have hlip := (hs_func s hs₁ (s + δ) hs₂ y u hfin).2.2
    have hdiff : |(s + δ) - s| = δ := by simp [abs_of_pos hδ_pos]
    rw [hdiff] at hlip
    have hprod : 0 ≤ (κ * (Λ s y u).toReal + A * ‖u‖ + γ s) * δ :=
      (abs_nonneg _).trans hlip
    exact nonneg_of_mul_nonneg_left hprod hδ_pos
  · have hs₁_ge : t₀ ≤ s - δ := by linarith [hs_mem.2]
    have hs₁ : s - δ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T :=
      ⟨⟨by linarith, by linarith⟩, ⟨hs₁_ge, by linarith [hs_mem.2]⟩⟩
    have hs₂ : s ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T :=
      ⟨⟨by linarith, by linarith⟩, hs_mem⟩
    have hlip := (hs_func (s - δ) hs₁ s hs₂ y u hfin).2.2
    have hdiff : |s - (s - δ)| = δ := by simp [abs_of_pos hδ_pos]
    rw [hdiff] at hlip
    have hprod : 0 ≤ (κ * (Λ s y u).toReal + A * ‖u‖ + γ s) * δ :=
      (abs_nonneg _).trans hlip
    exact nonneg_of_mul_nonneg_left hprod hδ_pos

private lemma aemeasurable_comp_bolza {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {t T : ℝ} (htT : t ≤ T) {Λ : ℝ → E → F → EReal} (hmeas : LebesgueBorelMeasurable Λ)
    {y : ℝ → E} {u : ℝ → F}
    (hy_cont : ContinuousOn y (Icc t T)) (hu_meas : AEMeasurable u (volume.restrict (Icc t T))) :
    AEMeasurable (fun s ↦ Λ s (y s) (u s)) (volume.restrict (Icc t T)) := by
  obtain ⟨Λ_b, N₀, hΛb, _, hN₀_vol, hΛ_eq⟩ :=
    lebesgueBorel_ae_eq_borel ((lebesgueBorelMeasurable_iff Λ).mp hmeas)
  let y_b : ℝ → E := fun s ↦ y (max t (min T s))
  have hclamp_cont : Continuous (fun s : ℝ ↦ max t (min T s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, max t (min T s) ∈ Icc t T :=
    fun s ↦ ⟨le_max_left _ _, max_le htT (min_le_left _ _)⟩
  have hyb_meas : Measurable y_b := (hy_cont.comp_continuous hclamp_cont hclamp_mem).measurable
  let u_b : ℝ → F := hu_meas.mk u
  have hub_meas : Measurable u_b := hu_meas.measurable_mk
  have hg_meas : Measurable (fun s ↦ Λ_b (s, (y_b s, u_b s))) :=
    hΛb.comp (measurable_id.prodMk (hyb_meas.prodMk hub_meas))
  refine hg_meas.aemeasurable.congr ?_
  have hnotN₀ : ∀ᵐ s ∂volume.restrict (Icc t T), s ∉ N₀ :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hN₀_vol)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hnotN₀, hu_meas.ae_eq_mk] with
    s hs hsN₀ hsu
  have hyb_eq : y_b s = y s := by
    dsimp [y_b]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  dsimp [u_b]
  rw [← hyb_eq, ← hsu]
  exact (hΛ_eq s hsN₀ (y_b s, u s)).symm

/-- For an admissible pair $(y_*, u_*)$ on $[t, T] \subseteq [t_0, T]$, standing measurability and
linear growth below yield a.e. finiteness and $L^1$ integrability of $\Lambda(s, y_*, u_*)$,
$\|u_*\|$, and the Condition `(S)` weight
$\psi(s) = \kappa \Lambda(s, y_*(s), u_*(s)) + A \|u_*(s)\| + \gamma(s)$. -/
theorem bolza_optimal_integrability_of_admissible {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {t₀ T t α d : ℝ} {γ : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (ht₀t : t₀ ≤ t) (htT : t < T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d) (hg_bot : ∀ y, g y ≠ ⊥)
    (κ A : ℝ) (hγ : IntegrableOn γ (Icc t₀ T) volume)
    (hadm : IsBolzaAdmissible t T Λ b U S g x y_star u_star) :
    let ψ : ℝ → ℝ := fun s ↦ κ * (Λ s (y_star s) (u_star s)).toReal + A * ‖u_star s‖ + γ s
    AEMeasurable (fun s ↦ Λ s (y_star s) (u_star s)) (volume.restrict (Icc t T)) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T), Λ s (y_star s) (u_star s) < ⊤) ∧
      IntegrableOn (fun s ↦ (Λ s (y_star s) (u_star s)).toReal) (Icc t T) volume ∧
      IntegrableOn (fun s ↦ ‖u_star s‖) (Icc t T) volume ∧
      IntegrableOn ψ (Icc t T) volume ∧
      g (y_star T) ≠ ⊤ ∧
      bolzaCost t T Λ g y_star u_star ≠ ⊥ ∧
      bolzaCost t T Λ g y_star u_star ≠ ⊤ ∧
      (bolzaCost t T Λ g y_star u_star).toReal =
        (∫ s in Icc t T, (Λ s (y_star s) (u_star s)).toReal ∂volume) + (g (y_star T)).toReal := by
  intro ψ
  rcases (isBolzaAdmissible_iff ..).mp hadm with ⟨hy_w11, hu_meas, _, _, hu_U, _, hcost_lt⟩
  rcases (hasLinearGrowthBelow_iff ..).mp hlg with ⟨hα, hd, hlg_ae⟩
  have hcomp_meas := aemeasurable_comp_bolza htT.le hmeas hy_w11.continuousOn hu_meas
  have hlg_sub : ∀ᵐ s ∂volume.restrict (Icc t T),
      ∀ y : E, ∀ u ∈ U, ((α * ‖u‖ - d : ℝ) : EReal) ≤ Λ s y u :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀t) hlg_ae
  have hlow_ae : ∀ᵐ s ∂volume.restrict (Icc t T),
      ((α * ‖u_star s‖ - d : ℝ) : EReal) ≤ Λ s (y_star s) (u_star s) := by
    filter_upwards [hlg_sub, hu_U] with s hlg_s hsU
    exact hlg_s (y_star s) (u_star s) hsU
  have hneg_lt : ∫⁻ s in Icc t T, (-Λ s (y_star s) (u_star s)).toENNReal ∂volume < ⊤ := by
    have hle : ∫⁻ s in Icc t T, (-Λ s (y_star s) (u_star s)).toENNReal ∂volume ≤
        ∫⁻ _ in Icc t T, ENNReal.ofReal d ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [hlow_ae] with s hs
      have hd_le : ((-d : ℝ) : EReal) ≤ Λ s (y_star s) (u_star s) := by
        refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hs
        linarith [mul_nonneg hα.le (norm_nonneg (u_star s))]
      have hneg_le : -Λ s (y_star s) (u_star s) ≤ (d : EReal) := by
        simpa using EReal.neg_le_neg_iff.mpr hd_le
      simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hneg_le
    refine lt_of_le_of_lt hle ?_
    simp only [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  have h_int_ne_bot : erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≠ ⊥ :=
    erealSetIntegral_ne_bot hneg_lt
  have h_int_lt_top : erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T < ⊤ := by
    rw [bolzaCost_def] at hcost_lt
    by_contra! htop
    rw [top_le_iff.mp htop, EReal.top_add_of_ne_bot (hg_bot (y_star T))] at hcost_lt
    exact (lt_irrefl ⊤) hcost_lt
  have hg_top : g (y_star T) ≠ ⊤ := by
    rw [bolzaCost_def] at hcost_lt
    intro htop
    rw [htop, EReal.add_top_of_ne_bot h_int_ne_bot] at hcost_lt
    exact (lt_irrefl ⊤) hcost_lt
  obtain ⟨hae_top, hint_L, hint_toReal⟩ := erealSetIntegral_lt_top_implies_integrableOn
    hcomp_meas (Eventually.of_forall fun s ↦ hnb s (y_star s) (u_star s)) hneg_lt h_int_lt_top
  have hint_u : IntegrableOn (fun s ↦ ‖u_star s‖) (Icc t T) volume := by
    have hsm : AEStronglyMeasurable (fun s ↦ ‖u_star s‖) (volume.restrict (Icc t T)) :=
      hu_meas.aestronglyMeasurable.norm
    have hbound : IntegrableOn (fun s ↦ ((Λ s (y_star s) (u_star s)).toReal + d) / α)
        (Icc t T) volume :=
      (hint_L.add (integrableOn_const (hs := measure_Icc_lt_top.ne))).div_const α
    refine hbound.mono' hsm ?_
    filter_upwards [hlow_ae, hae_top] with s hlow htop
    have hL_coe : Λ s (y_star s) (u_star s) = ((Λ s (y_star s) (u_star s)).toReal : EReal) :=
      (EReal.coe_toReal htop.ne (hnb s _ _)).symm
    rw [hL_coe, EReal.coe_le_coe_iff] at hlow
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (le_div_iff₀ hα).mpr (by linarith)
  have hint_ψ : IntegrableOn ψ (Icc t T) volume :=
    ((hint_L.const_mul κ).add (hint_u.const_mul A)).add (hγ.mono_set (Icc_subset_Icc_left ht₀t))
  have h_int_coe : erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T =
      ((∫ s in Icc t T, (Λ s (y_star s) (u_star s)).toReal ∂volume : ℝ) : EReal) := by
    rw [← hint_toReal, EReal.coe_toReal h_int_lt_top.ne h_int_ne_bot]
  have hg_coe : g (y_star T) = ((g (y_star T)).toReal : EReal) :=
    (EReal.coe_toReal hg_top (hg_bot _)).symm
  have hcost_coe : bolzaCost t T Λ g y_star u_star =
      (((∫ s in Icc t T, (Λ s (y_star s) (u_star s)).toReal ∂volume) +
        (g (y_star T)).toReal : ℝ) : EReal) := by
    conv_lhs => rw [bolzaCost_def, h_int_coe, hg_coe, ← EReal.coe_add]
  refine ⟨hcomp_meas, hae_top, hint_L, hint_u, hint_ψ, hg_top,
    by rw [hcost_coe]; exact EReal.coe_ne_bot _,
    by rw [hcost_coe]; exact EReal.coe_ne_top _,
    by rw [hcost_coe, EReal.toReal_coe]⟩

end ConditionSIntegrability

section ReparametrizationTransport

private lemma volume_image_null_of_lip {f : ℝ → ℝ} {s N : Set ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hNs : N ⊆ s) (hN0 : volume N = 0) :
    volume (f '' N) = 0 := by
  have hle := (hf.mono hNs).hausdorffMeasure_image_le zero_le_one
  rw [hausdorffMeasure_real, hN0, mul_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- Almost-everywhere properties on $[t, T]$ pull back under `TauCeti.reparamInv t T w` to hold
almost everywhere on $[t, \varphi(T)]$. -/
theorem ae_comp_reparamInv_of_ae {t T c C : ℝ} {w : ℝ → ℝ} {P : ℝ → Prop}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hP : ∀ᵐ τ ∂volume.restrict (Icc t T), P τ) :
    ∀ᵐ u ∂volume.restrict (Icc t (TauCeti.reparamMap t w T)),
      P (TauCeti.reparamInv t T w u) := by
  have hC : 0 ≤ C := hc.le.trans ((hw_lo t ⟨le_rfl, htT⟩).trans (hw_hi t ⟨le_rfl, htT⟩))
  have hlipφ := TauCeti.lipschitzOnWith_reparamMap hc.le hC hw_meas hw_lo hw_hi
  have hmaps := TauCeti.reparamInv_mapsTo htT hc.le hw_meas hw_lo hw_hi
  let N : Set ℝ := {τ ∈ Icc t T | ¬ P τ}
  have hN0 : volume N = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc] at hP
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hP] with τ hτ ⟨hτ_mem, hnot⟩
    exact hnot (hτ hτ_mem)
  have hφN0 : ∀ᵐ u, u ∉ TauCeti.reparamMap t w '' N :=
    measure_eq_zero_iff_ae_notMem.mp (volume_image_null_of_lip hlipφ (fun _ h ↦ h.1) hN0)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hφN0] with u hu hu_mem
  by_contra hnot
  exact hu ⟨TauCeti.reparamInv t T w u, ⟨hmaps hu_mem, hnot⟩,
    TauCeti.reparamMap_reparamInv htT hc.le hw_meas hw_lo hw_hi u hu_mem⟩

/-- A null set $N \subset \mathbb{R}$ is avoided almost everywhere by `TauCeti.reparamMap t w`
on $[t, T]$. -/
theorem ae_not_mem_null_of_comp_reparamMap {t T c C : ℝ} {w : ℝ → ℝ} {N : Set ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) (hN : volume N = 0) :
    ∀ᵐ τ ∂volume.restrict (Icc t T), TauCeti.reparamMap t w τ ∉ N := by
  have hlipψ := TauCeti.lipschitzOnWith_reparamInv htT hc hw_meas hw_lo hw_hi
  have hmaps_φ :
      MapsTo (TauCeti.reparamMap t w) (Icc t T) (Icc t (TauCeti.reparamMap t w T)) := by
    rw [← TauCeti.image_Icc_reparamMap htT hc.le hw_meas hw_lo hw_hi]
    exact mapsTo_image _ _
  let N' : Set ℝ := N ∩ Icc t (TauCeti.reparamMap t w T)
  have hN'0 : volume N' = 0 := measure_mono_null inter_subset_left hN
  have hψN0 : ∀ᵐ τ, τ ∉ TauCeti.reparamInv t T w '' N' :=
    measure_eq_zero_iff_ae_notMem.mp (volume_image_null_of_lip hlipψ inter_subset_right hN'0)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hψN0] with τ hτ hτ_mem hφN
  exact hτ ⟨TauCeti.reparamMap t w τ, ⟨hφN, hmaps_φ hτ_mem⟩,
    TauCeti.reparamInv_reparamMap hc hw_meas hw_lo hw_hi τ hτ_mem⟩

private lemma prod_ofReal_toENNReal_eq {a r : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a * ((r : EReal)).toENNReal = ENNReal.ofReal (max (a * r) 0) := by
  rw [EReal.real_coe_toENNReal]
  rcases le_total 0 r with hr | hr
  · rw [← ENNReal.ofReal_mul ha, max_eq_left (mul_nonneg ha hr)]
  · rw [ENNReal.ofReal_of_nonpos hr, mul_zero,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hr), ENNReal.ofReal_zero]

private lemma prod_ofReal_neg_toENNReal_eq {a r : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a * (-(r : EReal)).toENNReal = ENNReal.ofReal (max (-(a * r)) 0) := by
  have h1 : (-(r : EReal)).toENNReal = ((-r : ℝ) : EReal).toENNReal := by rw [← EReal.coe_neg]
  rw [h1, prod_ofReal_toENNReal_eq ha, mul_neg]

private lemma bolza_reparam_integral_eq {t T c C : ℝ} {w : ℝ → ℝ}
    {E F : Type*} [SMul ℝ F] {Λ : ℝ → E → F → EReal} {y_star : ℝ → E} {u_star : ℝ → F}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hφT : TauCeti.reparamMap t w T = T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥)
    (hΛ_fin : ∀ᵐ τ ∂volume.restrict (Icc t T),
      Λ (TauCeti.reparamMap t w τ) (y_star τ) ((w τ)⁻¹ • u_star τ) < ⊤)
    (hΛ_int : IntegrableOn
      (fun τ ↦ w τ * (Λ (TauCeti.reparamMap t w τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal)
      (Icc t T) volume) :
    let φ := TauCeti.reparamMap t w
    let ψ := TauCeti.reparamInv t T w
    let y_new := y_star ∘ ψ
    let u_new := fun u ↦ (w (ψ u))⁻¹ • u_star (ψ u)
    (∫⁻ u in Icc t T, (-Λ u (y_new u) (u_new u)).toENNReal ∂volume < ⊤) ∧
      erealSetIntegral (fun u ↦ Λ u (y_new u) (u_new u)) t T =
        ((∫ τ in Icc t T, w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal ∂volume : ℝ) :
          EReal) := by
  intro φ ψ y_new u_new
  let h_real : ℝ → ℝ := fun τ ↦ w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal
  let f_new : ℝ → EReal := fun u ↦ Λ u (y_new u) (u_new u)
  have hpos_int : IntegrableOn (fun τ ↦ max (h_real τ) 0) (Icc t T) volume :=
    hΛ_int.sup integrableOn_zero
  have hneg_int : IntegrableOn (fun τ ↦ max (-h_real τ) 0) (Icc t T) volume :=
    hΛ_int.neg.sup integrableOn_zero
  have himg : φ '' Icc t T = Icc t T := by
    rw [TauCeti.image_Icc_reparamMap htT hc.le hw_meas hw_lo hw_hi, hφT]
  have hf_eq : ∀ᵐ τ ∂volume.restrict (Icc t T),
      f_new (φ τ) = ((Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal : EReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hΛ_fin] with τ hτ hfin
    have hinv : ψ (φ τ) = τ := TauCeti.reparamInv_reparamMap hc hw_meas hw_lo hw_hi τ hτ
    dsimp [f_new, y_new, u_new]
    rw [hinv]
    exact (EReal.coe_toReal hfin.ne (hnb _ _ _)).symm
  have hl_pos : ∫⁻ u in Icc t T, (f_new u).toENNReal ∂volume =
      ENNReal.ofReal (∫ τ in Icc t T, max (h_real τ) 0 ∂volume) := by
    nth_rw 1 [← himg]
    rw [TauCeti.setLIntegral_image_reparamMap htT hc hw_meas hw_lo hw_hi
      measurableSet_Icc Subset.rfl]
    have hcongr : ∫⁻ τ in Icc t T, ENNReal.ofReal (w τ) * (f_new (φ τ)).toENNReal ∂volume =
        ∫⁻ τ in Icc t T, ENNReal.ofReal (max (h_real τ) 0) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hf_eq] with τ hτ hfeq
      rw [hfeq, prod_ofReal_toENNReal_eq (hc.le.trans (hw_lo τ hτ))]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hpos_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  have hl_neg : ∫⁻ u in Icc t T, (-f_new u).toENNReal ∂volume =
      ENNReal.ofReal (∫ τ in Icc t T, max (-h_real τ) 0 ∂volume) := by
    nth_rw 1 [← himg]
    rw [TauCeti.setLIntegral_image_reparamMap htT hc hw_meas hw_lo hw_hi
      measurableSet_Icc Subset.rfl]
    have hcongr : ∫⁻ τ in Icc t T, ENNReal.ofReal (w τ) * (-f_new (φ τ)).toENNReal ∂volume =
        ∫⁻ τ in Icc t T, ENNReal.ofReal (max (-h_real τ) 0) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hf_eq] with τ hτ hfeq
      rw [hfeq, prod_ofReal_neg_toENNReal_eq (hc.le.trans (hw_lo τ hτ))]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hneg_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  refine ⟨by rw [hl_neg]; exact ENNReal.ofReal_lt_top, ?_⟩
  rw [erealSetIntegral_def, hl_pos, hl_neg, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal]
  have hp_nn : 0 ≤ ∫ τ in Icc t T, max (h_real τ) 0 ∂volume :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ le_max_right _ _
  have hn_nn : 0 ≤ ∫ τ in Icc t T, max (-h_real τ) 0 ∂volume :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ le_max_right _ _
  rw [max_eq_left hp_nn, max_eq_left hn_nn, ← EReal.coe_sub]
  congr 1
  rw [← integral_sub hpos_int hneg_int]
  refine setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ ?_
  dsimp [h_real]
  rcases le_total 0 (w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal) with hτ | hτ <;>
    simp [hτ]

/-- Admissibility of the time-reparametrized pair $(y_* \circ \psi, (w \circ \psi)^{-1}
(u_* \circ \psi))$ when `reparamMap t w T = T` and the pulled-back integrand is real-integrable. -/
theorem isBolzaAdmissible_reparamInv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {t T c C : ℝ} {w : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hφT : TauCeti.reparamMap t w T = T)
    (hU : IsControlCone U) (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hg_top : g (y_star T) < ⊤)
    (hy_w11 : MemW11 t T y_star) (hu_meas : AEMeasurable u_star (volume.restrict (Icc t T)))
    (hy_deriv : ∀ᵐ s ∂volume.restrict (Icc t T), deriv y_star s = b (y_star s) (u_star s))
    (hy_t : y_star t = x)
    (hu_U : ∀ᵐ s ∂volume.restrict (Icc t T), u_star s ∈ U)
    (hy_S : ∀ s ∈ Icc t T, y_star s ∈ S)
    (hΛ_fin : ∀ᵐ τ ∂volume.restrict (Icc t T),
      Λ (TauCeti.reparamMap t w τ) (y_star τ) ((w τ)⁻¹ • u_star τ) < ⊤)
    (hΛ_int : IntegrableOn
      (fun τ ↦ w τ * (Λ (TauCeti.reparamMap t w τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal)
      (Icc t T) volume) :
    let ψ := TauCeti.reparamInv t T w
    IsBolzaAdmissible t T Λ b U S g x (y_star ∘ ψ) (fun u ↦ (w (ψ u))⁻¹ • u_star (ψ u)) := by
  intro ψ
  have hmaps : MapsTo ψ (Icc t T) (Icc t T) := by
    have h := TauCeti.reparamInv_mapsTo htT hc.le hw_meas hw_lo hw_hi
    rwa [hφT] at h
  have hψ_ac : AbsolutelyContinuousOnInterval ψ t T := by
    have h := TauCeti.absolutelyContinuousOnInterval_reparamInv htT hc hw_meas hw_lo hw_hi
    rwa [hφT] at h
  have hψ_mono : MonotoneOn ψ (uIcc t T) := by
    rw [uIcc_of_le htT]
    have h := (TauCeti.strictMonoOn_reparamInv htT hc hw_meas hw_lo hw_hi).monotoneOn
    rwa [hφT] at h
  have hy_ac : AbsolutelyContinuousOnInterval y_star t T := ((memW11_iff t T y_star).mp hy_w11).1
  have hy_new_ac : AbsolutelyContinuousOnInterval (y_star ∘ ψ) t T :=
    hy_ac.comp_monotoneOn hψ_ac hψ_mono (by rwa [uIcc_of_le htT])
  have hy_new_w11 : MemW11 t T (y_star ∘ ψ) := by
    rw [memW11_iff]
    refine ⟨hy_new_ac, memLp_one_iff_integrable.mpr ?_⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mp
      hy_new_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hψ_cont : ContinuousOn ψ (Icc t T) := by
    have h := (TauCeti.lipschitzOnWith_reparamInv htT hc hw_meas hw_lo hw_hi).continuousOn
    rwa [hφT] at h
  have hu_comp_meas : AEMeasurable (u_star ∘ ψ) (volume.restrict (Icc t T)) := by
    let u_b : ℝ → F := hu_meas.mk u_star
    have hcomp_ae : u_star ∘ ψ =ᵐ[volume.restrict (Icc t T)] u_b ∘ ψ := by
      have h := ae_comp_reparamInv_of_ae htT hc hw_meas hw_lo hw_hi hu_meas.ae_eq_mk
      rwa [hφT] at h
    exact (hu_meas.measurable_mk.comp_aemeasurable
      (hψ_cont.aemeasurable measurableSet_Icc)).congr hcomp_ae.symm
  have hw_comp_meas : AEMeasurable (fun u ↦ (w (ψ u))⁻¹) (volume.restrict (Icc t T)) := by
    let w_b : ℝ → ℝ := hw_meas.aemeasurable.mk w
    have hcomp_ae : (fun u ↦ w (ψ u)) =ᵐ[volume.restrict (Icc t T)] fun u ↦ w_b (ψ u) := by
      have h := ae_comp_reparamInv_of_ae htT hc hw_meas hw_lo hw_hi hw_meas.aemeasurable.ae_eq_mk
      rwa [hφT] at h
    exact ((hw_meas.aemeasurable.measurable_mk.comp_aemeasurable
      (hψ_cont.aemeasurable measurableSet_Icc)).congr hcomp_ae.symm).inv
  have hu_new_meas : AEMeasurable (fun u ↦ (w (ψ u))⁻¹ • u_star (ψ u))
      (volume.restrict (Icc t T)) :=
    hw_comp_meas.smul hu_comp_meas
  have hy_new_deriv : ∀ᵐ u ∂volume.restrict (Icc t T),
      deriv (y_star ∘ ψ) u = b (y_star (ψ u)) ((w (ψ u))⁻¹ • u_star (ψ u)) := by
    have hmono_Icc : MonotoneOn ψ (Icc t T) := by rwa [← uIcc_of_le htT]
    have hmaps_uIcc : MapsTo ψ (Icc t T) (uIcc t T) := by rwa [uIcc_of_le htT]
    have hchain := hy_ac.ae_deriv_comp_of_monotoneOn hψ_ac htT hmono_Icc hmaps_uIcc
    have hderiv_ψ : ∀ᵐ u ∂volume.restrict (Icc t T), HasDerivAt ψ ((w (ψ u))⁻¹) u := by
      have h := TauCeti.ae_hasDerivAt_reparamInv htT hc hw_meas hw_lo hw_hi
      rwa [hφT] at h
    have hderiv_y_pull : ∀ᵐ u ∂volume.restrict (Icc t T),
        deriv y_star (ψ u) = b (y_star (ψ u)) (u_star (ψ u)) := by
      have h := ae_comp_reparamInv_of_ae htT hc hw_meas hw_lo hw_hi hy_deriv
      rwa [hφT] at h
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv_ψ hderiv_y_pull ⊢
    filter_upwards [hchain, hderiv_ψ, hderiv_y_pull] with u hc_u hdψ hdy hu_mem
    have hu_uIcc : u ∈ uIcc t T := (uIcc_of_le htT).symm ▸ hu_mem
    rw [hc_u hu_uIcc, (hdψ hu_mem).deriv, hdy hu_mem, (b (y_star (ψ u))).map_smul]
  have hy_new_t : (y_star ∘ ψ) t = x := by
    rw [Function.comp_apply]
    dsimp only [ψ]
    rw [TauCeti.reparamInv_left htT hc hw_meas hw_lo hw_hi, hy_t]
  have hu_new_U : ∀ᵐ u ∂volume.restrict (Icc t T),
      (w (ψ u))⁻¹ • u_star (ψ u) ∈ U := by
    have hU_pull : ∀ᵐ u ∂volume.restrict (Icc t T), u_star (ψ u) ∈ U := by
      have h := ae_comp_reparamInv_of_ae htT hc hw_meas hw_lo hw_hi hu_U
      rwa [hφT] at h
    rw [isControlCone_iff] at hU
    filter_upwards [ae_restrict_mem measurableSet_Icc, hU_pull] with u hu huU
    exact hU (u_star (ψ u)) huU (w (ψ u))⁻¹ (inv_pos.mpr (hc.trans_le (hw_lo _ (hmaps hu))))
  have hy_new_S : ∀ u ∈ Icc t T, (y_star ∘ ψ) u ∈ S :=
    fun u hu ↦ hy_S (ψ u) (hmaps hu)
  have hint_eq := bolza_reparam_integral_eq htT hc hw_meas hw_lo hw_hi hφT hnb hΛ_fin hΛ_int
  have hcost_lt : bolzaCost t T Λ g (y_star ∘ ψ) (fun u ↦ (w (ψ u))⁻¹ • u_star (ψ u)) < ⊤ := by
    rw [bolzaCost_def, hint_eq.2]
    have hψ_T : ψ T = T := by
      have h := TauCeti.reparamInv_right htT hc hw_meas hw_lo hw_hi
      rwa [hφT] at h
    change ((∫ τ in Icc t T, w τ * (Λ (TauCeti.reparamMap t w τ) (y_star τ)
        ((w τ)⁻¹ • u_star τ)).toReal ∂volume : ℝ) : EReal) + g (y_star (ψ T)) < ⊤
    rw [hψ_T]
    exact EReal.add_lt_top (EReal.coe_ne_top _) hg_top.ne
  rw [isBolzaAdmissible_iff]
  exact ⟨hy_new_w11, hu_new_meas, hy_new_deriv, hy_new_t, hu_new_U, hy_new_S, hcost_lt⟩

/-- Exact real-valued Bolza cost formula under time reparametrization fixing $[t, T]$. -/
theorem bolzaCost_reparamInv {E F : Type*} [SMul ℝ F]
    {t T c C : ℝ} {w : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {g : E → EReal}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hφT : TauCeti.reparamMap t w T = T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hg_bot : g (y_star T) ≠ ⊥) (hg_top : g (y_star T) < ⊤)
    (hΛ_fin : ∀ᵐ τ ∂volume.restrict (Icc t T),
      Λ (TauCeti.reparamMap t w τ) (y_star τ) ((w τ)⁻¹ • u_star τ) < ⊤)
    (hΛ_int : IntegrableOn
      (fun τ ↦ w τ * (Λ (TauCeti.reparamMap t w τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal)
      (Icc t T) volume) :
    let φ := TauCeti.reparamMap t w
    let ψ := TauCeti.reparamInv t T w
    bolzaCost t T Λ g (y_star ∘ ψ) (fun u ↦ (w (ψ u))⁻¹ • u_star (ψ u)) =
      (((∫ τ in Icc t T, w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal ∂volume) +
        (g (y_star T)).toReal : ℝ) : EReal) := by
  intro φ ψ
  have hint_eq := bolza_reparam_integral_eq htT hc hw_meas hw_lo hw_hi hφT hnb hΛ_fin hΛ_int
  have hψ_T : ψ T = T := by
    have h := TauCeti.reparamInv_right htT hc hw_meas hw_lo hw_hi
    rwa [hφT] at h
  rw [bolzaCost_def, hint_eq.2]
  change ((∫ τ in Icc t T, w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal ∂volume :
      ℝ) : EReal) + g (y_star (ψ T)) = _
  rw [hψ_T]
  nth_rw 1 [(EReal.coe_toReal hg_top.ne hg_bot).symm]
  rw [← EReal.coe_add]

end ReparametrizationTransport

section W11Stability

private lemma exists_volume_threshold_setIntegral_norm_le {E : Type*} [NormedAddCommGroup E]
    {t T ε : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Icc t T) volume) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc t T → volume S ≤ ENNReal.ofReal η →
      ∫ s in S, ‖f s‖ ∂volume ≤ ε := by
  have hten := hf.norm.tendsto_setIntegral_nhds_zero (μ := volume.restrict (Icc t T))
    (s := fun S : Set ℝ ↦ S) Filter.tendsto_comap
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp (hten (Iio_mem_nhds hε))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hU_nhds
  let η : ℝ := (min δ 1).toReal / 2
  have hm_pos : 0 < min δ 1 := lt_min hδ_pos zero_lt_one
  have hm_top : min δ 1 ≠ ⊤ := (min_le_right δ 1 |>.trans_lt ENNReal.one_lt_top).ne
  have hη_pos : 0 < η := half_pos (ENNReal.toReal_pos hm_pos.ne' hm_top)
  refine ⟨η, hη_pos, fun S hS hS_sub hS_vol ↦ ?_⟩
  have hη_lt_min : ENNReal.ofReal η < min δ 1 := by
    rw [← ENNReal.ofReal_toReal hm_top]
    exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hm_pos.ne' hm_top) |>.mpr
      (half_lt_self (ENNReal.toReal_pos hm_pos.ne' hm_top))
  have hS_res : volume.restrict (Icc t T) S < δ := by
    rw [Measure.restrict_apply hS]
    exact (measure_mono inter_subset_left).trans_lt
      (hS_vol.trans_lt (hη_lt_min.trans_le (min_le_left _ _)))
  have hlt : ∫ s in S, ‖f s‖ ∂volume.restrict (Icc t T) < ε :=
    hU_sub (hδ_ball hS_res)
  have hres_eq : (volume.restrict (Icc t T)).restrict S = volume.restrict S := by
    rw [Measure.restrict_restrict hS, inter_eq_left.mpr hS_sub]
  rw [hres_eq] at hlt
  exact hlt.le

/-- Quantitative $W^{1,1}$ stability under small-mass bi-Lipschitz time reparametrizations:
for any $y_* \in W^{1,1}([t, T]; E)$, uniform bounds $0 < c_{\mathrm{lo}}$ and $1 \le
C_{\mathrm{hi}}$, and tolerance $\varepsilon > 0$, there exists $\delta > 0$ such that any
reparametrization speed $w$ with $c_{\mathrm{lo}} \le w \le C_{\mathrm{hi}}$ on $[t, T]$,
$\varphi(T) = T$, $w = 1$ outside $D \subseteq [t, T]$, $\mathrm{volume}(D) \le \delta$, and
$\int_{[t, T]} |w - 1| \le \delta$ satisfies
$\|y_* \circ \psi - y_*\|_{L^1([t, T])} + \|(y_* \circ \psi)' - y_*'\|_{L^1([t, T])}
\le \varepsilon$. -/
theorem exists_mass_threshold_w11_reparamInv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {t T c_lo C_hi ε : ℝ} {y_star : ℝ → E}
    (htT : t < T) (hc : 0 < c_lo) (h1C : 1 ≤ C_hi)
    (hy_w11 : MemW11 t T y_star) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {w : ℝ → ℝ} {D : Set ℝ},
      MeasurableSet D → D ⊆ Icc t T →
      AEStronglyMeasurable w (volume.restrict (Icc t T)) →
      (∀ s ∈ Icc t T, c_lo ≤ w s) → (∀ s ∈ Icc t T, w s ≤ C_hi) →
      TauCeti.reparamMap t w T = T →
      (∀ s ∈ Icc t T \ D, w s = 1) →
      volume D ≤ ENNReal.ofReal δ →
      (∫ s in Icc t T, |w s - 1| ∂volume) ≤ δ →
      let ψ := TauCeti.reparamInv t T w
      (∫ u in Icc t T, ‖(y_star ∘ ψ) u - y_star u‖ ∂volume) +
        (∫ u in Icc t T, ‖deriv (y_star ∘ ψ) u - deriv y_star u‖ ∂volume) ≤ ε := by
  have hTt : 0 < T - t := sub_pos.mpr htT
  have hC_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one h1C
  let ε_y : ℝ := ε / (4 * (T - t))
  have hε_y : 0 < ε_y := by positivity
  obtain ⟨η₁, hη₁, huc_y⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := t) (b := T)).uniformContinuousOn_of_continuous hy_w11.continuousOn)
    ε_y hε_y
  have hy_deriv_int : IntegrableOn (deriv y_star) (Icc t T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT.le).mp hy_w11.intervalIntegrable_deriv
  let ε_h : ℝ := ε / 16
  have hε_h : 0 < ε_h := by positivity
  obtain ⟨h, _, hh_sub_le, hh_cont, hh_int⟩ :=
    (hy_deriv_int.integrable_indicator measurableSet_Icc).exists_hasCompactSupport_integral_sub_le
      hε_h
  have hh_sub : ∫ s in Icc t T, ‖deriv y_star s - h s‖ ∂volume ≤ ε_h := by
    have hnorm_int : Integrable (fun s ↦ ‖(Icc t T).indicator (deriv y_star) s - h s‖) volume :=
      ((hy_deriv_int.integrable_indicator measurableSet_Icc).sub hh_int).norm
    have hle : ∫ s in Icc t T, ‖(Icc t T).indicator (deriv y_star) s - h s‖ ∂volume ≤
        ∫ s, ‖(Icc t T).indicator (deriv y_star) s - h s‖ ∂volume :=
      setIntegral_le_integral hnorm_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hcongr : ∫ s in Icc t T, ‖deriv y_star s - h s‖ ∂volume =
        ∫ s in Icc t T, ‖(Icc t T).indicator (deriv y_star) s - h s‖ ∂volume :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp [indicator_of_mem hs]
    rw [hcongr]
    exact hle.trans hh_sub_le
  let ε_h_uc : ℝ := ε / (16 * (T - t))
  have hε_h_uc : 0 < ε_h_uc := by positivity
  obtain ⟨η₂, hη₂, huc_h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := t) (b := T)).uniformContinuousOn_of_continuous hh_cont.continuousOn)
    ε_h_uc hε_h_uc
  obtain ⟨η₃, hη₃, hvol_dy⟩ := exists_volume_threshold_setIntegral_norm_le hy_deriv_int
    (ε := ε / 8) (by positivity)
  let δ : ℝ := min (min (η₁ / 2) (η₂ / 2)) (min η₃ (η₃ / C_hi))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun {w D} hD hD_sub hw_meas hw_lo hw_hi hφT hD_one hD_vol hw_mass ↦ ?_⟩
  intro ψ
  let φ := TauCeti.reparamMap t w
  have hmaps_ψ : MapsTo ψ (Icc t T) (Icc t T) := by
    have h := TauCeti.reparamInv_mapsTo htT.le hc.le hw_meas hw_lo hw_hi
    rwa [hφT] at h
  have hψ_ac : AbsolutelyContinuousOnInterval ψ t T := by
    have h := TauCeti.absolutelyContinuousOnInterval_reparamInv htT.le hc hw_meas hw_lo hw_hi
    rwa [hφT] at h
  have hψ_mono : MonotoneOn ψ (uIcc t T) := by
    rw [uIcc_of_le htT.le]
    have h := (TauCeti.strictMonoOn_reparamInv htT.le hc hw_meas hw_lo hw_hi).monotoneOn
    rwa [hφT] at h
  have hy_ac : AbsolutelyContinuousOnInterval y_star t T := ((memW11_iff t T y_star).mp hy_w11).1
  have hyψ_ac : AbsolutelyContinuousOnInterval (y_star ∘ ψ) t T :=
    hy_ac.comp_monotoneOn hψ_ac hψ_mono (by rwa [uIcc_of_le htT.le])
  have hyψ_deriv_int : IntegrableOn (deriv (y_star ∘ ψ)) (Icc t T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT.le).mp
      hyψ_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hyψ_cont : ContinuousOn (y_star ∘ ψ) (Icc t T) :=
    hyψ_ac.continuousOn.mono Icc_subset_uIcc
  have hy_sub_int : IntegrableOn (fun u ↦ ‖(y_star ∘ ψ) u - y_star u‖) (Icc t T) volume :=
    (hyψ_cont.sub hy_w11.continuousOn).norm.integrableOn_Icc
  have hy_term : ∫ u in Icc t T, ‖(y_star ∘ ψ) u - y_star u‖ ∂volume ≤ ε / 4 := by
    have hpt : ∀ u ∈ Icc t T, ‖(y_star ∘ ψ) u - y_star u‖ ≤ ε_y := by
      intro u hu
      have hdist : dist (ψ u) u < η₁ := by
        rw [Real.dist_eq]
        have hu' : u ∈ Icc t (TauCeti.reparamMap t w T) := by rwa [hφT]
        have hle1 := TauCeti.abs_reparamInv_sub_self_le htT.le hc.le hw_meas hw_lo hw_hi hu'
        have hδ_le : δ ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hδ_lt : δ < η₁ := hδ_le.trans_lt (half_lt_self hη₁)
        exact hle1.trans_lt (hw_mass.trans_lt hδ_lt)
      simpa [dist_eq_norm] using (huc_y (ψ u) (hmaps_ψ hu) u hu hdist).le
    calc ∫ u in Icc t T, ‖(y_star ∘ ψ) u - y_star u‖ ∂volume
        ≤ ∫ _ in Icc t T, ε_y ∂volume :=
          setIntegral_mono_on hy_sub_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc hpt
      _ = ε / 4 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le htT.le, smul_eq_mul]
          dsimp [ε_y]
          field_simp [hTt.ne']
  have hchain_ae : ∀ᵐ u ∂volume.restrict (Icc t T),
      deriv (y_star ∘ ψ) u = (w (ψ u))⁻¹ • deriv y_star (ψ u) := by
    have hmono_Icc : MonotoneOn ψ (Icc t T) := by rwa [← uIcc_of_le htT.le]
    have hmaps_uIcc : MapsTo ψ (Icc t T) (uIcc t T) := by rwa [uIcc_of_le htT.le]
    have hchain := hy_ac.ae_deriv_comp_of_monotoneOn hψ_ac htT.le hmono_Icc hmaps_uIcc
    have hderiv_ψ : ∀ᵐ u ∂volume.restrict (Icc t T), HasDerivAt ψ ((w (ψ u))⁻¹) u := by
      have h := TauCeti.ae_hasDerivAt_reparamInv htT.le hc hw_meas hw_lo hw_hi
      rwa [hφT] at h
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv_ψ ⊢
    filter_upwards [hchain, hderiv_ψ] with u hc_u hdψ hu_mem
    have hu_uIcc : u ∈ uIcc t T := (uIcc_of_le htT.le).symm ▸ hu_mem
    rw [hc_u hu_uIcc, (hdψ hu_mem).deriv]
  let D' : Set ℝ := φ '' D
  let S_c : Set ℝ := Icc t T \ D
  let S_c' : Set ℝ := φ '' S_c
  have hD'_meas : MeasurableSet D' :=
    TauCeti.measurableSet_image_reparamMap hc.le hw_meas hw_lo hw_hi hD hD_sub
  have hSc_meas : MeasurableSet S_c := measurableSet_Icc.diff hD
  have hSc'_meas : MeasurableSet S_c' :=
    TauCeti.measurableSet_image_reparamMap hc.le hw_meas hw_lo hw_hi hSc_meas sdiff_subset
  have himg_full : φ '' Icc t T = Icc t T := by
    rw [TauCeti.image_Icc_reparamMap htT.le hc.le hw_meas hw_lo hw_hi, hφT]
  have hD'_sub : D' ⊆ Icc t T := himg_full ▸ image_mono hD_sub
  have hSc'_sub : S_c' ⊆ Icc t T := himg_full ▸ image_mono sdiff_subset
  have hdisj : Disjoint D' S_c' := by
    have hinj := (TauCeti.strictMonoOn_reparamMap hc hw_meas hw_lo hw_hi).injOn
    rw [disjoint_left]
    rintro u ⟨τ₁, h₁, rfl⟩ ⟨τ₂, h₂, heq⟩
    exact h₂.2 (hinj (hD_sub h₁) (sdiff_subset h₂) heq.symm ▸ h₁)
  have hunion : D' ∪ S_c' = Icc t T := by
    rw [← image_union, union_sdiff_cancel hD_sub, himg_full]
  have hdiff_int : IntegrableOn (fun u ↦ ‖deriv (y_star ∘ ψ) u - deriv y_star u‖)
      (Icc t T) volume :=
    (hyψ_deriv_int.sub hy_deriv_int).norm
  have hsplit_D : ∫ u in Icc t T, ‖deriv (y_star ∘ ψ) u - deriv y_star u‖ ∂volume =
      (∫ u in D', ‖deriv (y_star ∘ ψ) u - deriv y_star u‖ ∂volume) +
        (∫ u in S_c', ‖deriv (y_star ∘ ψ) u - deriv y_star u‖ ∂volume) := by
    rw [← hunion, setIntegral_union hdisj hSc'_meas
      (hdiff_int.mono_set hD'_sub) (hdiff_int.mono_set hSc'_sub)]
  have hD_vol_eta : volume D ≤ ENNReal.ofReal η₃ :=
    hD_vol.trans (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_left _ _)))
  have hD'_vol : volume D' ≤ ENNReal.ofReal η₃ := by
    rw [TauCeti.volume_image_reparamMap htT.le hc hw_meas hw_lo hw_hi hD hD_sub]
    calc ∫⁻ τ in D, ENNReal.ofReal (w τ)
        ≤ ∫⁻ _ in D, ENNReal.ofReal C_hi :=
          setLIntegral_mono_ae' hD (Eventually.of_forall fun τ hτ ↦
            ENNReal.ofReal_le_ofReal (hw_hi τ (hD_sub hτ)))
      _ = ENNReal.ofReal C_hi * volume D := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ENNReal.ofReal C_hi * ENNReal.ofReal (η₃ / C_hi) := by
          refine mul_le_mul_right (hD_vol.trans ?_) _
          exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _))
      _ = ENNReal.ofReal η₃ := by
          rw [← ENNReal.ofReal_mul hC_pos.le, mul_div_cancel₀ _ hC_pos.ne']
  have hD'_term : ∫ u in D', ‖deriv (y_star ∘ ψ) u - deriv y_star u‖ ∂volume ≤ ε / 4 := by
    have htri : ∫ u in D', ‖deriv (y_star ∘ ψ) u - deriv y_star u‖ ∂volume ≤
        (∫ u in D', ‖deriv (y_star ∘ ψ) u‖ ∂volume) + (∫ u in D', ‖deriv y_star u‖ ∂volume) := by
      rw [← integral_add (hyψ_deriv_int.mono_set hD'_sub).norm (hy_deriv_int.mono_set hD'_sub).norm]
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hyψ_deriv_int.mono_set hD'_sub).norm.add (hy_deriv_int.mono_set hD'_sub).norm)
        (Eventually.of_forall fun _ ↦ norm_sub_le _ _)
    have h2 : ∫ u in D', ‖deriv y_star u‖ ∂volume ≤ ε / 8 :=
      hvol_dy D' hD'_meas hD'_sub hD'_vol
    have h1_cov : ∫ u in D', ‖deriv (y_star ∘ ψ) u‖ ∂volume =
        ∫ τ in D, ‖deriv y_star τ‖ ∂volume := by
      rw [TauCeti.setIntegral_image_reparamMap htT.le hc hw_meas hw_lo hw_hi hD hD_sub]
      refine setIntegral_congr_ae hD ?_
      let N : Set ℝ := {u ∈ Icc t T | deriv (y_star ∘ ψ) u ≠ (w (ψ u))⁻¹ • deriv y_star (ψ u)}
      have hN0 : volume N = 0 := by
        rw [ae_restrict_iff' measurableSet_Icc] at hchain_ae
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hchain_ae] with u hu ⟨hu_mem, hne⟩
        exact hne (hu hu_mem)
      have hae_φ := ae_not_mem_null_of_comp_reparamMap htT.le hc hw_meas hw_lo hw_hi hN0
      have hmaps_φ : MapsTo φ (Icc t T) (Icc t T) := by
        nth_rw 2 [← himg_full]
        exact mapsTo_image _ _
      rw [ae_restrict_iff' measurableSet_Icc] at hae_φ
      filter_upwards [hae_φ] with τ hτ hτD
      have hτ_mem : τ ∈ Icc t T := hD_sub hτD
      have hchain_φ : deriv (y_star ∘ ψ) (φ τ) =
          (w (ψ (φ τ)))⁻¹ • deriv y_star (ψ (φ τ)) := by
        by_contra hne
        exact hτ hτ_mem ⟨hmaps_φ hτ_mem, hne⟩
      have hinv : ψ (φ τ) = τ := TauCeti.reparamInv_reparamMap hc hw_meas hw_lo hw_hi τ hτ_mem
      rw [hchain_φ, hinv, smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr
        (hc.trans_le (hw_lo τ hτ_mem))).le, ← mul_assoc,
        mul_inv_cancel₀ (hc.trans_le (hw_lo τ hτ_mem)).ne', one_mul]
    have h1 : ∫ u in D', ‖deriv (y_star ∘ ψ) u‖ ∂volume ≤ ε / 8 := by
      rw [h1_cov]; exact hvol_dy D hD hD_sub hD_vol_eta
    linarith
  have hSc'_term : ∫ u in S_c', ‖deriv (y_star ∘ ψ) u - deriv y_star u‖ ∂volume ≤ 3 * ε / 16 := by
    have hae_deriv_Sc' : ∀ᵐ u ∂volume.restrict S_c',
        deriv (y_star ∘ ψ) u = deriv y_star (ψ u) := by
      have hchain_sub := ae_restrict_of_ae_restrict_of_subset hSc'_sub hchain_ae
      filter_upwards [ae_restrict_mem hSc'_meas, hchain_sub] with u hu hch
      rcases hu with ⟨τ, hτ_mem, rfl⟩
      have hinv : ψ (φ τ) = τ :=
        TauCeti.reparamInv_reparamMap hc hw_meas hw_lo hw_hi τ (sdiff_subset hτ_mem)
      rw [hch, hinv, hD_one τ hτ_mem, inv_one, one_smul]
    have hae_eq_Sc' : ∀ᵐ u ∂volume.restrict S_c',
        ‖deriv (y_star ∘ ψ) u - deriv y_star u‖ = ‖deriv y_star (ψ u) - deriv y_star u‖ :=
      hae_deriv_Sc'.mono fun _ h ↦ by rw [h]
    have h_rew : ∫ u in S_c', ‖deriv (y_star ∘ ψ) u - deriv y_star u‖ ∂volume =
        ∫ u in S_c', ‖deriv y_star (ψ u) - deriv y_star u‖ ∂volume :=
      setIntegral_congr_ae hSc'_meas ((ae_restrict_iff' hSc'_meas).mp hae_eq_Sc')
    have hψ_cont : ContinuousOn ψ (Icc t T) := by
      have h := (TauCeti.lipschitzOnWith_reparamInv htT.le hc hw_meas hw_lo hw_hi).continuousOn
      rwa [hφT] at h
    have hdy_ψ_meas : AEStronglyMeasurable (fun u ↦ deriv y_star (ψ u))
        (volume.restrict S_c') :=
      (hyψ_deriv_int.mono_set hSc'_sub).aestronglyMeasurable.congr hae_deriv_Sc'
    have h_diff_ψ_lint :
        ∫⁻ u in S_c', ENNReal.ofReal ‖deriv y_star (ψ u) - h (ψ u)‖ ∂volume ≤
          ENNReal.ofReal ε_h := by
      rw [TauCeti.setLIntegral_image_reparamMap htT.le hc hw_meas hw_lo hw_hi hSc_meas sdiff_subset]
      have hcongr_l :
          ∫⁻ τ in S_c, ENNReal.ofReal (w τ) *
              ENNReal.ofReal ‖deriv y_star (ψ (φ τ)) - h (ψ (φ τ))‖ ∂volume =
            ∫⁻ τ in S_c, ENNReal.ofReal ‖deriv y_star τ - h τ‖ ∂volume := by
        refine setLIntegral_congr_fun hSc_meas fun τ hτ ↦ ?_
        have hτ_Icc : τ ∈ Icc t T := sdiff_subset hτ
        have hinv : ψ (φ τ) = τ := TauCeti.reparamInv_reparamMap hc hw_meas hw_lo hw_hi τ hτ_Icc
        rw [hD_one τ hτ, ENNReal.ofReal_one, one_mul, hinv]
      rw [hcongr_l]
      refine (lintegral_mono_set sdiff_subset).trans ?_
      have hnorm_int : IntegrableOn (fun τ ↦ ‖deriv y_star τ - h τ‖) (Icc t T) volume :=
        (hy_deriv_int.sub hh_int.integrableOn).norm
      rw [← ofReal_integral_eq_lintegral_ofReal hnorm_int
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hh_sub
    have h_diff_ψ_aesm :
        AEStronglyMeasurable (fun u ↦ ‖deriv y_star (ψ u) - h (ψ u)‖)
          (volume.restrict S_c') :=
      (hdy_ψ_meas.sub
        (((hh_cont.continuousOn.comp hψ_cont hmaps_ψ).mono hSc'_sub).aestronglyMeasurable
          hSc'_meas)).norm
    have h_diff_ψ_int : IntegrableOn (fun u ↦ ‖deriv y_star (ψ u) - h (ψ u)‖) S_c' volume := by
      refine ⟨h_diff_ψ_aesm, ?_⟩
      have hhas : ∫⁻ u in S_c', ‖‖deriv y_star (ψ u) - h (ψ u)‖‖ₑ ∂volume =
          ∫⁻ u in S_c', ENNReal.ofReal ‖deriv y_star (ψ u) - h (ψ u)‖ ∂volume := by
        refine setLIntegral_congr_fun hSc'_meas fun u _ ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
      rw [HasFiniteIntegral, hhas]
      exact h_diff_ψ_lint.trans_lt ENNReal.ofReal_lt_top
    have h_term1 : ∫ u in S_c', ‖deriv y_star (ψ u) - h (ψ u)‖ ∂volume ≤ ε_h := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        h_diff_ψ_aesm]
      exact ENNReal.toReal_le_of_le_ofReal hε_h.le h_diff_ψ_lint
    have h_diff_h_int : IntegrableOn (fun u ↦ ‖h (ψ u) - h u‖) (Icc t T) volume :=
      (((hh_cont.continuousOn.comp hψ_cont hmaps_ψ).sub
        hh_cont.continuousOn).norm).integrableOn_Icc
    have h_term2 : ∫ u in S_c', ‖h (ψ u) - h u‖ ∂volume ≤ ε / 16 := by
      have hpt : ∀ u ∈ Icc t T, ‖h (ψ u) - h u‖ ≤ ε_h_uc := by
        intro u hu
        have hdist : dist (ψ u) u < η₂ := by
          rw [Real.dist_eq]
          have hu' : u ∈ Icc t (TauCeti.reparamMap t w T) := by rwa [hφT]
          have hle1 := TauCeti.abs_reparamInv_sub_self_le htT.le hc.le hw_meas hw_lo hw_hi hu'
          have hδ_le : δ ≤ η₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
          have hδ_lt : δ < η₂ := hδ_le.trans_lt (half_lt_self hη₂)
          exact hle1.trans_lt (hw_mass.trans_lt hδ_lt)
        simpa [dist_eq_norm] using (huc_h (ψ u) (hmaps_ψ hu) u hu hdist).le
      calc ∫ u in S_c', ‖h (ψ u) - h u‖ ∂volume
          ≤ ∫ u in Icc t T, ‖h (ψ u) - h u‖ ∂volume :=
            setIntegral_mono_set h_diff_h_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
              hSc'_sub.eventuallySubset
        _ ≤ ∫ _ in Icc t T, ε_h_uc ∂volume :=
            setIntegral_mono_on h_diff_h_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc hpt
        _ = ε / 16 := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le htT.le, smul_eq_mul]
            dsimp [ε_h_uc]
            field_simp [hTt.ne']
    have h_diff_3_int : IntegrableOn (fun u ↦ ‖h u - deriv y_star u‖) (Icc t T) volume :=
      (hh_int.integrableOn.sub hy_deriv_int).norm
    have h_term3 : ∫ u in S_c', ‖h u - deriv y_star u‖ ∂volume ≤ ε_h := by
      calc ∫ u in S_c', ‖h u - deriv y_star u‖ ∂volume
          ≤ ∫ u in Icc t T, ‖h u - deriv y_star u‖ ∂volume :=
            setIntegral_mono_set h_diff_3_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
              hSc'_sub.eventuallySubset
        _ = ∫ u in Icc t T, ‖deriv y_star u - h u‖ ∂volume :=
            setIntegral_congr_fun measurableSet_Icc fun u _ ↦ norm_sub_rev _ _
        _ ≤ ε_h := hh_sub
    have hsum_int : IntegrableOn
        (fun u ↦ ‖deriv y_star (ψ u) - h (ψ u)‖ + ‖h (ψ u) - h u‖ + ‖h u - deriv y_star u‖)
        S_c' volume :=
      (h_diff_ψ_int.add (h_diff_h_int.mono_set hSc'_sub)).add (h_diff_3_int.mono_set hSc'_sub)
    have h_lhs_int : IntegrableOn (fun u ↦ ‖deriv y_star (ψ u) - deriv y_star u‖) S_c' volume := by
      refine hsum_int.mono' (hdy_ψ_meas.sub (hy_deriv_int.aestronglyMeasurable.mono_set
        hSc'_sub)).norm ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_le_norm_sub_add_norm_sub (deriv y_star (ψ u)) (h (ψ u)) (deriv y_star u),
        norm_sub_le_norm_sub_add_norm_sub (h (ψ u)) (h u) (deriv y_star u)]
    have htri_Sc' : ∫ u in S_c', ‖deriv y_star (ψ u) - deriv y_star u‖ ∂volume ≤
        (∫ u in S_c', ‖deriv y_star (ψ u) - h (ψ u)‖ ∂volume) +
          (∫ u in S_c', ‖h (ψ u) - h u‖ ∂volume) +
          (∫ u in S_c', ‖h u - deriv y_star u‖ ∂volume) := by
      have h_eq : ∫ u in S_c',
          (‖deriv y_star (ψ u) - h (ψ u)‖ + ‖h (ψ u) - h u‖ + ‖h u - deriv y_star u‖) ∂volume =
          (∫ u in S_c', ‖deriv y_star (ψ u) - h (ψ u)‖ ∂volume) +
            (∫ u in S_c', ‖h (ψ u) - h u‖ ∂volume) +
            (∫ u in S_c', ‖h u - deriv y_star u‖ ∂volume) := by
        rw [integral_add (f := fun u ↦ ‖deriv y_star (ψ u) - h (ψ u)‖ + ‖h (ψ u) - h u‖)
            (g := fun u ↦ ‖h u - deriv y_star u‖)
            (h_diff_ψ_int.add (h_diff_h_int.mono_set hSc'_sub)) (h_diff_3_int.mono_set hSc'_sub),
          integral_add (f := fun u ↦ ‖deriv y_star (ψ u) - h (ψ u)‖)
            (g := fun u ↦ ‖h (ψ u) - h u‖)
            h_diff_ψ_int (h_diff_h_int.mono_set hSc'_sub)]
      rw [← h_eq]
      refine setIntegral_mono_on h_lhs_int hsum_int hSc'_meas fun u _ ↦ ?_
      linarith [norm_sub_le_norm_sub_add_norm_sub (deriv y_star (ψ u)) (h (ψ u)) (deriv y_star u),
        norm_sub_le_norm_sub_add_norm_sub (h (ψ u)) (h u) (deriv y_star u)]
    rw [h_rew]
    dsimp [ε_h] at h_term1 h_term3
    linarith
  linarith

end W11Stability

end OptimalControl
