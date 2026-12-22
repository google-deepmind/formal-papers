/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Sobolev.GagliardoWsp

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Calculus.GraphFlattening.Mollification
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bounded Compactly Supported Fractional Extension on Lipschitz Domains

For bounded Lipschitz domains $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) and fractional order
$s \in (0, 1)$, this module constructs a bounded, compactly supported extension operator
$W^{s,2}(\Omega) \to W^{s,2}(\mathbb{R}^n)$ under standard Lean axioms:

* `MeasureTheory.exists_fractional_extension_of_isBoundedLipschitzDomain`: given any bounded
  Lipschitz domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) and $s \in (0, 1)$, there exist a
  radius $R_0 > 0$ and a constant $C > 0$ such that every $u \in W^{s,2}(\Omega)$ admits an
  extension $Eu \in W^{s,2}(\mathbb{R}^n)$ supported inside $B(0, R_0)$, agreeing with $u$
  Lebesgue-almost everywhere on $\Omega$, and satisfying
  $\lVert Eu \rVert_{W^{s,2}(\mathbb{R}^n)} \le C \lVert u \rVert_{W^{s,2}(\Omega)}$,
  constructed via local Lipschitz boundary charts, bi-Lipschitz graph flattening, even reflection
  across the flattened boundary, and a smooth partition of unity.

## Main declarations

* `MeasureTheory.exists_fractional_extension_of_isBoundedLipschitzDomain`

## References

* Joshua M. Siktar, *Existence of Solutions for Fractional Optimal Control Problems with
  Superlinear-subcritical Controls*, arXiv:2408.09586 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Fractional Extension on Bounded Lipschitz Domains -/

section ExtensionHelpers

private lemma exists_pos_dist_le_of_isCompact_subset_isOpen {F : Type*} [PseudoMetricSpace F]
    {K W : Set F} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∉ W, δ ≤ dist x y := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, by simp⟩
  rcases (Wᶜ : Set F).eq_empty_or_nonempty with hWc | hWcne
  · refine ⟨1, zero_lt_one, fun _ _ y hy ↦ False.elim ?_⟩
    have : y ∈ (∅ : Set F) := hWc ▸ hy; exact this
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Wᶜ).continuousOn
  have hx₀_pos : 0 < Metric.infDist x₀ Wᶜ :=
    (hW.isClosed_compl.notMem_iff_infDist_pos hWcne).mp fun h ↦ h (hKW hx₀K)
  exact ⟨Metric.infDist x₀ Wᶜ, hx₀_pos, fun x hxK y hyW ↦
    (hx₀min hxK).trans (Metric.infDist_le_dist_of_mem hyW)⟩

private lemma setLIntegral_compl_ball_enorm_rpow_lt_top {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F]
    [BorelSpace F] {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    ∫⁻ h in (ball (0 : F) R)ᶜ, ‖h‖ₑ ^ (-((Module.finrank ℝ F : ℝ) + α)) ∂volume < ⊤ := by
  have hint : IntegrableOn (fun h : F ↦ ‖h‖ ^ (-((Module.finrank ℝ F : ℝ) + α)))
      (closedBall (0 : F) (R / 2))ᶜ (volume : Measure F) :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := F) (mu := volume)
      (half_pos hR)).mpr (by linarith)
  have hlt : ∫⁻ h in (closedBall (0 : F) (R / 2))ᶜ,
      ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ F : ℝ) + α))) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_mono_set (compl_subset_compl.mpr
    (closedBall_subset_ball (half_lt_self hR)))).trans_lt ((lintegral_congr_ae ?_).trans_lt hlt)
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with h hh
  have hh0 : 0 < ‖h‖ := (half_pos hR).trans (by simpa [mem_closedBall_zero_iff] using hh)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh0]

private lemma setLIntegral_ball_enorm_rpow_lt_top {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {s R : ℝ} (hs1 : s < 1) (hR : 0 ≤ R) :
    ∫⁻ h in ball (0 : F) R, ‖h‖ₑ ^ ((2 : ℝ) - ((Module.finrank ℝ F : ℝ) + 2 * s)) ∂volume < ⊤ := by
  have h0 := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := F) (mu := volume)
    (by nlinarith : -(Module.finrank ℝ F : ℝ) < (2 : ℝ) - ((Module.finrank ℝ F : ℝ) + 2 * s)) hR 0
  have heq : ∫⁻ h in closedBall (0 : F) R,
      ‖h‖ₑ ^ ((2 : ℝ) - ((Module.finrank ℝ F : ℝ) + 2 * s)) ∂volume =
      ∫⁻ h in closedBall (0 : F) R,
        ‖(0 : F) - h‖ₑ ^ ((2 : ℝ) - ((Module.finrank ℝ F : ℝ) + 2 * s)) ∂volume :=
    lintegral_congr fun h ↦ by simp [zero_sub]
  exact (lintegral_mono_set ball_subset_closedBall).trans_lt
    (by rw [heq, h0]; exact ENNReal.ofReal_lt_top)

private lemma gagliardoEnergy_comp_affineIsometryEquiv {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [MeasurableSpace F₂] [BorelSpace F₂]
    (e : F₁ ≃ᵃⁱ[ℝ] F₂) (p s : ℝ) (Ω : Set F₁) (u : F₁ → ℝ) :
    TauCeti.gagliardoEnergy p s (e '' Ω) (fun z ↦ u (e.symm z)) =
      TauCeti.gagliardoEnergy p s Ω u := by
  have hpre : e.symm ⁻¹' Ω = e '' Ω := (e.toEquiv.image_eq_preimage_symm Ω).symm
  rw [TauCeti.gagliardoEnergy_def, TauCeti.gagliardoEnergy_def,
    e.linearIsometryEquiv.finrank_eq.symm]
  conv_rhs => rw [← e.symm.measurePreserving.setLIntegral_comp_preimage_emb
    e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  rw [← hpre]; refine lintegral_congr fun x ↦ ?_
  conv_rhs => rw [← e.symm.measurePreserving.setLIntegral_comp_preimage_emb
    e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine lintegral_congr fun y ↦ ?_
  have hdist : ‖e (e.symm x) - e (e.symm y)‖ₑ = ‖e.symm x - e.symm y‖ₑ := by
    rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, e.isometry.edist_eq]
  rw [e.apply_symm_apply, e.apply_symm_apply] at hdist; rw [hdist]

private lemma wspNorm_comp_affineIsometryEquiv {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [MeasurableSpace F₂] [BorelSpace F₂]
    (e : F₁ ≃ᵃⁱ[ℝ] F₂) (p s : ℝ) (Ω : Set F₁) (u : F₁ → ℝ) :
    TauCeti.wspNorm p s (e '' Ω) (fun z ↦ u (e.symm z)) = TauCeti.wspNorm p s Ω u := by
  have hpre : e.symm ⁻¹' Ω = e '' Ω := (e.toEquiv.image_eq_preimage_symm Ω).symm
  rw [TauCeti.wspNorm_def, TauCeti.wspNorm_def, gagliardoEnergy_comp_affineIsometryEquiv]; congr 2
  conv_rhs => rw [← e.symm.measurePreserving.setLIntegral_comp_preimage_emb
    e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  rw [← hpre]

private lemma memWsp_comp_affineIsometryEquiv_iff {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [MeasurableSpace F₂] [BorelSpace F₂]
    (e : F₁ ≃ᵃⁱ[ℝ] F₂) (p s : ℝ) (Ω : Set F₁) (u : F₁ → ℝ) :
    TauCeti.MemWsp p s (e '' Ω) (fun z ↦ u (e.symm z)) ↔ TauCeti.MemWsp p s Ω u := by
  have hpre : e.symm ⁻¹' Ω = e '' Ω := (e.toEquiv.image_eq_preimage_symm Ω).symm
  have hmp_res : MeasurePreserving e.symm (volume.restrict (e '' Ω)) (volume.restrict Ω) := by
    rw [← hpre]; exact e.symm.measurePreserving.restrict_preimage_emb
      e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding Ω
  rw [TauCeti.memWsp_def, TauCeti.memWsp_def, gagliardoEnergy_comp_affineIsometryEquiv]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ h.comp_measurePreserving hmp_res⟩
  have hcomp : u = (fun z ↦ u (e.symm z)) ∘ e := funext fun x ↦ by simp
  rw [hcomp]; exact h.comp_measurePreserving (hmp_res.symm e.symm.toHomeomorph.toMeasurableEquiv)

private lemma gagliardoEnergy_comp_biLipschitz_mp {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (Φ : F ≃ₜ F) (hΦ_mp : MeasurePreserving Φ volume volume)
    {K : ℝ≥0} (hK1 : (1 : ℝ) ≤ K) (hΦ_lip : LipschitzWith K Φ)
    {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (S : Set F) (u : F → ℝ) :
    TauCeti.gagliardoEnergy p s S (fun x ↦ u (Φ x)) ≤
      ENNReal.ofReal ((K : ℝ) ^ ((Module.finrank ℝ F : ℝ) + p * s)) *
        TauCeti.gagliardoEnergy p s (Φ '' S) u := by
  set d : ℕ := Module.finrank ℝ F
  have hexp_nn : 0 ≤ (d : ℝ) + p * s := by positivity
  have hKc : ENNReal.ofReal ((K : ℝ) ^ ((d : ℝ) + p * s)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [TauCeti.gagliardoEnergy_def, TauCeti.gagliardoEnergy_def, ← lintegral_const_mul' _ _ hKc]
  have hpre : Φ ⁻¹' (Φ '' S) = S := Φ.preimage_image S
  conv_rhs => rw [← hΦ_mp.setLIntegral_comp_preimage_emb Φ.toMeasurableEquiv.measurableEmbedding]
  rw [hpre]; refine lintegral_mono fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ hKc]
  conv_rhs => rw [← hΦ_mp.setLIntegral_comp_preimage_emb Φ.toMeasurableEquiv.measurableEmbedding]
  rw [hpre]; refine lintegral_mono fun y ↦ ?_
  have hKc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((K : ℝ) ^ ((d : ℝ) + p * s)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le hK1) _)
  rw [← mul_div_assoc, mul_comm (ENNReal.ofReal _),
    ← ENNReal.mul_div_mul_right _ _ hKc_pos.ne' hKc]
  refine ENNReal.div_le_div_left ?_ _
  have hdist : ‖Φ x - Φ y‖ₑ ≤ ENNReal.ofReal (K : ℝ) * ‖x - y‖ₑ := by
    rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
    simpa [ENNReal.ofReal_coe_nnreal] using hΦ_lip x y
  calc ‖Φ x - Φ y‖ₑ ^ ((d : ℝ) + p * s)
      ≤ (ENNReal.ofReal (K : ℝ) * ‖x - y‖ₑ) ^ ((d : ℝ) + p * s) :=
        ENNReal.rpow_le_rpow hdist hexp_nn
    _ = ENNReal.ofReal (K : ℝ) ^ ((d : ℝ) + p * s) * ‖x - y‖ₑ ^ ((d : ℝ) + p * s) :=
        ENNReal.mul_rpow_of_nonneg _ _ hexp_nn
    _ = ‖x - y‖ₑ ^ ((d : ℝ) + p * s) * ENNReal.ofReal ((K : ℝ) ^ ((d : ℝ) + p * s)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hK1) hexp_nn, mul_comm]

private lemma enorm_add_sq_le (a b : ℝ) :
    ‖a + b‖ₑ ^ (2 : ℝ) ≤ 4 * (‖a‖ₑ ^ (2 : ℝ) + ‖b‖ₑ ^ (2 : ℝ)) := by
  have htri : ‖a + b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ :=
    (eNorm_add_le a b).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
      (two_mul _).symm)
  have h2 : (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 := by norm_num
  calc ‖a + b‖ₑ ^ (2 : ℝ) ≤ (2 * max ‖a‖ₑ ‖b‖ₑ) ^ (2 : ℝ) := ENNReal.rpow_le_rpow htri zero_le_two
    _ = 4 * (max ‖a‖ₑ ‖b‖ₑ) ^ (2 : ℝ) := by rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, h2]
    _ ≤ 4 * (‖a‖ₑ ^ (2 : ℝ) + ‖b‖ₑ ^ (2 : ℝ)) := mul_le_mul_right (by
        rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add) 4

private lemma gagliardoEnergy_indicator_mul_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Nontrivial F] [MeasurableSpace F] [BorelSpace F]
    {U H W K : Set F} (hU : U = W ∩ H) (hW : IsOpen W) (hH : MeasurableSet H)
    (hK : IsCompact K) (hKW : K ⊆ W)
    {ψ : F → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ_lip : ∀ x y : F, |ψ x - ψ y| ≤ M * ‖x - y‖)
    (hψ_bd : ∀ x : F, |ψ x| ≤ 1)
    (hψ_supp : ∀ x ∉ K, ψ x = 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C > 0, ∀ v : F → ℝ, AEStronglyMeasurable v (volume.restrict U) →
      TauCeti.gagliardoEnergy 2 s H (U.indicator (fun x ↦ ψ x * v x)) ≤
        ENNReal.ofReal C *
          (∫⁻ x in U, ‖v x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s U v) := by
  set d : ℕ := Module.finrank ℝ F
  have hU_meas : MeasurableSet U := hU ▸ hW.measurableSet.inter hH
  have hUH : U ⊆ H := hU ▸ inter_subset_right
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_le_of_isCompact_subset_isOpen hK hW hKW
  set I_near : ℝ≥0∞ :=
    ∫⁻ h in ball (0 : F) 1, ‖h‖ₑ ^ ((2 : ℝ) - ((d : ℝ) + 2 * s)) ∂volume
  set I_far : ℝ≥0∞ :=
    ∫⁻ h in (ball (0 : F) 1)ᶜ, ‖h‖ₑ ^ (-((d : ℝ) + 2 * s)) ∂volume
  set I_ext : ℝ≥0∞ :=
    ∫⁻ h in (ball (0 : F) δ)ᶜ, ‖h‖ₑ ^ (-((d : ℝ) + 2 * s)) ∂volume
  have hI_near : I_near < ⊤ := setLIntegral_ball_enorm_rpow_lt_top hs1 zero_le_one
  have hI_far : I_far < ⊤ :=
    setLIntegral_compl_ball_enorm_rpow_lt_top (mul_pos two_pos hs0) zero_lt_one
  have hI_ext : I_ext < ⊤ :=
    setLIntegral_compl_ball_enorm_rpow_lt_top (mul_pos two_pos hs0) hδ_pos
  set C₀ : ℝ≥0∞ := 4 * (ENNReal.ofReal (M ^ 2) * I_near + 4 * I_far) + 2 * I_ext + 4
  have hC₀_lt : C₀ < ⊤ := by
    have h1 : ENNReal.ofReal (M ^ 2) * I_near < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_near
    have h2 : (4 : ℝ≥0∞) * I_far < ⊤ := ENNReal.mul_lt_top (by norm_num) hI_far
    have h3 : (2 : ℝ≥0∞) * I_ext < ⊤ := ENNReal.mul_lt_top (by norm_num) hI_ext
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨h1, h2⟩), h3⟩, by norm_num⟩
  refine ⟨C₀.toReal + 1, by positivity, fun v hv ↦ ?_⟩
  have hC₀_le : C₀ ≤ ENNReal.ofReal (C₀.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hC₀_lt.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hv_ae : v =ᵐ[volume.restrict U] hv.mk v := hv.ae_eq_mk
  have hw_ae : U.indicator (fun x ↦ ψ x * v x) =ᵐ[volume.restrict H]
      U.indicator (fun x ↦ ψ x * hv.mk v x) := by
    have h1 : ∀ᵐ x ∂volume.restrict H, x ∈ U → v x = hv.mk v x :=
      (ae_restrict_iff' hU_meas).mp (by
        rw [Measure.restrict_restrict hU_meas, inter_eq_left.mpr hUH]; exact hv_ae)
    filter_upwards [h1] with x hx
    by_cases hxU : x ∈ U
    · simp [hxU, hx hxU]
    · simp [hxU]
  have hlp_eq : ∫⁻ x in U, ‖v x‖ₑ ^ (2 : ℝ) ∂volume =
      ∫⁻ x in U, ‖hv.mk v x‖ₑ ^ (2 : ℝ) ∂volume :=
    lintegral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  set v' : F → ℝ := hv.mk v
  have hv'_m : Measurable v' := hv.measurable_mk
  rw [TauCeti.gagliardoEnergy_congr_ae hw_ae, hlp_eq,
    TauCeti.gagliardoEnergy_congr_ae hv_ae]
  let hM_nn : ℝ≥0 := ⟨M, hM⟩
  have hψ_m : Measurable ψ :=
    (LipschitzWith.of_dist_le_mul (K := hM_nn) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact hψ_lip x y).continuous.measurable
  let w : F → ℝ := U.indicator (fun x ↦ ψ x * v' x)
  have hw_m : Measurable w := (hψ_m.mul hv'_m).indicator hU_meas
  have hker_m : Measurable fun z : F × F ↦
      ‖w z.1 - w z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((d : ℝ) + 2 * s) :=
    ((((hw_m.comp measurable_fst).sub (hw_m.comp measurable_snd)).eNorm).pow_const 2).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hsplit_inner : ∀ x : F,
      ∫⁻ y in H, ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume =
        (∫⁻ y in U, ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume) +
        ∫⁻ y in H \ U, ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume := fun x ↦ by
    rw [← lintegral_add_compl _ hU_meas, Measure.restrict_restrict hU_meas,
      Measure.restrict_restrict hU_meas.compl, inter_eq_left.mpr hUH, Set.sdiff_eq_compl_inter]
  have hsplit_outer : TauCeti.gagliardoEnergy 2 s H w =
      (∫⁻ x in U, ∫⁻ y in U,
          ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume) +
      (∫⁻ x in U, ∫⁻ y in H \ U,
          ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume) +
      (∫⁻ x in H \ U, ∫⁻ y in U,
          ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume) +
      ∫⁻ x in H \ U, ∫⁻ y in H \ U,
          ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume := by
    rw [TauCeti.gagliardoEnergy_def]
    change (∫⁻ x in H, ∫⁻ y in H,
        ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume) = _
    simp_rw [hsplit_inner]
    rw [← lintegral_add_compl _ hU_meas, Measure.restrict_restrict hU_meas,
      Measure.restrict_restrict hU_meas.compl, inter_eq_left.mpr hUH, Set.sdiff_eq_compl_inter,
      lintegral_add_left (hker_m.lintegral_prod_right' (ν := volume.restrict U)),
      lintegral_add_left (hker_m.lintegral_prod_right' (ν := volume.restrict U))]
    simp only [add_assoc]
  have h_hh : ∫⁻ x in H \ U, ∫⁻ y in H \ U,
      ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume = 0 := by
    refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
    filter_upwards [ae_restrict_mem (hH.diff hU_meas)] with x hx
    refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
    filter_upwards [ae_restrict_mem (hH.diff hU_meas)] with y hy
    simp [w, indicator_of_notMem hx.2, indicator_of_notMem hy.2]
  have h_uh : ∫⁻ x in U, ∫⁻ y in H \ U,
      ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume ≤
      I_ext * ∫⁻ x in U, ‖v' x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_const_mul _ (hv'_m.eNorm.pow_const 2)]
    refine setLIntegral_mono' hU_meas fun x hxU ↦ ?_
    by_cases hxK : x ∈ K
    · have hsub : H \ U ⊆ (ball x δ)ᶜ := fun y hy ↦ by
        rw [mem_compl_iff, mem_ball, dist_comm, not_lt]
        exact hδ x hxK y fun hyW ↦ hy.2 (hU ▸ ⟨hyW, hy.1⟩)
      have hbd_x : ‖w x‖ₑ ≤ ‖v' x‖ₑ := by
        simp only [w, indicator_of_mem hxU, eNorm_mul]
        exact mul_le_of_le_one_left' (by
          simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hψ_bd x))
      calc ∫⁻ y in H \ U, ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume
          ≤ ∫⁻ y in H \ U, ‖v' x‖ₑ ^ (2 : ℝ) * ‖x - y‖ₑ ^ (-((d : ℝ) + 2 * s)) ∂volume := by
            refine setLIntegral_mono' (hH.diff hU_meas) fun y hy ↦ ?_
            simp only [w, indicator_of_notMem hy.2, sub_zero, div_eq_mul_inv, ← ENNReal.rpow_neg]
            exact mul_le_mul_left (ENNReal.rpow_le_rpow hbd_x zero_le_two) _
        _ ≤ ∫⁻ y in (ball x δ)ᶜ, ‖v' x‖ₑ ^ (2 : ℝ) * ‖x - y‖ₑ ^ (-((d : ℝ) + 2 * s)) ∂volume :=
            lintegral_mono_set hsub
        _ = I_ext * ‖v' x‖ₑ ^ (2 : ℝ) := by
            rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_lt_top.ne), mul_comm]; congr 1
            have hpre_b : (fun y : F ↦ x - y) ⁻¹' (ball (0 : F) δ)ᶜ = (ball x δ)ᶜ := by
              ext y; simp [dist_eq_norm, norm_sub_rev]
            rw [← hpre_b]
            exact (Measure.measurePreserving_sub_left volume x).setLIntegral_comp_preimage_emb
              (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding
              (fun h : F ↦ ‖h‖ₑ ^ (-((d : ℝ) + 2 * s))) (ball (0 : F) δ)ᶜ
    · have hzero : ∫⁻ y in H \ U,
          ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume = 0 := by
        refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
        filter_upwards [ae_restrict_mem (hH.diff hU_meas)] with y hy
        simp [w, indicator_of_mem hxU, indicator_of_notMem hy.2, hψ_supp x hxK]
      rw [hzero]; exact bot_le
  have h_hu : ∫⁻ x in H \ U, ∫⁻ y in U,
      ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume ≤
      I_ext * ∫⁻ x in U, ‖v' x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [lintegral_lintegral_swap hker_m.aemeasurable]
    exact (lintegral_congr fun y ↦ lintegral_congr fun x ↦ by
      rw [eNorm_sub_rev (w x), eNorm_sub_rev x]).trans_le h_uh
  have h_lip_kernel : ∀ y : F,
      ∫⁻ x in U, ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ≤
        ENNReal.ofReal (M ^ 2) * I_near + 4 * I_far := by
    intro y
    refine (setLIntegral_le_lintegral _ _).trans
      (le_trans (le_of_eq (lintegral_add_compl _ (measurableSet_ball (x := y) (ε := 1))).symm)
        (add_le_add ?_ ?_))
    · have hpre_y : (fun h : F ↦ h + y) ⁻¹' ball y 1 = ball (0 : F) 1 := by
        ext h; simp [dist_eq_norm]
      calc ∫⁻ x in ball y 1, ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume
          ≤ ∫⁻ x in ball y 1, ENNReal.ofReal (M ^ 2) *
              ‖x - y‖ₑ ^ ((2 : ℝ) - ((d : ℝ) + 2 * s)) ∂volume := by
            refine setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_
            have hlip_e : ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (M ^ 2) * ‖x - y‖ₑ ^ (2 : ℝ) := by
              have h1 : ‖ψ x - ψ y‖ₑ ≤ ENNReal.ofReal M * ‖x - y‖ₑ := by
                simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul hM] using
                  ENNReal.ofReal_le_ofReal (hψ_lip x y)
              exact (ENNReal.rpow_le_rpow h1 zero_le_two).trans_eq (by
                rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two, ENNReal.rpow_two,
                  ← ENNReal.ofReal_pow hM])
            by_cases hxy : x = y
            · subst hxy; simp [ENNReal.zero_rpow_of_pos two_pos]
            · have hne : ‖x - y‖ₑ ≠ 0 := by simp [sub_eq_zero.not.mpr hxy]
              refine (ENNReal.div_le_div_right hlip_e _).trans_eq ?_
              rw [mul_div_assoc, div_eq_mul_inv, ← ENNReal.rpow_neg,
                ← ENNReal.rpow_add _ _ hne eNorm_lt_top.ne]; congr 1
        _ = ENNReal.ofReal (M ^ 2) * I_near := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1; dsimp only [I_near]
            rw [← hpre_y, ← (measurePreserving_add_right volume y).setLIntegral_comp_preimage_emb
              (Homeomorph.addRight y).toMeasurableEquiv.measurableEmbedding]; simp
    · have hpre_y : (fun h : F ↦ h + y) ⁻¹' (ball y 1)ᶜ = (ball (0 : F) 1)ᶜ := by
        ext h; simp [dist_eq_norm]
      have hψ_e (z : F) : ‖ψ z‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact (ENNReal.ofReal_le_ofReal (hψ_bd z)).trans_eq ENNReal.ofReal_one
      calc ∫⁻ x in (ball y 1)ᶜ, ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume
          ≤ ∫⁻ x in (ball y 1)ᶜ, 4 * ‖x - y‖ₑ ^ (-((d : ℝ) + 2 * s)) ∂volume := by
            refine setLIntegral_mono' measurableSet_ball.compl fun x _ ↦ ?_
            have h1 : ‖ψ x - ψ y‖ₑ ≤ 2 :=
              (eNorm_sub_le).trans ((add_le_add (hψ_e x) (hψ_e y)).trans_eq one_add_one_eq_two)
            have h2 : ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) ≤ 4 :=
              (ENNReal.rpow_le_rpow h1 zero_le_two).trans_eq (by norm_num)
            rw [div_eq_mul_inv, ← ENNReal.rpow_neg]; exact mul_le_mul_left h2 _
        _ = 4 * I_far := by
            rw [lintegral_const_mul' _ _ (by norm_num)]; congr 1; dsimp only [I_far]
            rw [← hpre_y, ← (measurePreserving_add_right volume y).setLIntegral_comp_preimage_emb
              (Homeomorph.addRight y).toMeasurableEquiv.measurableEmbedding]; simp
  have h_uu : ∫⁻ x in U, ∫⁻ y in U,
      ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume ≤
      4 * TauCeti.gagliardoEnergy 2 s U v' +
        4 * (ENNReal.ofReal (M ^ 2) * I_near + 4 * I_far) *
          ∫⁻ y in U, ‖v' y‖ₑ ^ (2 : ℝ) ∂volume := by
    have hpt : ∀ x ∈ U, ∀ y ∈ U,
        ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ≤
          4 * (‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) +
          4 * (‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) * ‖v' y‖ₑ ^ (2 : ℝ) := by
      intro x hxU y hyU
      have hdecomp : w x - w y = ψ x * (v' x - v' y) + (ψ x - ψ y) * v' y := by
        simp only [w, indicator_of_mem hxU, indicator_of_mem hyU]; ring
      have h1 : ‖ψ x * (v' x - v' y)‖ₑ ≤ ‖v' x - v' y‖ₑ := by
        rw [eNorm_mul]; exact mul_le_of_le_one_left' (by
          simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hψ_bd x))
      rw [hdecomp]
      calc ‖ψ x * (v' x - v' y) + (ψ x - ψ y) * v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)
          ≤ (4 * (‖ψ x * (v' x - v' y)‖ₑ ^ (2 : ℝ) + ‖(ψ x - ψ y) * v' y‖ₑ ^ (2 : ℝ))) /
              ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) := ENNReal.div_le_div_right (enorm_add_sq_le _ _) _
        _ ≤ (4 * (‖v' x - v' y‖ₑ ^ (2 : ℝ) + ‖ψ x - ψ y‖ₑ ^ (2 : ℝ) * ‖v' y‖ₑ ^ (2 : ℝ))) /
              ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) := by
            gcongr; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
        _ = 4 * (‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) +
              4 * (‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) * ‖v' y‖ₑ ^ (2 : ℝ) := by
            simp only [mul_add, div_eq_mul_inv]; ring
    have hm_a0 : Measurable fun z : F × F ↦
        ‖v' z.1 - v' z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((d : ℝ) + 2 * s) := by fun_prop
    have hm_b : Measurable fun z : F × F ↦
        4 * (‖ψ z.1 - ψ z.2‖ₑ ^ (2 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((d : ℝ) + 2 * s)) *
          ‖v' z.2‖ₑ ^ (2 : ℝ) := by fun_prop
    have h_second :
        (∫⁻ x in U, ∫⁻ y in U,
          4 * (‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) * ‖v' y‖ₑ ^ (2 : ℝ)
          ∂volume ∂volume) ≤
        4 * (ENNReal.ofReal (M ^ 2) * I_near + 4 * I_far) *
          ∫⁻ y in U, ‖v' y‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [lintegral_lintegral_swap hm_b.aemeasurable,
        ← lintegral_const_mul _ (hv'_m.eNorm.pow_const 2)]
      refine setLIntegral_mono' hU_meas fun y _ ↦ ?_
      rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_lt_top.ne),
        lintegral_const_mul' _ _ (by norm_num)]
      have hlip_y := h_lip_kernel y; gcongr
    calc (∫⁻ x in U, ∫⁻ y in U,
            ‖w x - w y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s) ∂volume ∂volume)
        ≤ ∫⁻ x in U, ∫⁻ y in U,
            (4 * (‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) +
             4 * (‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) * ‖v' y‖ₑ ^ (2 : ℝ))
            ∂volume ∂volume :=
          setLIntegral_mono' hU_meas fun x hxU ↦
            setLIntegral_mono' hU_meas fun y hyU ↦ hpt x hxU y hyU
      _ = 4 * TauCeti.gagliardoEnergy 2 s U v' +
            ∫⁻ x in U, ∫⁻ y in U,
              4 * (‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) * ‖v' y‖ₑ ^ (2 : ℝ)
              ∂volume ∂volume := by
          have hinner (x : F) : ∫⁻ y in U,
              (4 * (‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) +
               4 * (‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) * ‖v' y‖ₑ ^ (2 : ℝ))
              ∂volume =
              4 * ∫⁻ y in U, (‖v' x - v' y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) ∂volume +
              ∫⁻ y in U,
                4 * (‖ψ x - ψ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * s)) * ‖v' y‖ₑ ^ (2 : ℝ)
                ∂volume := by
            rw [lintegral_add_left' (by fun_prop), lintegral_const_mul' _ _ (by norm_num)]
          simp_rw [hinner]
          rw [lintegral_add_left' ((hm_a0.lintegral_prod_right' (ν := volume.restrict U)).const_mul
            4).aemeasurable, lintegral_const_mul' _ _ (by norm_num), TauCeti.gagliardoEnergy_def]
      _ ≤ 4 * TauCeti.gagliardoEnergy 2 s U v' +
            4 * (ENNReal.ofReal (M ^ 2) * I_near + 4 * I_far) *
              ∫⁻ y in U, ‖v' y‖ₑ ^ (2 : ℝ) ∂volume := add_le_add le_rfl h_second
  calc TauCeti.gagliardoEnergy 2 s H w
      ≤ (4 * TauCeti.gagliardoEnergy 2 s U v' +
          4 * (ENNReal.ofReal (M ^ 2) * I_near + 4 * I_far) *
            ∫⁻ y in U, ‖v' y‖ₑ ^ (2 : ℝ) ∂volume) +
        I_ext * (∫⁻ x in U, ‖v' x‖ₑ ^ (2 : ℝ) ∂volume) +
        I_ext * (∫⁻ x in U, ‖v' x‖ₑ ^ (2 : ℝ) ∂volume) + 0 := by
        rw [hsplit_outer, h_hh]; exact add_le_add (add_le_add (add_le_add h_uu h_uh) h_hu) le_rfl
    _ = (4 * (ENNReal.ofReal (M ^ 2) * I_near + 4 * I_far) + 2 * I_ext) *
          (∫⁻ x in U, ‖v' x‖ₑ ^ (2 : ℝ) ∂volume) + 4 * TauCeti.gagliardoEnergy 2 s U v' := by ring
    _ ≤ C₀ * (∫⁻ x in U, ‖v' x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s U v') := by
        rw [mul_add C₀]
        exact add_le_add (mul_le_mul_left (le_self_add : _ ≤ C₀) _)
          (mul_le_mul_left (le_add_self : _ ≤ C₀) _)
    _ ≤ ENNReal.ofReal (C₀.toReal + 1) *
          (∫⁻ x in U, ‖v' x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s U v') :=
        mul_le_mul_left hC₀_le _

private def posHalfSpace (E : Type*) : Set (WithLp 2 (ℝ × E)) := {z | 0 < z.fst}

private def negHalfSpace (E : Type*) : Set (WithLp 2 (ℝ × E)) := {z | z.fst < 0}

private lemma isOpen_posHalfSpace (E : Type*) [TopologicalSpace E] :
    IsOpen (posHalfSpace E) :=
  isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ E).fst

private lemma isOpen_negHalfSpace (E : Type*) [TopologicalSpace E] :
    IsOpen (negHalfSpace E) :=
  isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ E).fst continuous_const

private def evenReflect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : WithLp 2 (ℝ × E) → ℝ)
    (z : WithLp 2 (ℝ × E)) : ℝ :=
  if 0 < z.fst then f z else if z.fst < 0 then f (TauCeti.normalReflection (E := E) 0 z) else 0

private lemma measurable_evenReflect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : Measurable f) :
    Measurable (evenReflect f) := by
  have hfst : Measurable fun z : WithLp 2 (ℝ × E) ↦ z.fst :=
    (WithLp.prod_continuous_ofLp 2 ℝ E).fst.measurable
  have hρ : Measurable (TauCeti.normalReflection (E := E) 0) :=
    (TauCeti.normalReflection (E := E) 0).continuous.measurable
  exact hf.ite (measurableSet_lt measurable_const hfst)
    ((hf.comp hρ).ite (measurableSet_lt hfst measurable_const) measurable_const)

private lemma volume_fst_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure (WithLp 2 (ℝ × E))) {z | z.fst = 0} = 0 := by
  let S : Submodule ℝ (WithLp 2 (ℝ × E)) :=
    LinearMap.ker (WithLp.fstL 2 ℝ ℝ E).toLinearMap
  have hS : S ≠ ⊤ := by
    intro htop
    have hmem : WithLp.toLp 2 ((1 : ℝ), (0 : E)) ∈ S := htop ▸ Submodule.mem_top
    simp [S, LinearMap.mem_ker] at hmem
  have heq : ({z : WithLp 2 (ℝ × E) | z.fst = 0} : Set _) = (S : Set _) := by
    ext z; simp [S, LinearMap.mem_ker]
  rw [heq]
  exact Measure.addHaar_submodule volume S hS

private lemma lintegral_eq_pos_add_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : WithLp 2 (ℝ × E) → ℝ≥0∞) :
    ∫⁻ z, g z ∂volume =
      ∫⁻ z in posHalfSpace E, g z ∂volume + ∫⁻ z in negHalfSpace E, g z ∂volume := by
  rw [← lintegral_add_compl g (isOpen_posHalfSpace E).measurableSet]
  congr 1
  refine setLIntegral_congr ?_
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun z hz ↦ ?_) volume_fst_eq_zero,
    measure_mono_null (fun z hz ↦ ?_) volume_fst_eq_zero⟩
  · simp only [Set.mem_sdiff, mem_compl_iff, posHalfSpace, negHalfSpace, mem_ofPred_eq, not_lt]
      at hz ⊢
    linarith
  · simp only [Set.mem_sdiff, mem_compl_iff, posHalfSpace, negHalfSpace, mem_ofPred_eq, not_lt]
      at hz ⊢
    linarith

private lemma norm_sub_normalReflection_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {z w : WithLp 2 (ℝ × E)}
    (hz : z ∈ posHalfSpace E) (hw : w ∈ negHalfSpace E) :
    ‖z - TauCeti.normalReflection (E := E) 0 w‖ ≤ ‖z - w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, TauCeti.normalReflection_apply, mul_zero, zero_sub,
    WithLp.toLp_fst, WithLp.toLp_snd, sub_neg_eq_add, Real.norm_eq_abs, sq_abs]
  have hz' : 0 < z.fst := hz
  have hw' : w.fst < 0 := hw
  nlinarith

private lemma gagliardoEnergy_evenReflection_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 ≤ s) {f : WithLp 2 (ℝ × E) → ℝ} (hf : Measurable f) :
    TauCeti.gagliardoEnergy 2 s Set.univ (evenReflect f) ≤
      4 * TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f := by
  set d : ℕ := Module.finrank ℝ (WithLp 2 (ℝ × E))
  have hexp_nn : 0 ≤ (d : ℝ) + 2 * s := by positivity
  let ρ : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) := TauCeti.normalReflection (E := E) 0
  let emb := ρ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hρ_pre : ρ ⁻¹' posHalfSpace E = negHalfSpace E := by
    ext z; simp [ρ, posHalfSpace, negHalfSpace]
  have hker_m : Measurable fun p : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦
      ‖evenReflect f p.1 - evenReflect f p.2‖ₑ ^ (2 : ℝ) /
        ‖p.1 - p.2‖ₑ ^ ((d : ℝ) + 2 * s) := by
    have := measurable_evenReflect hf; fun_prop
  rw [TauCeti.gagliardoEnergy_def, Measure.restrict_univ, lintegral_eq_pos_add_neg]
  simp_rw [lintegral_eq_pos_add_neg]
  have h_pp : ∫⁻ z in posHalfSpace E, ∫⁻ w in posHalfSpace E,
      ‖evenReflect f z - evenReflect f w‖ₑ ^ (2 : ℝ) / ‖z - w‖ₑ ^ ((d : ℝ) + 2 * s)
        ∂volume ∂volume =
      TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f := by
    rw [TauCeti.gagliardoEnergy_def]
    refine setLIntegral_congr_fun (isOpen_posHalfSpace E).measurableSet fun z hz ↦
      setLIntegral_congr_fun (isOpen_posHalfSpace E).measurableSet fun w hw ↦ ?_
    simp [evenReflect, show 0 < z.fst from hz, show 0 < w.fst from hw, d]
  have h_nn : ∫⁻ z in negHalfSpace E, ∫⁻ w in negHalfSpace E,
      ‖evenReflect f z - evenReflect f w‖ₑ ^ (2 : ℝ) / ‖z - w‖ₑ ^ ((d : ℝ) + 2 * s)
        ∂volume ∂volume =
      TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f := by
    rw [TauCeti.gagliardoEnergy_def]
    conv_rhs => rw [← ρ.measurePreserving.setLIntegral_comp_preimage_emb emb, hρ_pre]
    refine setLIntegral_congr_fun (isOpen_negHalfSpace E).measurableSet fun z hz ↦ ?_
    conv_rhs => rw [← ρ.measurePreserving.setLIntegral_comp_preimage_emb emb, hρ_pre]
    refine setLIntegral_congr_fun (isOpen_negHalfSpace E).measurableSet fun w hw ↦ ?_
    have hz' : ¬ (0 < z.fst) := not_lt.mpr (le_of_lt hz)
    have hw' : ¬ (0 < w.fst) := not_lt.mpr (le_of_lt hw)
    dsimp only [d]
    simp only [evenReflect, hz', hw', show z.fst < 0 from hz, show w.fst < 0 from hw, ↓reduceIte]
    rw [← eDist_eq_eNorm_sub (ρ z), ρ.isometry.edist_eq, eDist_eq_eNorm_sub]
  have h_pn : ∫⁻ z in posHalfSpace E, ∫⁻ w in negHalfSpace E,
      ‖evenReflect f z - evenReflect f w‖ₑ ^ (2 : ℝ) / ‖z - w‖ₑ ^ ((d : ℝ) + 2 * s)
        ∂volume ∂volume ≤
      TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f := by
    rw [TauCeti.gagliardoEnergy_def]
    refine setLIntegral_mono' (isOpen_posHalfSpace E).measurableSet fun z hz ↦ ?_
    conv_rhs => rw [← ρ.measurePreserving.setLIntegral_comp_preimage_emb emb, hρ_pre]
    refine setLIntegral_mono' (isOpen_negHalfSpace E).measurableSet fun w hw ↦ ?_
    have hw' : ¬ (0 < w.fst) := not_lt.mpr (le_of_lt hw)
    simp only [evenReflect, show 0 < z.fst from hz, ↓reduceIte, hw', show w.fst < 0 from hw, ρ, d]
    refine ENNReal.div_le_div_left (ENNReal.rpow_le_rpow ?_ hexp_nn) _
    rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, edist_dist, edist_dist, dist_eq_norm,
      dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (norm_sub_normalReflection_le hz hw)
  have h_np : ∫⁻ z in negHalfSpace E, ∫⁻ w in posHalfSpace E,
      ‖evenReflect f z - evenReflect f w‖ₑ ^ (2 : ℝ) / ‖z - w‖ₑ ^ ((d : ℝ) + 2 * s)
        ∂volume ∂volume ≤
      TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f := by
    rw [TauCeti.gagliardoEnergy_def]
    conv_rhs => rw [← ρ.measurePreserving.setLIntegral_comp_preimage_emb emb, hρ_pre]
    refine setLIntegral_mono' (isOpen_negHalfSpace E).measurableSet fun z hz ↦
      setLIntegral_mono' (isOpen_posHalfSpace E).measurableSet fun w hw ↦ ?_
    have hz' : ¬ (0 < z.fst) := not_lt.mpr (le_of_lt hz)
    simp only [evenReflect, hz', ↓reduceIte, show z.fst < 0 from hz, show 0 < w.fst from hw, ρ, d]
    refine ENNReal.div_le_div_left (ENNReal.rpow_le_rpow ?_ hexp_nn) _
    rw [eNorm_sub_rev (ρ z) w, ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, edist_dist, edist_dist,
      dist_eq_norm, dist_eq_norm, norm_sub_rev z w]
    exact ENNReal.ofReal_le_ofReal (norm_sub_normalReflection_le hw hz)
  rw [lintegral_add_left (hker_m.lintegral_prod_right' (ν := volume.restrict (posHalfSpace E))),
    lintegral_add_left (hker_m.lintegral_prod_right' (ν := volume.restrict (posHalfSpace E)))]
  calc _ ≤ (TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f +
            TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f) +
          (TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f +
            TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f) :=
        add_le_add (add_le_add (le_of_eq h_pp) h_pn) (add_le_add h_np (le_of_eq h_nn))
    _ = 4 * TauCeti.gagliardoEnergy 2 s (posHalfSpace E) f := by ring

private lemma exists_lipschitz_of_contDiff_hasCompactSupport {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : F → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : F, |ψ x - ψ y| ≤ M * ‖x - y‖ := by
  have hdiff : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
  have hcont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (hψ_cpt.fderiv ℝ).exists_bound_of_continuous hcont
  refine ⟨max M 0, le_max_right M 0, fun x y ↦ ?_⟩
  have hlip : LipschitzWith (Real.toNNReal (max M 0)) ψ :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
      exact (hM z).trans (le_max_left M 0)
  simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_max_right M 0)] using
    hlip.dist_le_mul x y

private lemma finset_sum_le_four_pow {ι F : Type*} [MeasurableSpace F]
    (Φ : (F → ℝ) → ℝ≥0∞) (h0 : Φ 0 = 0)
    (hadd : ∀ f g, Measurable f → Φ (f + g) ≤ 4 * Φ f + 4 * Φ g)
    (t : Finset ι) (g : ι → F → ℝ) (hg : ∀ i ∈ t, Measurable (g i)) :
    Φ (fun z ↦ ∑ i ∈ t, g i z) ≤ (4 : ℝ≥0∞) ^ t.card * ∑ i ∈ t, Φ (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa [show (fun _ : F ↦ (0 : ℝ)) = 0 from rfl] using le_of_eq h0
  | @insert a t ha ih =>
    have ha_m : Measurable (g a) := hg a (Finset.mem_insert_self a t)
    have ht_m : ∀ i ∈ t, Measurable (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a t, g i z) = g a + fun z ↦ ∑ i ∈ t, g i z := by
      ext z; simp [Finset.sum_insert ha]
    have h4 : (1 : ℝ≥0∞) ≤ (4 : ℝ≥0∞) ^ t.card := one_le_pow₀ (by norm_num)
    rw [hfun, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, pow_succ', mul_assoc]
    calc Φ (g a + fun z ↦ ∑ i ∈ t, g i z)
        ≤ 4 * Φ (g a) + 4 * Φ (fun z ↦ ∑ i ∈ t, g i z) := hadd _ _ ha_m
      _ ≤ 4 * ((4 : ℝ≥0∞) ^ t.card * Φ (g a)) + 4 * ((4 : ℝ≥0∞) ^ t.card * ∑ i ∈ t, Φ (g i)) :=
          add_le_add (mul_le_mul_right (le_mul_of_one_le_left' h4) 4)
            (mul_le_mul_right (ih ht_m) 4)
      _ = 4 * ((4 : ℝ≥0∞) ^ t.card * (Φ (g a) + ∑ i ∈ t, Φ (g i))) := by rw [mul_add, mul_add]

private lemma chart_extension_piece {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {ψ : WithLp 2 (ℝ × E) → ℝ}
    (hchart : Ω'.IsLipschitzChartWith L e φ a b)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_rng : range ψ ⊆ Icc 0 1) (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder (a - 2 * (L : ℝ) * b) b)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ R_p > 0, ∃ C_p > 0, ∀ v' : WithLp 2 (ℝ × E) → ℝ, Measurable v' →
      ∃ E_p : WithLp 2 (ℝ × E) → ℝ,
        Measurable E_p ∧
        (∀ z ∈ Ω', E_p z = ψ z * v' z) ∧
        (∀ z ∉ ball 0 R_p, E_p z = 0) ∧
        ∫⁻ z, ‖E_p z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ E_p ≤
          ENNReal.ofReal C_p *
            (∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v') := by
  let F := WithLp 2 (ℝ × E)
  set d : ℕ := Module.finrank ℝ F
  let Ω_x : Set F := e '' Ω'
  let C_x : Set F := TauCeti.normalCylinder a b
  let C'_x : Set F := TauCeti.normalCylinder (a - 2 * (L : ℝ) * b) b
  have hC'_sub : C'_x ⊆ C_x :=
    TauCeti.normalCylinder_mono (by nlinarith [L.coe_nonneg, hchart.toIsLipschitzChart.radius_pos])
      le_rfl
  let K_x : Set F := e '' tsupport ψ
  have hK_cpt : IsCompact K_x := hψ_cpt.isCompact.image e.continuous
  have hK_sub' : K_x ⊆ C'_x := image_subset_iff.mpr hψ_supp
  obtain ⟨R₁, hR₁⟩ := hK_cpt.isBounded.subset_ball (0 : F)
  let R₁' : ℝ := max R₁ 1
  have hK_ball : K_x ⊆ ball (0 : F) R₁' := hR₁.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨M, hM, hψ_lip⟩ := exists_lipschitz_of_contDiff_hasCompactSupport hψ_cd hψ_cpt
  have hψ_bd : ∀ z : F, |ψ z| ≤ 1 := fun z ↦ by
    have hz := hψ_rng (mem_range_self z); rw [abs_le]; exact ⟨by linarith [hz.1], hz.2⟩
  let Φ : F ≃ₜ F := TauCeti.graphFlattening φ hchart.lipschitzWith.continuous
  have hΦ_lip : LipschitzWith (1 + L) Φ :=
    TauCeti.lipschitzWith_graphFlattening hchart.lipschitzWith
  have hΦs_lip : LipschitzWith (1 + L) Φ.symm :=
    TauCeti.lipschitzWith_graphFlattening_symm hchart.lipschitzWith
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    TauCeti.measurePreserving_graphFlattening φ hchart.lipschitzWith.continuous
  have hΦs_mp : MeasurePreserving Φ.symm volume volume :=
    TauCeti.measurePreserving_graphFlattening_symm φ hchart.lipschitzWith.continuous
  let W_x : Set F := Φ '' C_x
  have hW_open : IsOpen W_x := Φ.isOpenMap _ (TauCeti.isOpen_normalCylinder a b)
  let U_x : Set F := W_x ∩ posHalfSpace E
  let Ktilde_x : Set F := Φ '' K_x
  have hKtilde_cpt : IsCompact Ktilde_x := hK_cpt.image Φ.continuous
  have hKtilde_W : Ktilde_x ⊆ W_x := image_mono (hK_sub'.trans hC'_sub)
  have hΦs_U : Φ.symm '' U_x = Ω_x ∩ C_x := by
    ext y
    rw [Φ.symm.image_eq_preimage_symm, Homeomorph.symm_symm]
    change Φ y ∈ W_x ∩ posHalfSpace E ↔ y ∈ Ω_x ∩ C_x
    rw [mem_inter_iff, mem_inter_iff]
    dsimp only [W_x, posHalfSpace]
    rw [Φ.injective.mem_set_image, TauCeti.graphFlattening_apply]
    change y ∈ C_x ∧ 0 < (WithLp.toLp 2 (y.ofLp.1 - φ y.snd, y.snd)).fst ↔ y ∈ Ω_x ∧ y ∈ C_x
    rw [WithLp.toLp_fst, sub_pos, and_comm]
    exact and_congr_left fun hyC ↦
      ⟨fun hlt ↦ ⟨e.symm y, (hchart.symm_mem_iff hyC).mpr hlt, e.apply_symm_apply y⟩,
        fun ⟨z, hzΩ, hze⟩ ↦ by subst hze; exact (hchart.mem_iff hyC).mp hzΩ⟩
  let ψtilde_x : F → ℝ := fun w ↦ ψ (e.symm (Φ.symm w))
  have hψtilde_lip : ∀ w₁ w₂ : F, |ψtilde_x w₁ - ψtilde_x w₂| ≤ M * (1 + (L : ℝ)) * ‖w₁ - w₂‖ := by
    intro w₁ w₂
    have h1 := hψ_lip (e.symm (Φ.symm w₁)) (e.symm (Φ.symm w₂))
    rw [← dist_eq_norm, e.symm.isometry.dist_eq, dist_eq_norm] at h1
    have h2 : ‖Φ.symm w₁ - Φ.symm w₂‖ ≤ (1 + (L : ℝ)) * ‖w₁ - w₂‖ := by
      simpa [dist_eq_norm] using hΦs_lip.dist_le_mul w₁ w₂
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hM).trans_eq (by ring))
  have hψtilde_supp : ∀ w ∉ Ktilde_x, ψtilde_x w = 0 := fun w hw ↦
    image_eq_zero_of_notMem_tsupport (f := ψ) fun hmem ↦
      hw ⟨e (e.symm (Φ.symm w)), ⟨e.symm (Φ.symm w), hmem, rfl⟩, by simp⟩
  obtain ⟨C_loc, hCloc_pos, hCloc⟩ := gagliardoEnergy_indicator_mul_le
    (rfl : U_x = W_x ∩ posHalfSpace E)
    hW_open (isOpen_posHalfSpace E).measurableSet hKtilde_cpt hKtilde_W
    (mul_nonneg hM (by positivity)) hψtilde_lip (fun w ↦ hψ_bd _) hψtilde_supp hs0 hs1
  let K_bilip : ℝ := (1 + (L : ℝ)) ^ ((d : ℝ) + 2 * s)
  have hKbilip_pos : 0 < K_bilip := by positivity
  let R_p : ℝ := (1 + (L : ℝ)) ^ 2 * R₁' + ‖e 0‖ + 1
  let C_p : ℝ := max (2 + 4 * C_loc * K_bilip) (4 * C_loc * K_bilip ^ 2) + 1
  refine ⟨R_p, by positivity, C_p, by positivity, fun v' hv' ↦ ?_⟩
  let v_x : F → ℝ := fun y ↦ v' (e.symm y)
  let v_flat : F → ℝ := fun w ↦ v_x (Φ.symm w)
  have hvflat_m : Measurable v_flat :=
    (hv'.comp e.symm.continuous.measurable).comp Φ.symm.continuous.measurable
  have hψtilde_m : Measurable ψtilde_x := hψ_cd.continuous.measurable.comp
    (e.symm.continuous.measurable.comp Φ.symm.continuous.measurable)
  have hU_meas : MeasurableSet U_x :=
    hW_open.measurableSet.inter (isOpen_posHalfSpace E).measurableSet
  let vtilde_x : F → ℝ := U_x.indicator (fun w ↦ ψtilde_x w * v_flat w)
  have hvtilde_m : Measurable vtilde_x := (hψtilde_m.mul hvflat_m).indicator hU_meas
  let w_refl : F → ℝ := evenReflect vtilde_x
  let E_p : F → ℝ := fun z ↦ w_refl (Φ (e z))
  let ρ : F ≃ᵃⁱ[ℝ] F := TauCeti.normalReflection (E := E) 0
  refine ⟨E_p, (measurable_evenReflect hvtilde_m).comp
    (Φ.continuous.measurable.comp e.continuous.measurable), fun z hzΩ ↦ ?_, fun z hzR ↦ ?_, ?_⟩
  · let y : F := e z; let w : F := Φ y
    by_cases hyC : y ∈ C_x
    · have hw_pos : 0 < w.fst := by
        dsimp only [w, Φ]; rw [TauCeti.graphFlattening_apply, WithLp.toLp_fst, sub_pos]
        exact (hchart.mem_iff hyC).mp hzΩ
      have hwU : w ∈ U_x := ⟨⟨y, hyC, rfl⟩, hw_pos⟩
      dsimp only [E_p, w_refl, evenReflect]
      change (if 0 < w.fst then vtilde_x w else _) = _
      simp only [hw_pos, ↓reduceIte, indicator_of_mem hwU, vtilde_x, ψtilde_x, v_flat, v_x, w, y,
        Φ.symm_apply_apply, e.symm_apply_apply]
    · have hyK : y ∉ K_x := fun h ↦ hyC (hC'_sub (hK_sub' h))
      have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport (f := ψ) fun h ↦ hyK ⟨z, h, rfl⟩
      have hvtilde_w : vtilde_x w = 0 :=
        indicator_of_notMem (fun (hwU : w ∈ U_x) ↦ by
          obtain ⟨y₀, hy₀C, hy₀eq⟩ := hwU.1; exact hyC (Φ.injective hy₀eq ▸ hy₀C)) _
      have hwrefl_0 : w_refl w = 0 := by
        dsimp only [w_refl, evenReflect]; rw [hvtilde_w]
        split_ifs with hw_pos hw_neg
        · rfl
        · have hρwK : ρ w ∉ Ktilde_x := by
            rintro ⟨y', hy'K, hy'eq⟩
            have hy'C' : y' ∈ C'_x := hK_sub' hy'K
            dsimp only [C'_x] at hy'C'; rw [TauCeti.mem_normalCylinder] at hy'C'
            have hy_eq_refl : y' = Φ.symm (ρ (Φ y)) := by rw [← hy'eq, Φ.symm_apply_apply]
            have hysnd : y'.snd = y.snd := by
              rw [hy_eq_refl]; dsimp only [Φ, ρ]
              rw [TauCeti.graphFlattening_apply, TauCeti.normalReflection_apply,
                TauCeti.graphFlattening_symm_apply]; simp
            have hyfst : y'.fst = 2 * φ y.snd - y.fst := by
              rw [hy_eq_refl]; dsimp only [Φ, ρ]
              rw [TauCeti.graphFlattening_apply, TauCeti.normalReflection_apply,
                TauCeti.graphFlattening_symm_apply]; simp; ring
            have hφ_bd : |φ y.snd| ≤ (L : ℝ) * b := by
              have h1 : |φ y.snd - φ 0| ≤ (L : ℝ) * ‖y.snd - 0‖ := by
                simpa [Real.dist_eq, dist_eq_norm] using hchart.lipschitzWith.dist_le_mul y.snd 0
              rw [hchart.apply_zero, sub_zero, sub_zero] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left (hysnd ▸ hy'C'.2.2.le) L.coe_nonneg)
            rw [abs_le] at hφ_bd; refine hyC ?_
            dsimp only [C_x]; rw [TauCeti.mem_normalCylinder]
            exact ⟨by linarith [hy'C'.1, hy'C'.2.1, hφ_bd.1, hφ_bd.2],
              by linarith [hy'C'.1, hy'C'.2.1, hφ_bd.1, hφ_bd.2], hysnd ▸ hy'C'.2.2⟩
          dsimp only [vtilde_x]
          exact indicator_apply_eq_zero.mpr fun _ ↦ by rw [hψtilde_supp (ρ w) hρwK, zero_mul]
        · rfl
      dsimp only [E_p]; rw [hwrefl_0, hψz, zero_mul]
  · by_contra hne
    let y : F := e z; let w : F := Φ y
    have hΦ0 : Φ 0 = 0 := by
      apply (WithLp.ext_iff 2).2; dsimp only [Φ]
      rw [TauCeti.graphFlattening_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      simp [hchart.apply_zero]
    have hΦs0 : Φ.symm 0 = 0 := by
      apply (WithLp.ext_iff 2).2; dsimp only [Φ]
      rw [TauCeti.graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      simp [hchart.apply_zero]
    have hρ0 : ρ 0 = 0 := by
      apply (WithLp.ext_iff 2).2; dsimp only [ρ]
      rw [TauCeti.normalReflection_apply, WithLp.toLp_fst, WithLp.toLp_snd]; simp
    have hρρ : ∀ u : F, ρ (ρ u) = u := fun u ↦ by
      apply (WithLp.ext_iff 2).2; dsimp only [ρ]
      rw [TauCeti.normalReflection_apply, TauCeti.normalReflection_apply,
        WithLp.toLp_fst, WithLp.toLp_snd]
      apply Prod.ext <;> simp
    have hK_bd : ∀ y' ∈ K_x, ‖Φ.symm (ρ (Φ y'))‖ ≤ (1 + (L : ℝ)) ^ 2 * R₁' := by
      intro y' hy'K
      have hy'R : ‖y'‖ < R₁' := by simpa [mem_ball_zero_iff] using hK_ball hy'K
      calc ‖Φ.symm (ρ (Φ y'))‖ = ‖Φ.symm (ρ (Φ y')) - Φ.symm 0‖ := by rw [hΦs0, sub_zero]
        _ ≤ (1 + (L : ℝ)) * ‖ρ (Φ y') - 0‖ := by
            simpa [dist_eq_norm] using hΦs_lip.dist_le_mul (ρ (Φ y')) 0
        _ = (1 + (L : ℝ)) * ‖Φ y' - Φ 0‖ := by
            rw [← hρ0, ← dist_eq_norm, ← dist_eq_norm, ρ.isometry.dist_eq, hρ0, hΦ0]
        _ ≤ (1 + (L : ℝ)) * ((1 + (L : ℝ)) * ‖y' - 0‖) :=
            mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hΦ_lip.dist_le_mul y' 0)
              (by positivity)
        _ ≤ (1 + (L : ℝ)) ^ 2 * R₁' := by
            rw [sub_zero, sq, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hy'R.le (by positivity)) (by positivity)
    have hmem_K : ∀ u : F, vtilde_x u ≠ 0 → u ∈ Ktilde_x := fun u hu ↦ by
      by_contra hnot
      exact hu (indicator_apply_eq_zero.mpr fun _ ↦ by rw [hψtilde_supp u hnot, zero_mul])
    have hy_bd : ‖y‖ ≤ (1 + (L : ℝ)) ^ 2 * R₁' := by
      have hwne : w_refl w ≠ 0 := hne
      dsimp only [w_refl, evenReflect] at hwne
      split_ifs at hwne with h1 h2
      · obtain ⟨y', hy'K, hy'eq⟩ := hmem_K w hwne
        have hy'R : ‖y'‖ < R₁' := by simpa [mem_ball_zero_iff] using hK_ball hy'K
        have h1L : (1 : ℝ) ≤ (1 + (L : ℝ)) ^ 2 := by nlinarith [L.coe_nonneg]
        rw [← Φ.injective hy'eq]
        exact hy'R.le.trans (le_mul_of_one_le_left (by positivity) h1L)
      · obtain ⟨y', hy'K, hy'eq⟩ := hmem_K (ρ w) hwne
        have hy_repr : y = Φ.symm (ρ (Φ y')) := by
          rw [hy'eq, hρρ, Φ.symm_apply_apply]
        rw [hy_repr]; exact hK_bd y' hy'K
      · exact False.elim (hwne rfl)
    have hz_lt : ‖z‖ < R_p := by
      have hz_dist : ‖z‖ = ‖y - e 0‖ := by
        rw [← dist_zero_right, ← dist_eq_norm, e.isometry.dist_eq]
      calc ‖z‖ = ‖y - e 0‖ := hz_dist
        _ ≤ ‖y‖ + ‖e 0‖ := norm_sub_le y (e 0)
        _ < R_p := by dsimp only [R_p]; linarith
    exact hzR (mem_ball_zero_iff.mpr hz_lt)
  · have hL2_vx : ∫⁻ y in Ω_x, ‖v_x y‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume := by
      have hpre : e.symm ⁻¹' Ω' = Ω_x := (e.toEquiv.image_eq_preimage_symm Ω').symm
      conv_rhs =>
        rw [← e.symm.measurePreserving.setLIntegral_comp_preimage_emb
          e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
      rw [hpre]
    have hL2_vflat : ∫⁻ w in U_x, ‖v_flat w‖ₑ ^ (2 : ℝ) ∂volume ≤
        ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [← hL2_vx, ← Φ.symm.preimage_image U_x,
        hΦs_mp.setLIntegral_comp_preimage_emb Φ.symm.toMeasurableEquiv.measurableEmbedding
          (fun y ↦ ‖v_x y‖ₑ ^ (2 : ℝ)) (Φ.symm '' U_x)]
      exact lintegral_mono_set (hΦs_U ▸ inter_subset_left)
    have h1L : (1 : ℝ) ≤ (1 + L : ℝ≥0) := by simp [L.coe_nonneg]
    have hG_vflat : TauCeti.gagliardoEnergy 2 s U_x v_flat ≤
        ENNReal.ofReal K_bilip * TauCeti.gagliardoEnergy 2 s Ω' v' :=
      (gagliardoEnergy_comp_biLipschitz_mp Φ.symm hΦs_mp h1L hΦs_lip zero_le_two hs0.le
          U_x v_x).trans
        ((mul_le_mul_right (TauCeti.gagliardoEnergy_mono (hΦs_U ▸ inter_subset_left) v_x)
          _).trans_eq (by
            rw [gagliardoEnergy_comp_affineIsometryEquiv e 2 s Ω' v']; simp [K_bilip, d]))
    have hL2_vtilde : ∫⁻ w in posHalfSpace E, ‖vtilde_x w‖ₑ ^ (2 : ℝ) ∂volume ≤
        ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume := by
      calc ∫⁻ w in posHalfSpace E, ‖vtilde_x w‖ₑ ^ (2 : ℝ) ∂volume
          = ∫⁻ w in U_x, ‖ψtilde_x w * v_flat w‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [← lintegral_indicator hU_meas,
              ← lintegral_indicator (isOpen_posHalfSpace E).measurableSet]
            refine lintegral_congr fun w ↦ ?_
            by_cases hwU : w ∈ U_x
            · simp [vtilde_x, hwU, show w ∈ posHalfSpace E from hwU.2]
            · by_cases hwP : w ∈ posHalfSpace E <;> simp [vtilde_x, hwU, hwP]
        _ ≤ ∫⁻ w in U_x, ‖v_flat w‖ₑ ^ (2 : ℝ) ∂volume :=
            setLIntegral_mono' hU_meas fun w _ ↦ ENNReal.rpow_le_rpow
              (by rw [eNorm_mul]; exact mul_le_of_le_one_left' (by
                simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hψ_bd _)))
              zero_le_two
        _ ≤ ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume := hL2_vflat
    have hG_vtilde : TauCeti.gagliardoEnergy 2 s (posHalfSpace E) vtilde_x ≤
        ENNReal.ofReal C_loc *
          (∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume +
            ENNReal.ofReal K_bilip * TauCeti.gagliardoEnergy 2 s Ω' v') :=
      (hCloc v_flat hvflat_m.aestronglyMeasurable).trans
        (mul_le_mul_right (add_le_add hL2_vflat hG_vflat) _)
    have hL2_Ep : ∫⁻ z, ‖E_p z‖ₑ ^ (2 : ℝ) ∂volume ≤ 2 * ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume := by
      have hcomp : ∫⁻ z, ‖E_p z‖ₑ ^ (2 : ℝ) ∂volume = ∫⁻ w, ‖w_refl w‖ₑ ^ (2 : ℝ) ∂volume := by
        have h1 : ∫⁻ z, ‖E_p z‖ₑ ^ (2 : ℝ) ∂volume = ∫⁻ y, ‖w_refl (Φ y)‖ₑ ^ (2 : ℝ) ∂volume := by
          conv_rhs => rw [← e.measurePreserving.lintegral_comp_emb
            e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
        rw [h1, hΦ_mp.lintegral_comp_emb Φ.toMeasurableEquiv.measurableEmbedding
          (fun w ↦ ‖w_refl w‖ₑ ^ (2 : ℝ))]
      rw [hcomp, lintegral_eq_pos_add_neg]
      have hpos : ∫⁻ w in posHalfSpace E, ‖w_refl w‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ w in posHalfSpace E, ‖vtilde_x w‖ₑ ^ (2 : ℝ) ∂volume :=
        setLIntegral_congr_fun (isOpen_posHalfSpace E).measurableSet fun w hw ↦ by
          simp [w_refl, evenReflect, show 0 < w.fst from hw]
      have hneg : ∫⁻ w in negHalfSpace E, ‖w_refl w‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ w in posHalfSpace E, ‖vtilde_x w‖ₑ ^ (2 : ℝ) ∂volume := by
        have hρ_pre : ρ ⁻¹' posHalfSpace E = negHalfSpace E := by
          ext w; dsimp only [posHalfSpace, negHalfSpace]
          rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, TauCeti.normalReflection_apply,
            WithLp.toLp_fst]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        conv_rhs => rw [← ρ.measurePreserving.setLIntegral_comp_preimage_emb
          ρ.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
        rw [hρ_pre]
        refine setLIntegral_congr_fun (isOpen_negHalfSpace E).measurableSet fun w hw ↦ ?_
        have hw' : ¬ (0 < w.fst) := not_lt.mpr (le_of_lt hw)
        simp only [w_refl, evenReflect, hw', show w.fst < 0 from hw, ↓reduceIte, ρ]
      rw [hpos, hneg, ← two_mul]; exact mul_le_mul_right hL2_vtilde 2
    have hG_Ep : TauCeti.gagliardoEnergy 2 s Set.univ E_p ≤
        ENNReal.ofReal K_bilip * (4 * TauCeti.gagliardoEnergy 2 s (posHalfSpace E) vtilde_x) := by
      have huniv_e : e.symm '' (Set.univ : Set F) = Set.univ :=
        e.symm.toEquiv.image_eq_preimage_symm Set.univ
      have huniv_Φ : Φ '' (Set.univ : Set F) = Set.univ := Φ.toEquiv.image_eq_preimage_symm Set.univ
      have hcomp_e : TauCeti.gagliardoEnergy 2 s Set.univ E_p =
          TauCeti.gagliardoEnergy 2 s Set.univ (fun y ↦ w_refl (Φ y)) := by
        simpa [huniv_e, E_p] using
          gagliardoEnergy_comp_affineIsometryEquiv e.symm 2 s Set.univ (fun y ↦ w_refl (Φ y))
      rw [hcomp_e]
      exact (gagliardoEnergy_comp_biLipschitz_mp Φ hΦ_mp h1L hΦ_lip
        zero_le_two hs0.le Set.univ w_refl).trans (by
          rw [huniv_Φ]
          exact mul_le_mul_right (gagliardoEnergy_evenReflection_le hs0.le hvtilde_m) _)
    have h4 : (ENNReal.ofReal 4 : ℝ≥0∞) = 4 := by norm_num
    have hcoeff1 : (2 : ℝ≥0∞) + ENNReal.ofReal K_bilip * (4 * ENNReal.ofReal C_loc) ≤
        ENNReal.ofReal C_p := by
      have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
      have h1 : (2 : ℝ≥0∞) + ENNReal.ofReal K_bilip * (4 * ENNReal.ofReal C_loc) =
          ENNReal.ofReal (2 + 4 * C_loc * K_bilip) := by
        rw [ENNReal.ofReal_add zero_le_two (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), h2, h4]; ring
      rw [h1]; exact ENNReal.ofReal_le_ofReal (by
        dsimp only [C_p]
        linarith [le_max_left (2 + 4 * C_loc * K_bilip) (4 * C_loc * K_bilip ^ 2)])
    have hcoeff2 : ENNReal.ofReal K_bilip *
        (4 * (ENNReal.ofReal C_loc * ENNReal.ofReal K_bilip)) ≤ ENNReal.ofReal C_p := by
      have h1 : ENNReal.ofReal K_bilip *
          (4 * (ENNReal.ofReal C_loc * ENNReal.ofReal K_bilip)) =
          ENNReal.ofReal (4 * C_loc * K_bilip ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow hKbilip_pos.le, h4]; ring
      rw [h1]; exact ENNReal.ofReal_le_ofReal (by
        dsimp only [C_p]
        linarith [le_max_right (2 + 4 * C_loc * K_bilip) (4 * C_loc * K_bilip ^ 2)])
    calc ∫⁻ z, ‖E_p z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ E_p
        ≤ 2 * ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume +
            ENNReal.ofReal K_bilip * (4 * (ENNReal.ofReal C_loc *
              (∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume +
                ENNReal.ofReal K_bilip * TauCeti.gagliardoEnergy 2 s Ω' v'))) :=
          add_le_add hL2_Ep (hG_Ep.trans (mul_le_mul_right (mul_le_mul_right hG_vtilde 4) _))
      _ = (2 + ENNReal.ofReal K_bilip * (4 * ENNReal.ofReal C_loc)) *
            ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume +
          (ENNReal.ofReal K_bilip * (4 * (ENNReal.ofReal C_loc * ENNReal.ofReal K_bilip))) *
            TauCeti.gagliardoEnergy 2 s Ω' v' := by ring
      _ ≤ ENNReal.ofReal C_p * ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume +
          ENNReal.ofReal C_p * TauCeti.gagliardoEnergy 2 s Ω' v' :=
          add_le_add (mul_le_mul_left hcoeff1 _) (mul_le_mul_left hcoeff2 _)
      _ = ENNReal.ofReal C_p *
            (∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v') :=
          (mul_add _ _ _).symm

end ExtensionHelpers

section FractionalExtension

/-- **Fractional Sobolev extension on bounded Lipschitz domains (`W^{s,2}(Ω) → W^{s,2}(ℝ^n)`)**:
for any dimension `n > 0`, fractional order `0 < s < 1`, and bounded Lipschitz domain
`Ω ⊆ ℝ^n` (`MeasureTheory.IsBoundedLipschitzDomain Ω`), there exist a support radius `R₀ > 0`
and a constant `C > 0` depending only on `n`, `s`, and `Ω` such that every `u ∈ W^{s,2}(Ω)`
admits an extension `Eu : ℝ^n → ℝ` agreeing with `u` Lebesgue-almost everywhere on `Ω`,
vanishing outside `Metric.ball 0 R₀`, belonging to `W^{s,2}(ℝ^n)`, and satisfying
`‖Eu‖_{W^{s,2}(ℝ^n)} ≤ C * ‖u‖_{W^{s,2}(Ω)}`. -/
theorem exists_fractional_extension_of_isBoundedLipschitzDomain
    {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ R₀ > 0, ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      TauCeti.MemWsp 2 s Ω u →
        ∃ Eu : EuclideanSpace ℝ (Fin n) → ℝ,
          Eu =ᵐ[volume.restrict Ω] u ∧
          (∀ x ∉ Metric.ball 0 R₀, Eu x = 0) ∧
          TauCeti.MemWsp 2 s Set.univ Eu ∧
          TauCeti.wspNorm 2 s Set.univ Eu ≤ C * TauCeti.wspNorm 2 s Ω u := by
  classical
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let F := WithLp 2 (ℝ × E)
  let ι : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] F :=
    (TauCeti.PDE.euclideanSplitEquiv hn).toAffineIsometryEquiv
  let Ω' : Set F := ι '' Ω
  have hΩ'_open : IsOpen Ω' := by
    obtain ⟨_, r₀, M, hlip_bd⟩ := isBoundedLipschitzDomain_iff.mp hΩ
    exact ι.toHomeomorph.isOpenMap Ω hlip_bd.isOpen
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hn
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hchart, ⟨hψ₀_cd, hψ₀_rng, hψ₀_cpt, hψ₀_supp⟩,
    hψ_props, hsum_one⟩ := hLD.exists_contDiff_partitionOfUnity hbdd
  obtain ⟨R_int, hR_int⟩ := hψ₀_cpt.isCompact.isBounded.subset_ball (0 : F)
  obtain ⟨M₀, hM₀, hψ₀_lip⟩ := exists_lipschitz_of_contDiff_hasCompactSupport hψ₀_cd hψ₀_cpt
  have hψ₀_bd : ∀ z : F, |ψ₀ z| ≤ 1 := fun z ↦ by
    have hz := hψ₀_rng (mem_range_self z); rw [abs_le]; exact ⟨by linarith [hz.1], hz.2⟩
  obtain ⟨C_int, hCint_pos, hCint⟩ := gagliardoEnergy_indicator_mul_le
    (inter_univ Ω').symm hΩ'_open MeasurableSet.univ hψ₀_cpt.isCompact hψ₀_supp
    hM₀ hψ₀_lip hψ₀_bd (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz) hs0 hs1
  have hpiece_ex : ∀ x ∈ t, ∃ R_p > 0, ∃ C_p > 0, ∀ v' : F → ℝ, Measurable v' →
      ∃ E_p : F → ℝ, Measurable E_p ∧ (∀ z ∈ Ω', E_p z = ψ x z * v' z) ∧
        (∀ z ∉ ball 0 R_p, E_p z = 0) ∧
        ∫⁻ z, ‖E_p z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ E_p ≤
          ENNReal.ofReal C_p *
            (∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v') := by
    intro x hx
    obtain ⟨_, _, hcx, _⟩ := hchart x hx
    obtain ⟨hcd, hrng, hcpt, hsupp⟩ := hψ_props x hx
    exact chart_extension_piece hcx hcd hrng hcpt hsupp hs0 hs1
  choose R_p hRp_pos C_p hCp_pos hEp_spec using hpiece_ex
  let R₀ : ℝ := max (max R_int 1) (t.sum (fun x ↦ if hx : x ∈ t then R_p x hx else 0) + 1)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (lt_max_of_lt_right zero_lt_one) (le_max_left _ _)
  let C_sum : ℝ := t.sum (fun x ↦ if hx : x ∈ t then C_p x hx else 0)
  have hCsum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun x hx ↦ by
    simp only [hx, ↓reduceDIte]; exact (hCp_pos x hx).le
  let C_sq : ℝ := 4 * (1 + C_int) + 4 * ((4 : ℝ) ^ t.card * C_sum)
  have hCsq_pos : 0 < C_sq := by positivity
  refine ⟨R₀, hR₀_pos, Real.sqrt C_sq, Real.sqrt_pos.mpr hCsq_pos, fun u hu ↦ ?_⟩
  let v : F → ℝ := fun z ↦ u (ι.symm z)
  have hv_mem : TauCeti.MemWsp 2 s Ω' v :=
    (memWsp_comp_affineIsometryEquiv_iff ι 2 s Ω u).mpr hu
  rw [TauCeti.memWsp_def] at hv_mem
  have hv_ae : v =ᵐ[volume.restrict Ω'] hv_mem.1.aestronglyMeasurable.mk v :=
    hv_mem.1.aestronglyMeasurable.ae_eq_mk
  let v' : F → ℝ := hv_mem.1.aestronglyMeasurable.mk v
  have hv'_m : Measurable v' := hv_mem.1.aestronglyMeasurable.measurable_mk
  let E₀ : F → ℝ := Ω'.indicator (fun z ↦ ψ₀ z * v' z)
  have hE₀_m : Measurable E₀ :=
    ((hψ₀_cd.continuous.measurable).mul hv'_m).indicator hΩ'_open.measurableSet
  have hEp_all : ∀ x : F, ∃ E_p : F → ℝ, (hx : x ∈ t) →
      Measurable E_p ∧ (∀ z ∈ Ω', E_p z = ψ x z * v' z) ∧
      (∀ z ∉ ball 0 (R_p x hx), E_p z = 0) ∧
      ∫⁻ z, ‖E_p z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ E_p ≤
        ENNReal.ofReal (C_p x hx) *
          (∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v') := by
    intro x
    by_cases hx : x ∈ t
    · obtain ⟨E_p, h1, h2, h3, h4⟩ := hEp_spec x hx v' hv'_m; exact ⟨E_p, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hx h)⟩
  choose E_p hEp_prop using hEp_all
  let Ev : F → ℝ := fun z ↦ E₀ z + ∑ x ∈ t, E_p x z
  have hEv_m : Measurable Ev := hE₀_m.add (Finset.measurable_sum t fun x hx ↦ (hEp_prop x hx).1)
  have hEv_ae_v : Ev =ᵐ[volume.restrict Ω'] v := by
    filter_upwards [ae_restrict_mem hΩ'_open.measurableSet, hv_ae] with z hzΩ hzv
    have hsum_z : ∑ x ∈ t, E_p x z = (∑ x ∈ t, ψ x z) * v' z := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ (hEp_prop x hx).2.1 z hzΩ
    dsimp only [Ev, E₀]
    rw [indicator_of_mem hzΩ, hsum_z, ← add_mul, hsum_one z (subset_closure hzΩ), one_mul, hzv]
  have hEv_supp : ∀ z ∉ ball (0 : F) R₀, Ev z = 0 := by
    intro z hzR₀
    have hz_int : z ∉ ball (0 : F) R_int := fun h ↦
      hzR₀ (ball_subset_ball ((le_max_left _ _).trans (le_max_left _ _)) h)
    have hE₀_z : E₀ z = 0 := by
      by_cases hzΩ : z ∈ Ω'
      · simp [E₀, hzΩ, image_eq_zero_of_notMem_tsupport (fun h ↦ hz_int (hR_int h))]
      · simp [E₀, hzΩ]
    have hsum_z : ∑ x ∈ t, E_p x z = 0 := Finset.sum_eq_zero fun x hx ↦
      (hEp_prop x hx).2.2.1 z fun hRp ↦ hzR₀ <| by
        have h1 := Finset.single_le_sum (f := fun y ↦ if hy : y ∈ t then R_p y hy else 0)
          (fun y hy ↦ by simp only [hy, ↓reduceDIte]; exact (hRp_pos y hy).le) hx
        simp only [hx, ↓reduceDIte] at h1
        exact ball_subset_ball ((by linarith : R_p x hx ≤ _).trans (le_max_right _ _)) hRp
    simp [Ev, hE₀_z, hsum_z]
  have hL2_E₀ : ∫⁻ z, ‖E₀ z‖ₑ ^ (2 : ℝ) ∂volume ≤ ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_indicator hΩ'_open.measurableSet]
    refine lintegral_mono fun z ↦ ?_
    by_cases hzΩ : z ∈ Ω'
    · simp only [E₀, indicator_of_mem hzΩ, eNorm_mul]
      exact ENNReal.rpow_le_rpow (mul_le_of_le_one_left' (by
        simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hψ₀_bd z))) zero_le_two
    · simp [E₀, hzΩ, ENNReal.zero_rpow_of_pos two_pos]
  set J_v : ℝ≥0∞ := ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v'
  have hsum_pieces :
      (∑ x ∈ t, ∫⁻ z, ‖E_p x z‖ₑ ^ (2 : ℝ) ∂volume) +
        (∑ x ∈ t, TauCeti.gagliardoEnergy 2 s Set.univ (E_p x)) ≤ ENNReal.ofReal C_sum * J_v := by
    rw [← Finset.sum_add_distrib, show ENNReal.ofReal C_sum =
      ∑ x ∈ t, ENNReal.ofReal (if hx : x ∈ t then C_p x hx else 0) from
        ENNReal.ofReal_sum_of_nonneg fun x hx ↦ by
          simp only [hx, ↓reduceDIte]; exact (hCp_pos x hx).le,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    simp only [hx, ↓reduceDIte]; exact (hEp_prop x hx).2.2.2
  have hL2_Ev : ∫⁻ z, ‖Ev z‖ₑ ^ (2 : ℝ) ∂volume ≤
      4 * ∫⁻ z, ‖E₀ z‖ₑ ^ (2 : ℝ) ∂volume + 4 * ∫⁻ z, ‖∑ x ∈ t, E_p x z‖ₑ ^ (2 : ℝ) ∂volume := by
    calc ∫⁻ z, ‖Ev z‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ z, (4 * ‖E₀ z‖ₑ ^ (2 : ℝ) + 4 * ‖∑ x ∈ t, E_p x z‖ₑ ^ (2 : ℝ)) ∂volume :=
          lintegral_mono fun z ↦ by dsimp only [Ev]; rw [← mul_add]; exact enorm_add_sq_le _ _
      _ = 4 * ∫⁻ z, ‖E₀ z‖ₑ ^ (2 : ℝ) ∂volume +
            4 * ∫⁻ z, ‖∑ x ∈ t, E_p x z‖ₑ ^ (2 : ℝ) ∂volume := by
          rw [lintegral_add_left' (by fun_prop), lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]
  have hG_Ev : TauCeti.gagliardoEnergy 2 s Set.univ Ev ≤
      4 * TauCeti.gagliardoEnergy 2 s Set.univ E₀ +
        4 * TauCeti.gagliardoEnergy 2 s Set.univ (fun z ↦ ∑ x ∈ t, E_p x z) := by
    have h2 : (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 := by norm_num
    change TauCeti.gagliardoEnergy 2 s Set.univ (E₀ + fun z ↦ ∑ x ∈ t, E_p x z) ≤ _
    exact (TauCeti.gagliardoEnergy_add_le one_le_two s Set.univ hE₀_m.aemeasurable).trans
      (by rw [h2, mul_add])
  have hCsq_eq : ENNReal.ofReal C_sq =
      4 * (1 + ENNReal.ofReal C_int) + 4 * ((4 : ℝ≥0∞) ^ t.card * ENNReal.ofReal C_sum) := by
    dsimp only [C_sq]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add zero_le_one hCint_pos.le, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    have h1 : ENNReal.ofReal 1 = 1 := by norm_num
    have h4 : ENNReal.ofReal 4 = 4 := by norm_num
    rw [h1, h4]
  have hEv_energy : ∫⁻ z, ‖Ev z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ Ev ≤
      ENNReal.ofReal C_sq *
        (∫⁻ z in Ω', ‖v z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v) := by
    have hJv_eq : J_v =
        ∫⁻ z in Ω', ‖v z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v := by
      dsimp only [J_v]
      rw [TauCeti.gagliardoEnergy_congr_ae hv_ae.symm]
      congr 1
      exact lintegral_congr_ae (hv_ae.symm.mono fun z hz ↦ by dsimp only [v']; rw [hz])
    rw [← hJv_eq]
    calc ∫⁻ z, ‖Ev z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ Ev
        ≤ (4 * ∫⁻ z, ‖E₀ z‖ₑ ^ (2 : ℝ) ∂volume + 4 * ∫⁻ z, ‖∑ x ∈ t, E_p x z‖ₑ ^ (2 : ℝ) ∂volume) +
          (4 * TauCeti.gagliardoEnergy 2 s Set.univ E₀ +
            4 * TauCeti.gagliardoEnergy 2 s Set.univ (fun z ↦ ∑ x ∈ t, E_p x z)) :=
          add_le_add hL2_Ev hG_Ev
      _ ≤ (4 * ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume +
            4 * ((4 : ℝ≥0∞) ^ t.card * ∑ x ∈ t, ∫⁻ z, ‖E_p x z‖ₑ ^ (2 : ℝ) ∂volume)) +
          (4 * (ENNReal.ofReal C_int * J_v) +
            4 * ((4 : ℝ≥0∞) ^ t.card * ∑ x ∈ t, TauCeti.gagliardoEnergy 2 s Set.univ (E_p x))) :=
          add_le_add
            (add_le_add (mul_le_mul_right hL2_E₀ 4) (mul_le_mul_right (finset_sum_le_four_pow
              (fun g ↦ ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂volume)
              (by simp [ENNReal.zero_rpow_of_pos two_pos])
              (fun f g hf ↦ ((lintegral_mono fun z ↦ enorm_add_sq_le (f z) (g z)).trans_eq
                (by rw [lintegral_const_mul' _ _ (by norm_num),
                  lintegral_add_left' (hf.eNorm.pow_const 2).aemeasurable, mul_add])))
              t E_p fun x hx ↦ (hEp_prop x hx).1) 4))
            (add_le_add (mul_le_mul_right (hCint v' hv'_m.aestronglyMeasurable) 4)
              (mul_le_mul_right (finset_sum_le_four_pow (TauCeti.gagliardoEnergy 2 s Set.univ)
                (by simp) (fun f g hf ↦
                  (TauCeti.gagliardoEnergy_add_le one_le_two s Set.univ hf.aemeasurable).trans_eq
                    (by rw [show (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 by norm_num, mul_add]))
                t E_p fun x hx ↦ (hEp_prop x hx).1) 4))
      _ = 4 * ∫⁻ z in Ω', ‖v' z‖ₑ ^ (2 : ℝ) ∂volume + 4 * (ENNReal.ofReal C_int * J_v) +
          4 * ((4 : ℝ≥0∞) ^ t.card * ((∑ x ∈ t, ∫⁻ z, ‖E_p x z‖ₑ ^ (2 : ℝ) ∂volume) +
            (∑ x ∈ t, TauCeti.gagliardoEnergy 2 s Set.univ (E_p x)))) := by ring
      _ ≤ 4 * J_v + 4 * (ENNReal.ofReal C_int * J_v) +
          4 * ((4 : ℝ≥0∞) ^ t.card * (ENNReal.ofReal C_sum * J_v)) :=
          add_le_add (add_le_add (mul_le_mul_right le_self_add 4) le_rfl)
            (mul_le_mul_right (mul_le_mul_right hsum_pieces _) 4)
      _ = ENNReal.ofReal C_sq * J_v := by rw [hCsq_eq]; ring
  have hv_lp_lt : ∫⁻ z in Ω', ‖v z‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    have he := hv_mem.1.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
      hv_mem.1.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_two] at he
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at he; exact lt_irrefl ⊤ he
  have hRHS_lt : ENNReal.ofReal C_sq *
      (∫⁻ z in Ω', ‖v z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hv_lp_lt, hv_mem.2.lt_top⟩)
  have hEv_lt : ∫⁻ z, ‖Ev z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ Ev < ⊤ :=
    hEv_energy.trans_lt hRHS_lt
  have hEv_lp : MemLp Ev (ENNReal.ofReal 2) (volume.restrict Set.univ) := by
    rw [memLp_iff_eLpNorm_of_pos (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
      hEv_m.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_two, Measure.restrict_univ]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt le_self_add hEv_lt).ne
  have hEv_mem : TauCeti.MemWsp 2 s Set.univ Ev :=
    (TauCeti.memWsp_def 2 s Set.univ Ev).mpr ⟨hEv_lp, (lt_of_le_of_lt le_add_self hEv_lt).ne⟩
  have hEv_norm : TauCeti.wspNorm 2 s Set.univ Ev ≤ Real.sqrt C_sq * TauCeti.wspNorm 2 s Ω' v := by
    rw [TauCeti.wspNorm_def, TauCeti.wspNorm_def, Measure.restrict_univ]
    have hreal :
        (∫⁻ z, ‖Ev z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ Ev).toReal ≤
          C_sq *
            (∫⁻ z in Ω', ‖v z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v).toReal := by
      have hm := ENNReal.toReal_mono hRHS_lt.ne hEv_energy
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCsq_pos.le] at hm
    calc (∫⁻ z, ‖Ev z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ Ev).toReal ^
            (1 / 2 : ℝ)
        ≤ (C_sq *
            (∫⁻ z in Ω', ‖v z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v).toReal) ^
            (1 / 2 : ℝ) := Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by norm_num)
      _ = Real.sqrt C_sq *
            (∫⁻ z in Ω', ‖v z‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Ω' v).toReal ^
              (1 / 2 : ℝ) := by
          rw [Real.mul_rpow hCsq_pos.le ENNReal.toReal_nonneg, Real.sqrt_eq_rpow]
  let Eu : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Ev (ι x)
  have hEu_ae : Eu =ᵐ[volume.restrict Ω] u := by
    have hpre : ι ⁻¹' Ω' = Ω := ι.toEquiv.preimage_image Ω
    have hmp_res : MeasurePreserving ι (volume.restrict Ω) (volume.restrict Ω') := by
      rw [← hpre]; exact ι.measurePreserving.restrict_preimage_emb
        ι.toHomeomorph.toMeasurableEquiv.measurableEmbedding Ω'
    filter_upwards [hmp_res.quasiMeasurePreserving.ae_eq_comp hEv_ae_v] with x hx
    simpa [Eu, v] using hx
  have hEu_supp : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀, Eu x = 0 := fun x hx ↦
    hEv_supp (ι x) fun hmem ↦ hx <| by
      rw [mem_ball_zero_iff] at hmem ⊢
      have hnorm : ‖ι x‖ = ‖x‖ := (TauCeti.PDE.euclideanSplitEquiv hn).norm_map x
      rwa [← hnorm]
  have hEu_eq : Eu = fun x ↦ Ev (ι.symm.symm x) := funext fun x ↦ by simp [Eu]
  have huniv_img : ι.symm '' (Set.univ : Set F) = Set.univ :=
    ι.symm.toEquiv.image_eq_preimage_symm Set.univ
  refine ⟨Eu, hEu_ae, hEu_supp, ?_, ?_⟩
  · rw [hEu_eq, ← huniv_img]
    exact (memWsp_comp_affineIsometryEquiv_iff ι.symm 2 s Set.univ Ev).mpr hEv_mem
  · have h1 : TauCeti.wspNorm 2 s Set.univ Eu = TauCeti.wspNorm 2 s Set.univ Ev := by
      rw [hEu_eq, ← huniv_img]; exact wspNorm_comp_affineIsometryEquiv ι.symm 2 s Set.univ Ev
    rw [h1, ← wspNorm_comp_affineIsometryEquiv ι 2 s Ω u]; exact hEv_norm

end FractionalExtension


end MeasureTheory
