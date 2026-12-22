/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.BolzaProblem
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

import PaperLib.MeasureTheory.Integral.BiLipschitzReparam
import PaperLib.Optimization.Control.BolzaReparam
import PaperLib.Optimization.Control.BolzaTimeVariation
import PaperLib.Optimization.Control.RadialSubdiffExtension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Du Bois--Reymond--Erdmann Necessary Condition for Discontinuous Bolza Problems

Nonsmooth Du Bois--Reymond--Erdmann necessary optimality condition in radial convex subdifferential
form for controlled-linear Bolza optimal control problems with Borel dynamics, cone control
constraints, state constraints, and Lebesgue--Borel Lagrangians satisfying Cesari--Clarke
time-Lipschitz Condition `(S)`.

## Main declarations

* `OptimalControl.duBoisReymond_bolza`: Du Bois--Reymond--Erdmann necessary condition for
  extended-real Lagrangians satisfying domain-propagating Condition `(S)` and open radial
  effective domains, without requiring lower semicontinuity in `(s, u)` (Bettiol--Mariconda,
  *J. Math. Anal. Appl.* 489 (2020), Theorem 3.1).
* `OptimalControl.duBoisReymond_bolza_of_finite`: finite-valued Du Bois--Reymond--Erdmann
  necessary condition under literal Condition `(S)` without lower semicontinuity or openness
  hypotheses on `(s, u) ↦ Λ(s, y, u)` (Bettiol--Mariconda, *Appl. Math. Optim.* 83 (2021),
  Theorem 2).
* `OptimalControl.duBoisReymond_bolza_of_isBolzaMin`,
  `OptimalControl.duBoisReymond_bolza_of_finite_of_isBolzaMin`: specializations to global
  minimizers.
* `OptimalControl.not_duBoisReymond_without_conditionS`,
  `OptimalControl.not_duBoisReymond_without_domainPropagation`: sharpness counterexamples showing
  that both time-Lipschitz Condition `(S)` and domain propagation are necessary.

## Literature references

* P. Bettiol and C. Mariconda, *Regularity and necessary conditions for a Bolza optimal control
  problem*, J. Math. Anal. Appl. 489 (2020), no. 1, 124123.
* P. Bettiol and C. Mariconda, *A Du Bois--Reymond convex inclusion for non-autonomous problems of
  the Calculus of Variations and regularity of minimizers*, Appl. Math. Optim. 83 (2021),
  2083--2107.

## References

* Piernicola Bettiol, Carlo Mariconda, *Uniform boundedness for the optimal controls of a
  discontinuous, non-convex Bolza problem*, arXiv:2201.06158 (2022) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimalControl

section MainTheorems

private lemma memW11_const_real (t T c : ℝ) : MemW11 t T (fun _ : ℝ ↦ c) := by
  rw [memW11_iff]
  refine ⟨(LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  simp only [deriv_const']
  exact MemLp.zero

private lemma exists_disjoint_borel_subsets_of_pos {a b : ℝ} (hab : a ≤ b)
    {B₁' B₂' : Set ℝ} (hB₁ : MeasurableSet B₁') (hB₁_sub : B₁' ⊆ Icc a b)
    (hB₁_pos : 0 < volume B₁') (hB₂ : MeasurableSet B₂') (_hB₂_sub : B₂' ⊆ Icc a b)
    (hB₂_pos : 0 < volume B₂') :
    ∃ B₁₀ B₂₀ : Set ℝ, MeasurableSet B₁₀ ∧ B₁₀ ⊆ B₁' ∧ 0 < volume B₁₀ ∧
      MeasurableSet B₂₀ ∧ B₂₀ ⊆ B₂' ∧ 0 < volume B₂₀ ∧ Disjoint B₁₀ B₂₀ := by
  by_cases hdiff : 0 < volume (B₁' \ B₂')
  · exact ⟨B₁' \ B₂', B₂', hB₁.diff hB₂, sdiff_subset, hdiff, hB₂, le_rfl, hB₂_pos,
      disjoint_sdiff_self_left⟩
  · have hdiff_zero : volume (B₁' \ B₂') = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hdiff)
    set E : Set ℝ := B₁' ∩ B₂'
    have hE_meas : MeasurableSet E := hB₁.inter hB₂
    have hE_sub : E ⊆ Icc a b := inter_subset_left.trans hB₁_sub
    have hE_ne_top : volume E ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hE_sub)
    have hE_pos : 0 < volume E := by
      have hsub : B₁' ⊆ E ∪ (B₁' \ B₂') := fun x hx ↦ by
        by_cases hx₂ : x ∈ B₂' <;> [exact Or.inl ⟨hx, hx₂⟩; exact Or.inr ⟨hx, hx₂⟩]
      have hle : volume B₁' ≤ volume E + volume (B₁' \ B₂') :=
        (measure_mono hsub).trans (measure_union_le E (B₁' \ B₂'))
      rw [hdiff_zero, add_zero] at hle
      exact hB₁_pos.trans_le hle
    have hE_toReal_pos : 0 < (volume E).toReal := ENNReal.toReal_pos hE_pos.ne' hE_ne_top
    set half : ℝ := (volume E).toReal / 2
    have hhalf_pos : 0 < half := half_pos hE_toReal_pos
    have hhalf_lt : ENNReal.ofReal half < volume E := by
      rw [← ENNReal.ofReal_toReal hE_ne_top, ENNReal.ofReal_lt_ofReal_iff hE_toReal_pos]
      dsimp [half]; linarith
    obtain ⟨r, _, hr_vol⟩ :=
      TauCeti.exists_Icc_inter_volume_eq hab hE_meas hE_sub hhalf_pos.le hhalf_lt.le
    refine ⟨E ∩ Icc a r, E \ Icc a r, hE_meas.inter measurableSet_Icc,
      inter_subset_left.trans inter_subset_left, ?_, hE_meas.diff measurableSet_Icc,
      sdiff_subset.trans inter_subset_right, ?_, disjoint_sdiff_right.mono_left inter_subset_right⟩
    · rw [hr_vol, ENNReal.ofReal_pos]
      exact hhalf_pos
    · by_contra h0
      have hz : volume (E \ Icc a r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have hsub : E ⊆ (E ∩ Icc a r) ∪ (E \ Icc a r) := fun x hx ↦ by
        by_cases hxr : x ∈ Icc a r <;> [exact Or.inl ⟨hx, hxr⟩; exact Or.inr ⟨hx, hxr⟩]
      have hle : volume E ≤ volume (E ∩ Icc a r) + volume (E \ Icc a r) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      rw [hz, add_zero, hr_vol] at hle
      exact hhalf_lt.not_ge hle

private lemma twoSet_radialSlope_contradiction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {t₀ T t α d κ A ε_star : ℝ} {γ γ_b : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {Λ_b : ℝ × (E × F) → EReal}
    {b : E → F →L[ℝ] E} {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star y_b : ℝ → E} {u_star u_b : ℝ → F} {G₀ : Set ℝ} {a b_hi q₁ q₂ : ℚ}
    (ht₀t : t₀ ≤ t) (htT : t < T)
    (hta : t < (a : ℝ)) (hab : (a : ℝ) ≤ (b_hi : ℝ)) (hbT : (b_hi : ℝ) < T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hU : IsControlCone U) (hg_bot : ∀ y, g y ≠ ⊥)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star)
    (hmin : IsBolzaW11WeakMin t T Λ b U S g x y_star u_star)
    (hΛb_meas : Measurable Λ_b) (hyb_meas : Measurable y_b)
    (hub_meas : Measurable u_b) (hγb_meas : Measurable γ_b)
    (hG₀_meas : MeasurableSet G₀)
    (hG₀_eq : ∀ s ∈ G₀, y_b s = y_star s ∧ u_b s = u_star s ∧ γ_b s = γ s ∧
      ∀ (y : E) (u : F), Λ s y u = Λ_b (s, (y, u)))
    (hL_pos : 0 < volume {s ∈ G₀ ∩ Icc (a : ℝ) (b_hi : ℝ) |
      ((q₁ : ℝ) : EReal) <
        radialMuLeftSup (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s)})
    (hR_pos : 0 < volume {s ∈ G₀ ∩ Icc (a : ℝ) (b_hi : ℝ) |
      radialMuRightInf (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) <
        ((q₂ : ℝ) : EReal)})
    (h_lt : ∫ τ in Icc (a : ℝ) (b_hi : ℝ),
        (κ * (Λ τ (y_star τ) (u_star τ)).toReal + A * ‖u_star τ‖ + γ τ) ∂volume <
      (q₁ : ℝ) - (q₂ : ℝ)) : False := by
  let Λ'_b : ℝ → E → F → EReal := fun s y u ↦ Λ_b (s, (y, u))
  set G_ab : Set ℝ := G₀ ∩ Icc (a : ℝ) (b_hi : ℝ)
  have hG_ab_meas : MeasurableSet G_ab := hG₀_meas.inter measurableSet_Icc
  obtain ⟨B₁', μ₁, hB₁'_meas, hB₁'_pos, hB₁'_sub, hμ₁_meas, hB₁'_mem⟩ :=
    exists_borel_subset_radialMuLeftSup_gt_and_selector hΛb_meas hyb_meas hub_meas hG_ab_meas hL_pos
  obtain ⟨B₂', μ₂, hB₂'_meas, hB₂'_pos, hB₂'_sub, hμ₂_meas, hB₂'_mem⟩ :=
    exists_borel_subset_radialMuRightInf_lt_and_selector
      hΛb_meas hyb_meas hub_meas hG_ab_meas hR_pos
  obtain ⟨B₁₀, B₂₀, hB₁₀_meas, hB₁₀_sub, hB₁₀_pos, hB₂₀_meas, hB₂₀_sub, hB₂₀_pos, hdisj⟩ :=
    exists_disjoint_borel_subsets_of_pos hab hB₁'_meas (hB₁'_sub.trans inter_subset_right)
      hB₁'_pos hB₂'_meas (hB₂'_sub.trans inter_subset_right) hB₂'_pos
  let invL₁ : ℝ → EReal := fun s ↦ Λ_b (s, (y_b s, (μ₁ s)⁻¹ • u_b s))
  let invL₂ : ℝ → EReal := fun s ↦ Λ_b (s, (y_b s, (μ₂ s)⁻¹ • u_b s))
  have hinvL₁_meas : Measurable invL₁ :=
    hΛb_meas.comp (measurable_id.prodMk (hyb_meas.prodMk (hμ₁_meas.inv.smul hub_meas)))
  have hinvL₂_meas : Measurable invL₂ :=
    hΛb_meas.comp (measurable_id.prodMk (hyb_meas.prodMk (hμ₂_meas.inv.smul hub_meas)))
  have htoR₁_meas : Measurable (fun s ↦ |(invL₁ s).toReal|) :=
    continuous_abs.measurable.comp (measurable_ereal_toReal.comp hinvL₁_meas)
  have htoR₂_meas : Measurable (fun s ↦ |(invL₂ s).toReal|) :=
    continuous_abs.measurable.comp (measurable_ereal_toReal.comp hinvL₂_meas)
  have hu_meas : Measurable (fun s ↦ ‖u_b s‖) := hub_meas.norm
  have hγ_meas : Measurable (fun s ↦ |γ_b s|) := continuous_abs.measurable.comp hγb_meas
  let B₁_N : ℕ → Set ℝ := fun N ↦ B₁₀ ∩
    {s | (1 : ℝ) / ((N : ℝ) + 2) ≤ μ₁ s} ∩
    {s | μ₁ s ≤ 1 - (1 : ℝ) / ((N : ℝ) + 2)} ∩
    {s | |(invL₁ s).toReal| ≤ (N : ℝ)} ∩
    {s | ‖u_b s‖ ≤ (N : ℝ)} ∩
    {s | |γ_b s| ≤ (N : ℝ)}
  let B₂_N : ℕ → Set ℝ := fun N ↦ B₂₀ ∩
    {s | 1 + (1 : ℝ) / ((N : ℝ) + 2) ≤ μ₂ s} ∩
    {s | μ₂ s ≤ (N : ℝ) + 2} ∩
    {s | |(invL₂ s).toReal| ≤ (N : ℝ)} ∩
    {s | ‖u_b s‖ ≤ (N : ℝ)} ∩
    {s | |γ_b s| ≤ (N : ℝ)}
  have hB₁_N_meas : ∀ N, MeasurableSet (B₁_N N) := fun N ↦
    (((((hB₁₀_meas.inter (measurableSet_le measurable_const hμ₁_meas)).inter
      (measurableSet_le hμ₁_meas measurable_const)).inter
      (measurableSet_le htoR₁_meas measurable_const)).inter
      (measurableSet_le hu_meas measurable_const)).inter
      (measurableSet_le hγ_meas measurable_const))
  have hB₂_N_meas : ∀ N, MeasurableSet (B₂_N N) := fun N ↦
    (((((hB₂₀_meas.inter (measurableSet_le measurable_const hμ₂_meas)).inter
      (measurableSet_le hμ₂_meas measurable_const)).inter
      (measurableSet_le htoR₂_meas measurable_const)).inter
      (measurableSet_le hu_meas measurable_const)).inter
      (measurableSet_le hγ_meas measurable_const))
  have hB₁_mono : Monotone B₁_N := fun N M hNM s hs ↦ by
    dsimp only [B₁_N] at hs ⊢
    simp only [mem_inter_iff, mem_ofPred_eq] at hs ⊢
    rcases hs with ⟨⟨⟨⟨⟨hs0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    have hinv : (1 : ℝ) / ((M : ℝ) + 2) ≤ (1 : ℝ) / ((N : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hNM' : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
    exact ⟨⟨⟨⟨⟨hs0, hinv.trans h1⟩, h2.trans (by linarith)⟩, h3.trans hNM'⟩,
      h4.trans hNM'⟩, h5.trans hNM'⟩
  have hB₂_mono : Monotone B₂_N := fun N M hNM s hs ↦ by
    dsimp only [B₂_N] at hs ⊢
    simp only [mem_inter_iff, mem_ofPred_eq] at hs ⊢
    rcases hs with ⟨⟨⟨⟨⟨hs0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    have hinv : (1 : ℝ) / ((M : ℝ) + 2) ≤ (1 : ℝ) / ((N : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hNM' : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
    have hinc : (1 : ℝ) + 1 / ((M : ℝ) + 2) ≤ 1 + 1 / ((N : ℝ) + 2) := by linarith
    exact ⟨⟨⟨⟨⟨hs0, hinc.trans h1⟩, h2.trans (by linarith)⟩, h3.trans hNM'⟩, h4.trans hNM'⟩,
      h5.trans hNM'⟩
  have hB₁_union : B₁₀ ⊆ ⋃ N, B₁_N N := fun s hs0 ↦ by
    have hs₁ := hB₁'_mem s (hB₁₀_sub hs0)
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hs₁.1
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hs₁.2.1)
    obtain ⟨n₃, hn₃⟩ := exists_nat_ge |(invL₁ s).toReal|
    obtain ⟨n₄, hn₄⟩ := exists_nat_ge ‖u_b s‖
    obtain ⟨n₅, hn₅⟩ := exists_nat_ge |γ_b s|
    let N := max n₁ (max n₂ (max n₃ (max n₄ n₅)))
    have hle₁ : (n₁ : ℝ) + 1 ≤ (N : ℝ) + 2 := by
      exact_mod_cast (by dsimp [N]; omega : n₁ + 1 ≤ N + 2)
    have hle₂ : (n₂ : ℝ) + 1 ≤ (N : ℝ) + 2 := by
      exact_mod_cast (by dsimp [N]; omega : n₂ + 1 ≤ N + 2)
    have hN₃ : (n₃ : ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : n₃ ≤ N)
    have hN₄ : (n₄ : ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : n₄ ≤ N)
    have hN₅ : (n₅ : ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : n₅ ≤ N)
    refine mem_iUnion.mpr ⟨N, ?_⟩
    dsimp only [B₁_N]
    simp only [mem_inter_iff, mem_ofPred_eq]
    have h1 := (one_div_le_one_div_of_le (by positivity) hle₁).trans hn₁.le
    have h2 := (one_div_le_one_div_of_le (by positivity) hle₂).trans hn₂.le
    exact ⟨⟨⟨⟨⟨hs0, h1⟩, by linarith⟩, hn₃.trans hN₃⟩, hn₄.trans hN₄⟩, hn₅.trans hN₅⟩
  have hB₂_union : B₂₀ ⊆ ⋃ N, B₂_N N := fun s hs0 ↦ by
    have hs₂ := hB₂'_mem s (hB₂₀_sub hs0)
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hs₂.1)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge (μ₂ s)
    obtain ⟨n₃, hn₃⟩ := exists_nat_ge |(invL₂ s).toReal|
    obtain ⟨n₄, hn₄⟩ := exists_nat_ge ‖u_b s‖
    obtain ⟨n₅, hn₅⟩ := exists_nat_ge |γ_b s|
    let N := max n₁ (max n₂ (max n₃ (max n₄ n₅)))
    have hle₁ : (n₁ : ℝ) + 1 ≤ (N : ℝ) + 2 := by
      exact_mod_cast (by dsimp [N]; omega : n₁ + 1 ≤ N + 2)
    have hN₂ : (n₂ : ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : n₂ ≤ N)
    have hN₃ : (n₃ : ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : n₃ ≤ N)
    have hN₄ : (n₄ : ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : n₄ ≤ N)
    have hN₅ : (n₅ : ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : n₅ ≤ N)
    refine mem_iUnion.mpr ⟨N, ?_⟩
    dsimp only [B₂_N]
    simp only [mem_inter_iff, mem_ofPred_eq]
    have h1 := (one_div_le_one_div_of_le (by positivity) hle₁).trans hn₁.le
    exact ⟨⟨⟨⟨⟨hs0, by linarith⟩, by linarith⟩, hn₃.trans hN₃⟩, hn₄.trans hN₄⟩, hn₅.trans hN₅⟩
  obtain ⟨N₁, hN₁⟩ :=
    exists_measure_pos_of_not_measure_iUnion_null (ne_zero_of_lt (hB₁₀_pos.trans_le
      (measure_mono hB₁_union)))
  obtain ⟨N₂, hN₂⟩ :=
    exists_measure_pos_of_not_measure_iUnion_null (ne_zero_of_lt (hB₂₀_pos.trans_le
      (measure_mono hB₂_union)))
  set N : ℕ := max N₁ N₂
  have hB₁_pos : 0 < volume (B₁_N N) := hN₁.trans_le (measure_mono (hB₁_mono (le_max_left _ _)))
  have hB₂_pos : 0 < volume (B₂_N N) := hN₂.trans_le (measure_mono (hB₂_mono (le_max_right _ _)))
  have hB₁_G : B₁_N N ⊆ G_ab := fun s hs ↦ hB₁'_sub (hB₁₀_sub hs.1.1.1.1.1)
  have hB₂_G : B₂_N N ⊆ G_ab := fun s hs ↦ hB₂'_sub (hB₂₀_sub hs.1.1.1.1.1)
  have hdisj_N : Disjoint (B₁_N N) (B₂_N N) :=
    hdisj.mono (fun _ hs ↦ hs.1.1.1.1.1) (fun _ hs ↦ hs.1.1.1.1.1)
  have hB₁_bd : ∀ s ∈ B₁_N N,
      (1 : ℝ) / ((N : ℝ) + 2) ≤ μ₁ s ∧ μ₁ s ≤ 1 - (1 : ℝ) / ((N : ℝ) + 2) ∧
      Λ s (y_star s) ((μ₁ s)⁻¹ • u_star s) < ⊤ ∧
      |(Λ s (y_star s) ((μ₁ s)⁻¹ • u_star s)).toReal| ≤ (N : ℝ) ∧
      ‖u_star s‖ ≤ (N : ℝ) ∧ |γ s| ≤ (N : ℝ) ∧
      (q₁ : ℝ) < radialMuSlope Λ s (y_star s) (u_star s) (μ₁ s) := by
    intro s hs
    have hsG_ab : s ∈ G_ab := hB₁_G hs
    rcases hG₀_eq s hsG_ab.1 with ⟨hy, hu, hγ_s, hΛ_s⟩
    have hs_mem := hB₁'_mem s (hB₁₀_sub hs.1.1.1.1.1)
    have hslope_eq : radialMuSlope Λ'_b s (y_b s) (u_b s) (μ₁ s) =
        radialMuSlope Λ s (y_star s) (u_star s) (μ₁ s) := by
      simp only [radialMuSlope_apply, Λ'_b, hy, hu, hΛ_s]
    have hfin_s : Λ s (y_star s) ((μ₁ s)⁻¹ • u_star s) < ⊤ := by
      rw [hΛ_s, ← hy, ← hu]; exact hs_mem.2.2.1
    have htoR_s : |(Λ s (y_star s) ((μ₁ s)⁻¹ • u_star s)).toReal| ≤ (N : ℝ) := by
      rw [hΛ_s, ← hy, ← hu]; exact hs.1.1.2
    exact ⟨hs.1.1.1.1.2, hs.1.1.1.2, hfin_s, htoR_s, hu ▸ hs.1.2, hγ_s ▸ hs.2,
      hslope_eq ▸ hs_mem.2.2.2⟩
  have hB₂_bd : ∀ s ∈ B₂_N N,
      1 + (1 : ℝ) / ((N : ℝ) + 2) ≤ μ₂ s ∧ μ₂ s ≤ (N : ℝ) + 2 ∧
      Λ s (y_star s) ((μ₂ s)⁻¹ • u_star s) < ⊤ ∧
      |(Λ s (y_star s) ((μ₂ s)⁻¹ • u_star s)).toReal| ≤ (N : ℝ) ∧
      ‖u_star s‖ ≤ (N : ℝ) ∧ |γ s| ≤ (N : ℝ) ∧
      radialMuSlope Λ s (y_star s) (u_star s) (μ₂ s) < (q₂ : ℝ) := by
    intro s hs
    have hsG_ab : s ∈ G_ab := hB₂_G hs
    rcases hG₀_eq s hsG_ab.1 with ⟨hy, hu, hγ_s, hΛ_s⟩
    have hs_mem := hB₂'_mem s (hB₂₀_sub hs.1.1.1.1.1)
    have hslope_eq : radialMuSlope Λ'_b s (y_b s) (u_b s) (μ₂ s) =
        radialMuSlope Λ s (y_star s) (u_star s) (μ₂ s) := by
      simp only [radialMuSlope_apply, Λ'_b, hy, hu, hΛ_s]
    have hfin_s : Λ s (y_star s) ((μ₂ s)⁻¹ • u_star s) < ⊤ := by
      rw [hΛ_s, ← hy, ← hu]; exact hs_mem.2.1
    have htoR_s : |(Λ s (y_star s) ((μ₂ s)⁻¹ • u_star s)).toReal| ≤ (N : ℝ) := by
      rw [hΛ_s, ← hy, ← hu]; exact hs.1.1.2
    exact ⟨hs.1.1.1.1.2, hs.1.1.1.2, hfin_s, htoR_s, hu ▸ hs.1.2, hγ_s ▸ hs.2,
      hslope_eq ▸ hs_mem.2.2⟩
  have hineq := bolza_twoSet_timeVariation_ineq ht₀t hta.le hab hbT.le htT hnb hmeas hU hg_bot
    hlg hS hmin (hB₁_N_meas N) (hB₁_G.trans inter_subset_right) hB₁_pos
    (hB₂_N_meas N) (hB₂_G.trans inter_subset_right) hB₂_pos hdisj_N hμ₁_meas hμ₂_meas
    (by positivity : 0 < (1 : ℝ) / ((N : ℝ) + 2))
    (by positivity : 0 < (1 : ℝ) / ((N : ℝ) + 2)) (Nat.cast_nonneg N) hB₁_bd hB₂_bd
  linarith

private theorem duBoisReymond_bolza_core {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {t₀ T t α d κ A ε_star : ℝ} {γ : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (ht₀T : t₀ < T) (ht : t ∈ Icc t₀ T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥)
    (hmeas : LebesgueBorelMeasurable Λ)
    (hU : IsControlCone U)
    (hg_bot : ∀ y, g y ≠ ⊥)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star)
    (hαβ_open : ∀ᵐ s ∂volume.restrict (Icc t T),
      Λ s (y_star s) (u_star s) < ⊤ →
        radialMuLeftSup Λ s (y_star s) (u_star s) ≠ ⊥ ∧
        radialMuRightInf Λ s (y_star s) (u_star s) ≠ ⊤)
    (hmin : IsBolzaW11WeakMin t T Λ b U S g x y_star u_star) :
    ∃ p : ℝ → ℝ, MemW11 t T p ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s)) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        |deriv p s| ≤ κ * (Λ s (y_star s) (u_star s)).toReal + A * ‖u_star s‖ + γ s) := by
  classical
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · exact ⟨fun _ ↦ 0, memW11_const_real t t 0, by simp, by simp⟩
  rcases (conditionSWitness_iff t₀ T Λ κ A γ ε_star).mp hS with ⟨_, _, _, hγ, _⟩
  rcases (isBolzaW11WeakMin_iff t T Λ b U S g x y_star u_star).mp hmin with ⟨hadm, _, _, _⟩
  rcases (isBolzaAdmissible_iff ..).mp hadm with ⟨hy_w11, hu_meas, _, _, _, _, _⟩
  obtain ⟨_, hΛ_star_fin, _, _, hint_ψ, _, _, _, _⟩ :=
    bolza_optimal_integrability_of_admissible ht.1 htT hnb hmeas hlg hg_bot κ A hγ hadm
  let ψ_wt : ℝ → ℝ := fun τ ↦ κ * (Λ τ (y_star τ) (u_star τ)).toReal + A * ‖u_star τ‖ + γ τ
  have hS_nn := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1)
    (conditionSWitness_nonneg_bound ht₀T hS)
  have hψ_nn : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 ≤ ψ_wt τ := by
    filter_upwards [hS_nn, hΛ_star_fin] with τ hτ hfin
    exact hτ (y_star τ) (u_star τ) hfin
  obtain ⟨Λ_b, N₀, hΛb_meas, hN₀_meas, hN₀_vol, hΛ_eq⟩ :=
    lebesgueBorel_ae_eq_borel ((lebesgueBorelMeasurable_iff Λ).mp hmeas)
  let y_b : ℝ → E := fun s ↦ y_star (max t (min s T))
  have hyb_cont : Continuous y_b := hy_w11.continuousOn.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    fun s ↦ ⟨le_max_left _ _, max_le htT.le (min_le_right _ _)⟩
  have hyb_meas : Measurable y_b := hyb_cont.measurable
  have hyb_eq : ∀ s ∈ Icc t T, y_b s = y_star s := fun s hs ↦ by
    dsimp only [y_b]; rw [min_eq_left hs.2, max_eq_right hs.1]
  let u_b : ℝ → F := hu_meas.mk u_star
  have hub_meas : Measurable u_b := hu_meas.measurable_mk
  have hub_ae : ∀ᵐ s ∂volume.restrict (Icc t T), u_b s = u_star s := hu_meas.ae_eq_mk.symm
  have hγ_sub : IntegrableOn γ (Icc t T) volume := hγ.mono_set (Icc_subset_Icc_left ht.1)
  let γ_b : ℝ → ℝ := hγ_sub.aemeasurable.mk γ
  have hγb_meas : Measurable γ_b := hγ_sub.aemeasurable.measurable_mk
  have hγb_ae : ∀ᵐ s ∂volume.restrict (Icc t T), γ_b s = γ s :=
    hγ_sub.aemeasurable.ae_eq_mk.symm
  have hbad_ae_real : ∀ᵐ s ∂volume, s ∈ Icc t T →
      (u_b s = u_star s ∧ γ_b s = γ s ∧ Λ s (y_star s) (u_star s) < ⊤ ∧
        radialMuLeftSup Λ s (y_star s) (u_star s) ≠ ⊥ ∧
        radialMuRightInf Λ s (y_star s) (u_star s) ≠ ⊤) := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hub_ae, hγb_ae, hΛ_star_fin, hαβ_open] with s hu hγ' hfin hopen
    exact ⟨hu, hγ', hfin, hopen hfin⟩
  set N_raw : Set ℝ := {s ∈ Icc t T | ¬ (u_b s = u_star s ∧ γ_b s = γ s ∧
    Λ s (y_star s) (u_star s) < ⊤ ∧
    radialMuLeftSup Λ s (y_star s) (u_star s) ≠ ⊥ ∧
    radialMuRightInf Λ s (y_star s) (u_star s) ≠ ⊤)}
  have hN_raw_null : volume N_raw = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hbad_ae_real] with s hs ⟨hsI, hns⟩
    exact hns (hs hsI)
  let N₁ : Set ℝ := toMeasurable volume N_raw
  have hN₁_meas : MeasurableSet N₁ := measurableSet_toMeasurable volume N_raw
  have hN₁_vol : volume N₁ = 0 := by rw [measure_toMeasurable]; exact hN_raw_null
  let G₀ : Set ℝ := Ioo t T \ (N₀ ∪ N₁)
  have hG₀_meas : MeasurableSet G₀ := measurableSet_Ioo.diff (hN₀_meas.union hN₁_meas)
  have hG₀_sub : G₀ ⊆ Icc t T := sdiff_subset.trans Ioo_subset_Icc_self
  have hIcc_diff_G₀ : volume (Icc t T \ G₀) = 0 := by
    have hsub : Icc t T \ G₀ ⊆ ({t, T} : Set ℝ) ∪ (N₀ ∪ N₁) := by
      intro s ⟨hsI, hns⟩
      by_cases hsN : s ∈ N₀ ∪ N₁
      · exact Or.inr hsN
      · refine Or.inl ?_
        have hnIoo : s ∉ Ioo t T := fun hIoo ↦ hns ⟨hIoo, hsN⟩
        rcases eq_or_lt_of_le hsI.1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (le_antisymm hsI.2 (not_lt.mp fun hlt2 ↦ hnIoo ⟨hlt, hlt2⟩))
    exact measure_mono_null hsub (measure_union_null
      (measure_union_null (measure_singleton t) (measure_singleton T))
      (measure_union_null hN₀_vol hN₁_vol))
  have hG₀_prop : ∀ s ∈ G₀, y_b s = y_star s ∧ u_b s = u_star s ∧ γ_b s = γ s ∧
      Λ s (y_star s) (u_star s) < ⊤ ∧
      radialMuLeftSup Λ s (y_star s) (u_star s) ≠ ⊥ ∧
      radialMuRightInf Λ s (y_star s) (u_star s) ≠ ⊤ ∧
      ∀ (y : E) (u : F), Λ s y u = Λ_b (s, (y, u)) := by
    intro s ⟨hsIoo, hsN⟩
    have hsI := Ioo_subset_Icc_self hsIoo
    have hs_nN₀ : s ∉ N₀ := fun h ↦ hsN (Or.inl h)
    have hs_nN₁ : s ∉ N₁ := fun h ↦ hsN (Or.inr h)
    have hs_nraw : s ∉ N_raw := fun h ↦ hs_nN₁ (subset_toMeasurable volume N_raw h)
    have hok : u_b s = u_star s ∧ γ_b s = γ s ∧ Λ s (y_star s) (u_star s) < ⊤ ∧
        radialMuLeftSup Λ s (y_star s) (u_star s) ≠ ⊥ ∧
        radialMuRightInf Λ s (y_star s) (u_star s) ≠ ⊤ := by
      by_contra hnot
      exact hs_nraw ⟨hsI, hnot⟩
    exact ⟨hyb_eq s hsI, hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2,
      fun y u ↦ hΛ_eq s hs_nN₀ (y, u)⟩
  have hG₀_eq : ∀ s ∈ G₀, y_b s = y_star s ∧ u_b s = u_star s ∧ γ_b s = γ s ∧
      ∀ (y : E) (u : F), Λ s y u = Λ_b (s, (y, u)) :=
    fun s hs ↦ let ⟨h1, h2, h3, _, _, _, h7⟩ := hG₀_prop s hs; ⟨h1, h2, h3, h7⟩
  let Λ'_b : ℝ → E → F → EReal := fun s y u ↦ Λ_b (s, (y, u))
  have hαβ_b_eq : ∀ s ∈ G₀,
      radialMuLeftSup Λ'_b s (y_b s) (u_b s) = radialMuLeftSup Λ s (y_star s) (u_star s) ∧
      radialMuRightInf Λ'_b s (y_b s) (u_b s) = radialMuRightInf Λ s (y_star s) (u_star s) := by
    intro s hs
    rcases hG₀_eq s hs with ⟨hy, hu, _, hΛ⟩
    constructor
    · simp only [radialMuLeftSup_def, radialMuSlope_apply, Λ'_b, hy, hu, hΛ]
    · simp only [radialMuRightInf_def, radialMuSlope_apply, Λ'_b, hy, hu, hΛ]
  let ValidTuple : ℚ × ℚ × ℚ × ℚ → Prop := fun k ↦
    t < (k.1 : ℝ) ∧ (k.1 : ℝ) ≤ (k.2.1 : ℝ) ∧ (k.2.1 : ℝ) < T ∧
      ∫ τ in Icc (k.1 : ℝ) (k.2.1 : ℝ), ψ_wt τ ∂volume < (k.2.2.1 : ℝ) - (k.2.2.2 : ℝ)
  let L : ℚ × ℚ × ℚ × ℚ → Set ℝ := fun k ↦
    {s ∈ G₀ ∩ Icc (k.1 : ℝ) (k.2.1 : ℝ) |
      ((k.2.2.1 : ℝ) : EReal) < radialMuLeftSup Λ'_b s (y_b s) (u_b s)}
  let R : ℚ × ℚ × ℚ × ℚ → Set ℝ := fun k ↦
    {s ∈ G₀ ∩ Icc (k.1 : ℝ) (k.2.1 : ℝ) |
      radialMuRightInf Λ'_b s (y_b s) (u_b s) < ((k.2.2.2 : ℝ) : EReal)}
  let bad : ℚ × ℚ × ℚ × ℚ → Set ℝ := fun k ↦
    if ValidTuple k then
      toMeasurable volume (if volume (L k) = 0 then L k else R k)
    else ∅
  have hbad_vol : ∀ k, volume (bad k) = 0 := fun k ↦ by
    dsimp only [bad]
    split_ifs with hk hL0
    · rw [measure_toMeasurable]; exact hL0
    · have hL_pos : 0 < volume (L k) := pos_iff_ne_zero.mpr hL0
      rw [measure_toMeasurable]
      by_contra hR0
      have hR_pos : 0 < volume (R k) := pos_iff_ne_zero.mpr hR0
      exact twoSet_radialSlope_contradiction ht.1 htT hk.1 hk.2.1 hk.2.2.1 hnb hmeas hU
        hg_bot hlg hS hmin hΛb_meas hyb_meas hub_meas hγb_meas hG₀_meas hG₀_eq hL_pos hR_pos
        hk.2.2.2
    · exact measure_empty
  let G : Set ℝ := G₀ \ ⋃ k : ℚ × ℚ × ℚ × ℚ, bad k
  have hG_sub : G ⊆ Icc t T := sdiff_subset.trans hG₀_sub
  have hIcc_diff_G : volume (Icc t T \ G) = 0 := by
    have hsub : Icc t T \ G ⊆ (Icc t T \ G₀) ∪ ⋃ k, bad k := by
      intro s ⟨hsI, hns⟩
      by_cases hsG₀ : s ∈ G₀
      · refine Or.inr ?_
        by_contra hnbad
        exact hns ⟨hsG₀, hnbad⟩
      · exact Or.inl ⟨hsI, hsG₀⟩
    exact measure_mono_null hsub (measure_union_null hIcc_diff_G₀ (measure_iUnion_null hbad_vol))
  have hG_ne : G.Nonempty := by
    refine MeasureTheory.nonempty_of_measure_ne_zero (μ := volume) fun hG0 ↦ ?_
    have hsub : Icc t T ⊆ G ∪ (Icc t T \ G) := fun s hs ↦ by
      by_cases hsG : s ∈ G <;> [exact Or.inl hsG; exact Or.inr ⟨hs, hsG⟩]
    have hle : volume (Icc t T) ≤ volume G + volume (Icc t T \ G) :=
      (measure_mono hsub).trans (measure_union_le G (Icc t T \ G))
    rw [hG0, hIcc_diff_G, zero_add, nonpos_iff_eq_zero] at hle
    have hpos : 0 < volume (Icc t T) := by
      rw [Real.volume_Icc, ENNReal.ofReal_pos]; exact sub_pos.mpr htT
    exact hpos.ne' hle
  let Ψ : ℝ → ℝ := fun z ↦ ∫ τ in t..z, ψ_wt τ
  have hψ_ii : IntervalIntegrable ψ_wt volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT.le).mpr hint_ψ
  have hΨ_cont : ContinuousOn Ψ (Icc t T) := by
    have hcon := (hψ_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
    rwa [uIcc_of_le htT.le] at hcon
  have hΨ_sub : ∀ {a b : ℝ}, t ≤ a → a ≤ b → b ≤ T →
      ∫ τ in Icc a b, ψ_wt τ ∂volume = Ψ b - Ψ a := fun {a b} hta' hab' hbT' ↦ by
    have h1 : ∫ τ in Icc a b, ψ_wt τ ∂volume = ∫ τ in a..b, ψ_wt τ := by
      rw [intervalIntegral.integral_of_le hab', Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have ha_u : a ∈ uIcc t T := (uIcc_of_le htT.le).symm ▸ ⟨hta', hab'.trans hbT'⟩
    have hb_u : b ∈ uIcc t T := (uIcc_of_le htT.le).symm ▸ ⟨hta'.trans hab', hbT'⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hψ_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc ha_u))
      (hψ_ii.mono_set (uIcc_subset_uIcc ha_u hb_u))
    dsimp only [Ψ]; linarith
  have habs_int_eq : ∀ {r s : ℝ}, r ∈ Icc t T → s ∈ Icc t T →
      |∫ u in r..s, ψ_wt u| = Ψ (max r s) - Ψ (min r s) := fun {r s} hr hs ↦ by
    rcases le_total r s with hrs | hsr
    · rw [min_eq_left hrs, max_eq_right hrs, ← hΨ_sub hr.1 hrs hs.2]
      have hint_rs : ∫ τ in Icc r s, ψ_wt τ ∂volume = ∫ u in r..s, ψ_wt u := by
        rw [intervalIntegral.integral_of_le hrs, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      rw [← hint_rs, abs_of_nonneg]
      refine setIntegral_nonneg_of_ae_restrict ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc hr.1 hs.2) hψ_nn] with τ hτ
      exact hτ
    · rw [min_eq_right hsr, max_eq_left hsr, ← hΨ_sub hs.1 hsr hr.2, intervalIntegral.integral_symm,
        abs_neg]
      have hint_sr : ∫ τ in Icc s r, ψ_wt τ ∂volume = ∫ u in s..r, ψ_wt u := by
        rw [intervalIntegral.integral_of_le hsr, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      rw [← hint_sr, abs_of_nonneg]
      refine setIntegral_nonneg_of_ae_restrict ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc hs.1 hr.2) hψ_nn] with τ hτ
      exact hτ
  have himposs : ∀ r ∈ G, ∀ s ∈ G, ∀ (q₁ q₂ : ℚ),
      ((q₁ : ℝ) : EReal) < radialMuLeftSup Λ r (y_star r) (u_star r) →
      radialMuRightInf Λ s (y_star s) (u_star s) < ((q₂ : ℝ) : EReal) →
      |∫ u in r..s, ψ_wt u| < (q₁ : ℝ) - (q₂ : ℝ) → False := by
    intro r hr s hs q₁ q₂ hq₁ hq₂ hlt
    have hrG₀ : r ∈ G₀ := hr.1
    have hsG₀ : s ∈ G₀ := hs.1
    have hrI := hG₀_sub hrG₀
    have hsI := hG₀_sub hsG₀
    rw [habs_int_eq hrI hsI] at hlt
    let lo : ℝ := min r s
    let hi : ℝ := max r s
    have hlo_t : t < lo := lt_min hrG₀.1.1 hsG₀.1.1
    have hhi_T : hi < T := max_lt hrG₀.1.2 hsG₀.1.2
    have hlo_hi : lo ≤ hi := min_le_max
    have hlo_I : lo ∈ Icc t T := ⟨hlo_t.le, (hlo_hi.trans hhi_T.le)⟩
    have hhi_I : hi ∈ Icc t T := ⟨hlo_t.le.trans hlo_hi, hhi_T.le⟩
    set δ₀ : ℝ := (q₁ : ℝ) - (q₂ : ℝ) - (Ψ hi - Ψ lo)
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hlt
    obtain ⟨ε₁, hε₁, hball₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hΨ_cont lo hlo_I) (δ₀ / 2) (half_pos hδ₀)
    obtain ⟨ε₂, hε₂, hball₂⟩ :=
      Metric.continuousWithinAt_iff.mp (hΨ_cont hi hhi_I) (δ₀ / 2) (half_pos hδ₀)
    obtain ⟨a, hta, ha_lo⟩ := exists_rat_btwn (max_lt hlo_t (sub_lt_self lo hε₁))
    obtain ⟨b_hi, hhi_b, hbT⟩ := exists_rat_btwn (lt_min hhi_T (lt_add_of_pos_right hi hε₂))
    have hta' : t < (a : ℝ) := (le_max_left _ _).trans_lt hta
    have ha_I : (a : ℝ) ∈ Icc t T := ⟨hta'.le, (ha_lo.le.trans (hlo_hi.trans hhi_I.2))⟩
    have hbT' : (b_hi : ℝ) < T := hbT.trans_le (min_le_left _ _)
    have hb_I : (b_hi : ℝ) ∈ Icc t T :=
      ⟨(hta'.le.trans (ha_lo.le.trans hlo_hi)).trans hhi_b.le, hbT'.le⟩
    have hab' : (a : ℝ) ≤ (b_hi : ℝ) := (ha_lo.le.trans hlo_hi).trans hhi_b.le
    have ha_dist : dist (a : ℝ) lo < ε₁ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith [le_max_right t (lo - ε₁)]⟩
    have hb_dist : dist (b_hi : ℝ) hi < ε₂ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [min_le_right T (hi + ε₂)], by linarith⟩
    have hΨa : |Ψ (a : ℝ) - Ψ lo| < δ₀ / 2 := by simpa [Real.dist_eq] using hball₁ ha_I ha_dist
    have hΨb : |Ψ (b_hi : ℝ) - Ψ hi| < δ₀ / 2 := by simpa [Real.dist_eq] using hball₂ hb_I hb_dist
    have hint_ab : ∫ τ in Icc (a : ℝ) (b_hi : ℝ), ψ_wt τ ∂volume = Ψ (b_hi : ℝ) - Ψ (a : ℝ) :=
      hΨ_sub hta'.le hab' hbT'.le
    have hΨ_lt : Ψ (b_hi : ℝ) - Ψ (a : ℝ) < (q₁ : ℝ) - (q₂ : ℝ) := by
      have h1 := (abs_lt.mp hΨa).1
      have h2 := (abs_lt.mp hΨb).2
      dsimp only [δ₀] at h1 h2
      linarith
    let k : ℚ × ℚ × ℚ × ℚ := (a, b_hi, q₁, q₂)
    have hk_valid : ValidTuple k := ⟨hta', hab', hbT', hint_ab ▸ hΨ_lt⟩
    have hr_ab : r ∈ Icc (a : ℝ) (b_hi : ℝ) :=
      ⟨ha_lo.le.trans (min_le_left r s), (le_max_left r s).trans hhi_b.le⟩
    have hs_ab : s ∈ Icc (a : ℝ) (b_hi : ℝ) :=
      ⟨ha_lo.le.trans (min_le_right r s), (le_max_right r s).trans hhi_b.le⟩
    have hr_L : r ∈ L k := ⟨⟨hrG₀, hr_ab⟩, (hαβ_b_eq r hrG₀).1.symm ▸ hq₁⟩
    have hs_R : s ∈ R k := ⟨⟨hsG₀, hs_ab⟩, (hαβ_b_eq s hsG₀).2.symm ▸ hq₂⟩
    have hr_nbad : r ∉ bad k := fun hmem ↦ hr.2 (mem_iUnion.mpr ⟨k, hmem⟩)
    have hs_nbad : s ∉ bad k := fun hmem ↦ hs.2 (mem_iUnion.mpr ⟨k, hmem⟩)
    by_cases hL0 : volume (L k) = 0
    · have hbad_eq : bad k = toMeasurable volume (L k) := by
        dsimp only [bad]; rw [ite_eq_left hk_valid, ite_eq_left hL0]
      exact hr_nbad (hbad_eq ▸ subset_toMeasurable volume (L k) hr_L)
    · have hbad_eq : bad k = toMeasurable volume (R k) := by
        dsimp only [bad]; rw [ite_eq_left hk_valid, ite_eq_right hL0]
      exact hs_nbad (hbad_eq ▸ subset_toMeasurable volume (R k) hs_R)
  have hα_fin : ∀ r ∈ G,
      radialMuLeftSup Λ r (y_star r) (u_star r) ≠ ⊥ ∧
      radialMuLeftSup Λ r (y_star r) (u_star r) ≠ ⊤ := fun r hr ↦ by
    rcases hG₀_prop r hr.1 with ⟨_, _, _, _, hα_bot, hβ_top, _⟩
    refine ⟨hα_bot, fun hα_top ↦ ?_⟩
    obtain ⟨q₂, hq₂⟩ :
        ∃ q₂ : ℚ, radialMuRightInf Λ r (y_star r) (u_star r) < ((q₂ : ℝ) : EReal) := by
      cases hval : radialMuRightInf Λ r (y_star r) (u_star r) with
      | top => exact absurd hval hβ_top
      | bot => exact ⟨0, by simp⟩
      | coe v =>
        obtain ⟨q₂, hq₂⟩ := exists_rat_gt v
        exact ⟨q₂, EReal.coe_lt_coe_iff.mpr hq₂⟩
    obtain ⟨q₁, hq₁⟩ := exists_rat_gt (q₂ : ℝ)
    have hlt : |∫ u in r..r, ψ_wt u| < (q₁ : ℝ) - (q₂ : ℝ) := by
      rw [intervalIntegral.integral_same, abs_zero]; exact sub_pos.mpr hq₁
    exact himposs r hr r hr q₁ q₂ (hα_top ▸ EReal.coe_lt_top _) hq₂ hlt
  have hβ_fin : ∀ s ∈ G,
      radialMuRightInf Λ s (y_star s) (u_star s) ≠ ⊥ ∧
      radialMuRightInf Λ s (y_star s) (u_star s) ≠ ⊤ := fun s hs ↦ by
    rcases hG₀_prop s hs.1 with ⟨_, _, _, _, hα_bot, hβ_top, _⟩
    refine ⟨fun hβ_bot ↦ ?_, hβ_top⟩
    obtain ⟨q₁, hq₁⟩ :
        ∃ q₁ : ℚ, ((q₁ : ℝ) : EReal) < radialMuLeftSup Λ s (y_star s) (u_star s) := by
      cases hval : radialMuLeftSup Λ s (y_star s) (u_star s) with
      | bot => exact absurd hval hα_bot
      | top => exact ⟨0, by simp⟩
      | coe v =>
        obtain ⟨q₁, hq₁⟩ := exists_rat_lt v
        exact ⟨q₁, EReal.coe_lt_coe_iff.mpr hq₁⟩
    obtain ⟨q₂, hq₂⟩ := exists_rat_lt (q₁ : ℝ)
    have hlt : |∫ u in s..s, ψ_wt u| < (q₁ : ℝ) - (q₂ : ℝ) := by
      rw [intervalIntegral.integral_same, abs_zero]; exact sub_pos.mpr hq₂
    exact himposs s hs s hs q₁ q₂ hq₁ (hβ_bot ▸ EReal.bot_lt_coe _) hlt
  have hcompat : ∀ r ∈ G, ∀ s ∈ G,
      (radialMuLeftSup Λ r (y_star r) (u_star r)).toReal -
          (radialMuRightInf Λ s (y_star s) (u_star s)).toReal ≤
        |∫ u in r..s, ψ_wt u| := fun r hr s hs ↦ by
    by_contra! hlt
    set αr := (radialMuLeftSup Λ r (y_star r) (u_star r)).toReal
    set βs := (radialMuRightInf Λ s (y_star s) (u_star s)).toReal
    set ε := αr - βs - |∫ u in r..s, ψ_wt u|
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self αr (div_pos hε three_pos))
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right βs (div_pos hε three_pos))
    have hq₁_ereal : ((q₁ : ℝ) : EReal) < radialMuLeftSup Λ r (y_star r) (u_star r) := by
      rw [← EReal.coe_toReal (hα_fin r hr).2 (hα_fin r hr).1]
      exact EReal.coe_lt_coe_iff.mpr hq₁_hi
    have hq₂_ereal : radialMuRightInf Λ s (y_star s) (u_star s) < ((q₂ : ℝ) : EReal) := by
      rw [← EReal.coe_toReal (hβ_fin s hs).2 (hβ_fin s hs).1]
      exact EReal.coe_lt_coe_iff.mpr hq₂_lo
    have hq_lt : |∫ u in r..s, ψ_wt u| < (q₁ : ℝ) - (q₂ : ℝ) := by
      dsimp only [ε] at hq₁_lo hq₂_hi; linarith
    exact himposs r hr s hs q₁ q₂ hq₁_ereal hq₂_ereal hq_lt
  obtain ⟨hp_w11, hp_bounds, hp_deriv⟩ :=
    memW11_and_ae_abs_deriv_le_of_mcshaneAcExtension htT hG_sub hG_ne hint_ψ hψ_nn
      hα_fin hβ_fin hcompat
  refine ⟨_, hp_w11, ?_, hp_deriv⟩
  have hG_ae : ∀ᵐ s ∂volume.restrict (Icc t T), s ∈ G := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hnot : ∀ᵐ s ∂volume, s ∉ Icc t T \ G := by
      rw [ae_iff, show {a | ¬ a ∉ Icc t T \ G} = Icc t T \ G by ext; simp [and_assoc]]
      exact hIcc_diff_G
    filter_upwards [hnot] with s hs hsI
    by_contra hnsG
    exact hs ⟨hsI, hnsG⟩
  filter_upwards [hG_ae] with s hsG
  have hfin_s : Λ s (y_star s) (u_star s) < ⊤ := (hG₀_prop s hsG.1).2.2.2.1
  exact (mem_radialMuSubdiff_iff_radialMuLeftSup_le_and_le_radialMuRightInf
    (hnb s (y_star s) (u_star s)) hfin_s.ne (fun w ↦ hnb s (y_star s) w)).mpr (hp_bounds s hsG)

/-- **Du Bois--Reymond--Erdmann Condition for Extended-Real Bolza Problems**
(Bettiol--Mariconda, *J. Math. Anal. Appl.* 489 (2020), no. 1, 124123, Theorem 3.1):
for a $W^{1,1}$-weak optimal pair `(y_star, u_star)` of a controlled-linear Bolza problem
satisfying the standing measurability/growth hypotheses, domain-propagating time-Lipschitz
Condition `(S)` (`ConditionSWitness`), and openness of `{r > 0 | Λ s y (r • u) < ⊤}` on the
effective domain, there exists `p ∈ W^{1,1}([t, T]; ℝ)` such that
`p(s) ∈ radialMuSubdiff Λ s (y_star s) (u_star s)` and
`|deriv p s| ≤ κ * (Λ s (y_star s) (u_star s)).toReal + A * ‖u_star s‖ + γ s` a.e. on `[t, T]`
(without requiring lower semicontinuity in `(s, u)` or a linear growth bound on `b`). -/
theorem duBoisReymond_bolza {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {t₀ T t α d κ A ε_star : ℝ} {γ : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (ht₀T : t₀ < T) (ht : t ∈ Icc t₀ T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥)
    (hmeas : LebesgueBorelMeasurable Λ)
    (hU : IsControlCone U)
    (hg_bot : ∀ y, g y ≠ ⊥)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star)
    (hb_open : ∀ s ∈ Icc t₀ T, ∀ (y : E) (u : F), Λ s y u < ⊤ →
      IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤})
    (hmin : IsBolzaW11WeakMin t T Λ b U S g x y_star u_star) :
    ∃ p : ℝ → ℝ, MemW11 t T p ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s)) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        |deriv p s| ≤ κ * (Λ s (y_star s) (u_star s)).toReal + A * ‖u_star s‖ + γ s) := by
  have hαβ_open : ∀ᵐ s ∂volume.restrict (Icc t T),
      Λ s (y_star s) (u_star s) < ⊤ →
        radialMuLeftSup Λ s (y_star s) (u_star s) ≠ ⊥ ∧
        radialMuRightInf Λ s (y_star s) (u_star s) ≠ ⊤ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hfin
    have hopen := hb_open s (Icc_subset_Icc_left ht.1 hs) (y_star s) (u_star s) hfin
    exact ⟨radialMuLeftSup_ne_bot_of_isOpen hfin hopen,
      radialMuRightInf_ne_top_of_isOpen hfin hopen⟩
  exact duBoisReymond_bolza_core ht₀T ht hnb hmeas hU hg_bot hlg hS hαβ_open hmin

/-- **Du Bois--Reymond--Erdmann Condition for Finite-Valued Bolza Problems**
(Bettiol--Mariconda, *Appl. Math. Optim.* 83 (2021), 2083--2107, Theorem 2;
cf. *J. Math. Anal. Appl.* 489 (2020), Theorem 3.1):
when `Λ` is finite-valued on `[t₀, T]` and satisfies literal time-Lipschitz Condition `(S)`
(`ConditionSLiteralWitness`) together with the standing measurability/growth hypotheses, every
$W^{1,1}$-weak optimal pair `(y_star, u_star)` admits `p ∈ W^{1,1}([t, T]; ℝ)` satisfying the
radial convex subdifferential inclusion and derivative bound a.e. on `[t, T]`, without requiring
lower semicontinuity in `u` or a growth bound on `b`. -/
theorem duBoisReymond_bolza_of_finite {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {t₀ T t α d κ A ε_star : ℝ} {γ : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (ht₀T : t₀ < T) (ht : t ∈ Icc t₀ T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hmeas : LebesgueBorelMeasurable Λ)
    (hU : IsControlCone U)
    (hg_bot : ∀ y, g y ≠ ⊥)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hS : ConditionSLiteralWitness t₀ T Λ κ A γ ε_star)
    (hmin : IsBolzaW11WeakMin t T Λ b U S g x y_star u_star) :
    ∃ p : ℝ → ℝ, MemW11 t T p ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s)) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        |deriv p s| ≤ κ * (Λ s (y_star s) (u_star s)).toReal + A * ‖u_star s‖ + γ s) := by
  have hS' := (conditionSWitness_iff_literal_of_finite hfin κ A γ ε_star).mpr hS
  have hαβ_open : ∀ᵐ s ∂volume.restrict (Icc t T),
      Λ s (y_star s) (u_star s) < ⊤ →
        radialMuLeftSup Λ s (y_star s) (u_star s) ≠ ⊥ ∧
        radialMuRightInf Λ s (y_star s) (u_star s) ≠ ⊤ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hfin'
    have hopen : IsOpen {r : ℝ | 0 < r ∧ Λ s (y_star s) (r • u_star s) < ⊤} := by
      have heq : {r : ℝ | 0 < r ∧ Λ s (y_star s) (r • u_star s) < ⊤} = Ioi 0 := by
        ext r
        simp only [mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
        intro _; exact hfin s (Icc_subset_Icc_left ht.1 hs) (y_star s) (r • u_star s)
      rw [heq]; exact isOpen_Ioi
    exact ⟨radialMuLeftSup_ne_bot_of_isOpen hfin' hopen,
      radialMuRightInf_ne_top_of_isOpen hfin' hopen⟩
  exact duBoisReymond_bolza_core ht₀T ht hnb hmeas hU hg_bot hlg hS' hαβ_open hmin

end MainTheorems

section Corollaries

/-- Global-minimizer specialization of `OptimalControl.duBoisReymond_bolza`. -/
theorem duBoisReymond_bolza_of_isBolzaMin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {t₀ T t α d κ A ε_star : ℝ} {γ : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (ht₀T : t₀ < T) (ht : t ∈ Icc t₀ T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥)
    (hmeas : LebesgueBorelMeasurable Λ)
    (hU : IsControlCone U)
    (hg_bot : ∀ y, g y ≠ ⊥)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star)
    (hb_open : ∀ s ∈ Icc t₀ T, ∀ (y : E) (u : F), Λ s y u < ⊤ →
      IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤})
    (hmin : IsBolzaMin t T Λ b U S g x y_star u_star) :
    ∃ p : ℝ → ℝ, MemW11 t T p ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s)) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        |deriv p s| ≤ κ * (Λ s (y_star s) (u_star s)).toReal + A * ‖u_star s‖ + γ s) :=
  duBoisReymond_bolza ht₀T ht hnb hmeas hU hg_bot hlg hS hb_open hmin.isBolzaW11WeakMin

/-- Global-minimizer specialization of `OptimalControl.duBoisReymond_bolza_of_finite`. -/
theorem duBoisReymond_bolza_of_finite_of_isBolzaMin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {t₀ T t α d κ A ε_star : ℝ} {γ : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (ht₀T : t₀ < T) (ht : t ∈ Icc t₀ T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hmeas : LebesgueBorelMeasurable Λ)
    (hU : IsControlCone U)
    (hg_bot : ∀ y, g y ≠ ⊥)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hS : ConditionSLiteralWitness t₀ T Λ κ A γ ε_star)
    (hmin : IsBolzaMin t T Λ b U S g x y_star u_star) :
    ∃ p : ℝ → ℝ, MemW11 t T p ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s)) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        |deriv p s| ≤ κ * (Λ s (y_star s) (u_star s)).toReal + A * ‖u_star s‖ + γ s) :=
  duBoisReymond_bolza_of_finite ht₀T ht hnb hfin hmeas hU hg_bot hlg hS hmin.isBolzaW11WeakMin

end Corollaries

section StandardAxiomsWitnesses

private lemma continuousOn_eq_of_ae_on_Icc {p : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hae : ∀ᵐ s ∂volume.restrict (Icc a b), p s = c) :
    ∀ s ∈ Icc a b, p s = c := by
  intro s hs
  by_contra hne
  have hcont_at : ContinuousWithinAt (fun r ↦ p r - c) (Icc a b) s :=
    (hp s hs).sub continuousWithinAt_const
  have hne0 : p s - c ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨r, hr, hball⟩ :=
    Metric.continuousWithinAt_iff.mp hcont_at (|p s - c| / 2) (by positivity)
  have hpos_vol : 0 < volume (Icc a b ∩ Ioo (s - r) (s + r)) := by
    have hsub : Ioo (max a (s - r)) (min b (s + r)) ⊆ Icc a b ∩ Ioo (s - r) (s + r) := by
      intro z hz
      exact ⟨⟨(le_max_left _ _).trans hz.1.le, hz.2.le.trans (min_le_left _ _)⟩,
        ⟨(le_max_right _ _).trans_lt hz.1, hz.2.trans_le (min_le_right _ _)⟩⟩
    have hnon : max a (s - r) < min b (s + r) := by
      simp only [lt_min_iff, max_lt_iff]
      refine ⟨⟨hab, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hnon
  have h_ae_inter : ∃ t ∈ Icc a b ∩ Ioo (s - r) (s + r), p t = c := by
    by_contra hnone
    push Not at hnone
    have hnot : ∀ᵐ t ∂volume.restrict (Icc a b), t ∉ Ioo (s - r) (s + r) := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t hpt htI htr
      exact hnone t ⟨htI, htr⟩ hpt
    have hzero : volume (Ioo (s - r) (s + r) ∩ Icc a b) = 0 := by
      rw [← Measure.restrict_apply measurableSet_Ioo,
        show Ioo (s - r) (s + r) = {t | ¬ t ∉ Ioo (s - r) (s + r)} by ext; simp]
      exact ae_iff.mp hnot
    rw [inter_comm] at hzero
    exact hpos_vol.ne' hzero
  obtain ⟨t, ⟨htI, htr⟩, hpt⟩ := h_ae_inter
  have hdist : dist t s < r := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [htr.2], by linarith [htr.1]⟩
  have hlt := hball htI hdist
  rw [Real.dist_eq, hpt, sub_self, zero_sub, abs_neg] at hlt
  linarith [abs_pos.mpr hne0]

private lemma integral_Icc_ite_half (a b : ℝ) :
    ∫ s in Icc (0 : ℝ) 1, (if s ≤ 1 / 2 then a else b) ∂volume = (a + b) / 2 := by
  have hint : IntegrableOn (fun s : ℝ ↦ if s ≤ 1 / 2 then a else b) (Icc 0 1) volume := by
    refine (integrableOn_const (C := max |a| |b|)
      (hs := measure_Icc_lt_top.ne)).mono'
      ((Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable)
      ?_
    filter_upwards with s
    split_ifs <;> simp [Real.norm_eq_abs]
  have hU : Ioc (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioc (1 / 2) 1 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, hU,
    setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))))
      (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))),
    setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ ite_eq_left hs.2),
    setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ ite_eq_right (not_le.mpr hs.1)),
    setIntegral_const, setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num),
    Real.volume_real_Ioc_of_le (by norm_num)]
  simp only [smul_eq_mul]; ring

private lemma lintegral_neg_toENNReal_lt_top_of_ge {f : ℝ → EReal} {c : ℝ≥0}
    (hc : ∀ s, -((c : ℝ) : EReal) ≤ f s) :
    ∫⁻ s in Icc (0 : ℝ) 1, (-f s).toENNReal ∂volume < ⊤ := by
  have hle : ∫⁻ s in Icc (0 : ℝ) 1, (-f s).toENNReal ∂volume ≤
      ∫⁻ _ in Icc (0 : ℝ) 1, (c : ℝ≥0∞) ∂volume := by
    refine lintegral_mono fun s ↦ ?_
    have hneg : -f s ≤ ((c : ℝ) : EReal) := by
      simpa using EReal.neg_le_neg_iff.mpr (hc s)
    simpa [EReal.coe_nnreal_eq_coe_real, EReal.toENNReal_coe] using
      EReal.toENNReal_le_toENNReal hneg
  refine lt_of_le_of_lt hle ?_
  simp [Real.volume_Icc]

/-- **Sharpness counterexample under standard Lean axioms (omitting Condition `(S)`)**:
for `Λ(s, y, u) = u²` on `s ≤ 1/2` and `u² + 1` on `s > 1/2`, all standing measurability, linear
growth, cone, lower semicontinuity, and open-domain hypotheses hold, and `(y_* ≡ 0, u_* ≡ 0)` is
a global minimizer, yet no `W^{1,1}([0, 1])` function `p` satisfies `p(s) ∈ radialMuSubdiff Λ s 0 0`
a.e. on `[0, 1]`. -/
theorem not_duBoisReymond_without_conditionS :
    let Λ : ℝ → ℝ → ℝ → EReal := fun s _ u ↦
      if s ≤ 1 / 2 then ((u ^ 2 : ℝ) : EReal) else ((u ^ 2 + 1 : ℝ) : EReal)
    let b : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → EReal := fun _ ↦ (0 : EReal)
    let y_star : ℝ → ℝ := fun _ ↦ 0
    let u_star : ℝ → ℝ := fun _ ↦ 0
    (∀ s y u, Λ s y u ≠ ⊥ ∧ Λ s y u < ⊤) ∧
      HasLinearGrowthBelow 0 1 Λ univ 1 1 ∧
      IsBolzaMin 0 1 Λ b univ univ g 0 y_star u_star ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : ℝ), Λ s y u < ⊤ →
        LowerSemicontinuousWithinAt (fun q : ℝ × ℝ ↦ Λ q.1 y q.2) (Icc 0 1 ×ˢ univ) (s, u)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : ℝ), Λ s y u < ⊤ →
        IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) ∧
      ¬ ∃ p : ℝ → ℝ, MemW11 0 1 p ∧
        ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
          p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s) := by
  intro Λ b g y_star u_star
  refine ⟨fun s _ u ↦ by dsimp [Λ]; split_ifs <;> exact ⟨EReal.coe_ne_bot _, EReal.coe_lt_top _⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, zero_le_one, Eventually.of_forall fun s _ u _ ↦ ?_⟩
    dsimp [Λ]
    split_ifs <;> norm_cast <;> simp only [one_mul] <;>
      nlinarith [abs_nonneg u, sq_abs u]
  · have hcost_star : bolzaCost 0 1 Λ g y_star u_star = ((1 / 2 : ℝ) : EReal) := by
      rw [bolzaCost_def]
      have hf : (fun s ↦ Λ s (y_star s) (u_star s)) =
          fun s ↦ ((if s ≤ 1 / 2 then (0 : ℝ) else 1 : ℝ) : EReal) := by
        ext s; dsimp [Λ, y_star, u_star]; split_ifs <;> simp
      have hint : IntegrableOn (fun s : ℝ ↦ if s ≤ 1 / 2 then (0 : ℝ) else 1) (Icc 0 1) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
          (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ by split_ifs <;> norm_num)
      rw [hf, erealSetIntegral_coe_eq_integral hint, integral_Icc_ite_half 0 1]
      simp [g]
    have hadm_star : IsBolzaAdmissible 0 1 Λ b univ univ g 0 y_star u_star := by
      rw [isBolzaAdmissible_iff]
      refine ⟨memW11_const_real 0 1 0, aestronglyMeasurable_const.aemeasurable,
        Eventually.of_forall fun _ ↦ by simp [y_star, u_star, b], rfl,
        Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, ?_⟩
      rw [hcost_star]; exact EReal.coe_lt_top _
    rw [isBolzaMin_iff]
    refine ⟨hadm_star, fun y u _ ↦ ?_⟩
    rw [hcost_star, bolzaCost_def]
    simp only [g, add_zero]
    have hle_pt : ∀ s, Λ s (y_star s) (u_star s) ≤ Λ s (y s) (u s) := fun s ↦ by
      dsimp [Λ, y_star, u_star]
      split_ifs <;> exact EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg (u s)])
    have h0 : -((0 : ℝ≥0) : EReal) = ((0 : ℝ) : EReal) := by simp
    have hnn : ∀ (y₀ : ℝ → ℝ) (u₀ : ℝ → ℝ) s, -((0 : ℝ≥0) : EReal) ≤ Λ s (y₀ s) (u₀ s) :=
      fun _ u₀ s ↦ by
        rw [h0]
        dsimp [Λ]
        split_ifs <;> exact EReal.coe_le_coe_iff.mpr (by positivity)
    have hmono := erealSetIntegral_mono_ae (Eventually.of_forall hle_pt)
      (lintegral_neg_toENNReal_lt_top_of_ge (hnn y_star u_star))
      (lintegral_neg_toENNReal_lt_top_of_ge (hnn y u))
    have heq_star : erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) 0 1 =
        ((1 / 2 : ℝ) : EReal) := by simpa [bolzaCost_def, g] using hcost_star
    exact heq_star ▸ hmono
  · intro s _ y u _ c hc
    dsimp only at hc
    by_cases hs : s ≤ 1 / 2
    · have hsq : c < ((u ^ 2 : ℝ) : EReal) := by dsimp [Λ] at hc; rwa [ite_eq_left hs] at hc
      have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, u), c < ((q.2 ^ 2 : ℝ) : EReal) :=
        (continuous_coe_real_ereal.comp (continuous_snd.pow 2)).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hsq)
      filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with q hq
      dsimp [Λ]; split_ifs
      · exact hq
      · exact hq.trans (EReal.coe_lt_coe_iff.mpr (by linarith))
    · have hsq : c < ((u ^ 2 + 1 : ℝ) : EReal) := by dsimp [Λ] at hc; rwa [ite_eq_right hs] at hc
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, u), 1 / 2 < q.1 :=
        continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hs))
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, u), c < ((q.2 ^ 2 + 1 : ℝ) : EReal) :=
        (continuous_coe_real_ereal.comp
          ((continuous_snd.pow 2).add continuous_const)).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hsq)
      filter_upwards [(h1.and h2).filter_mono nhdsWithin_le_nhds] with q ⟨hq1, hq2⟩
      dsimp [Λ]; rw [ite_eq_right (not_le.mpr hq1)]; exact hq2
  · intro s _ y u _
    have heq : {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} = Ioi 0 := by
      ext r; simp only [Set.mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
      intro _; dsimp [Λ]; split_ifs <;> exact EReal.coe_lt_top _
    rw [heq]; exact isOpen_Ioi
  · rintro ⟨p, hp_w11, hp_ae⟩
    have hp_0 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (1 / 2)), p s = 0 := by
      have hp' := ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)) hp_ae
      filter_upwards [hp', ae_restrict_mem measurableSet_Icc] with s hps hs
      rw [mem_radialMuSubdiff_iff] at hps
      have h2 := hps.2.2 2 (by norm_num)
      have hh := hps.2.2 (1 / 2) (by norm_num)
      simp only [u_star, smul_zero, Λ, hs.2, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, EReal.coe_zero, zero_add, zero_mul] at h2 hh
      have h2' : ((2 : ℝ) - 1) * p s ≤ 0 := by exact_mod_cast h2
      have hh' : ((1 / 2 : ℝ) - 1) * p s ≤ 0 := by exact_mod_cast hh
      linarith
    have hp_1 : ∀ᵐ s ∂volume.restrict (Icc (1 / 2 : ℝ) 1), p s = 1 := by
      have hp' := ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) hp_ae
      filter_upwards [hp', ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ 1 / 2} = 0))]
        with s hps hs hne
      have hsgt : ¬ s ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hne))
      rw [mem_radialMuSubdiff_iff] at hps
      have h2 := hps.2.2 2 (by norm_num)
      have hh := hps.2.2 (1 / 2) (by norm_num)
      simp only [u_star, smul_zero, Λ, hsgt, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add] at h2 hh
      have h2' : (1 : ℝ) + (2 - 1) * p s ≤ 1 * 2 := by exact_mod_cast h2
      have hh' : (1 : ℝ) + (1 / 2 - 1) * p s ≤ 1 * (1 / 2) := by exact_mod_cast hh
      linarith
    have hcont : ContinuousOn p (Icc 0 1) := hp_w11.continuousOn
    have h_eq0 := continuousOn_eq_of_ae_on_Icc (by norm_num : (0 : ℝ) < 1 / 2)
      (hcont.mono (Icc_subset_Icc_right (by norm_num))) hp_0
    have h_eq1 := continuousOn_eq_of_ae_on_Icc (by norm_num : (1 / 2 : ℝ) < 1)
      (hcont.mono (Icc_subset_Icc_left (by norm_num))) hp_1
    have h0 := h_eq0 (1 / 2) ⟨by norm_num, le_rfl⟩
    have h1 := h_eq1 (1 / 2) ⟨le_rfl, by norm_num⟩
    linarith

/-- **Sharpness counterexample under standard Lean axioms (omitting domain propagation in `(S)`)**:
for `φ(u) = min(u², (u - 3)² - 1)` and `Λ(s, y, u) = φ(u)` when `s ≤ 1/2` or `|u| < 1` and `⊤`
otherwise, all standing hypotheses, literal Condition `(S)` (`ConditionSLiteralWitness`), lower
semicontinuity on `Dom(Λ)`, and radial domain openness hold, and `u_*(s) = 3 · 𝟏_{[0, 1/2]}(s)`
yields a global minimizer, yet no `W^{1,1}([0, 1])` multiplier `p` exists. -/
theorem not_duBoisReymond_without_domainPropagation :
    let φ : ℝ → ℝ := fun u ↦ min (u ^ 2) ((u - 3) ^ 2 - 1)
    let Λ : ℝ → ℝ → ℝ → EReal := fun s _ u ↦
      if s ≤ 1 / 2 ∨ |u| < 1 then (φ u : EReal) else ⊤
    let b : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → EReal := fun _ ↦ (0 : EReal)
    let y_star : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then 3 * s else 3 / 2
    let u_star : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then 3 else 0
    (∀ s y u, Λ s y u ≠ ⊥) ∧
      LebesgueBorelMeasurable Λ ∧
      HasLinearGrowthBelow 0 1 Λ univ 1 5 ∧
      ConditionSLiteralWitness 0 1 Λ 0 0 (fun _ ↦ 0) 1 ∧
      IsBolzaMin 0 1 Λ b univ univ g 0 y_star u_star ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : ℝ), Λ s y u < ⊤ →
        LowerSemicontinuousWithinAt (fun q : ℝ × ℝ ↦ Λ q.1 y q.2) (Icc 0 1 ×ˢ univ) (s, u)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : ℝ), Λ s y u < ⊤ →
        IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) ∧
      ¬ ∃ p : ℝ → ℝ, MemW11 0 1 p ∧
        ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
          p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s) := by
  intro φ Λ b g y_star u_star
  have hφ_cont : Continuous φ :=
    (continuous_id.pow 2).min (((continuous_id.sub continuous_const).pow 2).sub continuous_const)
  have hφ_lg : ∀ u : ℝ, |u| - 5 ≤ φ u := fun u ↦
    le_min (by nlinarith [abs_nonneg u, sq_abs u])
      (by nlinarith [abs_nonneg u, sq_abs u, le_abs_self u])
  have hφ_ge_m1 : ∀ u : ℝ, -1 ≤ φ u := fun u ↦ le_min (by nlinarith) (by nlinarith)
  have hφ_nonneg_small : ∀ u : ℝ, |u| < 1 → 0 ≤ φ u := fun u hu ↦
    have : u < 1 := (abs_lt.mp hu).2
    le_min (sq_nonneg u) (by nlinarith)
  have hφ3 : φ 3 = -1 := by norm_num [φ]
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  have hmeas_cond : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.1 ≤ 1 / 2 ∨ |p.2.2| < 1} :=
    (measurableSet_Iic.preimage continuous_fst.measurable).union
      (measurableSet_Iio.preimage (continuous_abs.comp continuous_snd.snd).measurable)
  refine ⟨fun s _ u ↦ by dsimp [Λ]; split_ifs <;> simp,
    lebesgueBorelMeasurable_of_measurable (Measurable.ite hmeas_cond
      (measurable_coe_real_ereal.comp (hφ_cont.measurable.comp continuous_snd.snd.measurable))
      measurable_const),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, by norm_num, Eventually.of_forall fun s _ u _ ↦ ?_⟩
    dsimp [Λ]; split_ifs
    · exact EReal.coe_le_coe_iff.mpr (by simpa [Real.norm_eq_abs] using hφ_lg u)
    · exact le_top
  · rw [conditionSLiteralWitness_iff]
    refine ⟨le_rfl, le_rfl, zero_lt_one, integrableOn_zero, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s _ s₁ _ s₂ _ x u hfin₁ hfin₂ ↦ ?_
    have hc₁ : s₁ ≤ 1 / 2 ∨ |u| < 1 := by
      by_contra hnot; dsimp [Λ] at hfin₁; rw [ite_eq_right hnot] at hfin₁; exact (lt_irrefl ⊤) hfin₁
    have hc₂ : s₂ ≤ 1 / 2 ∨ |u| < 1 := by
      by_contra hnot; dsimp [Λ] at hfin₂; rw [ite_eq_right hnot] at hfin₂; exact (lt_irrefl ⊤) hfin₂
    have heq₁ : Λ s₁ x u = (φ u : EReal) := ite_eq_left hc₁
    have heq₂ : Λ s₂ x u = (φ u : EReal) := ite_eq_left hc₂
    refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
      { rw [heq₁, heq₂, sub_self, abs_zero]; ring_nf; exact le_rfl }
  · have hy_lip : LipschitzWith 3 y_star := by
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      dsimp [y_star]
      split_ifs with h1 h2 h2
      · rw [show 3 * s₁ - 3 * s₂ = 3 * (s₁ - s₂) by ring, abs_mul, abs_of_pos (by norm_num)]
      · have hgt : 1 / 2 < s₂ := lt_of_not_ge h2
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; norm_num; linarith
      · have hgt : 1 / 2 < s₁ := lt_of_not_ge h1
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; norm_num; linarith
      · simp
    have hae_d : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), deriv y_star s = u_star s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ᵐ s : ℝ, s ≠ 1 / 2 := ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ 1 / 2} = 0)
      filter_upwards [hne] with s hne_s _
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · have hev : y_star =ᶠ[𝓝 s] fun t ↦ 3 * t := by
          filter_upwards [Iio_mem_nhds hlt] with t ht; exact ite_eq_left (le_of_lt ht)
        rw [hev.deriv_eq]; dsimp [u_star]; rw [ite_eq_left (le_of_lt hlt)]; simp
      · have hev : y_star =ᶠ[𝓝 s] fun _ ↦ (3 / 2 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with t ht; exact ite_eq_right (not_le.mpr ht)
        rw [hev.deriv_eq]; dsimp [u_star]; rw [ite_eq_right (not_le.mpr hgt), deriv_const']
    have hu_int : IntegrableOn u_star (Icc (0 : ℝ) 1) volume :=
      (integrableOn_const (C := (3 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by dsimp [u_star]; split_ifs <;> norm_num)
    have hy_w11 : MemW11 0 1 y_star := (memW11_iff ..).mpr
      ⟨hy_lip.lipschitzOnWith.absolutelyContinuousOnInterval,
        (memLp_one_iff_integrable.mpr hu_int).ae_eq (hae_d.mono fun _ h ↦ h.symm)⟩
    have hcost_star : bolzaCost 0 1 Λ g y_star u_star = ((-1 / 2 : ℝ) : EReal) := by
      rw [bolzaCost_def]
      have hf : (fun s ↦ Λ s (y_star s) (u_star s)) =
          fun s ↦ ((if s ≤ 1 / 2 then (-1 : ℝ) else 0 : ℝ) : EReal) := by
        ext s; dsimp [Λ, y_star, u_star]
        by_cases hs : s ≤ 1 / 2
        · rw [ite_eq_left hs, ite_eq_left (Or.inl hs), ite_eq_left hs, hφ3]
        · rw [ite_eq_right hs, ite_eq_left (Or.inr (by norm_num : |(0 : ℝ)| < 1)),
            ite_eq_right hs, hφ0]
      have hint : IntegrableOn (fun s : ℝ ↦ if s ≤ 1 / 2 then (-1 : ℝ) else 0) (Icc 0 1) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
          (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ by split_ifs <;> norm_num)
      rw [hf, erealSetIntegral_coe_eq_integral hint, integral_Icc_ite_half (-1) 0]
      simp [g]
    have hadm_star : IsBolzaAdmissible 0 1 Λ b univ univ g 0 y_star u_star := by
      rw [isBolzaAdmissible_iff]
      refine ⟨hy_w11, (Measurable.ite measurableSet_Iic
          measurable_const measurable_const).aemeasurable,
        hae_d.mono fun s hs ↦ by simp [b, hs], by dsimp [y_star]; norm_num,
        Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, ?_⟩
      rw [hcost_star]; exact EReal.coe_lt_top _
    rw [isBolzaMin_iff]
    refine ⟨hadm_star, fun y u _ ↦ ?_⟩
    rw [hcost_star, bolzaCost_def]
    simp only [g, add_zero]
    have hle_pt : ∀ s, Λ s (y_star s) (u_star s) ≤ Λ s (y s) (u s) := fun s ↦ by
      dsimp [Λ, y_star, u_star]
      by_cases hs : s ≤ 1 / 2
      · rw [ite_eq_left hs, ite_eq_left (Or.inl hs), hφ3]
        split_ifs
        · exact EReal.coe_le_coe_iff.mpr (hφ_ge_m1 (u s))
        · exact le_top
      · rw [ite_eq_right hs, ite_eq_left (Or.inr (by norm_num : |(0 : ℝ)| < 1)), hφ0]
        split_ifs with hcond
        · rcases hcond with hle | hlt
          · exact absurd hle hs
          · exact EReal.coe_le_coe_iff.mpr (hφ_nonneg_small (u s) hlt)
        · exact le_top
    have hge_m1 : ∀ (y₀ : ℝ → ℝ) (u₀ : ℝ → ℝ) s, -((1 : ℝ≥0) : EReal) ≤ Λ s (y₀ s) (u₀ s) :=
      fun _ u₀ s ↦ by
        dsimp [Λ]; split_ifs
        · exact EReal.coe_le_coe_iff.mpr (by simpa using hφ_ge_m1 (u₀ s))
        · exact le_top
    have hmono := erealSetIntegral_mono_ae (Eventually.of_forall hle_pt)
      (lintegral_neg_toENNReal_lt_top_of_ge (hge_m1 y_star u_star))
      (lintegral_neg_toENNReal_lt_top_of_ge (hge_m1 y u))
    have heq_star : erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) 0 1 =
        ((-1 / 2 : ℝ) : EReal) := by simpa [bolzaCost_def, g] using hcost_star
    exact heq_star ▸ hmono
  · intro s _ y u hfin
    have hcond : s ≤ 1 / 2 ∨ |u| < 1 := by
      by_contra hnot; dsimp [Λ] at hfin; rw [ite_eq_right hnot] at hfin; exact (lt_irrefl ⊤) hfin
    intro c hc
    dsimp only at hc
    have hc_phi : c < (φ u : EReal) := by dsimp [Λ] at hc; rwa [ite_eq_left hcond] at hc
    have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, u), c < (φ q.2 : EReal) :=
      (continuous_coe_real_ereal.comp (hφ_cont.comp continuous_snd)).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds hc_phi)
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with q hq
    dsimp [Λ]; split_ifs
    · exact hq
    · exact lt_top_of_lt hq
  · intro s _ y u hfin
    have hcond : s ≤ 1 / 2 ∨ |u| < 1 := by
      by_contra hnot; dsimp [Λ] at hfin; rw [ite_eq_right hnot] at hfin; exact (lt_irrefl ⊤) hfin
    rcases hcond with hs | _
    · have heq : {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} = Ioi 0 := by
        ext r; simp only [Set.mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
        intro _; dsimp [Λ]; rw [ite_eq_left (Or.inl hs)]; exact EReal.coe_lt_top _
      rw [heq]; exact isOpen_Ioi
    · by_cases hu0 : u = 0
      · subst hu0
        have heq : {r : ℝ | 0 < r ∧ Λ s y (r • (0 : ℝ)) < ⊤} = Ioi 0 := by
          ext r; simp only [Set.mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
          intro _; dsimp [Λ]; rw [ite_eq_left (Or.inr (by norm_num))]; exact EReal.coe_lt_top _
        rw [heq]; exact isOpen_Ioi
      · have habs_pos : 0 < |u| := abs_pos.mpr hu0
        have heq : {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} =
            if s ≤ 1 / 2 then Ioi 0 else Ioo 0 (1 / |u|) := by
          ext r; simp only [Set.mem_ofPred_eq, smul_eq_mul]
          split_ifs with hs'
          · simp only [mem_Ioi, and_iff_left_iff_imp]
            intro _; dsimp [Λ]; rw [ite_eq_left (Or.inl hs')]; exact EReal.coe_lt_top _
          · refine ⟨fun ⟨hr, hr_fin⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hr_lt⟩ ↦ ⟨hr, ?_⟩⟩
            · have hru : |r * u| < 1 := by
                by_contra hnot; dsimp [Λ] at hr_fin
                rw [ite_eq_right (not_or.mpr ⟨hs', hnot⟩)] at hr_fin; exact (lt_irrefl ⊤) hr_fin
              rw [abs_mul, abs_of_pos hr] at hru; exact (lt_div_iff₀ habs_pos).mpr hru
            · have hru : |r * u| < 1 := by
                rw [abs_mul, abs_of_pos hr]; exact (lt_div_iff₀ habs_pos).mp hr_lt
              dsimp [Λ]; rw [ite_eq_left (Or.inr hru)]; exact EReal.coe_lt_top _
        rw [heq]; split_ifs <;> [exact isOpen_Ioi; exact isOpen_Ioo]
  · rintro ⟨p, hp_w11, hp_ae⟩
    have hp_le : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (1 / 2)),
        max (p s) (-10 / 19) = -10 / 19 := by
      have hp' := ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)) hp_ae
      filter_upwards [hp', ae_restrict_mem measurableSet_Icc] with s hps hs
      rw [mem_radialMuSubdiff_iff] at hps
      have h19 := hps.2.2 (19 / 18) (by norm_num)
      dsimp [Λ, u_star] at h19
      rw [ite_eq_left hs.2, ite_eq_left (Or.inl hs.2), ite_eq_left (Or.inl hs.2), hφ3,
        show φ (((19 / 18 : ℝ))⁻¹ * 3) = (((19 / 18 : ℝ))⁻¹ * 3 - 3) ^ 2 - 1 by
          dsimp [φ]; norm_num] at h19
      have h19' : (-1 : ℝ) + (19 / 18 - 1) * p s ≤
          ((((19 / 18 : ℝ))⁻¹ * 3 - 3) ^ 2 - 1) * (19 / 18) := by exact_mod_cast h19
      exact max_eq_right (by linarith)
    have hp_0 : ∀ᵐ s ∂volume.restrict (Icc (1 / 2 : ℝ) 1), p s = 0 := by
      have hp' := ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) hp_ae
      filter_upwards [hp', ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ 1 / 2} = 0))]
        with s hps hs hne
      have hsgt : ¬ s ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hne))
      have hc : s ≤ 1 / 2 ∨ |(0 : ℝ)| < 1 := Or.inr (by norm_num)
      rw [mem_radialMuSubdiff_iff] at hps
      have h2 := hps.2.2 2 (by norm_num)
      have hh := hps.2.2 (1 / 2) (by norm_num)
      dsimp [Λ, u_star] at h2 hh
      rw [ite_eq_right hsgt, ite_eq_left hc] at h2 hh
      simp only [mul_zero] at h2 hh
      rw [ite_eq_left hc, hφ0] at h2 hh
      have h2' : (0 : ℝ) + (2 - 1) * p s ≤ 0 * 2 := by exact_mod_cast h2
      have hh' : (0 : ℝ) + (1 / 2 - 1) * p s ≤ 0 * (1 / 2) := by exact_mod_cast hh
      linarith
    have hcont : ContinuousOn p (Icc 0 1) := hp_w11.continuousOn
    have h_eq_max := continuousOn_eq_of_ae_on_Icc (by norm_num : (0 : ℝ) < 1 / 2)
      ((hcont.mono (Icc_subset_Icc_right (by norm_num))).sup continuousOn_const) hp_le
    have h_eq_0 := continuousOn_eq_of_ae_on_Icc (by norm_num : (1 / 2 : ℝ) < 1)
      (hcont.mono (Icc_subset_Icc_left (by norm_num))) hp_0
    have hm1 := h_eq_max (1 / 2) ⟨by norm_num, le_rfl⟩
    have h0 := h_eq_0 (1 / 2) ⟨le_rfl, by norm_num⟩
    have hle_half : p (1 / 2) ≤ -10 / 19 := max_eq_right_iff.mp hm1
    linarith

end StandardAxiomsWitnesses

end OptimalControl
