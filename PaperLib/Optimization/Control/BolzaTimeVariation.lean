/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.BolzaProblem
public import PaperLib.Optimization.Control.RadialSubdiffExtension

import PaperLib.MeasureTheory.Integral.BiLipschitzReparam
import PaperLib.Optimization.Control.BolzaReparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Two-Set Condition `(S)` Time-Variation Inequality for Bolza Optimal Control

Two-set bi-Lipschitz time-variation inequality for $W^{1,1}$-weak optimal pairs of controlled-linear
Bolza optimal control problems satisfying Cesari--Clarke time-Lipschitz Condition `(S)`:
incompatibility between strict radial-slope level sets on disjoint positive-measure Borel subsets
beyond the integral of the Condition `(S)` weight $\psi = \kappa \Lambda + A \|u_*\| + \gamma$.

## Main declarations

* `OptimalControl.bolza_twoSet_timeVariation_ineq`: two-set Condition `(S)` time-variation
  inequality for $W^{1,1}$-weak optimal pairs.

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

section TwoSetTimeVariation

/-- **Two-set Condition `(S)` time-variation inequality** for a $W^{1,1}$-weak optimal pair
$(y_*, u_*)$: if $B_1, B_2 \subseteq [a_{\mathrm{lo}}, b_{\mathrm{hi}}] \subseteq [t, T]$ are
disjoint positive-measure Borel sets carrying uniformly bounded radial-slope selectors
$\mu_1 \in [c_1, 1 - c_1]$ with $q_1 < m(\mu_1)$ on $B_1$ and $\mu_2 \in [1 + c_2, C_2]$ with
$m(\mu_2) < q_2$ on $B_2$, then
$$q_1 - q_2 \le \int_{a_{\mathrm{lo}}}^{b_{\mathrm{hi}}} \psi(\tau)\,d\tau,$$
where $\psi(\tau) = \kappa \Lambda(\tau, y_*(\tau), u_*(\tau)) + A \|u_*(\tau)\| + \gamma(\tau)$. -/
theorem bolza_twoSet_timeVariation_ineq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {t₀ T t a_lo b_hi α d κ A ε_star : ℝ} {γ : ℝ → ℝ}
    {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    {B₁ B₂ : Set ℝ} {μ₁ μ₂ : ℝ → ℝ} {c₁ c₂ C₂ R₀ q₁ q₂ : ℝ}
    (ht₀t : t₀ ≤ t) (hta : t ≤ a_lo) (hab : a_lo ≤ b_hi) (hbT : b_hi ≤ T) (htT : t < T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hU : IsControlCone U) (hg_bot : ∀ y, g y ≠ ⊥)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star)
    (hmin : IsBolzaW11WeakMin t T Λ b U S g x y_star u_star)
    (hB₁_meas : MeasurableSet B₁) (hB₁_sub : B₁ ⊆ Icc a_lo b_hi) (hB₁_pos : 0 < volume B₁)
    (hB₂_meas : MeasurableSet B₂) (hB₂_sub : B₂ ⊆ Icc a_lo b_hi) (hB₂_pos : 0 < volume B₂)
    (hdisj : Disjoint B₁ B₂)
    (hμ₁_meas : Measurable μ₁) (hμ₂_meas : Measurable μ₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hR₀ : 0 ≤ R₀)
    (hB₁_bd : ∀ s ∈ B₁, c₁ ≤ μ₁ s ∧ μ₁ s ≤ 1 - c₁ ∧
      Λ s (y_star s) ((μ₁ s)⁻¹ • u_star s) < ⊤ ∧
      |(Λ s (y_star s) ((μ₁ s)⁻¹ • u_star s)).toReal| ≤ R₀ ∧
      ‖u_star s‖ ≤ R₀ ∧ |γ s| ≤ R₀ ∧
      q₁ < radialMuSlope Λ s (y_star s) (u_star s) (μ₁ s))
    (hB₂_bd : ∀ s ∈ B₂, 1 + c₂ ≤ μ₂ s ∧ μ₂ s ≤ C₂ ∧
      Λ s (y_star s) ((μ₂ s)⁻¹ • u_star s) < ⊤ ∧
      |(Λ s (y_star s) ((μ₂ s)⁻¹ • u_star s)).toReal| ≤ R₀ ∧
      ‖u_star s‖ ≤ R₀ ∧ |γ s| ≤ R₀ ∧
      radialMuSlope Λ s (y_star s) (u_star s) (μ₂ s) < q₂) :
    q₁ - q₂ ≤
      ∫ τ in Icc a_lo b_hi,
        (κ * (Λ τ (y_star τ) (u_star τ)).toReal + A * ‖u_star τ‖ + γ τ) ∂volume := by
  classical
  let ψ_wt : ℝ → ℝ := fun τ ↦ κ * (Λ τ (y_star τ) (u_star τ)).toReal + A * ‖u_star τ‖ + γ τ
  change q₁ - q₂ ≤ ∫ τ in Icc a_lo b_hi, ψ_wt τ ∂volume
  rcases (conditionSWitness_iff t₀ T Λ κ A γ ε_star).mp hS with
    ⟨hκ, hA, hε_star, hγ, hS_ae⟩
  rcases (isBolzaW11WeakMin_iff t T Λ b U S g x y_star u_star).mp hmin with
    ⟨hadm, ε_min, hε_min, hweak⟩
  rcases (isBolzaAdmissible_iff ..).mp hadm with
    ⟨hy_w11, hu_meas, hy_deriv, hy_t, hu_U, hy_S, _⟩
  obtain ⟨_, hΛ_star_fin, hint_L, hint_u, hint_ψ, hg_top, hcost_bot, hcost_top, hcost_real⟩ :=
    bolza_optimal_integrability_of_admissible ht₀t htT hnb hmeas hlg hg_bot κ A hγ hadm
  have hψ_nn : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 ≤ ψ_wt τ := by
    have hS_nn := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀t)
      (conditionSWitness_nonneg_bound (ht₀t.trans_lt htT) hS)
    filter_upwards [hS_nn, hΛ_star_fin] with τ hτ hfin
    exact hτ (y_star τ) (u_star τ) hfin
  have hB₁_ne_top : volume B₁ ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hB₁_sub)
  have hB₂_ne_top : volume B₂ ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hB₂_sub)
  let c_lo : ℝ := min c₁ 1
  let C_hi : ℝ := max C₂ 1
  have hc_lo_pos : 0 < c_lo := lt_min hc₁ zero_lt_one
  have h1_le_C_hi : 1 ≤ C_hi := le_max_right _ _
  have hC_hi_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one h1_le_C_hi
  obtain ⟨δ, hδ_pos, hstab⟩ :=
    exists_mass_threshold_w11_reparamInv htT hc_lo_pos h1_le_C_hi hy_w11 hε_min
  let f₁ : ℝ → ℝ := fun s ↦ if s ∈ B₁ then 1 - μ₁ s else 0
  let f₂ : ℝ → ℝ := fun s ↦ if s ∈ B₂ then μ₂ s - 1 else 0
  have hf₁_meas : Measurable f₁ := Measurable.ite hB₁_meas (measurable_const.sub hμ₁_meas)
    measurable_const
  have hf₂_meas : Measurable f₂ := Measurable.ite hB₂_meas (hμ₂_meas.sub measurable_const)
    measurable_const
  have hf₁_bd : ∀ s, 0 ≤ f₁ s ∧ f₁ s ≤ 1 := fun s ↦ by
    dsimp [f₁]
    split_ifs with hs
    · have hbd := hB₁_bd s hs
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hf₂_bd : ∀ s, 0 ≤ f₂ s ∧ f₂ s ≤ C_hi := fun s ↦ by
    dsimp [f₂]
    split_ifs with hs
    · have hbd := hB₂_bd s hs
      have hC2 : C₂ ≤ C_hi := le_max_left _ _
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, hC_hi_pos.le⟩
  have hf₁_int : IntegrableOn f₁ (Icc a_lo b_hi) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hf₁_meas.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (hf₁_bd s).1]
    exact (hf₁_bd s).2
  have hf₂_int : IntegrableOn f₂ (Icc a_lo b_hi) volume := by
    refine (integrableOn_const (C := C_hi) (hs := measure_Icc_lt_top.ne)).mono'
      hf₂_meas.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (hf₂_bd s).1]
    exact (hf₂_bd s).2
  let F₁ : ℝ → ℝ := fun r ↦ ∫ s in a_lo..r, f₁ s
  let F₂ : ℝ → ℝ := fun r ↦ ∫ s in a_lo..r, f₂ s
  have hf₁_ii : IntervalIntegrable f₁ volume a_lo b_hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf₁_int
  have hf₂_ii : IntervalIntegrable f₂ volume a_lo b_hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf₂_int
  have hF₁_cont : ContinuousOn F₁ (Icc a_lo b_hi) := by
    rw [← uIcc_of_le hab]
    exact (hf₁_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hF₂_cont : ContinuousOn F₂ (Icc a_lo b_hi) := by
    rw [← uIcc_of_le hab]
    exact (hf₂_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hF₁_left : F₁ a_lo = 0 := intervalIntegral.integral_same
  have hF₂_left : F₂ a_lo = 0 := intervalIntegral.integral_same
  have hF₁_pos : 0 < F₁ b_hi := by
    have heq : F₁ b_hi = ∫ s in B₁, (1 - μ₁ s) ∂volume := by
      dsimp [F₁]
      rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator hB₁_meas]
      congr 1
      ext s
      by_cases hs : s ∈ B₁
      · simp [indicator_of_mem, hs, hB₁_sub hs, f₁]
      · simp [indicator_of_notMem, hs, f₁]
    have hlow : c₁ * (volume B₁).toReal ≤ ∫ s in B₁, (1 - μ₁ s) ∂volume := by
      have hcon : ∫ _ in B₁, c₁ ∂volume = c₁ * (volume B₁).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      rw [← hcon]
      refine setIntegral_mono_on (integrableOn_const (hs := hB₁_ne_top)) ?_ hB₁_meas ?_
      · exact (hf₁_int.mono_set hB₁_sub).congr_fun (fun s hs ↦ ite_eq_left hs) hB₁_meas
      · intro s hs; linarith [(hB₁_bd s hs).2.1]
    rw [heq]
    exact lt_of_lt_of_le (mul_pos hc₁ (ENNReal.toReal_pos hB₁_pos.ne' hB₁_ne_top)) hlow
  have hF₂_pos : 0 < F₂ b_hi := by
    have heq : F₂ b_hi = ∫ s in B₂, (μ₂ s - 1) ∂volume := by
      dsimp [F₂]
      rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator hB₂_meas]
      congr 1
      ext s
      by_cases hs : s ∈ B₂
      · simp [indicator_of_mem, hs, hB₂_sub hs, f₂]
      · simp [indicator_of_notMem, hs, f₂]
    have hlow : c₂ * (volume B₂).toReal ≤ ∫ s in B₂, (μ₂ s - 1) ∂volume := by
      have hcon : ∫ _ in B₂, c₂ ∂volume = c₂ * (volume B₂).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      rw [← hcon]
      refine setIntegral_mono_on (integrableOn_const (hs := hB₂_ne_top)) ?_ hB₂_meas ?_
      · exact (hf₂_int.mono_set hB₂_sub).congr_fun (fun s hs ↦ ite_eq_left hs) hB₂_meas
      · intro s hs; linarith [(hB₂_bd s hs).1]
    rw [heq]
    exact lt_of_lt_of_le (mul_pos hc₂ (ENNReal.toReal_pos hB₂_pos.ne' hB₂_ne_top)) hlow
  let M_max : ℝ := min (F₁ b_hi) (F₂ b_hi)
  have hM_max_pos : 0 < M_max := lt_min hF₁_pos hF₂_pos
  let K_D : ℝ := C_hi * (κ * R₀ + A * c_lo⁻¹ * R₀ + R₀)
  have hK_D_nn : 0 ≤ K_D := by positivity
  let C_vol : ℝ := c₁⁻¹ + c₂⁻¹
  have hC_vol_pos : 0 < C_vol := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let M : ℝ := min (min M_max ε_star)
    (min (δ / 2) (min (δ / (2 * C_vol)) (η / (2 * (K_D * C_vol + 1)))))
  have hM_pos : 0 < M := by positivity
  have hM_le_max : M ≤ M_max := (min_le_left _ _).trans (min_le_left _ _)
  have hM_le_ε : M ≤ ε_star := (min_le_left _ _).trans (min_le_right _ _)
  have h2M_le_δ : 2 * M ≤ δ := by
    have h1 : M ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hC_vol_M_le_δ : C_vol * M ≤ δ := by
    have h1 : M ≤ δ / (2 * C_vol) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : C_vol * M ≤ δ / 2 := by
      have hmul := (le_div_iff₀' (by positivity : 0 < 2 * C_vol)).mp h1
      linarith
    linarith
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hab hF₁_cont
    ⟨hF₁_left.symm ▸ hM_pos.le, hM_le_max.trans (min_le_left _ _)⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc hab hF₂_cont
    ⟨hF₂_left.symm ▸ hM_pos.le, hM_le_max.trans (min_le_right _ _)⟩
  let E₁ : Set ℝ := B₁ ∩ Ioc a_lo r₁
  let E₂ : Set ℝ := B₂ ∩ Ioc a_lo r₂
  have hE₁_meas : MeasurableSet E₁ := hB₁_meas.inter measurableSet_Ioc
  have hE₂_meas : MeasurableSet E₂ := hB₂_meas.inter measurableSet_Ioc
  have hE₁_sub_ab : E₁ ⊆ Icc a_lo b_hi := inter_subset_left.trans hB₁_sub
  have hE₂_sub_ab : E₂ ⊆ Icc a_lo b_hi := inter_subset_left.trans hB₂_sub
  have hE₁_sub_Ioc : E₁ ⊆ Ioc a_lo b_hi :=
    inter_subset_right.trans (Ioc_subset_Ioc_right hr₁_mem.2)
  have hE₂_sub_Ioc : E₂ ⊆ Ioc a_lo b_hi :=
    inter_subset_right.trans (Ioc_subset_Ioc_right hr₂_mem.2)
  have hE₁_sub_tT : E₁ ⊆ Icc t T := hE₁_sub_ab.trans (Icc_subset_Icc hta hbT)
  have hE₂_sub_tT : E₂ ⊆ Icc t T := hE₂_sub_ab.trans (Icc_subset_Icc hta hbT)
  have hdisj_E : Disjoint E₁ E₂ := hdisj.mono inter_subset_left inter_subset_left
  let D : Set ℝ := E₁ ∪ E₂
  have hD_meas : MeasurableSet D := hE₁_meas.union hE₂_meas
  have hD_sub_ab : D ⊆ Icc a_lo b_hi := union_subset hE₁_sub_ab hE₂_sub_ab
  have hD_sub_tT : D ⊆ Icc t T := hD_sub_ab.trans (Icc_subset_Icc hta hbT)
  have hmass₁ : ∫ s in E₁, (1 - μ₁ s) ∂volume = M := by
    rw [← hr₁_eq]
    dsimp [F₁]
    rw [intervalIntegral.integral_of_le hr₁_mem.1, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator hE₁_meas]
    congr 1
    ext s
    by_cases hs : s ∈ E₁
    · simp [indicator_of_mem, hs, hs.2, f₁, hs.1]
    · simp only [indicator_of_notMem hs]
      by_cases hs_ioc : s ∈ Ioc a_lo r₁
      · have hsB : s ∉ B₁ := fun h ↦ hs ⟨h, hs_ioc⟩
        simp [indicator_of_mem hs_ioc, f₁, hsB]
      · simp [indicator_of_notMem hs_ioc]
  have hmass₂ : ∫ s in E₂, (μ₂ s - 1) ∂volume = M := by
    rw [← hr₂_eq]
    dsimp [F₂]
    rw [intervalIntegral.integral_of_le hr₂_mem.1, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator hE₂_meas]
    congr 1
    ext s
    by_cases hs : s ∈ E₂
    · simp [indicator_of_mem, hs, hs.2, f₂, hs.1]
    · simp only [indicator_of_notMem hs]
      by_cases hs_ioc : s ∈ Ioc a_lo r₂
      · have hsB : s ∉ B₂ := fun h ↦ hs ⟨h, hs_ioc⟩
        simp [indicator_of_mem hs_ioc, f₂, hsB]
      · simp [indicator_of_notMem hs_ioc]
  have hE₁_ne_top : volume E₁ ≠ ⊤ :=
    ne_top_of_le_ne_top hB₁_ne_top (measure_mono inter_subset_left)
  have hE₂_ne_top : volume E₂ ≠ ⊤ :=
    ne_top_of_le_ne_top hB₂_ne_top (measure_mono inter_subset_left)
  have hE₁_vol : volume E₁ ≤ ENNReal.ofReal (c₁⁻¹ * M) := by
    have hlow : c₁ * (volume E₁).toReal ≤ M := by
      rw [← hmass₁]
      have hcon : ∫ _ in E₁, c₁ ∂volume = c₁ * (volume E₁).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      rw [← hcon]
      exact setIntegral_mono_on (integrableOn_const (hs := hE₁_ne_top))
        ((hf₁_int.mono_set hE₁_sub_ab).congr_fun (fun s hs ↦ ite_eq_left hs.1) hE₁_meas)
        hE₁_meas fun s hs ↦ by linarith [(hB₁_bd s hs.1).2.1]
    have hreal : (volume E₁).toReal ≤ c₁⁻¹ * M := (le_inv_mul_iff₀ hc₁).mpr hlow
    rw [← ENNReal.ofReal_toReal hE₁_ne_top]
    exact ENNReal.ofReal_le_ofReal hreal
  have hE₂_vol : volume E₂ ≤ ENNReal.ofReal (c₂⁻¹ * M) := by
    have hlow : c₂ * (volume E₂).toReal ≤ M := by
      rw [← hmass₂]
      have hcon : ∫ _ in E₂, c₂ ∂volume = c₂ * (volume E₂).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      rw [← hcon]
      exact setIntegral_mono_on (integrableOn_const (hs := hE₂_ne_top))
        ((hf₂_int.mono_set hE₂_sub_ab).congr_fun (fun s hs ↦ ite_eq_left hs.1) hE₂_meas)
        hE₂_meas fun s hs ↦ by linarith [(hB₂_bd s hs.1).1]
    have hreal : (volume E₂).toReal ≤ c₂⁻¹ * M := (le_inv_mul_iff₀ hc₂).mpr hlow
    rw [← ENNReal.ofReal_toReal hE₂_ne_top]
    exact ENNReal.ofReal_le_ofReal hreal
  have hD_vol_bound : volume D ≤ ENNReal.ofReal (C_vol * M) := by
    calc volume D ≤ volume E₁ + volume E₂ := measure_union_le E₁ E₂
      _ ≤ ENNReal.ofReal (c₁⁻¹ * M) + ENNReal.ofReal (c₂⁻¹ * M) := add_le_add hE₁_vol hE₂_vol
      _ = ENNReal.ofReal (C_vol * M) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hD_vol_δ : volume D ≤ ENNReal.ofReal δ :=
    hD_vol_bound.trans (ENNReal.ofReal_le_ofReal hC_vol_M_le_δ)
  let w : ℝ → ℝ := fun s ↦ if s ∈ E₁ then μ₁ s else if s ∈ E₂ then μ₂ s else 1
  have hw_meas : Measurable w :=
    Measurable.ite hE₁_meas hμ₁_meas (Measurable.ite hE₂_meas hμ₂_meas measurable_const)
  have hw_aesm : AEStronglyMeasurable w (volume.restrict (Icc t T)) := hw_meas.aestronglyMeasurable
  have hw_lo : ∀ s ∈ Icc t T, c_lo ≤ w s := fun s _ ↦ by
    dsimp [w]
    split_ifs with h1 h2
    · exact (min_le_left _ _).trans (hB₁_bd s h1.1).1
    · exact (min_le_right _ _).trans (by linarith [(hB₂_bd s h2.1).1])
    · exact min_le_right _ _
  have hw_hi : ∀ s ∈ Icc t T, w s ≤ C_hi := fun s _ ↦ by
    dsimp [w]
    split_ifs with h1 h2
    · exact (by linarith [(hB₁_bd s h1.1).2.1] : μ₁ s ≤ 1).trans h1_le_C_hi
    · exact (hB₂_bd s h2.1).2.1.trans (le_max_left _ _)
    · exact h1_le_C_hi
  have hD_one : ∀ s ∈ Icc t T \ D, w s = 1 := fun s hs ↦ by
    dsimp [w]
    have h1 : s ∉ E₁ := fun h ↦ hs.2 (Or.inl h)
    have h2 : s ∉ E₂ := fun h ↦ hs.2 (Or.inr h)
    rw [ite_eq_right h1, ite_eq_right h2]
  let f₁_sub : ℝ → ℝ := fun s ↦ if s ∈ E₁ then 1 - μ₁ s else 0
  let f₂_sub : ℝ → ℝ := fun s ↦ if s ∈ E₂ then μ₂ s - 1 else 0
  have hf₁s_meas : Measurable f₁_sub :=
    Measurable.ite hE₁_meas (measurable_const.sub hμ₁_meas) measurable_const
  have hf₂s_meas : Measurable f₂_sub :=
    Measurable.ite hE₂_meas (hμ₂_meas.sub measurable_const) measurable_const
  have hf₁s_bd : ∀ s, 0 ≤ f₁_sub s ∧ f₁_sub s ≤ 1 := fun s ↦ by
    dsimp [f₁_sub]
    split_ifs with hs
    · have hbd := hB₁_bd s hs.1
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hf₂s_bd : ∀ s, 0 ≤ f₂_sub s ∧ f₂_sub s ≤ C_hi := fun s ↦ by
    dsimp [f₂_sub]
    split_ifs with hs
    · have hbd := hB₂_bd s hs.1
      have hC2 : C₂ ≤ C_hi := le_max_left _ _
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, hC_hi_pos.le⟩
  have hf₁s_int : IntegrableOn f₁_sub (Icc t T) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hf₁s_meas.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (hf₁s_bd s).1]
    exact (hf₁s_bd s).2
  have hf₂s_int : IntegrableOn f₂_sub (Icc t T) volume := by
    refine (integrableOn_const (C := C_hi) (hs := measure_Icc_lt_top.ne)).mono'
      hf₂s_meas.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (hf₂s_bd s).1]
    exact (hf₂s_bd s).2
  have hw_sub_eq : ∀ s, w s - 1 = f₂_sub s - f₁_sub s := fun s ↦ by
    dsimp [w, f₁_sub, f₂_sub]
    by_cases h1 : s ∈ E₁
    · have h2 : s ∉ E₂ := disjoint_left.mp hdisj_E h1
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2]; ring
    · by_cases h2 : s ∈ E₂
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
  have hw_abs_eq : ∀ s, |w s - 1| = f₂_sub s + f₁_sub s := fun s ↦ by
    dsimp [w, f₁_sub, f₂_sub]
    by_cases h1 : s ∈ E₁
    · have h2 : s ∉ E₂ := disjoint_left.mp hdisj_E h1
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2,
        abs_of_nonpos (by linarith [(hB₁_bd s h1.1).2.1])]
      ring
    · by_cases h2 : s ∈ E₂
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
          abs_of_nonneg (by linarith [(hB₂_bd s h2.1).1])]
        ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; simp
  have hint_f₁_full : ∫ s in Ioc t T, f₁_sub s ∂volume = M := by
    rw [← hmass₁, ← integral_indicator measurableSet_Ioc, ← integral_indicator hE₁_meas]
    congr 1
    ext s
    by_cases hs : s ∈ E₁
    · have hs_ioc : s ∈ Ioc t T :=
        ⟨hta.trans_lt (hE₁_sub_Ioc hs).1, (hE₁_sub_Ioc hs).2.trans hbT⟩
      simp [indicator_of_mem, hs, hs_ioc, f₁_sub]
    · simp [indicator_of_notMem, hs, f₁_sub]
  have hint_f₂_full : ∫ s in Ioc t T, f₂_sub s ∂volume = M := by
    rw [← hmass₂, ← integral_indicator measurableSet_Ioc, ← integral_indicator hE₂_meas]
    congr 1
    ext s
    by_cases hs : s ∈ E₂
    · have hs_ioc : s ∈ Ioc t T :=
        ⟨hta.trans_lt (hE₂_sub_Ioc hs).1, (hE₂_sub_Ioc hs).2.trans hbT⟩
      simp [indicator_of_mem, hs, hs_ioc, f₂_sub]
    · simp [indicator_of_notMem, hs, f₂_sub]
  have hw_mass_eq : ∫ s in Icc t T, |w s - 1| ∂volume = 2 * M := by
    have heq : (fun s ↦ |w s - 1|) = fun s ↦ f₂_sub s + f₁_sub s := funext hw_abs_eq
    rw [heq, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      integral_add (hf₂s_int.mono_set Ioc_subset_Icc_self)
        (hf₁s_int.mono_set Ioc_subset_Icc_self),
      hint_f₂_full, hint_f₁_full]
    ring
  have hw_mass_le_δ : ∫ s in Icc t T, |w s - 1| ∂volume ≤ δ := by
    rw [hw_mass_eq]; exact h2M_le_δ
  let φ := TauCeti.reparamMap t w
  let ψ := TauCeti.reparamInv t T w
  have hφ_sub : ∀ τ ∈ Icc t T, φ τ - τ =
      (∫ s in Ioc t τ, f₂_sub s ∂volume) - (∫ s in Ioc t τ, f₁_sub s ∂volume) := by
    intro τ hτ
    have hw_int : IntegrableOn w (Icc t T) volume := by
      refine (integrableOn_const (C := C_hi) (hs := measure_Icc_lt_top.ne)).mono' hw_aesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (hc_lo_pos.le.trans (hw_lo s hs))]
      exact hw_hi s hs
    have hw_ii : IntervalIntegrable w volume t τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hw_int.mono_set (Icc_subset_Icc_right hτ.2))
    dsimp [φ]
    rw [TauCeti.reparamMap_def,
      show t + (∫ s in t..τ, w s) - τ = ∫ s in t..τ, (w s - 1) by
        rw [intervalIntegral.integral_sub hw_ii intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
        ring,
      intervalIntegral.integral_of_le hτ.1]
    simp_rw [hw_sub_eq]
    exact integral_sub (hf₂s_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)))
      (hf₁s_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)))
  have hφT : φ T = T := by
    have hT := hφ_sub T ⟨htT.le, le_rfl⟩
    rw [hint_f₂_full, hint_f₁_full, sub_self] at hT
    linarith
  have hφ_disp : ∀ τ ∈ Icc t T, |φ τ - τ| ≤ M := by
    intro τ hτ
    rw [hφ_sub τ hτ]
    have hIoc : Ioc t τ ⊆ Ioc t T := Ioc_subset_Ioc_right hτ.2
    have h1_lo : 0 ≤ ∫ s in Ioc t τ, f₁_sub s ∂volume :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦ (hf₁s_bd s).1
    have h1_hi : ∫ s in Ioc t τ, f₁_sub s ∂volume ≤ M := by
      rw [← hint_f₁_full]
      exact setIntegral_mono_set (hf₁s_int.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun s ↦ (hf₁s_bd s).1) hIoc.eventuallySubset
    have h2_lo : 0 ≤ ∫ s in Ioc t τ, f₂_sub s ∂volume :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦ (hf₂s_bd s).1
    have h2_hi : ∫ s in Ioc t τ, f₂_sub s ∂volume ≤ M := by
      rw [← hint_f₂_full]
      exact setIntegral_mono_set (hf₂s_int.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun s ↦ (hf₂s_bd s).1) hIoc.eventuallySubset
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hφ_outside : ∀ τ ∈ Icc t T, τ ∉ Icc a_lo b_hi → φ τ = τ := by
    intro τ hτ hnot
    have hsub := hφ_sub τ hτ
    rcases not_and_or.mp hnot with hlt | hgt
    · have hτ_lt : τ < a_lo := lt_of_not_ge hlt
      have h1 : ∫ s in Ioc t τ, f₁_sub s ∂volume = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hs_not : s ∉ E₁ :=
          fun h ↦ absurd ((hE₁_sub_Ioc h).1.trans_le hs.2) (not_lt.mpr hτ_lt.le)
        exact ite_eq_right hs_not
      have h2 : ∫ s in Ioc t τ, f₂_sub s ∂volume = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hs_not : s ∉ E₂ :=
          fun h ↦ absurd ((hE₂_sub_Ioc h).1.trans_le hs.2) (not_lt.mpr hτ_lt.le)
        exact ite_eq_right hs_not
      linarith
    · have hb_lt : b_hi < τ := lt_of_not_ge hgt
      have h1 : ∫ s in Ioc t τ, f₁_sub s ∂volume = M := by
        rw [← hint_f₁_full, ← integral_indicator measurableSet_Ioc,
          ← integral_indicator measurableSet_Ioc]
        congr 1; ext s
        by_cases hs : s ∈ E₁
        · have hs₁ : s ∈ Ioc t τ := ⟨hta.trans_lt (hE₁_sub_Ioc hs).1,
            (hE₁_sub_Ioc hs).2.trans hb_lt.le⟩
          have hs₂ : s ∈ Ioc t T := ⟨hta.trans_lt (hE₁_sub_Ioc hs).1,
            (hE₁_sub_Ioc hs).2.trans hbT⟩
          simp [indicator_of_mem, hs₁, hs₂]
        · simp [indicator, f₁_sub, hs]
      have h2 : ∫ s in Ioc t τ, f₂_sub s ∂volume = M := by
        rw [← hint_f₂_full, ← integral_indicator measurableSet_Ioc,
          ← integral_indicator measurableSet_Ioc]
        congr 1; ext s
        by_cases hs : s ∈ E₂
        · have hs₁ : s ∈ Ioc t τ := ⟨hta.trans_lt (hE₂_sub_Ioc hs).1,
            (hE₂_sub_Ioc hs).2.trans hb_lt.le⟩
          have hs₂ : s ∈ Ioc t T := ⟨hta.trans_lt (hE₂_sub_Ioc hs).1,
            (hE₂_sub_Ioc hs).2.trans hbT⟩
          simp [indicator_of_mem, hs₁, hs₂]
        · simp [indicator, f₂_sub, hs]
      linarith
  have hmaps_φ : MapsTo φ (Icc t T) (Icc t T) := by
    have himg : φ '' Icc t T = Icc t T := by
      change TauCeti.reparamMap t w '' Icc t T = Icc t T
      have hφT' : TauCeti.reparamMap t w T = T := hφT
      rw [TauCeti.image_Icc_reparamMap htT.le hc_lo_pos.le hw_aesm hw_lo hw_hi, hφT']
    nth_rw 2 [← himg]
    exact mapsTo_image _ _
  have hw11_near :=
    hstab hD_meas hD_sub_tT hw_aesm hw_lo hw_hi hφT hD_one hD_vol_δ hw_mass_le_δ
  have hS_sub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀t) hS_ae
  have hcondS_ae : ∀ᵐ τ ∂volume.restrict (Icc t T),
      Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ) < ⊤ ∧
      ((τ ∈ D →
        w τ * |(Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal -
          (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| ≤ K_D * M) ∧
       (τ ∈ Icc a_lo b_hi \ D →
        |(Λ (φ τ) (y_star τ) (u_star τ)).toReal - (Λ τ (y_star τ) (u_star τ)).toReal| ≤
          ψ_wt τ * M)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hS_sub, hΛ_star_fin, hψ_nn] with
      τ hτ_mem hS_τ hfin_τ hψ_τ
    have hτ_t₀T : τ ∈ Icc t₀ T := Icc_subset_Icc_left ht₀t hτ_mem
    have hφ_mem : φ τ ∈ Icc t T := hmaps_φ hτ_mem
    have hφ_t₀T : φ τ ∈ Icc t₀ T := Icc_subset_Icc_left ht₀t hφ_mem
    have hdist_le : |φ τ - τ| ≤ ε_star := (hφ_disp τ hτ_mem).trans hM_le_ε
    have hs₁ : τ ∈ Icc (τ - ε_star) (τ + ε_star) ∩ Icc t₀ T :=
      ⟨⟨by linarith, by linarith⟩, hτ_t₀T⟩
    have hs₂ : φ τ ∈ Icc (τ - ε_star) (τ + ε_star) ∩ Icc t₀ T := by
      have habs := abs_le.mp hdist_le
      exact ⟨⟨by linarith, by linarith⟩, hφ_t₀T⟩
    by_cases hτ_D : τ ∈ D
    · have hfin_base : Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ) < ⊤ := by
        rcases hτ_D with h1 | h2
        · dsimp [w]; rw [ite_eq_left h1]
          exact (hB₁_bd τ h1.1).2.2.1
        · have h1n : τ ∉ E₁ := disjoint_right.mp hdisj_E h2
          dsimp [w]; rw [ite_eq_right h1n, ite_eq_left h2]
          exact (hB₂_bd τ h2.1).2.2.1
      obtain ⟨_, hfin_new, hlip⟩ :=
        hS_τ τ hs₁ (φ τ) hs₂ (y_star τ) ((w τ)⁻¹ • u_star τ) hfin_base
      have hbd_in : κ * (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal +
          A * ‖(w τ)⁻¹ • u_star τ‖ + γ τ ≤ κ * R₀ + A * c_lo⁻¹ * R₀ + R₀ := by
        have hR_L : |(Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| ≤ R₀ := by
          rcases hτ_D with h1 | h2
          · dsimp [w]; rw [ite_eq_left h1]; exact (hB₁_bd τ h1.1).2.2.2.1
          · have h1n : τ ∉ E₁ := disjoint_right.mp hdisj_E h2
            dsimp [w]; rw [ite_eq_right h1n, ite_eq_left h2]; exact (hB₂_bd τ h2.1).2.2.2.1
        have hR_u : ‖u_star τ‖ ≤ R₀ := by
          rcases hτ_D with h1 | h2
          · exact (hB₁_bd τ h1.1).2.2.2.2.1
          · exact (hB₂_bd τ h2.1).2.2.2.2.1
        have hR_γ : |γ τ| ≤ R₀ := by
          rcases hτ_D with h1 | h2
          · exact (hB₁_bd τ h1.1).2.2.2.2.2.1
          · exact (hB₂_bd τ h2.1).2.2.2.2.2.1
        have hinv_le : (w τ)⁻¹ ≤ c_lo⁻¹ :=
          inv_anti₀ hc_lo_pos (hw_lo τ hτ_mem)
        have hnorm_smul : ‖(w τ)⁻¹ • u_star τ‖ ≤ c_lo⁻¹ * R₀ := by
          rw [norm_smul,
            Real.norm_of_nonneg (inv_pos.mpr (hc_lo_pos.trans_le (hw_lo τ hτ_mem))).le]
          exact mul_le_mul hinv_le hR_u (norm_nonneg _) (inv_nonneg.mpr hc_lo_pos.le)
        have h1 : κ * (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal ≤ κ * R₀ :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hR_L) hκ
        have h2 : A * ‖(w τ)⁻¹ • u_star τ‖ ≤ A * (c_lo⁻¹ * R₀) :=
          mul_le_mul_of_nonneg_left hnorm_smul hA
        have h3 : γ τ ≤ R₀ := (le_abs_self _).trans hR_γ
        linarith
      have hmul : w τ * |(Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal -
          (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| ≤ K_D * M := by
        have hw_nn : 0 ≤ w τ := hc_lo_pos.le.trans (hw_lo τ hτ_mem)
        have hrhs_nn : 0 ≤ κ * R₀ + A * c_lo⁻¹ * R₀ + R₀ := by
          have hc_inv : 0 ≤ c_lo⁻¹ := inv_nonneg.mpr hc_lo_pos.le
          have hm1 : 0 ≤ κ * R₀ := mul_nonneg hκ hR₀
          have hm2 : 0 ≤ A * c_lo⁻¹ * R₀ := mul_nonneg (mul_nonneg hA hc_inv) hR₀
          linarith
        calc w τ * |(Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal -
                (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal|
            ≤ w τ * ((κ * (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal +
                A * ‖(w τ)⁻¹ • u_star τ‖ + γ τ) * |φ τ - τ|) :=
              mul_le_mul_of_nonneg_left hlip hw_nn
          _ ≤ w τ * ((κ * R₀ + A * c_lo⁻¹ * R₀ + R₀) * M) := by
              refine mul_le_mul_of_nonneg_left ?_ hw_nn
              exact mul_le_mul hbd_in (hφ_disp τ hτ_mem) (abs_nonneg _) hrhs_nn
          _ ≤ C_hi * ((κ * R₀ + A * c_lo⁻¹ * R₀ + R₀) * M) :=
              mul_le_mul_of_nonneg_right (hw_hi τ hτ_mem) (mul_nonneg hrhs_nn hM_pos.le)
          _ = K_D * M := by dsimp [K_D]; ring
      exact ⟨hfin_new, ⟨fun _ ↦ hmul, fun hnot ↦ absurd hτ_D hnot.2⟩⟩
    · have hw1 : w τ = 1 := hD_one τ ⟨hτ_mem, hτ_D⟩
      by_cases hτ_ab : τ ∈ Icc a_lo b_hi
      · have hfin_base : Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ) < ⊤ := by
          simpa [hw1] using hfin_τ
        obtain ⟨_, hfin_new, hlip⟩ :=
          hS_τ τ hs₁ (φ τ) hs₂ (y_star τ) ((w τ)⁻¹ • u_star τ) hfin_base
        have hle_ab : |(Λ (φ τ) (y_star τ) (u_star τ)).toReal -
            (Λ τ (y_star τ) (u_star τ)).toReal| ≤ ψ_wt τ * M := by
          rw [hw1, inv_one, one_smul] at hlip
          exact hlip.trans (mul_le_mul_of_nonneg_left (hφ_disp τ hτ_mem) hψ_τ)
        exact ⟨hfin_new, ⟨fun hD ↦ absurd hD hτ_D, fun _ ↦ hle_ab⟩⟩
      · have hφeq : φ τ = τ := hφ_outside τ hτ_mem hτ_ab
        have hfin_new : Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ) < ⊤ := by
          simpa [hφeq, hw1] using hfin_τ
        exact ⟨hfin_new, ⟨fun hD ↦ absurd hD hτ_D, fun h ↦ absurd h.1 hτ_ab⟩⟩
  have hΛ_fin : ∀ᵐ τ ∂volume.restrict (Icc t T),
      Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ) < ⊤ :=
    hcondS_ae.mono fun _ h ↦ h.1
  have hΛ_aesm : AEStronglyMeasurable
      (fun τ ↦ w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal)
      (volume.restrict (Icc t T)) := by
    obtain ⟨Λ_b, N₀, hΛb, _, hN₀_vol, hΛ_eq⟩ :=
      lebesgueBorel_ae_eq_borel ((lebesgueBorelMeasurable_iff Λ).mp hmeas)
    let y_b : ℝ → E := fun s ↦ y_star (max t (min T s))
    have hclamp_cont : Continuous (fun s : ℝ ↦ max t (min T s)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ s : ℝ, max t (min T s) ∈ Icc t T :=
      fun s ↦ ⟨le_max_left _ _, max_le htT.le (min_le_left _ _)⟩
    have hyb_meas : Measurable y_b :=
      (hy_w11.continuousOn.comp_continuous hclamp_cont hclamp_mem).measurable
    let u_b : ℝ → F := hu_meas.mk u_star
    have hφ_cont : ContinuousOn φ (Icc t T) :=
      (TauCeti.lipschitzOnWith_reparamMap hc_lo_pos.le hC_hi_pos.le hw_aesm hw_lo
        hw_hi).continuousOn
    have hcomp_aem : AEMeasurable
        (fun τ ↦ Λ_b (φ τ, (y_b τ, (w τ)⁻¹ • u_b τ))) (volume.restrict (Icc t T)) :=
      hΛb.comp_aemeasurable
        ((hφ_cont.aemeasurable measurableSet_Icc).prodMk
          (hyb_meas.aemeasurable.prodMk
            ((hw_meas.inv.smul hu_meas.measurable_mk).aemeasurable)))
    have hae_eq :
        (fun τ ↦ Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)) =ᵐ[volume.restrict (Icc t T)]
          fun τ ↦ Λ_b (φ τ, (y_b τ, (w τ)⁻¹ • u_b τ)) := by
      have hae_N₀ :=
        ae_not_mem_null_of_comp_reparamMap htT.le hc_lo_pos hw_aesm hw_lo hw_hi hN₀_vol
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_N₀, hu_meas.ae_eq_mk] with
        τ hτ hN₀ hsu
      have hyb_eq : y_b τ = y_star τ := by
        dsimp [y_b]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
      dsimp [u_b]
      rw [← hyb_eq, ← hsu]
      exact hΛ_eq (φ τ) hN₀ (y_b τ, (w τ)⁻¹ • u_star τ)
    exact hw_aesm.mul ((hcomp_aem.congr hae_eq.symm).ereal_toReal.aestronglyMeasurable)
  have hΛ_int : IntegrableOn
      (fun τ ↦ w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal) (Icc t T) volume := by
    let B_dom : ℝ → ℝ := fun τ ↦
      ‖(Λ τ (y_star τ) (u_star τ)).toReal‖ + M * ψ_wt τ + C_hi * R₀ + K_D * M
    have hB_int : IntegrableOn B_dom (Icc t T) volume :=
      ((hint_L.norm.add (hint_ψ.const_mul M)).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    refine hB_int.mono' hΛ_aesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hcondS_ae, hψ_nn] with τ hτ hSτ hψτ
    rw [Real.norm_eq_abs]
    by_cases hτ_D : τ ∈ D
    · have hR_L : |(Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| ≤ R₀ := by
        rcases hτ_D with h1 | h2
        · dsimp [w]; rw [ite_eq_left h1]; exact (hB₁_bd τ h1.1).2.2.2.1
        · have h1n : τ ∉ E₁ := disjoint_right.mp hdisj_E h2
          dsimp [w]; rw [ite_eq_right h1n, ite_eq_left h2]; exact (hB₂_bd τ h2.1).2.2.2.1
      have hw_nn : 0 ≤ w τ := hc_lo_pos.le.trans (hw_lo τ hτ)
      have h1 : |w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| ≤
          w τ * |(Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| +
            w τ * |(Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal -
              (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| := by
        rw [abs_mul, abs_of_nonneg hw_nn, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hw_nn
        calc |(Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal|
            = |((Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal -
                (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal) +
                (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| := by ring_nf
          _ ≤ |(Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal -
                (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| +
                |(Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| := abs_add_le _ _
          _ = |(Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| +
                |(Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal -
                  (Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| := add_comm _ _
      have h2 : w τ * |(Λ τ (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal| ≤ C_hi * R₀ :=
        mul_le_mul (hw_hi τ hτ) hR_L (abs_nonneg _) hC_hi_pos.le
      have h3 := hSτ.2.1 hτ_D
      dsimp [B_dom]
      linarith [abs_nonneg (Λ τ (y_star τ) (u_star τ)).toReal, mul_nonneg hM_pos.le hψτ]
    · have hw1 : w τ = 1 := hD_one τ ⟨hτ, hτ_D⟩
      by_cases hτ_ab : τ ∈ Icc a_lo b_hi
      · have hdiff := hSτ.2.2 ⟨hτ_ab, hτ_D⟩
        rw [hw1, one_mul, inv_one, one_smul]
        have htri : |(Λ (φ τ) (y_star τ) (u_star τ)).toReal| ≤
            |(Λ τ (y_star τ) (u_star τ)).toReal| +
              |(Λ (φ τ) (y_star τ) (u_star τ)).toReal -
                (Λ τ (y_star τ) (u_star τ)).toReal| := by
          calc |(Λ (φ τ) (y_star τ) (u_star τ)).toReal|
              = |((Λ (φ τ) (y_star τ) (u_star τ)).toReal -
                  (Λ τ (y_star τ) (u_star τ)).toReal) +
                  (Λ τ (y_star τ) (u_star τ)).toReal| := by ring_nf
            _ ≤ |(Λ (φ τ) (y_star τ) (u_star τ)).toReal -
                  (Λ τ (y_star τ) (u_star τ)).toReal| +
                  |(Λ τ (y_star τ) (u_star τ)).toReal| := abs_add_le _ _
            _ = |(Λ τ (y_star τ) (u_star τ)).toReal| +
                  |(Λ (φ τ) (y_star τ) (u_star τ)).toReal -
                    (Λ τ (y_star τ) (u_star τ)).toReal| := add_comm _ _
        dsimp [B_dom]
        linarith [mul_comm M (ψ_wt τ), mul_nonneg hC_hi_pos.le hR₀, mul_nonneg hK_D_nn hM_pos.le]
      · have hφeq : φ τ = τ := hφ_outside τ hτ hτ_ab
        rw [hw1, one_mul, inv_one, one_smul, hφeq]
        dsimp [B_dom]
        linarith [mul_nonneg hM_pos.le hψτ, mul_nonneg hC_hi_pos.le hR₀,
          mul_nonneg hK_D_nn hM_pos.le]
  have hadm_new : IsBolzaAdmissible t T Λ b U S g x (y_star ∘ ψ)
      (fun u ↦ (w (ψ u))⁻¹ • u_star (ψ u)) :=
    isBolzaAdmissible_reparamInv htT.le hc_lo_pos hw_aesm hw_lo hw_hi hφT hU hnb hg_top.lt_top
      hy_w11 hu_meas hy_deriv hy_t hu_U hy_S hΛ_fin hΛ_int
  have hcost_new : bolzaCost t T Λ g (y_star ∘ ψ) (fun u ↦ (w (ψ u))⁻¹ • u_star (ψ u)) =
      (((∫ τ in Icc t T, w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal ∂volume) +
        (g (y_star T)).toReal : ℝ) : EReal) :=
    bolzaCost_reparamInv htT.le hc_lo_pos hw_aesm hw_lo hw_hi hφT hnb (hg_bot _) hg_top.lt_top
      hΛ_fin hΛ_int
  have hcost_le : bolzaCost t T Λ g y_star u_star ≤
      bolzaCost t T Λ g (y_star ∘ ψ) (fun u ↦ (w (ψ u))⁻¹ • u_star (ψ u)) :=
    hweak (y_star ∘ ψ) (fun u ↦ (w (ψ u))⁻¹ • u_star (ψ u)) hadm_new hw11_near
  have hcost_star_eq : bolzaCost t T Λ g y_star u_star =
      (((∫ τ in Icc t T, (Λ τ (y_star τ) (u_star τ)).toReal ∂volume) +
        (g (y_star T)).toReal : ℝ) : EReal) := by
    rw [← hcost_real, EReal.coe_toReal hcost_top hcost_bot]
  have hint_le : ∫ τ in Icc t T, (Λ τ (y_star τ) (u_star τ)).toReal ∂volume ≤
      ∫ τ in Icc t T, w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal ∂volume := by
    rw [hcost_star_eq, hcost_new, EReal.coe_le_coe_iff] at hcost_le
    linarith
  let Δ : ℝ → ℝ := fun τ ↦
    w τ * (Λ (φ τ) (y_star τ) ((w τ)⁻¹ • u_star τ)).toReal - (Λ τ (y_star τ) (u_star τ)).toReal
  have hΔ_int : IntegrableOn Δ (Icc t T) volume := hΛ_int.sub hint_L
  have hΔ_nonneg : 0 ≤ ∫ τ in Icc t T, Δ τ ∂volume := by
    dsimp [Δ]; rw [integral_sub hΛ_int hint_L]; linarith
  have hab_sub_tT : Icc a_lo b_hi ⊆ Icc t T := Icc_subset_Icc hta hbT
  have hsplit_tT : ∫ τ in Icc t T, Δ τ ∂volume =
      (∫ τ in Icc t T \ Icc a_lo b_hi, Δ τ ∂volume) + (∫ τ in Icc a_lo b_hi, Δ τ ∂volume) := by
    have hunion : (Icc t T \ Icc a_lo b_hi) ∪ Icc a_lo b_hi = Icc t T :=
      sdiff_union_of_subset hab_sub_tT
    nth_rw 1 [← hunion]
    rw [setIntegral_union disjoint_sdiff_self_left measurableSet_Icc
      (hΔ_int.mono_set sdiff_subset) (hΔ_int.mono_set hab_sub_tT)]
  have hout_zero : ∫ τ in Icc t T \ Icc a_lo b_hi, Δ τ ∂volume = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ ⟨hτ_tT, hτ_nab⟩ ↦ ?_
    have hτ_nD : τ ∉ D := fun h ↦ hτ_nab (hD_sub_ab h)
    have hw1 : w τ = 1 := hD_one τ ⟨hτ_tT, hτ_nD⟩
    have hφeq : φ τ = τ := hφ_outside τ hτ_tT hτ_nab
    dsimp [Δ]; rw [hw1, hφeq, one_mul, inv_one, one_smul, sub_self]
  have hsplit_ab : ∫ τ in Icc a_lo b_hi, Δ τ ∂volume =
      (∫ τ in Icc a_lo b_hi \ D, Δ τ ∂volume) +
        ((∫ τ in E₁, Δ τ ∂volume) + (∫ τ in E₂, Δ τ ∂volume)) := by
    have hunion_D : (Icc a_lo b_hi \ D) ∪ D = Icc a_lo b_hi := sdiff_union_of_subset hD_sub_ab
    have h1 : ∫ τ in Icc a_lo b_hi, Δ τ ∂volume =
        (∫ τ in Icc a_lo b_hi \ D, Δ τ ∂volume) + ∫ τ in D, Δ τ ∂volume := by
      nth_rw 1 [← hunion_D]
      rw [setIntegral_union disjoint_sdiff_self_left hD_meas
        (hΔ_int.mono_set (sdiff_subset.trans hab_sub_tT)) (hΔ_int.mono_set hD_sub_tT)]
    have h2 : ∫ τ in D, Δ τ ∂volume = (∫ τ in E₁, Δ τ ∂volume) + ∫ τ in E₂, Δ τ ∂volume :=
      setIntegral_union hdisj_E hE₂_meas (hΔ_int.mono_set hE₁_sub_tT) (hΔ_int.mono_set hE₂_sub_tT)
    linarith
  have hmid_bd : ∫ τ in Icc a_lo b_hi \ D, Δ τ ∂volume ≤
      M * ∫ τ in Icc a_lo b_hi, ψ_wt τ ∂volume := by
    have hsdiff_sub : Icc a_lo b_hi \ D ⊆ Icc t T := sdiff_subset.trans hab_sub_tT
    have hS_sub' := ae_restrict_of_ae_restrict_of_subset hsdiff_sub hcondS_ae
    have h_ae_le : ∀ᵐ τ ∂volume.restrict (Icc a_lo b_hi \ D), Δ τ ≤ M * ψ_wt τ := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.diff hD_meas), hS_sub'] with τ hτ hSτ
      have hτ_tT : τ ∈ Icc t T := hab_sub_tT hτ.1
      have hw1 : w τ = 1 := hD_one τ ⟨hτ_tT, hτ.2⟩
      have hdiff := hSτ.2.2 hτ
      dsimp [Δ]; rw [hw1, one_mul, inv_one, one_smul]
      exact (le_abs_self _).trans (hdiff.trans (by rw [mul_comm]))
    have hint_Mψ : IntegrableOn (fun τ ↦ M * ψ_wt τ) (Icc t T) volume :=
      hint_ψ.const_mul M
    have hmono1 : ∫ τ in Icc a_lo b_hi \ D, Δ τ ∂volume ≤
        ∫ τ in Icc a_lo b_hi \ D, M * ψ_wt τ ∂volume :=
      setIntegral_mono_ae_restrict (hΔ_int.mono_set hsdiff_sub)
        (hint_Mψ.mono_set hsdiff_sub) h_ae_le
    have hψ_ab_nn : ∀ᵐ τ ∂volume.restrict (Icc a_lo b_hi), 0 ≤ M * ψ_wt τ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hab_sub_tT hψ_nn] with τ hτ
      exact mul_nonneg hM_pos.le hτ
    have hmono2 : ∫ τ in Icc a_lo b_hi \ D, M * ψ_wt τ ∂volume ≤
        ∫ τ in Icc a_lo b_hi, M * ψ_wt τ ∂volume :=
      setIntegral_mono_set (hint_Mψ.mono_set hab_sub_tT)
        hψ_ab_nn (sdiff_subset (s := Icc a_lo b_hi) (t := D)).eventuallySubset
    nth_rw 2 [integral_const_mul] at hmono2
    exact hmono1.trans hmono2
  have hE₁_bd_int : ∫ τ in E₁, Δ τ ∂volume ≤
      K_D * M * (volume E₁).toReal - q₁ * M := by
    have hf₁_E₁ : IntegrableOn (fun s ↦ 1 - μ₁ s) E₁ volume :=
      (hf₁s_int.mono_set hE₁_sub_tT).congr_fun (fun s hs ↦ ite_eq_left hs) hE₁_meas
    let rhs₁ : ℝ → ℝ := fun τ ↦ K_D * M - q₁ * (1 - μ₁ τ)
    have hrhs₁_int : IntegrableOn rhs₁ E₁ volume :=
      (integrableOn_const (hs := hE₁_ne_top)).sub (hf₁_E₁.const_mul q₁)
    have hS_E₁ := ae_restrict_of_ae_restrict_of_subset hE₁_sub_tT hcondS_ae
    have h_ae_le : ∀ᵐ τ ∂volume.restrict E₁, Δ τ ≤ rhs₁ τ := by
      filter_upwards [ae_restrict_mem hE₁_meas, hS_E₁] with τ hτ hSτ
      have hw_eq : w τ = μ₁ τ := by dsimp [w]; rw [ite_eq_left hτ]
      have hSerr := hSτ.2.1 (Or.inl hτ)
      rw [hw_eq] at hSerr
      have herr1 : μ₁ τ * (Λ (φ τ) (y_star τ) ((μ₁ τ)⁻¹ • u_star τ)).toReal -
          μ₁ τ * (Λ τ (y_star τ) ((μ₁ τ)⁻¹ • u_star τ)).toReal ≤ K_D * M := by
        rw [← mul_sub]
        have hμ_nn : 0 ≤ μ₁ τ := hc₁.le.trans (hB₁_bd τ hτ.1).1
        calc μ₁ τ * ((Λ (φ τ) (y_star τ) ((μ₁ τ)⁻¹ • u_star τ)).toReal -
                (Λ τ (y_star τ) ((μ₁ τ)⁻¹ • u_star τ)).toReal)
            ≤ μ₁ τ * |(Λ (φ τ) (y_star τ) ((μ₁ τ)⁻¹ • u_star τ)).toReal -
                (Λ τ (y_star τ) ((μ₁ τ)⁻¹ • u_star τ)).toReal| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hμ_nn
          _ ≤ K_D * M := hSerr
      have hslope_lt : q₁ < radialMuSlope Λ τ (y_star τ) (u_star τ) (μ₁ τ) :=
        (hB₁_bd τ hτ.1).2.2.2.2.2.2
      have hμ_lt1 : μ₁ τ - 1 < 0 := by linarith [(hB₁_bd τ hτ.1).2.1]
      have hsec_eq : μ₁ τ * (Λ τ (y_star τ) ((μ₁ τ)⁻¹ • u_star τ)).toReal -
          (Λ τ (y_star τ) (u_star τ)).toReal =
          (μ₁ τ - 1) * radialMuSlope Λ τ (y_star τ) (u_star τ) (μ₁ τ) := by
        rw [radialMuSlope_apply]
        have hne : μ₁ τ - 1 ≠ 0 := hμ_lt1.ne
        field_simp [hne]
      have hsec_le : (μ₁ τ - 1) * radialMuSlope Λ τ (y_star τ) (u_star τ) (μ₁ τ) ≤
          -q₁ * (1 - μ₁ τ) := by
        have hmul := mul_le_mul_of_nonpos_left hslope_lt.le hμ_lt1.le
        linarith
      dsimp [Δ, rhs₁]; rw [hw_eq]
      linarith
    have hint_mono := setIntegral_mono_ae_restrict (hΔ_int.mono_set hE₁_sub_tT) hrhs₁_int h_ae_le
    have heq_rhs : ∫ τ in E₁, rhs₁ τ ∂volume = K_D * M * (volume E₁).toReal - q₁ * M := by
      dsimp [rhs₁]
      rw [integral_sub (integrableOn_const (hs := hE₁_ne_top)) (hf₁_E₁.const_mul q₁),
        setIntegral_const, smul_eq_mul, mul_comm (volume.real E₁), Measure.real_def,
        integral_const_mul, hmass₁]
    linarith
  have hE₂_bd_int : ∫ τ in E₂, Δ τ ∂volume ≤
      K_D * M * (volume E₂).toReal + q₂ * M := by
    have hf₂_E₂ : IntegrableOn (fun s ↦ μ₂ s - 1) E₂ volume :=
      (hf₂s_int.mono_set hE₂_sub_tT).congr_fun (fun s hs ↦ ite_eq_left hs) hE₂_meas
    let rhs₂ : ℝ → ℝ := fun τ ↦ K_D * M + q₂ * (μ₂ τ - 1)
    have hrhs₂_int : IntegrableOn rhs₂ E₂ volume :=
      (integrableOn_const (hs := hE₂_ne_top)).add (hf₂_E₂.const_mul q₂)
    have hS_E₂ := ae_restrict_of_ae_restrict_of_subset hE₂_sub_tT hcondS_ae
    have h_ae_le : ∀ᵐ τ ∂volume.restrict E₂, Δ τ ≤ rhs₂ τ := by
      filter_upwards [ae_restrict_mem hE₂_meas, hS_E₂] with τ hτ hSτ
      have h1n : τ ∉ E₁ := disjoint_right.mp hdisj_E hτ
      have hw_eq : w τ = μ₂ τ := by dsimp [w]; rw [ite_eq_right h1n, ite_eq_left hτ]
      have hSerr := hSτ.2.1 (Or.inr hτ)
      rw [hw_eq] at hSerr
      have herr2 : μ₂ τ * (Λ (φ τ) (y_star τ) ((μ₂ τ)⁻¹ • u_star τ)).toReal -
          μ₂ τ * (Λ τ (y_star τ) ((μ₂ τ)⁻¹ • u_star τ)).toReal ≤ K_D * M := by
        rw [← mul_sub]
        have hμ_nn : 0 ≤ μ₂ τ := by linarith [(hB₂_bd τ hτ.1).1]
        calc μ₂ τ * ((Λ (φ τ) (y_star τ) ((μ₂ τ)⁻¹ • u_star τ)).toReal -
                (Λ τ (y_star τ) ((μ₂ τ)⁻¹ • u_star τ)).toReal)
            ≤ μ₂ τ * |(Λ (φ τ) (y_star τ) ((μ₂ τ)⁻¹ • u_star τ)).toReal -
                (Λ τ (y_star τ) ((μ₂ τ)⁻¹ • u_star τ)).toReal| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hμ_nn
          _ ≤ K_D * M := hSerr
      have hslope_lt : radialMuSlope Λ τ (y_star τ) (u_star τ) (μ₂ τ) < q₂ :=
        (hB₂_bd τ hτ.1).2.2.2.2.2.2
      have hμ_gt1 : 0 < μ₂ τ - 1 := by linarith [(hB₂_bd τ hτ.1).1]
      have hsec_eq : μ₂ τ * (Λ τ (y_star τ) ((μ₂ τ)⁻¹ • u_star τ)).toReal -
          (Λ τ (y_star τ) (u_star τ)).toReal =
          (μ₂ τ - 1) * radialMuSlope Λ τ (y_star τ) (u_star τ) (μ₂ τ) := by
        rw [radialMuSlope_apply]
        have hne : μ₂ τ - 1 ≠ 0 := hμ_gt1.ne'
        field_simp [hne]
      have hsec_le : (μ₂ τ - 1) * radialMuSlope Λ τ (y_star τ) (u_star τ) (μ₂ τ) ≤
          q₂ * (μ₂ τ - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hslope_lt.le hμ_gt1.le
        linarith
      dsimp [Δ, rhs₂]; rw [hw_eq]
      linarith
    have hint_mono := setIntegral_mono_ae_restrict (hΔ_int.mono_set hE₂_sub_tT) hrhs₂_int h_ae_le
    have heq_rhs : ∫ τ in E₂, rhs₂ τ ∂volume = K_D * M * (volume E₂).toReal + q₂ * M := by
      dsimp [rhs₂]
      rw [integral_add (integrableOn_const (hs := hE₂_ne_top)) (hf₂_E₂.const_mul q₂),
        setIntegral_const, smul_eq_mul, mul_comm (volume.real E₂), Measure.real_def,
        integral_const_mul, hmass₂]
    linarith
  have hE₁_toReal : (volume E₁).toReal ≤ c₁⁻¹ * M :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hE₁_vol
  have hE₂_toReal : (volume E₂).toReal ≤ c₂⁻¹ * M :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hE₂_vol
  have hsum_bd : 0 ≤ M * (∫ τ in Icc a_lo b_hi, ψ_wt τ ∂volume) +
      K_D * C_vol * M * M - (q₁ - q₂) * M := by
    have hvol_sum : K_D * M * (volume E₁).toReal + K_D * M * (volume E₂).toReal ≤
        K_D * C_vol * M * M := by
      calc K_D * M * (volume E₁).toReal + K_D * M * (volume E₂).toReal
          = K_D * M * ((volume E₁).toReal + (volume E₂).toReal) := by ring
        _ ≤ K_D * M * (c₁⁻¹ * M + c₂⁻¹ * M) :=
            mul_le_mul_of_nonneg_left (add_le_add hE₁_toReal hE₂_toReal) (by positivity)
        _ = K_D * C_vol * M * M := by dsimp [C_vol]; ring
    linarith
  have hdiv : 0 ≤ (∫ τ in Icc a_lo b_hi, ψ_wt τ ∂volume) + K_D * C_vol * M - (q₁ - q₂) := by
    have hfac : 0 ≤ M * ((∫ τ in Icc a_lo b_hi, ψ_wt τ ∂volume) + K_D * C_vol * M - (q₁ - q₂)) := by
      linarith
    exact nonneg_of_mul_nonneg_right hfac hM_pos
  have hM_eta : M ≤ η / (2 * (K_D * C_vol + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK_err : K_D * C_vol * M ≤ η := by
    have h1 : K_D * C_vol ≤ K_D * C_vol + 1 := le_add_of_nonneg_right zero_le_one
    have h2 : K_D * C_vol * M ≤ (K_D * C_vol + 1) * (η / (2 * (K_D * C_vol + 1))) :=
      mul_le_mul h1 hM_eta hM_pos.le (by positivity)
    have hden : K_D * C_vol + 1 ≠ 0 := by positivity
    have hsimp : (K_D * C_vol + 1) * (η / (2 * (K_D * C_vol + 1))) = η / 2 := by
      field_simp [hden]
    linarith
  linarith

end TwoSetTimeVariation

end OptimalControl
