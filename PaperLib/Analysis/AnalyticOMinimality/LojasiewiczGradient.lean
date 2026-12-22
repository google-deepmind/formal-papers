/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.LojasiewiczExponent
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation
import PaperLib.Analysis.AnalyticOMinimality.PuiseuxTerms
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Multivariable Real-Analytic Łojasiewicz Gradient Inequality

This module establishes, under standard Lean axioms, the multivariable real-analytic Łojasiewicz
gradient inequality on finite-dimensional real normed spaces, together with a concrete quadratic
non-vacuity witness and a smooth non-analytic sharpness counterexample.

For any real-analytic scalar function $U \colon E \to \mathbb{R}$ at $x_0$ on a finite-dimensional
real normed space $E$, there exist an exponent $\theta \in [1/2, 1)$, a constant $C > 0$, and a
radius $\delta > 0$ such that
$$|U(x) - U(x_0)|^\theta \le C \|DU(x)\| \qquad \forall x \in B(x_0, \delta).$$
The proof works in the polynomially bounded geometric o-minimal structure induced by the
restricted analytic expansion $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$, combining definable Skolem
curve selection along positive level sets, o-minimal monotonicity at infinity, and Miller's
power-law valuation theorem.

## Main declarations

* `Real.exists_lojasiewicz_gradient_fin`:
  multivariable Łojasiewicz gradient inequality on `Fin m → ℝ`.
* `Real.exists_lojasiewicz_gradient_of_analyticAt`:
  multivariable Łojasiewicz gradient inequality on any finite-dimensional real normed space `E`.
* `Real.exists_lojasiewicz_gradient_normSq_witness`:
  concrete non-vacuity witness on `Fin 2 → ℝ` for `x ↦ (x 0) ^ 2 + (x 1) ^ 2` with explicit
  sharp exponent `1 / 2` and constant `1`.
* `Real.not_exists_lojasiewicz_gradient_cauchyFlatExp_zero`:
  sharpness counterexample showing that Cauchy's flat smooth function `Real.cauchyFlatExp` fails
  the Łojasiewicz gradient inequality at `0` for every `θ ∈ Set.Ico (1 / 2) 1`.

## References

* Hemanta Ban, Seddik M. Djouadi, Kevin Tomsovic, *Distributed Attraction-Repulsion Potential
  for Multi-Agent Formation Control*, arXiv:2605.01161 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Real

open Set Filter Metric Real.OMinimalStructure FirstOrder.Language
open scoped Topology

private noncomputable def anPowerBotOMinimal : Real.OMinimalStructure :=
  toOMinimalStructureOfRealExpansion Real.isOMinimal_anPower_bot

private lemma isPolynomiallyBounded_anPowerBotOMinimal :
    anPowerBotOMinimal.IsPolynomiallyBounded :=
  Real.isPolynomiallyBounded_anPower_bot

private lemma isExpansion_restrictedAnalytic_anPowerBotOMinimal :
    anPowerBotOMinimal.IsExpansion Real.restrictedAnalyticFamily :=
  IsExpansion.mono
    (isExpansion_toOMinimalStructureOfRealExpansion Real.isOMinimal_anPower_bot)
    fun _ _ hf ↦ Or.inl hf

private lemma eventually_mem_or_notMem_atTop_of_isOpenIntervalOrRay {I : Set ℝ}
    (hI : I.IsOpenIntervalOrRay) :
    (∀ᶠ t in atTop, t ∈ I) ∨ (∀ᶠ t in atTop, t ∉ I) := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact Or.inr (Filter.Eventually.of_forall fun _ ↦ id)
  · exact Or.inl (Filter.Eventually.of_forall fun x ↦ mem_univ x)
  · exact Or.inr ((eventually_ge_atTop b).mono fun _ (ht : b ≤ _) (hlt : _ < b) ↦
      not_lt_of_ge ht hlt)
  · exact Or.inl (eventually_gt_atTop a)
  · exact Or.inr ((eventually_ge_atTop b).mono fun _ (ht : b ≤ _) (hlt : _ ∈ Set.Ioo a b) ↦
      not_lt_of_ge ht hlt.2)

private lemma eventually_mem_or_notMem_atTop_of_isFiniteUnionOfPointsAndIntervals {A : Set ℝ}
    (hA : A.IsFiniteUnionOfPointsAndIntervals) :
    (∀ᶠ t in atTop, t ∈ A) ∨ (∀ᶠ t in atTop, t ∉ A) := by
  classical
  rcases hA with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  obtain ⟨B, hB⟩ := hP.bddAbove
  have hP_out : ∀ᶠ t in atTop, t ∉ P :=
    (eventually_gt_atTop B).mono fun t ht htP ↦ ht.not_ge (hB htP)
  by_cases hex : ∃ I ∈ ℐ, ∀ᶠ t in atTop, t ∈ I
  · obtain ⟨I, hImem, hIt⟩ := hex
    exact Or.inl (hIt.mono fun t ht ↦ Or.inr ⟨I, hImem, ht⟩)
  · have hall_out : ∀ I ∈ hℐ.toFinset, ∀ᶠ t in atTop, t ∉ I := fun I hIfin ↦
      (eventually_mem_or_notMem_atTop_of_isOpenIntervalOrRay
        (hI I (hℐ.mem_toFinset.mp hIfin))).resolve_left fun hIt ↦
          hex ⟨I, hℐ.mem_toFinset.mp hIfin, hIt⟩
    have hℐ_out : ∀ᶠ t in atTop, ∀ I ∈ ℐ, t ∉ I := by
      have hfin := (eventually_all_finset (hℐ.toFinset)).mpr hall_out
      exact hfin.mono fun t ht I hImem ↦ ht I (hℐ.mem_toFinset.mpr hImem)
    refine Or.inr ((hP_out.and hℐ_out).mono fun t ⟨htP, htℐ⟩ htA ↦ ?_)
    rcases htA with htP' | ⟨I, hImem, htI⟩
    · exact htP htP'
    · exact htℐ I hImem htI

private lemma eventually_mem_or_notMem_atTop_of_isDefinable_one {D : Real.OMinimalStructure}
    {S : Set (Fin 1 → ℝ)} (hS : D.IsDefinable S) :
    (∀ᶠ t in atTop, ![t] ∈ S) ∨ (∀ᶠ t in atTop, ![t] ∉ S) :=
  eventually_mem_or_notMem_atTop_of_isFiniteUnionOfPointsAndIntervals
      (D.property.2.2.2.2.2.2.2.2 S hS)

private lemma isDefinable_level_minimizer_set {D : Real.OMinimalStructure} {m : ℕ}
    {K : Set (Fin m → ℝ)} (hK : D.IsDefinable K)
    {g G : (Fin m → ℝ) → ℝ} (hg : D.IsDefinableFun K g) (hG : D.IsDefinableFun K G) :
    D.IsDefinable {z : Fin (1 + m) → ℝ |
      0 < z 0 ∧ splitRight z ∈ K ∧ z 0 * g (splitRight z) = 1 ∧
      ∀ y : Fin m → ℝ, y ∈ K → z 0 * g y = 1 → G (splitRight z) ≤ G y} := by
  let U₁ : Set (Fin (1 + m) → ℝ) := {z | splitRight z ∈ K}
  have hU₁ : D.IsDefinable U₁ := hK.preimage_splitRight
  have hmapR₁ : D.IsDefinableMap U₁ splitRight :=
    ⟨hU₁, fun j ↦ IsDefinableFun.proj hU₁ (Fin.natAdd 1 j)⟩
  have hg₁ : D.IsDefinableFun U₁ (fun z ↦ g (splitRight z)) :=
    hg.comp_map hmapR₁ fun _ hz ↦ hz
  have hG₁ : D.IsDefinableFun U₁ (fun z ↦ G (splitRight z)) :=
    hG.comp_map hmapR₁ fun _ hz ↦ hz
  have hS₁ : D.IsDefinable {z : Fin (1 + m) → ℝ | z ∈ U₁ ∧ z 0 * g (splitRight z) = 1} :=
    IsDefinable.eq_fun ((IsDefinableFun.proj hU₁ 0).mul hg₁) (IsDefinableFun.const hU₁ 1)
  let U₂ : Set (Fin ((1 + m) + m) → ℝ) := {w | splitLeft w ∈ U₁ ∧ splitRight w ∈ K}
  have hU₂ : D.IsDefinable U₂ := hU₁.prod hK
  have hmapL₂ : D.IsDefinableMap U₂ splitLeft :=
    ⟨hU₂, fun i ↦ IsDefinableFun.proj hU₂ (Fin.castAdd m i)⟩
  have hmapR₂ : D.IsDefinableMap U₂ splitRight :=
    ⟨hU₂, fun j ↦ IsDefinableFun.proj hU₂ (Fin.natAdd (1 + m) j)⟩
  have hz0_₂ : D.IsDefinableFun U₂ (fun w ↦ splitLeft w 0) :=
    IsDefinableFun.proj hU₂ (Fin.castAdd m 0)
  have hgy_₂ : D.IsDefinableFun U₂ (fun w ↦ g (splitRight w)) :=
    hg.comp_map hmapR₂ fun _ hw ↦ hw.2
  have hGz_₂ : D.IsDefinableFun U₂ (fun w ↦ G (splitRight (splitLeft w))) :=
    hG₁.comp_map hmapL₂ fun _ hw ↦ hw.1
  have hGy_₂ : D.IsDefinableFun U₂ (fun w ↦ G (splitRight w)) :=
    hG.comp_map hmapR₂ fun _ hw ↦ hw.2
  have hA₁ : D.IsDefinable {w : Fin ((1 + m) + m) → ℝ |
      w ∈ U₂ ∧ splitLeft w 0 * g (splitRight w) = 1} :=
    IsDefinable.eq_fun (hz0_₂.mul hgy_₂) (IsDefinableFun.const hU₂ 1)
  have hA₂ : D.IsDefinable {w : Fin ((1 + m) + m) → ℝ |
      w ∈ U₂ ∧ G (splitRight (splitLeft w)) ≤ G (splitRight w)} :=
    IsDefinable.le_fun hGz_₂ hGy_₂
  have hAll : D.IsDefinable {z : Fin (1 + m) → ℝ |
      ∀ y : Fin m → ℝ, Fin.append z y ∈ {w | w ∈ U₂ ∧ splitLeft w 0 * g (splitRight w) = 1}ᶜ ∪
        {w | w ∈ U₂ ∧ G (splitRight (splitLeft w)) ≤ G (splitRight w)}} :=
    (hA₁.compl.union hA₂).forall_append
  refine ((IsDefinable.const_lt_coord D 0 0).inter (hS₁.inter hAll)).of_eq (Set.ext fun z ↦ ?_)
  simp only [U₁, U₂, mem_inter_iff, mem_ofPred_eq, mem_union, mem_compl_iff,
    splitLeft_append, splitRight_append]
  refine ⟨fun ⟨hz0, ⟨hzK, hzg⟩, hall⟩ ↦ ⟨hz0, hzK, hzg, fun y hyK hyg ↦ ?_⟩,
    fun ⟨hz0, hzK, hzg, hall⟩ ↦ ⟨hz0, ⟨hzK, hzg⟩, fun y ↦ ?_⟩⟩
  · rcases hall y with hnot | hle
    · exact False.elim (hnot ⟨⟨hzK, hyK⟩, hyg⟩)
    · exact hle.2
  · by_cases hy : (splitRight z ∈ K ∧ y ∈ K) ∧ z 0 * g y = 1
    · exact Or.inr ⟨hy.1, hall y hy.1.2 hy.2⟩
    · exact Or.inl hy

private lemma exists_tendsto_atTop_of_isDefinableFun_univ_of_bdd {D : Real.OMinimalStructure}
    {f : ℝ → ℝ} (hf : D.IsDefinableFun Set.univ (fun w : Fin 1 → ℝ ↦ f (w 0)))
    {t₀ a b : ℝ} (ht₀ : 0 < t₀) (hbdd : ∀ t > t₀, a ≤ f t ∧ f t ≤ b) :
    ∃ l : ℝ, Tendsto f atTop (𝓝 l) := by
  let U : Set (Fin 1 → ℝ) := {u | u 0 ∈ Set.Ioo 0 t₀⁻¹}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 t₀⁻¹)
  have hinv : D.IsDefinableFun U (fun u ↦ (u 0)⁻¹) :=
    (IsDefinableFun.proj hU 0).inv fun _ hu ↦ hu.1.ne'
  have hmap : D.IsDefinableMap U (fun u : Fin 1 → ℝ ↦ ![(u 0)⁻¹]) :=
    ⟨hU, fun i ↦ by fin_cases i; exact hinv⟩
  have hcomp : D.IsDefinableFun U (fun u ↦ f (u 0)⁻¹) :=
    hf.comp_map hmap (Set.mapsTo_univ _ _)
  have hdef₁ : D.lang.IsDefinable₁On Set.univ (fun u : ℝ ↦ f u⁻¹) (Set.Ioo 0 t₀⁻¹) :=
    ⟨definable_lang_iff.mpr hU,
      definable_lang_iff.mpr (hcomp.of_eq <| Set.ext fun z ↦ by
        simp only [U, mem_ofPred_eq, Set.mem_graphOn, Fin.init, Fin.castSucc_zero, Fin.last]
        tauto)⟩
  have hbelow : BddBelow ((fun u : ℝ ↦ f u⁻¹) '' Set.Ioo 0 t₀⁻¹) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hbdd u⁻¹ ((lt_inv_comm₀ hu.1 ht₀).mp hu.2)).1
  have habove : BddAbove ((fun u : ℝ ↦ f u⁻¹) '' Set.Ioo 0 t₀⁻¹) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hbdd u⁻¹ ((lt_inv_comm₀ hu.1 ht₀).mp hu.2)).2
  obtain ⟨l, hl⟩ := exists_tendsto_nhdsWithin_Ioi_of_isDefinable₁On
    (a := (0 : ℝ)) (b := t₀⁻¹) (a' := t₀⁻¹) ⟨inv_pos.mpr ht₀, le_rfl⟩ hdef₁ hbelow habove
  refine ⟨l, ?_⟩
  have hcomp_lim := hl.comp tendsto_inv_atTop_nhdsGT_zero
  simpa only [Function.comp_def, inv_inv] using hcomp_lim

private lemma exists_deriv_power_bound_of_isPolynomiallyBounded {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) {γ : ℝ → ℝ} {x₁ : ℝ}
    (hγ_def : D.IsDefinableFun Set.univ (fun w : Fin 1 → ℝ ↦ γ (w 0)))
    (hγ_lim : Tendsto γ atTop (𝓝 x₁)) :
    ∃ a > (0 : ℝ), ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∃ f' : ℝ → ℝ,
      ∀ t > a, HasDerivAt γ (f' t) t ∧ |f' t| ≤ C * t ^ (-1 - r) := by
  let h : ℝ → ℝ := fun t ↦ γ t - x₁
  have hh_def_univ : D.IsDefinableFun Set.univ (fun w : Fin 1 → ℝ ↦ h (w 0)) :=
    hγ_def.sub (IsDefinableFun.const (IsDefinable.univ D 1) x₁)
  have hh_ev : D.IsEventuallyDefinableFun h :=
    ⟨0, hh_def_univ.mono (IsDefinable.const_lt_coord D 0 0) (Set.subset_univ _)⟩
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    simpa only [sub_self] using hγ_lim.sub (tendsto_const_nhds (x := x₁))
  have hzero_set : D.IsDefinable {w : Fin 1 → ℝ | w ∈ Set.univ ∧ h (w 0) = 0} :=
    IsDefinable.eq_fun hh_def_univ (IsDefinableFun.const (IsDefinable.univ D 1) 0)
  rcases eventually_mem_or_notMem_atTop_of_isDefinable_one hzero_set with hzero | hne
  · obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp hzero
    let a : ℝ := max a₀ 1
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right a₀ 1)
    refine ⟨a, ha_pos, 1 / 2, by norm_num, 1, one_pos, fun _ ↦ 0, fun t ht ↦ ?_⟩
    have heq : γ =ᶠ[𝓝 t] fun _ ↦ x₁ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs0 : h s = 0 := (ha₀ s ((le_max_left a₀ 1).trans hs.le)).2
      exact sub_eq_zero.mp hs0
    refine ⟨(hasDerivAt_const t x₁).congr_of_eventuallyEq heq, ?_⟩
    rw [abs_zero, one_mul]
    exact (Real.rpow_pos_of_pos (ha_pos.trans ht) _).le
  · have hne' : ∀ᶠ t in atTop, h t ≠ 0 :=
      hne.mono fun t ht h0 ↦ ht ⟨mem_univ _, h0⟩
    obtain ⟨a₁, ha₁_pos, f', _, hf'_deriv, e, ⟨c, ⟨_, hc_ne, hlim_c, _, hlim_e⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded hpoly hh_ev hne'
    have he_neg : e < 0 := by
      by_contra hnot
      push Not at hnot
      have hh_norm : Tendsto (fun t ↦ ‖h t‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hh_lim.norm
      have h0 : Tendsto (fun t ↦ h t * t ^ (-e)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_) hh_norm
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) (-e)).le]
        have hrle : t ^ (-e) ≤ 1 := by
          simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_le ht (neg_nonpos.mpr hnot)
        exact mul_le_of_le_one_right (norm_nonneg _) hrle
      exact hc_ne (tendsto_nhds_unique hlim_c h0)
    let r : ℝ := -e
    have hr_pos : 0 < r := neg_pos.mpr he_neg
    have hprod_lim : Tendsto (fun t ↦ f' t * t ^ (1 - e)) atTop (𝓝 (e * c)) := by
      have hmul := hlim_e.mul hlim_c
      refine hmul.congr' ?_
      filter_upwards [hne', eventually_gt_atTop (0 : ℝ)] with t hht ht_pos
      have hpow : t * t ^ (-e) = t ^ (1 - e) := by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
      calc (t * f' t / h t) * (h t * t ^ (-e))
          = ((t * f' t / h t) * h t) * t ^ (-e) := by ring
        _ = (t * f' t) * t ^ (-e) := by rw [div_mul_cancel₀ _ hht]
        _ = f' t * (t * t ^ (-e)) := by ring
        _ = f' t * t ^ (1 - e) := by rw [hpow]
    have habs_lt : ∀ᶠ t in atTop, |f' t * t ^ (1 - e)| < |e * c| + 1 :=
      (continuous_abs.tendsto (e * c)).comp hprod_lim |>.eventually
        (Iio_mem_nhds (lt_add_one |e * c|))
    obtain ⟨a₂, ha₂⟩ := eventually_atTop.mp habs_lt
    let a : ℝ := max a₁ (max a₂ 1)
    have ha_pos : 0 < a := ha₁_pos.trans_le (le_max_left _ _)
    let C : ℝ := |e * c| + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨a, ha_pos, r, hr_pos, C, hC_pos, f', fun t ht ↦ ?_⟩
    have ht_a₁ : a₁ < t := (le_max_left _ _).trans_lt ht
    have ht_a₂ : a₂ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht.le
    have ht_pos : 0 < t := ha_pos.trans ht
    have hγ_deriv : HasDerivAt γ (f' t) t := by
      have h1 := (hf'_deriv t ht_a₁).add (hasDerivAt_const t x₁)
      rw [add_zero] at h1
      exact h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (sub_add_cancel (γ s) x₁).symm)
    refine ⟨hγ_deriv, ?_⟩
    have hlt := (ha₂ t ht_a₂).le
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos (1 - e))] at hlt
    have hmul := mul_le_mul_of_nonneg_right hlt (Real.rpow_pos_of_pos ht_pos (-1 - r)).le
    have hpow_cancel : t ^ (1 - e) * t ^ (-1 - r) = 1 := by
      rw [← Real.rpow_add ht_pos]
      have hexp : (1 - e) + (-1 - r) = 0 := by dsimp only [r]; ring
      rw [hexp, Real.rpow_zero]
    rwa [mul_assoc, hpow_cancel, mul_one] at hmul

private lemma isDefinableFun_sum_finset {D : Real.OMinimalStructure} {m : ℕ} {ι : Type*}
    {K : Set (Fin m → ℝ)} (hK : D.IsDefinable K) (s : Finset ι) {f : ι → (Fin m → ℝ) → ℝ}
    (hf : ∀ i ∈ s, D.IsDefinableFun K (f i)) :
    D.IsDefinableFun K (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using IsDefinableFun.const hK 0
  | @insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr fun x _ ↦ (Finset.sum_insert (f := fun i ↦ f i x) ha).symm

private lemma exists_lojasiewicz_gradient_fin_pos_of_map_zero {m : ℕ}
    {g : (Fin m → ℝ) → ℝ} {x₀ : Fin m → ℝ} (hg : AnalyticAt ℝ g x₀) (hg0 : g x₀ = 0) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, ∃ C > 0, ∃ δ > 0,
      ∀ x ∈ Metric.ball x₀ δ, 0 < g x → (g x) ^ θ ≤ C * ‖fderiv ℝ g x‖ := by
  let D := anPowerBotOMinimal
  have hpoly : D.IsPolynomiallyBounded := isPolynomiallyBounded_anPowerBotOMinimal
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    isExpansion_restrictedAnalytic_anPowerBotOMinimal
  obtain ⟨r₀, hr₀, hg_an⟩ := hg.exists_ball_analyticOnNhd
  let δ₀ : ℝ := r₀ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hr₀
  let a : Fin m → ℝ := fun i ↦ x₀ i - δ₀
  let b : Fin m → ℝ := fun i ↦ x₀ i + δ₀
  have hab : ∀ i : Fin m, a i < b i := fun i ↦ by dsimp only [a, b]; linarith
  let K : Set (Fin m → ℝ) := Real.compactBox a b
  have hK_eq : K = Metric.closedBall x₀ δ₀ := by
    ext x
    simp only [K, Real.mem_compactBox_iff, Metric.mem_closedBall, dist_pi_le_iff hδ₀_pos.le,
      Real.dist_eq, abs_le, a, b]
    refine forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hK_compact : IsCompact K := hK_eq ▸ isCompact_closedBall x₀ δ₀
  have hK_sub : K ⊆ Metric.ball x₀ r₀ :=
    hK_eq ▸ Metric.closedBall_subset_ball (half_lt_self hr₀)
  have hK_def : D.IsDefinable K := by
    change D.IsDefinable (Real.compactBox a b)
    rw [Real.compactBox_def]
    exact isDefinable_pi_Icc D a b
  have hg_def : D.IsDefinableFun K g :=
    isDefinableFun_compactBox_of_analyticOnNhd hExp hab Metric.isOpen_ball hK_sub hg_an
  let d : Fin m → (Fin m → ℝ) → ℝ := fun i x ↦ fderiv ℝ g x (Pi.single i 1)
  have hd_an : ∀ i : Fin m, AnalyticOnNhd ℝ (d i) (Metric.ball x₀ r₀) := fun i x hx ↦ by
    let L : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
    exact (L.analyticAt (fderiv ℝ g x)).comp (hg_an.fderiv x hx)
  have hd_def : ∀ i : Fin m, D.IsDefinableFun K (d i) := fun i ↦
    isDefinableFun_compactBox_of_analyticOnNhd hExp hab Metric.isOpen_ball hK_sub (hd_an i)
  let G : (Fin m → ℝ) → ℝ := fun x ↦ ∑ i : Fin m, (d i x) ^ 2
  have hG_def : D.IsDefinableFun K G := by
    refine isDefinableFun_sum_finset hK_def Finset.univ fun i _ ↦ ?_
    exact ((hd_def i).mul (hd_def i)).congr fun x _ ↦ (sq (d i x)).symm
  have hg_cont : ContinuousOn g K := hg_an.continuousOn.mono hK_sub
  have hG_an : AnalyticOnNhd ℝ G (Metric.ball x₀ r₀) := fun x hx ↦
    Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hd_an i x hx).pow 2
  have hG_cont : ContinuousOn G K := hG_an.continuousOn.mono hK_sub
  let S : Set (Fin (1 + m) → ℝ) := {z |
    0 < z 0 ∧ splitRight z ∈ K ∧ z 0 * g (splitRight z) = 1 ∧
    ∀ y : Fin m → ℝ, y ∈ K → z 0 * g y = 1 → G (splitRight z) ≤ G y}
  have hS_def : D.IsDefinable S := isDefinable_level_minimizer_set hK_def hg_def hG_def
  have hz0_append : ∀ (t : ℝ) (u : Fin m → ℝ), (Fin.append ![t] u : Fin (1 + m) → ℝ) 0 = t :=
    fun t u ↦ Fin.append_left (![t] : Fin 1 → ℝ) u 0
  have hS_nonempty_of_mem : ∀ {t : ℝ} {x : Fin m → ℝ},
      0 < t → x ∈ K → t * g x = 1 → ∃ y : Fin m → ℝ, Fin.append ![t] y ∈ S := by
    intro t x ht hxK htx
    let F : Set (Fin m → ℝ) := K ∩ (fun y ↦ t * g y) ⁻¹' {1}
    have hF_ne : F.Nonempty := ⟨x, hxK, htx⟩
    have hF_compact : IsCompact F :=
      hK_compact.of_isClosed_subset
        ((continuousOn_const.mul hg_cont).preimage_isClosed_of_isClosed
          hK_compact.isClosed isClosed_singleton)
        fun _ h ↦ h.1
    obtain ⟨y, hyF, hy_min⟩ := hF_compact.exists_isMinOn hF_ne (hG_cont.mono fun _ h ↦ h.1)
    refine ⟨y, ?_⟩
    simp only [S, mem_ofPred_eq, hz0_append, splitRight_append]
    exact ⟨ht, hyF.1, hyF.2, fun z hzK htz ↦ hy_min ⟨hzK, htz⟩⟩
  rcases eventually_mem_or_notMem_atTop_of_isDefinable_one hS_def.exists_append with
    hev_in | hev_out
  · obtain ⟨s, hs_map, hs_sel⟩ := exists_definableMap_skolem hS_def
    obtain ⟨t₀', ht₀'⟩ := eventually_atTop.mp hev_in
    let t₀ : ℝ := max t₀' 1
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let γ : ℝ → (Fin m → ℝ) := fun t ↦ s ![t]
    have hγ_S : ∀ t > t₀,
        γ t ∈ K ∧ t * g (γ t) = 1 ∧ ∀ y ∈ K, t * g y = 1 → G (γ t) ≤ G y := fun t ht ↦ by
      have hmem := hs_sel ![t] (ht₀' t ((le_max_left _ _).trans ht.le))
      simp only [S, mem_ofPred_eq, hz0_append, splitRight_append] at hmem
      exact ⟨hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩
    have hγ_def_i : ∀ i : Fin m,
        D.IsDefinableFun Set.univ (fun w : Fin 1 → ℝ ↦ γ (w 0) i) := fun i ↦ by
      refine (hs_map.2 i).congr fun w _ ↦ ?_
      have hw : ![w 0] = w := funext fun j ↦ by fin_cases j; rfl
      simp [γ, hw]
    have hγ_lim_i : ∀ i : Fin m, ∃ l : ℝ, Tendsto (fun t ↦ γ t i) atTop (𝓝 l) := fun i ↦
      exists_tendsto_atTop_of_isDefinableFun_univ_of_bdd (hγ_def_i i) ht₀_pos fun t ht ↦
        (Real.mem_compactBox_iff.mp (hγ_S t ht).1) i
    choose x₁ hx₁ using hγ_lim_i
    have hpow_i : ∀ i : Fin m,
        ∃ a_i > (0 : ℝ), ∃ r_i > (0 : ℝ), ∃ C_i > (0 : ℝ), ∃ f'_i : ℝ → ℝ,
          ∀ t > a_i, HasDerivAt (fun s ↦ γ s i) (f'_i t) t ∧ |f'_i t| ≤ C_i * t ^ (-1 - r_i) :=
      fun i ↦ exists_deriv_power_bound_of_isPolynomiallyBounded hpoly (hγ_def_i i) (hx₁ i)
    choose a_i ha_i r_i hr_i C_i hC_i f'_i hf'_i using hpow_i
    let r : ℝ := Finset.univ.inf'
      (by simp) (Option.elim' (1 / 2 : ℝ) r_i)
    have hr_pos : 0 < r := by
      rw [Finset.lt_inf'_iff]
      intro o _
      cases o with
      | none => norm_num [Option.elim']
      | some i => exact hr_i i
    have hr_le_half : r ≤ 1 / 2 :=
      Finset.inf'_le (f := Option.elim' (1 / 2 : ℝ) r_i) (Finset.mem_univ none)
    have hr_le_i : ∀ i : Fin m, r ≤ r_i i := fun i ↦
      Finset.inf'_le (f := Option.elim' (1 / 2 : ℝ) r_i) (Finset.mem_univ (some i))
    let t₁ : ℝ := Finset.univ.sup' (by simp) (Option.elim' t₀ a_i)
    have ht₀_le_t₁ : t₀ ≤ t₁ :=
      Finset.le_sup' (f := Option.elim' t₀ a_i) (Finset.mem_univ none)
    have ha_i_le_t₁ : ∀ i : Fin m, a_i i ≤ t₁ := fun i ↦
      Finset.le_sup' (f := Option.elim' t₀ a_i) (Finset.mem_univ (some i))
    have ht₁_ge_one : 1 ≤ t₁ := (le_max_right t₀' 1).trans ht₀_le_t₁
    have ht₁_pos : 0 < t₁ := zero_lt_one.trans_le ht₁_ge_one
    let C₁ : ℝ := ∑ i : Fin m, C_i i + 1
    have hC₁_pos : 0 < C₁ := by
      have : 0 ≤ ∑ i : Fin m, C_i i := Finset.sum_nonneg fun i _ ↦ (hC_i i).le
      positivity
    let θ : ℝ := 1 - r
    have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let C : ℝ := C₁ * ((m : ℝ) + 1)
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg.continuousAt t₁⁻¹
      (inv_pos.mpr ht₁_pos)
    let δ : ℝ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
    refine ⟨θ, hθ_mem, C, hC_pos, δ, hδ_pos, fun y hy hy_pos ↦ ?_⟩
    have hyK : y ∈ K := by
      rw [hK_eq, Metric.mem_closedBall]
      exact ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _)).le
    have hgy_lt : g y < t₁⁻¹ := by
      have hdist := hδ₁ ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _))
      rwa [Real.dist_eq, hg0, sub_zero, abs_of_pos hy_pos] at hdist
    let t : ℝ := (g y)⁻¹
    have ht_gt_t₁ : t₁ < t := (lt_inv_comm₀ ht₁_pos hy_pos).mpr hgy_lt
    have ht_gt_t₀ : t₀ < t := ht₀_le_t₁.trans_lt ht_gt_t₁
    have ht_ge_one : 1 ≤ t := ht₁_ge_one.trans ht_gt_t₁.le
    have ht_pos : 0 < t := ht₁_pos.trans ht_gt_t₁
    have hty : t * g y = 1 := inv_mul_cancel₀ hy_pos.ne'
    have hγt := hγ_S t ht_gt_t₀
    have hG_le : G (γ t) ≤ G y := hγt.2.2 y hyK hty
    have hderiv_γ : HasDerivAt γ (fun i ↦ f'_i i t) t :=
      hasDerivAt_pi.mpr fun i ↦ (hf'_i i t ((ha_i_le_t₁ i).trans_lt ht_gt_t₁)).1
    have hderiv_g : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) :=
      (hg_an (γ t) (hK_sub hγt.1)).differentiableAt.hasFDerivAt
    have hcomp_deriv1 : HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (fun i ↦ f'_i i t)) t :=
      hderiv_g.comp_hasDerivAt t hderiv_γ
    have hcomp_deriv2 : HasDerivAt (g ∘ γ) (-(t ^ 2)⁻¹) t := by
      have heq : g ∘ γ =ᶠ[𝓝 t] Inv.inv := by
        filter_upwards [Ioi_mem_nhds ht_gt_t₀] with s hs
        exact eq_inv_of_mul_eq_one_right (hγ_S s hs).2.1
      exact (hasDerivAt_inv ht_pos.ne').congr_of_eventuallyEq heq
    have hderiv_eq : fderiv ℝ g (γ t) (fun i ↦ f'_i i t) = -(t ^ 2)⁻¹ :=
      hcomp_deriv1.unique hcomp_deriv2
    have hsum_eq : fderiv ℝ g (γ t) (fun i ↦ f'_i i t) =
        ∑ i : Fin m, f'_i i t * d i (γ t) := by
      have hpi : (fun i : Fin m ↦ f'_i i t) =
          ∑ i : Fin m, f'_i i t • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hpi, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    have hinv_sq_le : (t ^ 2)⁻¹ ≤ ∑ i : Fin m, |f'_i i t| * |d i (γ t)| := by
      calc (t ^ 2)⁻¹ = |-(t ^ 2)⁻¹| := by
            rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht_pos))]
        _ = |∑ i : Fin m, f'_i i t * d i (γ t)| := by rw [← hderiv_eq, hsum_eq]
        _ ≤ ∑ i : Fin m, |f'_i i t * d i (γ t)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, |f'_i i t| * |d i (γ t)| := by
            refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    have hd_bound : ∀ i : Fin m, |d i (γ t)| ≤ ((m : ℝ) + 1) * ‖fderiv ℝ g y‖ := fun i ↦ by
      have h1 : (d i (γ t)) ^ 2 ≤ G (γ t) :=
        Finset.single_le_sum (f := fun j : Fin m ↦ (d j (γ t)) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have h2 : G y ≤ (m : ℝ) * ‖fderiv ℝ g y‖ ^ 2 := by
        calc G y = ∑ j : Fin m, (d j y) ^ 2 := rfl
          _ ≤ ∑ _ : Fin m, ‖fderiv ℝ g y‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ sq_le_sq.mpr ?_
              rw [abs_of_nonneg (norm_nonneg _)]
              have hle := (fderiv ℝ g y).le_opNorm (Pi.single j (1 : ℝ))
              have hnorm1 : ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 := by
                rw [pi_norm_le_iff_of_nonneg zero_le_one]
                intro k
                by_cases hkj : k = j
                · subst hkj; simp
                · simp [hkj]
              exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm1)
          _ = (m : ℝ) * ‖fderiv ℝ g y‖ ^ 2 := by simp
      have h3 : (m : ℝ) * ‖fderiv ℝ g y‖ ^ 2 ≤ (((m : ℝ) + 1) * ‖fderiv ℝ g y‖) ^ 2 := by
        have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        calc (m : ℝ) * ‖fderiv ℝ g y‖ ^ 2
            ≤ ((m : ℝ) + 1) ^ 2 * ‖fderiv ℝ g y‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
          _ = (((m : ℝ) + 1) * ‖fderiv ℝ g y‖) ^ 2 := by ring
      have hsq : (d i (γ t)) ^ 2 ≤ (((m : ℝ) + 1) * ‖fderiv ℝ g y‖) ^ 2 :=
        (h1.trans hG_le).trans (h2.trans h3)
      have habs : |d i (γ t)| ≤ |((m : ℝ) + 1) * ‖fderiv ℝ g y‖| := sq_le_sq.mp hsq
      have hnonneg : 0 ≤ ((m : ℝ) + 1) * ‖fderiv ℝ g y‖ :=
        mul_nonneg (by positivity) (norm_nonneg _)
      rwa [abs_of_nonneg hnonneg] at habs
    have hf'_bound : ∀ i : Fin m, |f'_i i t| ≤ C_i i * t ^ (-1 - r) := fun i ↦ by
      have hbd := (hf'_i i t ((ha_i_le_t₁ i).trans_lt ht_gt_t₁)).2
      have hpow_le : t ^ (-1 - r_i i) ≤ t ^ (-1 - r) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge_one (by linarith [hr_le_i i])
      exact hbd.trans (mul_le_mul_of_nonneg_left hpow_le (hC_i i).le)
    have hsum_le : (t ^ 2)⁻¹ ≤ C * ‖fderiv ℝ g y‖ * t ^ (-1 - r) := by
      calc (t ^ 2)⁻¹ ≤ ∑ i : Fin m, |f'_i i t| * |d i (γ t)| := hinv_sq_le
        _ ≤ ∑ i : Fin m, (C_i i * t ^ (-1 - r)) * (((m : ℝ) + 1) * ‖fderiv ℝ g y‖) := by
            refine Finset.sum_le_sum fun i _ ↦
              mul_le_mul (hf'_bound i) (hd_bound i) (abs_nonneg _)
                (mul_nonneg (hC_i i).le (Real.rpow_pos_of_pos ht_pos _).le)
        _ = (∑ i : Fin m, C_i i) * ((m : ℝ) + 1) * ‖fderiv ℝ g y‖ * t ^ (-1 - r) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
        _ ≤ C * ‖fderiv ℝ g y‖ * t ^ (-1 - r) := by
            dsimp only [C, C₁]
            have hle : ∑ i : Fin m, C_i i ≤ ∑ i : Fin m, C_i i + 1 :=
              le_add_of_nonneg_right zero_le_one
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hle (by positivity)) (norm_nonneg _))
              (Real.rpow_pos_of_pos ht_pos _).le
    have hmul := mul_le_mul_of_nonneg_right hsum_le (Real.rpow_pos_of_pos ht_pos (1 + r)).le
    have hL : (t ^ 2)⁻¹ * t ^ (1 + r) = (g y) ^ θ := by
      have h1 : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht_pos.le]; norm_num
      rw [h1, ← Real.rpow_add ht_pos]
      have h2 : (-2 : ℝ) + (1 + r) = -θ := by dsimp only [θ]; ring
      rw [h2, Real.rpow_neg ht_pos.le, ← Real.inv_rpow ht_pos.le]
      dsimp only [t]
      rw [inv_inv]
    have hR : C * ‖fderiv ℝ g y‖ * t ^ (-1 - r) * t ^ (1 + r) = C * ‖fderiv ℝ g y‖ := by
      rw [mul_assoc (C * ‖fderiv ℝ g y‖), ← Real.rpow_add ht_pos]
      have h2 : (-1 - r) + (1 + r) = 0 := by ring
      rw [h2, Real.rpow_zero, mul_one]
    rwa [hL, hR] at hmul
  · obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_out
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg.continuousAt M⁻¹
      (inv_pos.mpr hM_pos)
    let δ : ℝ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
    refine ⟨1 / 2, ⟨le_rfl, by norm_num⟩, 1, one_pos, δ, hδ_pos, fun x hx hx_pos ↦ ?_⟩
    have hxK : x ∈ K := by
      rw [hK_eq, Metric.mem_closedBall]
      exact ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _)).le
    have hgx_lt : g x < M⁻¹ := by
      have hdist := hδ₁ ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _))
      rwa [Real.dist_eq, hg0, sub_zero, abs_of_pos hx_pos] at hdist
    let t : ℝ := (g x)⁻¹
    have ht_gt_M : M < t := (lt_inv_comm₀ hM_pos hx_pos).mpr hgx_lt
    have ht_pos : 0 < t := hM_pos.trans ht_gt_M
    have htx : t * g x = 1 := inv_mul_cancel₀ hx_pos.ne'
    exact False.elim (hM₀ t ((le_max_left _ _).trans ht_gt_M.le)
      (hS_nonempty_of_mem ht_pos hxK htx))

/-- **Multivariable Real-Analytic Łojasiewicz Gradient Inequality on
`Fin m → ℝ`**: for any function `g : (Fin m → ℝ) → ℝ` real-analytic at `x₀`, there exist an
exponent `θ ∈ Set.Ico (1 / 2 : ℝ) 1`, a constant `C > 0`, and a radius `δ > 0` such that
`|g x - g x₀| ^ θ ≤ C * ‖fderiv ℝ g x‖` for all `x ∈ Metric.ball x₀ δ`. -/
theorem exists_lojasiewicz_gradient_fin {m : ℕ} {g : (Fin m → ℝ) → ℝ} {x₀ : Fin m → ℝ}
    (hg : AnalyticAt ℝ g x₀) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, ∃ C > 0, ∃ δ > 0,
      ∀ x ∈ Metric.ball x₀ δ, |g x - g x₀| ^ θ ≤ C * ‖fderiv ℝ g x‖ := by
  let g₁ : (Fin m → ℝ) → ℝ := fun x ↦ g x - g x₀
  let g₂ : (Fin m → ℝ) → ℝ := fun x ↦ -(g x - g x₀)
  have hg₁ : AnalyticAt ℝ g₁ x₀ := hg.sub analyticAt_const
  have hg₂ : AnalyticAt ℝ g₂ x₀ := hg₁.neg
  obtain ⟨θ₁, hθ₁, C₁, hC₁, δ₁, hδ₁, hbd₁⟩ :=
    exists_lojasiewicz_gradient_fin_pos_of_map_zero hg₁ (sub_self (g x₀))
  obtain ⟨θ₂, hθ₂, C₂, hC₂, δ₂, hδ₂, hbd₂⟩ :=
    exists_lojasiewicz_gradient_fin_pos_of_map_zero hg₂ (by simp [g₂])
  obtain ⟨δ₃, hδ₃, hlt1⟩ := Metric.continuousAt_iff.mp hg.continuousAt 1 one_pos
  let θ : ℝ := max θ₁ θ₂
  have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    ⟨hθ₁.1.trans (le_max_left _ _), max_lt hθ₁.2 hθ₂.2⟩
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := hC₁.trans_le (le_max_left _ _)
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  refine ⟨θ, hθ_mem, C, hC_pos, δ, hδ_pos, fun x hx ↦ ?_⟩
  have hx₁ : x ∈ Metric.ball x₀ δ₁ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
  have hx₂ : x ∈ Metric.ball x₀ δ₂ :=
    Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hx₃ : x ∈ Metric.ball x₀ δ₃ :=
    Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have habs_lt1 : |g x - g x₀| < 1 := by
    simpa only [Real.dist_eq] using hlt1 hx₃
  have hfderiv₁ : ‖fderiv ℝ g₁ x‖ = ‖fderiv ℝ g x‖ := by
    change ‖fderiv ℝ (fun y ↦ g y - g x₀) x‖ = ‖fderiv ℝ g x‖
    rw [fderiv_sub_const]
  have hfderiv₂ : ‖fderiv ℝ g₂ x‖ = ‖fderiv ℝ g x‖ := by
    change ‖fderiv ℝ (-g₁) x‖ = ‖fderiv ℝ g x‖
    rw [fderiv_neg, norm_neg, hfderiv₁]
  rcases lt_trichotomy (g x - g x₀) 0 with hneg | hzero | hpos
  · have hg₂_pos : 0 < g₂ x := neg_pos.mpr hneg
    have habs_eq : |g x - g x₀| = g₂ x := abs_of_neg hneg
    rw [habs_eq]
    have hpow_le : (g₂ x) ^ θ ≤ (g₂ x) ^ θ₂ :=
      Real.rpow_le_rpow_of_exponent_ge hg₂_pos (habs_eq ▸ habs_lt1.le) (le_max_right _ _)
    have h1 := hbd₂ x hx₂ hg₂_pos
    rw [hfderiv₂] at h1
    exact hpow_le.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  · rw [hzero, abs_zero, Real.zero_rpow (by linarith [hθ_mem.1])]
    exact mul_nonneg hC_pos.le (norm_nonneg _)
  · have habs_eq : |g x - g x₀| = g₁ x := abs_of_pos hpos
    rw [habs_eq]
    have hpow_le : (g₁ x) ^ θ ≤ (g₁ x) ^ θ₁ :=
      Real.rpow_le_rpow_of_exponent_ge hpos (habs_eq ▸ habs_lt1.le) (le_max_left _ _)
    have h1 := hbd₁ x hx₁ hpos
    rw [hfderiv₁] at h1
    exact hpow_le.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

/-- **Multivariable Real-Analytic Łojasiewicz Gradient Inequality**: for any real-analytic scalar
function `U : E → ℝ` at `x₀` on a finite-dimensional real normed space `E`, there exist
`θ ∈ Set.Ico (1 / 2 : ℝ) 1`, `C > 0`, and `δ > 0` such that
`|U x - U x₀| ^ θ ≤ C * ‖fderiv ℝ U x‖` for all `x ∈ Metric.ball x₀ δ`. -/
theorem exists_lojasiewicz_gradient_of_analyticAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : E → ℝ} {x₀ : E} (hU : AnalyticAt ℝ U x₀) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, ∃ C > 0, ∃ δ > 0,
      ∀ x ∈ Metric.ball x₀ δ, |U x - U x₀| ^ θ ≤ C * ‖fderiv ℝ U x‖ := by
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv
  let g : (Fin (Module.finrank ℝ E) → ℝ) → ℝ := U ∘ e
  have hg : AnalyticAt ℝ g (e.symm x₀) :=
    hU.comp_of_eq (e.toContinuousLinearMap.analyticAt (e.symm x₀)) (e.apply_symm_apply x₀)
  obtain ⟨θ, hθ, C₀, hC₀, δ₀, hδ₀, hbd⟩ := exists_lojasiewicz_gradient_fin hg
  obtain ⟨r₁, hr₁, hU_an⟩ := hU.exists_ball_analyticOnNhd
  obtain ⟨δ₁, hδ₁, he_ball⟩ :=
    Metric.continuousAt_iff.mp e.symm.continuous.continuousAt δ₀ hδ₀
  let δ : ℝ := min r₁ δ₁
  have hδ_pos : 0 < δ := lt_min hr₁ hδ₁
  let C : ℝ := C₀ * (‖(e : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖ + 1)
  have hC_pos : 0 < C := mul_pos hC₀ (by positivity)
  refine ⟨θ, hθ, C, hC_pos, δ, hδ_pos, fun x hx ↦ ?_⟩
  have hx_r₁ : x ∈ Metric.ball x₀ r₁ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
  have hx_δ₁ : dist x x₀ < δ₁ := (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
  have hex_δ₀ : e.symm x ∈ Metric.ball (e.symm x₀) δ₀ := he_ball hx_δ₁
  have hgx : g (e.symm x) = U x := by simp [g]
  have hgx₀ : g (e.symm x₀) = U x₀ := by simp [g]
  have hderiv : HasFDerivAt g
      ((fderiv ℝ U x).comp (e : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)) (e.symm x) := by
    have hU_diff : HasFDerivAt U (fderiv ℝ U x) (e (e.symm x)) := by
      rw [e.apply_symm_apply]
      exact (hU_an x hx_r₁).differentiableAt.hasFDerivAt
    exact hU_diff.comp (e.symm x) (e : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).hasFDerivAt
  have hnorm_le : ‖fderiv ℝ g (e.symm x)‖ ≤
      ‖fderiv ℝ U x‖ * (‖(e : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖ + 1) := by
    rw [hderiv.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  calc |U x - U x₀| ^ θ
      = |g (e.symm x) - g (e.symm x₀)| ^ θ := by rw [hgx, hgx₀]
    _ ≤ C₀ * ‖fderiv ℝ g (e.symm x)‖ := hbd (e.symm x) hex_δ₀
    _ ≤ C₀ * (‖fderiv ℝ U x‖ * (‖(e : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖ + 1)) :=
        mul_le_mul_of_nonneg_left hnorm_le hC₀.le
    _ = C * ‖fderiv ℝ U x‖ := by dsimp only [C]; ring

/-- **Non-vacuity witness for the multivariable Łojasiewicz gradient inequality.** The quadratic
potential `U : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2` is real-analytic at `0`,
satisfies the explicit global gradient bound
`|U x - U 0| ^ (1 / 2 : ℝ) ≤ 1 * ‖fderiv ℝ U x‖` for all `x : Fin 2 → ℝ`, and instantiates
`Real.exists_lojasiewicz_gradient_fin` at `0`. -/
theorem exists_lojasiewicz_gradient_normSq_witness :
    let U : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2
    AnalyticAt ℝ U 0 ∧
      (∀ x : Fin 2 → ℝ, |U x - U 0| ^ (1 / 2 : ℝ) ≤ 1 * ‖fderiv ℝ U x‖) ∧
      ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, ∃ C > 0, ∃ δ > 0,
        ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) δ, |U x - U 0| ^ θ ≤ C * ‖fderiv ℝ U x‖ := by
  intro U
  have hproj : ∀ i : Fin 2, AnalyticAt ℝ (fun x : Fin 2 → ℝ ↦ x i) 0 := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).analyticAt 0
  have hU_an : AnalyticAt ℝ U 0 := ((hproj 0).pow 2).add ((hproj 1).pow 2)
  have hexplicit : ∀ x : Fin 2 → ℝ, |U x - U 0| ^ (1 / 2 : ℝ) ≤ 1 * ‖fderiv ℝ U x‖ := by
    intro x
    let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hfd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2) ((2 * x 0) • p₀) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 0) (x 0) := by
        simpa using hasDerivAt_pow 2 (x 0)
      exact hsq.comp_hasFDerivAt x p₀.hasFDerivAt
    have hfd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 1) ^ 2) ((2 * x 1) • p₁) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 1) (x 1) := by
        simpa using hasDerivAt_pow 2 (x 1)
      exact hsq.comp_hasFDerivAt x p₁.hasFDerivAt
    have hfd : fderiv ℝ U x = (2 * x 0) • p₀ + (2 * x 1) • p₁ := (hfd0.add hfd1).fderiv
    have hnorm_single : ∀ i : Fin 2, ‖(Pi.single i (1 : ℝ) : Fin 2 → ℝ)‖ ≤ 1 := fun i ↦ by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hbd0 : 2 * |x 0| ≤ ‖fderiv ℝ U x‖ := by
      have heval : fderiv ℝ U x (Pi.single 0 1) = 2 * x 0 := by
        rw [hfd]
        simp [p₀, p₁]
      have hle := (fderiv ℝ U x).le_opNorm (Pi.single 0 (1 : ℝ))
      rw [heval, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hle
      exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) (hnorm_single 0))
    have hbd1 : 2 * |x 1| ≤ ‖fderiv ℝ U x‖ := by
      have heval : fderiv ℝ U x (Pi.single 1 1) = 2 * x 1 := by
        rw [hfd]
        simp [p₀, p₁]
      have hle := (fderiv ℝ U x).le_opNorm (Pi.single 1 (1 : ℝ))
      rw [heval, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hle
      exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) (hnorm_single 1))
    have hsq_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ ‖fderiv ℝ U x‖ ^ 2 := by
      have h0sq : 4 * (x 0) ^ 2 ≤ ‖fderiv ℝ U x‖ ^ 2 := by
        have h := mul_self_le_mul_self (by positivity) hbd0
        have heq : (2 * |x 0|) * (2 * |x 0|) = 4 * (x 0) ^ 2 := by
          nlinarith [sq_abs (x 0)]
        linarith
      have h1sq : 4 * (x 1) ^ 2 ≤ ‖fderiv ℝ U x‖ ^ 2 := by
        have h := mul_self_le_mul_self (by positivity) hbd1
        have heq : (2 * |x 1|) * (2 * |x 1|) = 4 * (x 1) ^ 2 := by
          nlinarith [sq_abs (x 1)]
        linarith
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hU0 : U 0 = 0 := by simp [U]
    have hUx_nonneg : 0 ≤ U x := by dsimp only [U]; positivity
    rw [hU0, sub_zero, abs_of_nonneg hUx_nonneg, one_mul, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq_le⟩
  exact ⟨hU_an, hexplicit, exists_lojasiewicz_gradient_fin hU_an⟩

/-- **Sharpness counterexample for the multivariable Łojasiewicz gradient inequality.**
Cauchy's flat smooth function `Real.cauchyFlatExp` fails the Łojasiewicz gradient inequality
at `0` for every exponent `θ ∈ Set.Ico (1 / 2 : ℝ) 1`, constant `C > 0`, and radius `δ > 0`. -/
theorem not_exists_lojasiewicz_gradient_cauchyFlatExp_zero :
    ¬ ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, ∃ C > 0, ∃ δ > 0,
      ∀ x ∈ Metric.ball (0 : ℝ) δ,
        |Real.cauchyFlatExp x - Real.cauchyFlatExp 0| ^ θ ≤
          C * ‖fderiv ℝ Real.cauchyFlatExp x‖ := by
  rintro ⟨θ, hθ, C, hC, δ, hδ, hbd⟩
  have hθ01 : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  obtain ⟨x, hx, hlt⟩ := Real.exists_mem_Ioo_mul_abs_deriv_cauchyFlatExp_lt hθ01 hC hδ
  have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2
  have hnorm_eq : ‖fderiv ℝ Real.cauchyFlatExp x‖ = |deriv Real.cauchyFlatExp x| := by
    have hfd := (Real.differentiable_cauchyFlatExp x).hasDerivAt.hasFDerivAt.fderiv
    rw [hfd, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
  have hle := hbd x hx_ball
  rw [hnorm_eq] at hle
  exact hlt.not_ge hle

end Real

end
