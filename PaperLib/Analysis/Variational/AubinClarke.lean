/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.Topology.Semicontinuity.Sequences

/-!
# Weak-$^*$ Clarke Subdifferentials, Weak-Compact Semicontinuity, and Aubin–Clarke Functionals

Foundational nonsmooth variational tools on normed spaces and Bochner $L^2$ spaces:
global `LocallyLipschitz` calculus and weak-$^*$ compactness/upper hemicontinuity of
`TauCeti.clarkeSubdiff`, sequential weak upper semicontinuity on weakly compact sets,
and the Aubin–Clarke integral generalized-derivative inequality on `Lp E 2 μ`.

## Main declarations

* `VariationalAnalysis.clarkeDirDeriv_smul_pos_of_locallyLipschitz`,
  `VariationalAnalysis.clarkeDirDeriv_add_le_of_locallyLipschitz`,
  `VariationalAnalysis.upperSemicontinuous_clarkeDirDeriv_of_locallyLipschitz`,
  `VariationalAnalysis.abs_clarkeDirDeriv_le_of_nhds_lipschitzOnWith`,
  `VariationalAnalysis.norm_le_of_mem_clarkeSubdiff_of_nhds_lipschitzOnWith`,
  `VariationalAnalysis.isClosed_preimage_toStrongDual_tauCetiClarkeSubdiff`,
  `VariationalAnalysis.isCompact_toWeakDual_clarkeSubdiff_of_locallyLipschitz`,
  `VariationalAnalysis.isGreatest_eval_clarkeSubdiff_of_locallyLipschitz`,
  `VariationalAnalysis.isClosed_graph_toWeakDual_clarkeSubdiff`,
  `VariationalAnalysis.mem_clarkeSubdiff_of_tendsto_weakDual`,
  `VariationalAnalysis.eventually_toWeakDual_clarkeSubdiff_subset_of_isOpen`,
  `VariationalAnalysis.upperSemicontinuousOn_toWeakSpace_iff_seq`,
  `VariationalAnalysis.clarkeIntegralFunctional`,
  `VariationalAnalysis.clarkeIntegralFunctional_def`,
  `VariationalAnalysis.integrable_clarkeIntegral_apply`,
  `VariationalAnalysis.abs_clarkeIntegralFunctional_sub_le`,
  `VariationalAnalysis.lipschitzWith_clarkeIntegralFunctional`,
  `VariationalAnalysis.locallyLipschitz_clarkeIntegralFunctional`,
  `VariationalAnalysis.integrable_clarkeDirDeriv_comp_lp`,
  `VariationalAnalysis.clarkeDirDeriv_clarkeIntegralFunctional_le`,
  `VariationalAnalysis.clarkeDirDeriv_clarkeIntegralFunctional_le_of_le_mul`,
  `VariationalAnalysis.clarkeDirDeriv_clarkeIntegralFunctional_abs_Icc_zero_one`.

## References

* Yunru Bai, Nicușor Costea, Shengda Zeng, *Existence results for variational-hemivariational
  inequality systems with nonlinear couplings*, arXiv:2207.07076 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace VariationalAnalysis

open TauCeti

private lemma inf_comap_nhds_neBot_of_clusterPt_map {α β : Type*} [TopologicalSpace β]
    {f : Filter α} {g : α → β} {b : β} (h : ClusterPt b (Filter.map g f)) :
    (f ⊓ Filter.comap g (𝓝 b)).NeBot := by
  rw [Filter.inf_neBot_iff]
  rintro V hV W ⟨U, hU, hUW⟩
  obtain ⟨_, hUb, z, hzV, rfl⟩ := Filter.inf_neBot_iff.mp h hU (Filter.image_mem_map hV)
  exact ⟨z, hzV, hUW hUb⟩

/-! ### Global `LocallyLipschitz` calculus and weak-$^*$ topology of `clarkeSubdiff` -/

section WeakStarClarke

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Positive homogeneity of `TauCeti.clarkeDirDeriv` for locally Lipschitz `Φ` and `0 < c`. -/
theorem clarkeDirDeriv_smul_pos_of_locallyLipschitz {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ)
    (x u : X) {c : ℝ} (hc : 0 < c) :
    clarkeDirDeriv Φ x (c • u) = c * clarkeDirDeriv Φ x u :=
  clarkeDirDeriv_smul_of_pos isOpen_univ (locallyLipschitzOn_univ.mpr hΦ) (mem_univ x) u hc

/-- Directional subadditivity of `TauCeti.clarkeDirDeriv` for locally Lipschitz `Φ : X → ℝ`. -/
theorem clarkeDirDeriv_add_le_of_locallyLipschitz {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ)
    (x u v : X) :
    clarkeDirDeriv Φ x (u + v) ≤ clarkeDirDeriv Φ x u + clarkeDirDeriv Φ x v :=
  clarkeDirDeriv_add_le isOpen_univ (locallyLipschitzOn_univ.mpr hΦ) (mem_univ x) u v

/-- Global joint upper semicontinuity of `(x, u) ↦ clarkeDirDeriv Φ x u` when `Φ` is locally
Lipschitz. -/
theorem upperSemicontinuous_clarkeDirDeriv_of_locallyLipschitz {Φ : X → ℝ}
    (hΦ : LocallyLipschitz Φ) :
    UpperSemicontinuous (fun p : X × X ↦ clarkeDirDeriv Φ p.1 p.2) :=
  fun p ↦ upperSemicontinuousAt_clarkeDirDeriv isOpen_univ (locallyLipschitzOn_univ.mpr hΦ)
    (mem_univ p.1) p.2

/-- Quantitative Lipschitz bound `|clarkeDirDeriv Φ x u| ≤ K * ‖u‖` from a neighborhood Lipschitz
bound at `x`. -/
theorem abs_clarkeDirDeriv_le_of_nhds_lipschitzOnWith {Φ : X → ℝ} {x : X} {K : ℝ≥0}
    (hK : ∃ U ∈ 𝓝 x, LipschitzOnWith K Φ U) (u : X) :
    |clarkeDirDeriv Φ x u| ≤ (K : ℝ) * ‖u‖ :=
  let ⟨_, hU, hlip⟩ := hK; abs_clarkeDirDeriv_le_of_lipschitzOnWith hU hlip u

/-- Dual norm bound `‖ζ‖ ≤ K` for `ζ ∈ clarkeSubdiff Φ x` from a neighborhood Lipschitz bound. -/
theorem norm_le_of_mem_clarkeSubdiff_of_nhds_lipschitzOnWith {Φ : X → ℝ} {x : X} {K : ℝ≥0}
    (hK : ∃ U ∈ 𝓝 x, LipschitzOnWith K Φ U) {ζ : X →L[ℝ] ℝ} (hζ : ζ ∈ clarkeSubdiff Φ x) :
    ‖ζ‖ ≤ (K : ℝ) :=
  let ⟨_, hU, hlip⟩ := hK; norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith hU hlip hζ

/-- At every `x : X`, `WeakDual.toStrongDual ⁻¹' clarkeSubdiff Φ x` is weak-$^*$ closed. -/
theorem isClosed_preimage_toStrongDual_tauCetiClarkeSubdiff (Φ : X → ℝ) (x : X) :
    IsClosed (WeakDual.toStrongDual ⁻¹' clarkeSubdiff Φ x) := by
  rw [show WeakDual.toStrongDual ⁻¹' clarkeSubdiff Φ x =
    ⋂ u : X, {w : WeakDual ℝ X | w u ≤ clarkeDirDeriv Φ x u} by ext; simp]
  exact isClosed_iInter fun u ↦
    isClosed_le (WeakDual.continuous_eval continuous_id u) continuous_const

/-- Weak-$^*$ compactness of `StrongDual.toWeakDual '' clarkeSubdiff Φ x` when `Φ` is locally
Lipschitz. -/
theorem isCompact_toWeakDual_clarkeSubdiff_of_locallyLipschitz {Φ : X → ℝ}
    (hΦ : LocallyLipschitz Φ) (x : X) :
    IsCompact (StrongDual.toWeakDual '' clarkeSubdiff Φ x) := by
  obtain ⟨K, U, hU, hlip⟩ := hΦ x
  rw [show StrongDual.toWeakDual '' clarkeSubdiff Φ x =
    WeakDual.toStrongDual ⁻¹' clarkeSubdiff Φ x from Set.ext fun w ↦
      ⟨fun ⟨_, hζ, hw⟩ ↦ hw ▸ hζ, fun hw ↦ ⟨w.toStrongDual, hw, w.toWeakDual_toStrongDual⟩⟩]
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) K).of_isClosed_subset
    (isClosed_preimage_toStrongDual_tauCetiClarkeSubdiff Φ x) fun w hw ↦ ?_
  rw [mem_preimage, mem_closedBall_zero_iff]
  exact norm_le_of_mem_clarkeSubdiff_of_nhds_lipschitzOnWith ⟨U, hU, hlip⟩
    (ζ := w.toStrongDual) hw

/-- Support-function maximum attainment of `clarkeDirDeriv Φ x u` over `clarkeSubdiff Φ x` when
`Φ` is locally Lipschitz. -/
theorem isGreatest_eval_clarkeSubdiff_of_locallyLipschitz {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ)
    (x u : X) :
    IsGreatest ((fun ζ : X →L[ℝ] ℝ ↦ ζ u) '' clarkeSubdiff Φ x) (clarkeDirDeriv Φ x u) :=
  isGreatest_eval_clarkeSubdiff isOpen_univ (locallyLipschitzOn_univ.mpr hΦ) (mem_univ x) u

/-- Closedness of the graph `{(x, w) : X × WeakDual ℝ X | w.toStrongDual ∈ clarkeSubdiff Φ x}`
when `Φ` is locally Lipschitz. -/
theorem isClosed_graph_toWeakDual_clarkeSubdiff {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ) :
    IsClosed {p : X × WeakDual ℝ X | p.2.toStrongDual ∈ clarkeSubdiff Φ p.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  rintro ⟨x₀, w₀⟩ hnot
  simp only [mem_compl_iff, mem_ofPred_eq, mem_clarkeSubdiff_iff, not_forall, not_le] at hnot
  obtain ⟨u, hu⟩ := hnot; rw [WeakDual.toStrongDual_apply] at hu
  let m : ℝ := (clarkeDirDeriv Φ x₀ u + w₀ u) / 2
  have hx_ev : ∀ᶠ y : X in 𝓝 x₀, clarkeDirDeriv Φ y u < m :=
    (by fun_prop : ContinuousAt (fun y : X ↦ (y, u)) x₀).tendsto.eventually
      (eventually_clarkeDirDeriv_lt isOpen_univ (locallyLipschitzOn_univ.mpr hΦ) (mem_univ x₀)
        (by dsimp [m]; linarith))
  have hw_ev : ∀ᶠ w : WeakDual ℝ X in 𝓝 w₀, m < w u :=
    (isOpen_lt continuous_const (WeakDual.continuous_eval continuous_id u)).mem_nhds
      (by dsimp [m]; linarith)
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hx_ev hw_ev] with p ⟨hp₁, hp₂⟩ hp_mem
  exact (hp₁.trans hp₂).not_ge (hp_mem u)

/-- Weak-$^*$ closed-graph net stability for `TauCeti.clarkeSubdiff` along a nontrivial filter. -/
theorem mem_clarkeSubdiff_of_tendsto_weakDual {ι : Type*} {l : Filter ι} [l.NeBot] {Φ : X → ℝ}
    (hΦ : LocallyLipschitz Φ) {x_α : ι → X} {x : X} (hx : Tendsto x_α l (𝓝 x))
    {ζ_α : ι → X →L[ℝ] ℝ} {ζ : X →L[ℝ] ℝ}
    (hζ : Tendsto (fun i ↦ StrongDual.toWeakDual (ζ_α i)) l (𝓝 (StrongDual.toWeakDual ζ)))
    (hmem : ∀ᶠ i in l, ζ_α i ∈ clarkeSubdiff Φ (x_α i)) :
    ζ ∈ clarkeSubdiff Φ x :=
  (isClosed_graph_toWeakDual_clarkeSubdiff hΦ).mem_of_tendsto (hx.prodMk_nhds hζ) hmem

/-- Norm-to-weak-$^*$ upper hemicontinuity of `TauCeti.clarkeSubdiff` for locally Lipschitz `Φ`. -/
theorem eventually_toWeakDual_clarkeSubdiff_subset_of_isOpen {Φ : X → ℝ}
    (hΦ : LocallyLipschitz Φ) {x : X} {W : Set (WeakDual ℝ X)} (hW : IsOpen W)
    (hxW : StrongDual.toWeakDual '' clarkeSubdiff Φ x ⊆ W) :
    ∀ᶠ z in 𝓝 x, StrongDual.toWeakDual '' clarkeSubdiff Φ z ⊆ W := by
  classical
  obtain ⟨K, r, hr, -, hlip⟩ := exists_lipschitzOnWith_ball_of_locallyLipschitzOn
    isOpen_univ (locallyLipschitzOn_univ.mpr hΦ) (mem_univ x)
  by_contra hnot
  let S : Set X := {z | z ∈ ball x r ∧ ¬ StrongDual.toWeakDual '' clarkeSubdiff Φ z ⊆ W}
  have hl_ne : (𝓝 x ⊓ 𝓟 S).NeBot := Filter.frequently_iff_neBot.mp <|
    ((Filter.not_eventually.mp hnot).and_eventually (ball_mem_nhds x hr)).mono
      fun _ ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩
  have hex : ∀ z ∈ S, ∃ ζ ∈ clarkeSubdiff Φ z, StrongDual.toWeakDual ζ ∉ W := fun z hz ↦
    let ⟨_, ⟨ζ, hζ, rfl⟩, hwW⟩ := Set.not_subset.mp hz.2; ⟨ζ, hζ, hwW⟩
  let ζS : X → X →L[ℝ] ℝ := fun z ↦ if hz : z ∈ S then (hex z hz).choose else 0
  have hBstar_cpt : IsCompact (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) K \ W) :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) K).inter_right hW.isClosed_compl
  have hmap_le : Filter.map (fun z ↦ StrongDual.toWeakDual (ζS z)) (𝓝 x ⊓ 𝓟 S) ≤
      𝓟 (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) K \ W) := by
    rw [Filter.map_le_iff_le_comap, Filter.comap_principal, Filter.le_principal_iff]
    refine Filter.mem_inf_of_right fun z hz ↦ ?_
    have hζ_spec := (hex z hz).choose_spec
    have hnorm : ‖ζS z‖ ≤ K := by
      dsimp only [ζS]; rw [dite_eq_left_of_eq_true (eq_true hz)]
      exact norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith (isOpen_ball.mem_nhds hz.1)
        hlip hζ_spec.1
    refine ⟨by simpa [mem_closedBall_zero_iff] using hnorm, ?_⟩
    dsimp only [ζS]; rw [dite_eq_left_of_eq_true (eq_true hz)]; exact hζ_spec.2
  obtain ⟨w₀, hw₀_mem, hcl⟩ := hBstar_cpt hmap_le
  let l' : Filter X := (𝓝 x ⊓ 𝓟 S) ⊓ Filter.comap (fun z ↦ StrongDual.toWeakDual (ζS z)) (𝓝 w₀)
  have hl'_ne : l'.NeBot := inf_comap_nhds_neBot_of_clusterPt_map hcl
  have hw₀_sub : w₀.toStrongDual ∈ clarkeSubdiff Φ x :=
    mem_clarkeSubdiff_of_tendsto_weakDual (l := l') hΦ
      (tendsto_id.mono_left (inf_le_left.trans inf_le_left))
      (by simpa using tendsto_comap.mono_left inf_le_right)
      (Filter.mem_inf_of_left <| Filter.mem_inf_of_right fun z hz ↦ by
        change ζS z ∈ clarkeSubdiff Φ z; dsimp only [ζS]
        rw [dite_eq_left_of_eq_true (eq_true hz)]; exact (hex z hz).choose_spec.1)
  exact hw₀_mem.2 (hxW ⟨w₀.toStrongDual, hw₀_sub, w₀.toWeakDual_toStrongDual⟩)

end WeakStarClarke

/-! ### Weak-compact sequential-to-topological upper semicontinuity -/

section WeakCompactSemicontinuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On a weakly compact subset `K ⊆ X`, topological weak upper semicontinuity of `f : X → ℝ` is
equivalent to sequential weak upper semicontinuity. -/
theorem upperSemicontinuousOn_toWeakSpace_iff_seq {K : Set X}
    (hK : IsCompact (toWeakSpace ℝ X '' K)) (f : X → ℝ) :
    UpperSemicontinuousOn (fun w : WeakSpace ℝ X ↦ f ((toWeakSpace ℝ X).symm w))
        (toWeakSpace ℝ X '' K) ↔
      ∀ (u : ℕ → X) (a : X), a ∈ K → (∀ n, u n ∈ K) →
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X a)) →
        Filter.limsup (fun n ↦ (f (u n) : EReal)) atTop ≤ (f a : EReal) := by
  have hneg_anti : Antitone (@Neg.neg ℝ _) := fun _ _ h ↦ neg_le_neg h
  have hiff : UpperSemicontinuousOn (fun w : WeakSpace ℝ X ↦ f ((toWeakSpace ℝ X).symm w))
      (toWeakSpace ℝ X '' K) ↔
      LowerSemicontinuousOn (fun w : WeakSpace ℝ X ↦ (-f) ((toWeakSpace ℝ X).symm w))
        (toWeakSpace ℝ X '' K) :=
    ⟨fun h ↦ continuous_neg.comp_upperSemicontinuousOn_antitone h hneg_anti, fun h ↦ by
      simpa only [Function.comp_def, neg_neg, Pi.neg_apply] using
        continuous_neg.comp_lowerSemicontinuousOn_antitone h hneg_anti⟩
  rw [hiff, TauCeti.lowerSemicontinuousOn_weakSpace_iff_seqLowerSemicontinuousOn hK,
    TauCeti.seqLowerSemicontinuousOn_real_iff_le_liminf_ereal]
  have hseq_iff : (∀ w ∈ toWeakSpace ℝ X '' K, ∀ ⦃v : ℕ → WeakSpace ℝ X⦄,
      (∀ n, v n ∈ toWeakSpace ℝ X '' K) → Tendsto v atTop (𝓝 w) →
      (((-f) ((toWeakSpace ℝ X).symm w) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ (((-f) ((toWeakSpace ℝ X).symm (v n)) : ℝ) : EReal)) atTop) ↔
      ∀ (u : ℕ → X) (a : X), a ∈ K → (∀ n, u n ∈ K) →
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X a)) →
        ((-f a : ℝ) : EReal) ≤ Filter.liminf (fun n ↦ ((-f (u n) : ℝ) : EReal)) atTop := by
    constructor
    · intro h u a ha hu hlim
      simpa only [LinearEquiv.symm_apply_apply, Pi.neg_apply] using
        h _ (mem_image_of_mem _ ha) (fun n ↦ mem_image_of_mem _ (hu n)) hlim
    · rintro h _ ⟨a, ha, rfl⟩ v hv hlim
      let u : ℕ → X := fun n ↦ (toWeakSpace ℝ X).symm (v n)
      have hu : ∀ n, u n ∈ K := fun n ↦ by
        obtain ⟨x, hx, hwx⟩ := hv n; simpa [u, ← hwx] using hx
      have hlim' : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X a)) := by
        simpa only [u, LinearEquiv.apply_symm_apply] using hlim
      simpa only [u, LinearEquiv.symm_apply_apply, Pi.neg_apply] using h u a ha hu hlim'
  rw [hseq_iff]
  refine forall_congr' fun u ↦ forall_congr' fun a ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  simp only [EReal.coe_neg]
  refine ⟨fun hle ↦ le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_,
    fun hle ↦ le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_⟩
  · have hev := Filter.eventually_lt_of_lt_liminf
      ((EReal.neg_lt_neg_iff.mpr hc).trans_le hle) (by isBoundedDefault)
    exact Filter.limsup_le_of_le (by isBoundedDefault)
      (hev.mono fun _ hn ↦ (EReal.neg_lt_neg_iff.mp hn).le)
  · have hnb : (f a : EReal) < -b := by simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr hb
    have hev := Filter.eventually_lt_of_limsup_lt (hle.trans_lt hnb) (by isBoundedDefault)
    refine Filter.le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ hn ↦ ?_)
    exact (by simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr hn : b < _).le

end WeakCompactSemicontinuity

/-! ### Aubin–Clarke integral generalized-derivative inequality on `Lp E 2 μ` -/

section AubinClarkeIntegral

variable {α : Type*} [MeasurableSpace α]

section GeneralNormedFiber

variable {E : Type*} [NormedAddCommGroup E]

/-- The integral functional `J(y) = ∫ x, j x (y x) ∂μ` on `Lp E 2 μ`. -/
def clarkeIntegralFunctional (μ : Measure α) (j : α → E → ℝ) (y : Lp E 2 μ) : ℝ :=
  ∫ x, j x (y x) ∂μ

/-- Definitional formula for `VariationalAnalysis.clarkeIntegralFunctional`. -/
theorem clarkeIntegralFunctional_def (μ : Measure α) (j : α → E → ℝ) (y : Lp E 2 μ) :
    clarkeIntegralFunctional μ j y = ∫ x, j x (y x) ∂μ := rfl

/-- Pointwise upgrade of `|j x t₁ - j x t₂| ≤ p x * ‖t₁ - t₂‖` to `|p x| * ‖t₁ - t₂‖`. -/
theorem ae_abs_sub_le_abs_mul_of_le_mul {μ : Measure α} {j : α → E → ℝ} {p : α → ℝ}
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ p x * ‖t₁ - t₂‖) :
    ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖ :=
  hj_lip.mono fun x hx t₁ t₂ ↦
    (hx t₁ t₂).trans (mul_le_mul_of_nonneg_right (le_abs_self (p x)) (norm_nonneg _))

private lemma lipschitzWith_toNNReal_of_abs_sub_le {Φ : E → ℝ} {c : ℝ}
    (h : ∀ t₁ t₂ : E, |Φ t₁ - Φ t₂| ≤ |c| * ‖t₁ - t₂‖) :
    LipschitzWith (Real.toNNReal |c|) Φ :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg _)]; exact h t₁ t₂

private lemma aestronglyMeasurable_caratheodory_lip {μ : Measure α} {j : α → E → ℝ} {p : α → ℝ}
    (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t))
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖)
    {u : α → E} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ j x (u x)) μ :=
  hu.apply_of_forall_of_continuousAt (fun t ↦ (hj_meas t).aestronglyMeasurable) <|
    hj_lip.mono fun _ hx ↦ (lipschitzWith_toNNReal_of_abs_sub_le hx).continuous.continuousAt

variable [NormedSpace ℝ E]

private lemma integrable_abs_mul_norm_lp {μ : Measure α} (p : Lp ℝ 2 μ) (z : Lp E 2 μ) :
    Integrable (fun x ↦ |p x| * ‖z x‖) μ := by
  refine ((L1.integrable_coeFn (p • z : Lp E 1 μ)).norm).congr ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 1) p z] with x hx
  rw [hx]; change ‖p x • z x‖ = |p x| * ‖z x‖; rw [norm_smul, Real.norm_eq_abs]

private lemma integral_abs_mul_norm_lp_le {μ : Measure α} (p : Lp ℝ 2 μ) (z : Lp E 2 μ) :
    ∫ x, |p x| * ‖z x‖ ∂μ ≤ ‖p‖ * ‖z‖ := by
  refine (?_ : ∫ x, |p x| * ‖z x‖ ∂μ = ‖(p • z : Lp E 1 μ)‖).trans_le (Lp.norm_smul_le p z)
  rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 1) p z] with x hx
  rw [hx]; change |p x| * ‖z x‖ = ‖p x • z x‖; rw [norm_smul, Real.norm_eq_abs]

/-- Integrability of `x ↦ j x (y x)` for every `y : Lp E 2 μ` under Carathéodory measurability,
`L¹` integrability at `0`, and `L²` Lipschitz growth. -/
theorem integrable_clarkeIntegral_apply {μ : Measure α} {j : α → E → ℝ} {p : Lp ℝ 2 μ}
    (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t))
    (hj_zero : Integrable (fun x ↦ j x 0) μ)
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖)
    (y : Lp E 2 μ) :
    Integrable (fun x ↦ j x (y x)) μ := by
  refine ((integrable_abs_mul_norm_lp p y).add hj_zero.norm).mono'
    (aestronglyMeasurable_caratheodory_lip hj_meas hj_lip (Lp.aestronglyMeasurable y)) ?_
  filter_upwards [hj_lip] with x hx
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hsub := hx (y x) 0; rw [sub_zero] at hsub
  linarith [abs_sub_abs_le_abs_sub (j x (y x)) (j x 0)]

/-- Global `‖p‖`-Lipschitz difference bound for `VariationalAnalysis.clarkeIntegralFunctional` on
`Lp E 2 μ`. -/
theorem abs_clarkeIntegralFunctional_sub_le {μ : Measure α} {j : α → E → ℝ} {p : Lp ℝ 2 μ}
    (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t))
    (hj_zero : Integrable (fun x ↦ j x 0) μ)
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖)
    (y₁ y₂ : Lp E 2 μ) :
    |clarkeIntegralFunctional μ j y₁ - clarkeIntegralFunctional μ j y₂| ≤ ‖p‖ * ‖y₁ - y₂‖ := by
  rw [clarkeIntegralFunctional_def, clarkeIntegralFunctional_def,
    ← integral_sub (integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip y₁)
      (integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip y₂)]
  refine abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_abs_mul_norm_lp p (y₁ - y₂)) ?_).trans
      (integral_abs_mul_norm_lp_le p (y₁ - y₂))
  filter_upwards [hj_lip, Lp.coeFn_sub y₁ y₂] with x hx hsub
  rw [hsub, Pi.sub_apply]; exact hx (y₁ x) (y₂ x)

/-- `VariationalAnalysis.clarkeIntegralFunctional μ j` is globally `‖p‖₊`-Lipschitz on
`Lp E 2 μ`. -/
theorem lipschitzWith_clarkeIntegralFunctional {μ : Measure α} {j : α → E → ℝ} {p : Lp ℝ 2 μ}
    (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t))
    (hj_zero : Integrable (fun x ↦ j x 0) μ)
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖) :
    LipschitzWith ‖p‖₊ (clarkeIntegralFunctional μ j) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using
      abs_clarkeIntegralFunctional_sub_le hj_meas hj_zero hj_lip y₁ y₂

/-- `VariationalAnalysis.clarkeIntegralFunctional μ j` is globally locally Lipschitz on
`Lp E 2 μ`. -/
theorem locallyLipschitz_clarkeIntegralFunctional {μ : Measure α} {j : α → E → ℝ} {p : Lp ℝ 2 μ}
    (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t))
    (hj_zero : Integrable (fun x ↦ j x 0) μ)
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖) :
    LocallyLipschitz (clarkeIntegralFunctional μ j) :=
  (lipschitzWith_clarkeIntegralFunctional hj_meas hj_zero hj_lip).locallyLipschitz

private lemma ae_clarkeIntegral_diff_le {μ : Measure α} {j : α → E → ℝ} {p : Lp ℝ 2 μ}
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖)
    (w z : Lp E 2 μ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂μ, j x ((w + t • z) x) - j x (w x) ≤ t * (|p x| * ‖z x‖) := by
  filter_upwards [hj_lip, Lp.coeFn_add w (t • z), Lp.coeFn_smul t z] with x hx hadd hsmul
  calc j x ((w + t • z) x) - j x (w x)
      ≤ |p x| * ‖(w + t • z) x - w x‖ := (le_abs_self _).trans (hx _ _)
    _ = t * (|p x| * ‖z x‖) := by
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg ht.le]; ring

end GeneralNormedFiber

section SeparableFiber

variable {E : Type*} [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E]

private def clarkeDenseIdx (n : ℕ) : Type _ :=
  {q : ℕ × ℚ // ‖TopologicalSpace.denseSeq E q.1‖ < 1 / ((n : ℝ) + 1) ∧
    0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1 / ((n : ℝ) + 1)}

private instance countable_clarkeDenseIdx (n : ℕ) : Countable (clarkeDenseIdx (E := E) n) :=
  Subtype.countable

private lemma nonempty_clarkeDenseIdx (n : ℕ) : Nonempty (clarkeDenseIdx (E := E) n) := by
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp
    (TopologicalSpace.denseRange_denseSeq E (0 : E)) (1 / ((n : ℝ) + 1)) hr
  obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn hr
  exact ⟨⟨(k, q), by simpa [dist_zero_left] using hk, hq₀, hq₁⟩⟩

variable [NormedSpace ℝ E]

private lemma clarkeDirDeriv_eq_iInf_iSup_dense {Φ : E → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K Φ) (y₀ z₀ : E) :
    clarkeDirDeriv Φ y₀ z₀ =
      ⨅ n : ℕ, ⨆ idx : clarkeDenseIdx (E := E) n,
        (Φ (y₀ + TopologicalSpace.denseSeq E idx.val.1 + (idx.val.2 : ℝ) • z₀) -
          Φ (y₀ + TopologicalSpace.denseSeq E idx.val.1)) / (idx.val.2 : ℝ) := by
  set d := TopologicalSpace.denseSeq E
  let Q : ∀ n : ℕ, clarkeDenseIdx (E := E) n → ℝ := fun n idx ↦
    (Φ (y₀ + d idx.val.1 + (idx.val.2 : ℝ) • z₀) - Φ (y₀ + d idx.val.1)) / (idx.val.2 : ℝ)
  let S : ℕ → ℝ := fun n ↦ ⨆ idx : clarkeDenseIdx (E := E) n, Q n idx
  have hQ_abs : ∀ (n : ℕ) (idx : clarkeDenseIdx (E := E) n), |Q n idx| ≤ (K : ℝ) * ‖z₀‖ := by
    intro n idx
    have ht : 0 < (idx.val.2 : ℝ) := idx.property.2.1
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    have hdist := hlip.dist_le_mul (y₀ + d idx.val.1 + (idx.val.2 : ℝ) • z₀) (y₀ + d idx.val.1)
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le] at hdist
    linarith
  have hQ_bddAbove : ∀ n : ℕ, BddAbove (range (Q n)) :=
    fun n ↦ ⟨(K : ℝ) * ‖z₀‖, by rintro _ ⟨idx, rfl⟩; exact (abs_le.mp (hQ_abs n idx)).2⟩
  have hS_bddBelow : BddBelow (range S) := ⟨-((K : ℝ) * ‖z₀‖), by
    rintro _ ⟨n, rfl⟩; obtain ⟨idx₀⟩ := nonempty_clarkeDenseIdx (E := E) n
    exact (abs_le.mp (hQ_abs n idx₀)).1.trans (le_ciSup (hQ_bddAbove n) idx₀)⟩
  refine le_antisymm (le_ciInf fun n ↦ ?_) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine Filter.limsup_le_of_le (isCoboundedUnder_le_clarkeDirDeriv isOpen_univ
      hlip.locallyLipschitz.locallyLipschitzOn (mem_univ y₀) z₀) ?_
    filter_upwards [prod_mem_prod (ball_mem_nhds y₀ hr) (Ioo_mem_nhdsGT hr)] with ⟨w, t⟩ ⟨hw, ht⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let G : E × ℝ → ℝ := fun p ↦ (Φ (y₀ + p.1 + p.2 • z₀) - Φ (y₀ + p.1)) / p.2
    have hG_cont : ContinuousAt G (w - y₀, t) :=
      ((hlip.continuous.continuousAt.comp (by fun_prop)).sub
        (hlip.continuous.continuousAt.comp (by fun_prop))).div continuous_snd.continuousAt ht.1.ne'
    have hd_dense : DenseRange (fun p : ℕ × ℚ ↦ (d p.1, (p.2 : ℝ))) :=
      (TopologicalSpace.denseRange_denseSeq E).prodMap Rat.denseRange_cast
    have hopen_mem : (ball (0 : E) (1 / ((n : ℝ) + 1)) ×ˢ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) ∩
        {p : E × ℝ | G (w - y₀, t) - ε < G p} ∈ 𝓝 (w - y₀, t) := by
      refine Filter.inter_mem ?_ (hG_cont.eventually (lt_mem_nhds (by linarith)))
      rw [nhds_prod_eq]
      exact prod_mem_prod (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hw))
        (isOpen_Ioo.mem_nhds ht)
    obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, hkq_ball, hkq_gt⟩ := hd_dense.inter_nhds_nonempty hopen_mem
    let idx : clarkeDenseIdx (E := E) n :=
      ⟨(k, q), by simpa using hkq_ball.1, hkq_ball.2.1, hkq_ball.2.2⟩
    have hQ_le_sn : Q n idx ≤ S n := le_ciSup (hQ_bddAbove n) idx
    have hGw : G (w - y₀, t) = (Φ (w + t • z₀) - Φ w) / t := by dsimp [G]; rw [add_sub_cancel]
    change G (w - y₀, t) - ε < Q n idx at hkq_gt
    rw [hGw] at hkq_gt; linarith
  · have hev := Filter.eventually_lt_of_limsup_lt
      (by linarith : clarkeDirDeriv Φ y₀ z₀ < clarkeDirDeriv Φ y₀ z₀ + ε)
      (isBoundedUnder_le_clarkeDirDeriv isOpen_univ
        hlip.locallyLipschitz.locallyLipschitzOn (mem_univ y₀) z₀)
    rcases Filter.eventually_prod_iff.mp hev with ⟨P, hP, R, hR, hPR⟩
    obtain ⟨δ, hδ, hPball⟩ := Metric.mem_nhds_iff.mp hP
    obtain ⟨η, hη, hRball⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hR
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ hη)
    have _ : Nonempty (clarkeDenseIdx (E := E) n) := nonempty_clarkeDenseIdx (E := E) n
    refine (ciInf_le hS_bddBelow n).trans (ciSup_le fun idx ↦ le_of_lt (hPR ?_ ?_))
    · refine hPball (mem_ball.mpr ?_); rw [dist_eq_norm, add_sub_cancel_left]
      exact idx.property.1.trans (hn.trans_le (min_le_left _ _))
    · exact hRball ⟨idx.property.2.1, idx.property.2.2.trans (hn.trans_le (min_le_right _ _))⟩

private lemma integrable_clarkeDirDeriv_comp_lp_of_separableSpace {μ : Measure α} {j : α → E → ℝ}
    {p : Lp ℝ 2 μ} (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t))
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖)
    (y z : Lp E 2 μ) : Integrable (fun x ↦ clarkeDirDeriv (j x) (y x) (z x)) μ := by
  set d := TopologicalSpace.denseSeq E
  have hH_aem : AEMeasurable (fun x ↦ ⨅ n : ℕ, ⨆ idx : clarkeDenseIdx (E := E) n,
      (j x (y x + d idx.val.1 + (idx.val.2 : ℝ) • z x) -
        j x (y x + d idx.val.1)) / (idx.val.2 : ℝ)) μ :=
    AEMeasurable.iInf fun n ↦ AEMeasurable.iSup fun idx ↦ by
      have hu₁ : AEStronglyMeasurable (fun x ↦ y x + d idx.val.1 + (idx.val.2 : ℝ) • z x) μ :=
        ((Lp.aestronglyMeasurable y).add aestronglyMeasurable_const).add
          ((Lp.aestronglyMeasurable z).const_smul (idx.val.2 : ℝ))
      have hu₂ : AEStronglyMeasurable (fun x ↦ y x + d idx.val.1) μ :=
        (Lp.aestronglyMeasurable y).add aestronglyMeasurable_const
      exact ((aestronglyMeasurable_caratheodory_lip hj_meas hj_lip hu₁).aemeasurable.sub
        (aestronglyMeasurable_caratheodory_lip hj_meas hj_lip hu₂).aemeasurable).div_const _
  refine (integrable_abs_mul_norm_lp p z).mono' (hH_aem.aestronglyMeasurable.congr ?_) ?_
  · exact hj_lip.mono fun x hx ↦ (clarkeDirDeriv_eq_iInf_iSup_dense
      (lipschitzWith_toNNReal_of_abs_sub_le hx) (y x) (z x)).symm
  · filter_upwards [hj_lip] with x hx; rw [Real.norm_eq_abs]
    simpa [Real.coe_toNNReal _ (abs_nonneg _)] using abs_clarkeDirDeriv_le_of_lipschitzOnWith
      univ_mem (lipschitzOnWith_univ.mpr (lipschitzWith_toNNReal_of_abs_sub_le hx)) (z x)

private lemma exists_approx_seq_clarkeDirDeriv {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {J : Y → ℝ} (hJ : LocallyLipschitzOn univ J) (y z : Y) :
    ∃ (y_seq : ℕ → Y) (t_seq : ℕ → ℝ), Tendsto y_seq atTop (𝓝 y) ∧ (∀ k : ℕ, 0 < t_seq k) ∧
      (∀ k : ℕ, t_seq k < 1 / ((k : ℝ) + 1)) ∧ ∀ k : ℕ, clarkeDirDeriv J y z - 1 / ((k : ℝ) + 1) <
        (J (y_seq k + t_seq k • z) - J (y_seq k)) / t_seq k := by
  classical
  have hex : ∀ k : ℕ, ∃ w : Y, ∃ t : ℝ, dist w y < 1 / ((k : ℝ) + 1) ∧ 0 < t ∧
      t < 1 / ((k : ℝ) + 1) ∧ clarkeDirDeriv J y z - 1 / ((k : ℝ) + 1) <
        (J (w + t • z) - J w) / t := fun k ↦ by
    have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    by_contra! hle_all
    have hle_lim : clarkeDirDeriv J y z ≤ clarkeDirDeriv J y z - 1 / ((k : ℝ) + 1) := by
      refine Filter.limsup_le_of_le
        (isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hJ (mem_univ y) z) ?_
      filter_upwards [prod_mem_prod (ball_mem_nhds y hr) (Ioo_mem_nhdsGT hr)] with q ⟨hq₁, hq₂⟩
      exact hle_all q.1 q.2 hq₁ hq₂.1 hq₂.2
    linarith
  refine ⟨fun k ↦ (hex k).choose, fun k ↦ (hex k).choose_spec.choose,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun k ↦ (hex k).choose_spec.choose_spec.2.1,
    fun k ↦ (hex k).choose_spec.choose_spec.2.2.1, fun k ↦ (hex k).choose_spec.choose_spec.2.2.2⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  exact (hex k).choose_spec.choose_spec.1.trans
    (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hk') hN)

private lemma clarkeDirDeriv_clarkeIntegralFunctional_le_of_separableSpace {μ : Measure α}
    {j : α → E → ℝ} {p : Lp ℝ 2 μ} (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t))
    (hj_zero : Integrable (fun x ↦ j x 0) μ)
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖) (y z : Lp E 2 μ) :
    clarkeDirDeriv (clarkeIntegralFunctional μ j) y z ≤
      ∫ x, clarkeDirDeriv (j x) (y x) (z x) ∂μ := by
  set J := clarkeIntegralFunctional μ j
  let B : α → ℝ := fun x ↦ |p x| * ‖z x‖
  have hB_int : Integrable B μ := integrable_abs_mul_norm_lp p z
  have hJ_loc : LocallyLipschitzOn univ J :=
    locallyLipschitzOn_univ.mpr (locallyLipschitz_clarkeIntegralFunctional hj_meas hj_zero hj_lip)
  have hJ_le_intB : clarkeDirDeriv J y z ≤ ∫ x, B x ∂μ := by
    refine Filter.limsup_le_of_le (isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hJ_loc
      (mem_univ y) z) ?_
    filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with ⟨w, t⟩ hq
    rw [div_le_iff₀ hq.2, mul_comm, ← integral_const_mul]; dsimp only [J]
    rw [clarkeIntegralFunctional_def, clarkeIntegralFunctional_def,
      ← integral_sub (integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip (w + t • z))
        (integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip w)]
    exact integral_mono_ae ((integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip (w + t • z)).sub
      (integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip w)) (hB_int.const_mul t)
      (ae_clarkeIntegral_diff_le hj_lip w z hq.2)
  obtain ⟨y_seq, t_seq, hy_tend, ht_pos, ht_lt, hJ_lt⟩ :=
    exists_approx_seq_clarkeDirDeriv hJ_loc y z
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hy_tend).exists_seq_tendsto_ae
  let w_sub : ℕ → Lp E 2 μ := fun m ↦ y_seq (φ m)
  let s_sub : ℕ → ℝ := fun m ↦ t_seq (φ m)
  have hs_pos : ∀ m : ℕ, 0 < s_sub m := fun m ↦ ht_pos (φ m)
  have hs_tend : Tendsto s_sub atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun m ↦ (hs_pos m).le) (fun m ↦ (ht_lt (φ m)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop),
      Eventually.of_forall hs_pos⟩
  let f_sub : ℕ → α → ℝ := fun m x ↦ (j x ((w_sub m + s_sub m • z) x) - j x (w_sub m x)) / s_sub m
  have hf_int : ∀ m : ℕ, Integrable (f_sub m) μ := fun m ↦
    ((integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip (w_sub m + s_sub m • z)).sub
      (integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip (w_sub m))).div_const (s_sub m)
  have hclarke_int : Integrable (fun x ↦ clarkeDirDeriv (j x) (y x) (z x)) μ :=
    integrable_clarkeDirDeriv_comp_lp_of_separableSpace hj_meas hj_lip y z
  have hclarke_le_B : ∀ᵐ x ∂μ, clarkeDirDeriv (j x) (y x) (z x) ≤ B x :=
    hj_lip.mono fun x hx ↦ (le_abs_self _).trans <| by
      simpa [B, Real.coe_toNNReal _ (abs_nonneg _)] using abs_clarkeDirDeriv_le_of_lipschitzOnWith
        univ_mem (lipschitzOnWith_univ.mpr (lipschitzWith_toNNReal_of_abs_sub_le hx)) (z x)
  have hf_le_B : ∀ m : ℕ, ∀ᵐ x ∂μ, 0 ≤ B x - f_sub m x := fun m ↦
    (ae_clarkeIntegral_diff_le hj_lip (w_sub m) z (hs_pos m)).mono fun x hx ↦ by
      change 0 ≤ |p x| * ‖z x‖ - (j x ((w_sub m + s_sub m • z) x) - j x (w_sub m x)) / s_sub m
      rw [sub_nonneg, div_le_iff₀ (hs_pos m)]; linarith
  have hae_liminf : ∀ᵐ x ∂μ, ENNReal.ofReal (B x - clarkeDirDeriv (j x) (y x) (z x)) ≤
      Filter.liminf (fun m ↦ ENNReal.ofReal (B x - f_sub m x)) atTop := by
    have hcoe_all : ∀ᵐ x ∂μ, ∀ m : ℕ, (w_sub m + s_sub m • z) x = w_sub m x + s_sub m • z x :=
      ae_all_iff.mpr fun m ↦ by
        filter_upwards [Lp.coeFn_add (w_sub m) (s_sub m • z), Lp.coeFn_smul (s_sub m) z]
          with x hadd hsmul; rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
    filter_upwards [hj_lip, hφ_ae, hcoe_all] with x hx hwx hcoe
    have hlip_x : LocallyLipschitzOn univ (j x) :=
      (lipschitzWith_toNNReal_of_abs_sub_le hx).locallyLipschitz.locallyLipschitzOn
    have hf_eq : (fun m : ℕ ↦ f_sub m x) =
        fun m : ℕ ↦ (j x (w_sub m x + s_sub m • z x) - j x (w_sub m x)) / s_sub m :=
      funext fun m ↦ congrArg (fun v ↦ (j x v - j x (w_sub m x)) / s_sub m) (hcoe m)
    have hf_abs : ∀ m : ℕ, |f_sub m x| ≤ B x := fun m ↦ by
      rw [congr_fun hf_eq m, abs_div, abs_of_pos (hs_pos m), div_le_iff₀ (hs_pos m)]
      have h1 := hx (w_sub m x + s_sub m • z x) (w_sub m x)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs_pos m).le] at h1
      dsimp [B]; linarith
    have hbd_sub : atTop.IsBoundedUnder (· ≤ ·) (fun m : ℕ ↦ f_sub m x) :=
      Filter.isBoundedUnder_of ⟨B x, fun m ↦ (abs_le.mp (hf_abs m)).2⟩
    have hlimsup_le : Filter.limsup (fun m : ℕ ↦ f_sub m x) atTop ≤
        clarkeDirDeriv (j x) (y x) (z x) := by
      have hge : (Filter.map (fun m : ℕ ↦ (w_sub m x, s_sub m)) atTop).IsBoundedUnder
          (· ≥ ·) (fun p : E × ℝ ↦ (j x (p.1 + p.2 • z x) - j x p.1) / p.2) := ⟨-B x, by
        rw [Filter.eventually_map, Filter.eventually_map]
        exact Eventually.of_forall fun m ↦ by
          simpa only [← congr_fun hf_eq m] using (abs_le.mp (hf_abs m)).1⟩
      have h := Filter.limsup_le_limsup_of_le (hwx.prodMk hs_tend) hge.isCoboundedUnder_le
        (isBoundedUnder_le_clarkeDirDeriv isOpen_univ hlip_x (mem_univ (y x)) (z x))
      have hmap_eq : Filter.limsup (fun m : ℕ ↦ f_sub m x) atTop =
          Filter.limsup (fun p : E × ℝ ↦ (j x (p.1 + p.2 • z x) - j x p.1) / p.2)
            (Filter.map (fun m : ℕ ↦ (w_sub m x, s_sub m)) atTop) := by
        rw [hf_eq, Filter.limsup_eq, Filter.limsup_eq]; congr 1
      rwa [hmap_eq, clarkeDirDeriv_def]
    have hlim_eps : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (B x - clarkeDirDeriv (j x) (y x) (z x) - 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (B x - clarkeDirDeriv (j x) (y x) (z x)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have hsub := (tendsto_const_nhds (x := B x - clarkeDirDeriv (j x) (y x) (z x))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at hsub
    refine le_of_tendsto hlim_eps (Eventually.of_forall fun (k : ℕ) ↦ ?_)
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos k)
    have hev := Filter.eventually_lt_of_limsup_lt (by linarith :
      Filter.limsup (fun m ↦ f_sub m x) atTop <
        clarkeDirDeriv (j x) (y x) (z x) + 1 / ((k : ℝ) + 1)) hbd_sub
    exact Filter.le_liminf_of_le (by isBoundedDefault)
      (hev.mono fun _ hm ↦ ENNReal.ofReal_le_ofReal (by linarith))
  have hfatou : ENNReal.ofReal (∫ x, B x ∂μ - ∫ x, clarkeDirDeriv (j x) (y x) (z x) ∂μ) ≤
      ENNReal.ofReal (∫ x, B x ∂μ - clarkeDirDeriv J y z) := by
    calc ENNReal.ofReal (∫ x, B x ∂μ - ∫ x, clarkeDirDeriv (j x) (y x) (z x) ∂μ)
        = ∫⁻ x, ENNReal.ofReal (B x - clarkeDirDeriv (j x) (y x) (z x)) ∂μ := by
            rw [← integral_sub hB_int hclarke_int]
            exact ofReal_integral_eq_lintegral_ofReal (hB_int.sub hclarke_int)
              (hclarke_le_B.mono fun _ h ↦ sub_nonneg.mpr h)
      _ ≤ Filter.liminf (fun m ↦ ENNReal.ofReal (∫ x, B x ∂μ - ∫ x, f_sub m x ∂μ)) atTop := by
            refine ((lintegral_mono_ae hae_liminf).trans <| lintegral_liminf_le' fun m ↦
              (hB_int.sub (hf_int m)).aemeasurable.ennreal_ofReal).trans_eq ?_
            congr 1; ext m
            have h1 := ofReal_integral_eq_lintegral_ofReal (hB_int.sub (hf_int m)) (hf_le_B m)
            dsimp only [Pi.sub_apply] at h1; rw [← h1, integral_sub hB_int (hf_int m)]
      _ ≤ Filter.liminf (fun m ↦ ENNReal.ofReal
            (∫ x, B x ∂μ - clarkeDirDeriv J y z + 1 / ((φ m : ℝ) + 1))) atTop :=
            Filter.liminf_le_liminf <| Eventually.of_forall fun m ↦ by
              have hQm : ∫ x, f_sub m x ∂μ =
                  (J (w_sub m + s_sub m • z) - J (w_sub m)) / s_sub m := by
                change (∫ x, (j x ((w_sub m + s_sub m • z) x) - j x (w_sub m x)) / s_sub m ∂μ) = _
                rw [integral_div, integral_sub
                  (integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip _)
                  (integrable_clarkeIntegral_apply hj_meas hj_zero hj_lip _)]; rfl
              exact ENNReal.ofReal_le_ofReal (by linarith [hJ_lt (φ m), hQm])
      _ = ENNReal.ofReal (∫ x, B x ∂μ - clarkeDirDeriv J y z) := by
            refine Tendsto.liminf_eq <| (ENNReal.continuous_ofReal.tendsto _).comp ?_
            have hadd := (tendsto_const_nhds (x := ∫ x, B x ∂μ - clarkeDirDeriv J y z)).add
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
            rwa [add_zero] at hadd
  linarith [(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hJ_le_intB)).mp hfatou]
end SeparableFiber
section FiniteDimensionalFiber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Integrability of `x ↦ clarkeDirDeriv (j x) (y x) (z x)` on a finite-dimensional fiber `E`. -/
theorem integrable_clarkeDirDeriv_comp_lp {μ : Measure α} {j : α → E → ℝ} {p : Lp ℝ 2 μ}
    (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t))
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖) (y z : Lp E 2 μ) :
    Integrable (fun x ↦ clarkeDirDeriv (j x) (y x) (z x)) μ :=
  let _ : TopologicalSpace.SeparableSpace E := inferInstance
  integrable_clarkeDirDeriv_comp_lp_of_separableSpace hj_meas hj_lip y z

/-- **Aubin–Clarke integral generalized-derivative inequality** on `Lp E 2 μ` for a
finite-dimensional real normed fiber `E`: `J⁰(y; z) ≤ ∫ x, (j x)⁰(y x; z x) ∂μ`. -/
theorem clarkeDirDeriv_clarkeIntegralFunctional_le {μ : Measure α} {j : α → E → ℝ} {p : Lp ℝ 2 μ}
    (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t)) (hj_zero : Integrable (fun x ↦ j x 0) μ)
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ |p x| * ‖t₁ - t₂‖) (y z : Lp E 2 μ) :
    clarkeDirDeriv (clarkeIntegralFunctional μ j) y z ≤
      ∫ x, clarkeDirDeriv (j x) (y x) (z x) ∂μ :=
  let _ : TopologicalSpace.SeparableSpace E := inferInstance
  clarkeDirDeriv_clarkeIntegralFunctional_le_of_separableSpace hj_meas hj_zero hj_lip y z

/-- Convenience variant of `clarkeDirDeriv_clarkeIntegralFunctional_le` under the signed Lipschitz
bound `|j x t₁ - j x t₂| ≤ p x * ‖t₁ - t₂‖`. -/
theorem clarkeDirDeriv_clarkeIntegralFunctional_le_of_le_mul {μ : Measure α} {j : α → E → ℝ}
    {p : Lp ℝ 2 μ} (hj_meas : ∀ t : E, Measurable (fun x ↦ j x t))
    (hj_zero : Integrable (fun x ↦ j x 0) μ)
    (hj_lip : ∀ᵐ x ∂μ, ∀ t₁ t₂ : E, |j x t₁ - j x t₂| ≤ p x * ‖t₁ - t₂‖) (y z : Lp E 2 μ) :
    clarkeDirDeriv (clarkeIntegralFunctional μ j) y z ≤
      ∫ x, clarkeDirDeriv (j x) (y x) (z x) ∂μ :=
  clarkeDirDeriv_clarkeIntegralFunctional_le hj_meas hj_zero
    (ae_abs_sub_le_abs_mul_of_le_mul hj_lip) y z

end FiniteDimensionalFiber
end AubinClarkeIntegral

/-! ### Non-vacuity and benchmark witnesses -/

section Witnesses

/-- The weak-$^*$ compact Clarke subdifferential `StrongDual.toWeakDual '' clarkeSubdiff abs 0`
in `WeakDual ℝ ℝ` contains at least two distinct functionals. -/
theorem nontrivial_toWeakDual_clarkeSubdiff_abs_zero :
    (StrongDual.toWeakDual '' clarkeSubdiff abs (0 : ℝ)).Nontrivial :=
  nontrivial_clarkeSubdiff_abs_zero.image StrongDual.toWeakDual.injective

/-- Restricted Lebesgue measure on `Icc (0 : ℝ) 1` is a finite measure. -/
theorem isFiniteMeasure_restrict_Icc_zero_one :
    IsFiniteMeasure (Measure.restrict volume (Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩

/-- Nontriviality of the Bochner Hilbert space `Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
theorem nontrivial_lp_two_restrict_Icc_zero_one :
    Nontrivial (Lp ℝ 2 (Measure.restrict volume (Icc (0 : ℝ) 1))) := by
  let μ₀ := Measure.restrict volume (Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict_Icc_zero_one
  let p₀ : Lp ℝ 2 μ₀ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  refine ⟨p₀, 0, fun heq ↦ ?_⟩
  have hint : ∫ x, p₀ x ∂μ₀ = ∫ x, (0 : Lp ℝ 2 μ₀) x ∂μ₀ := by rw [heq]
  have hp₀ : ∫ x, p₀ x ∂μ₀ = 1 :=
    (integral_congr_ae (MemLp.coeFn_toLp _)).trans (by simp [μ₀, Measure.real_def, Real.volume_Icc])
  have h0 : ∫ x, (0 : Lp ℝ 2 μ₀) x ∂μ₀ = 0 :=
    (integral_congr_ae (Lp.coeFn_zero _ _ _)).trans (integral_zero _ _)
  linarith

/-- Benchmark witness for the Aubin–Clarke theorem on `Lp ℝ 2 (volume.restrict (Icc 0 1))` with
nonsmooth integrand `j _ t := |t|`: `clarkeIntegralFunctional` is `1`-Lipschitz and achieves
equality `J⁰(0; 1) = ∫ x ∈ [0, 1], |·|⁰(0; 1) = 1`. -/
theorem clarkeDirDeriv_clarkeIntegralFunctional_abs_Icc_zero_one :
    let μ₀ := Measure.restrict volume (Icc (0 : ℝ) 1)
    let _ : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict_Icc_zero_one
    let p₀ : Lp ℝ 2 μ₀ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    LipschitzWith 1 (clarkeIntegralFunctional μ₀ (fun _ t : ℝ ↦ |t|)) ∧
      clarkeDirDeriv (clarkeIntegralFunctional μ₀ (fun _ t : ℝ ↦ |t|)) 0 p₀ = 1 ∧
      (∫ x, clarkeDirDeriv abs ((0 : Lp ℝ 2 μ₀) x) (p₀ x) ∂μ₀) = 1 := by
  intro μ₀ _ p₀
  have hp₀_ae : ∀ᵐ x ∂μ₀, p₀ x = 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hj_meas : ∀ t : ℝ, Measurable (fun _ : ℝ ↦ |t|) := fun _ ↦ measurable_const
  have hj_zero : Integrable (fun _ : ℝ ↦ |(0 : ℝ)|) μ₀ := by simp
  have hj_lip : ∀ᵐ x ∂μ₀, ∀ t₁ t₂ : ℝ, |(|t₁| - |t₂|)| ≤ |p₀ x| * ‖t₁ - t₂‖ :=
    hp₀_ae.mono fun x hx t₁ t₂ ↦ by
      rw [hx, abs_one, one_mul, Real.norm_eq_abs]; exact abs_abs_sub_abs_le_abs_sub t₁ t₂
  have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦ by
    have h1 : μ₀ univ = 0 := by simp [h0]
    simp [μ₀, Real.volume_Icc] at h1
  have hp₀_norm : ‖p₀‖₊ = 1 := NNReal.eq <| by
    change ‖p₀‖ = 1; rw [Lp.norm_toLp, eLpNorm_const (1 : ℝ) (by norm_num) hμ₀_ne]
    simp [μ₀, Real.volume_Icc]
  have hlip1 : LipschitzWith 1 (clarkeIntegralFunctional μ₀ (fun _ t : ℝ ↦ |t|)) :=
    hp₀_norm ▸ lipschitzWith_clarkeIntegralFunctional hj_meas hj_zero hj_lip
  have hrhs : (∫ x, clarkeDirDeriv abs ((0 : Lp ℝ 2 μ₀) x) (p₀ x) ∂μ₀) = 1 :=
    (integral_congr_ae (g := fun _ : ℝ ↦ (1 : ℝ)) <| by
      filter_upwards [Lp.coeFn_zero ℝ 2 μ₀, hp₀_ae] with x hz hp
      rw [hz, Pi.zero_apply, hp, clarkeDirDeriv_abs_zero, abs_one]).trans
      (by simp [μ₀, Measure.real_def, Real.volume_Icc])
  have hle : clarkeDirDeriv (clarkeIntegralFunctional μ₀ (fun _ t : ℝ ↦ |t|)) 0 p₀ ≤ 1 :=
    (clarkeDirDeriv_clarkeIntegralFunctional_le hj_meas hj_zero hj_lip 0 p₀).trans_eq hrhs
  have hge : 1 ≤ clarkeDirDeriv (clarkeIntegralFunctional μ₀ (fun _ t : ℝ ↦ |t|)) 0 p₀ := by
    set J := clarkeIntegralFunctional μ₀ (fun _ t : ℝ ↦ |t|)
    have hJ0 : J 0 = 0 := by
      dsimp only [J]; rw [clarkeIntegralFunctional_def]
      refine (integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [Lp.coeFn_zero ℝ 2 μ₀] with x hx; rw [hx, Pi.zero_apply, abs_zero]
    have hJt : ∀ {t : ℝ}, 0 < t → (J (0 + t • p₀) - J 0) / t = 1 := fun {t} ht ↦ by
      rw [zero_add, hJ0, sub_zero]; dsimp only [J]; rw [clarkeIntegralFunctional_def]
      have hint_eq : ∫ x, |(t • p₀) x| ∂μ₀ = t :=
        (integral_congr_ae (g := fun _ : ℝ ↦ t) <| by
          filter_upwards [Lp.coeFn_smul t p₀, hp₀_ae] with x hs hp
          rw [hs, Pi.smul_apply, hp, smul_eq_mul, mul_one, abs_of_pos ht]).trans
          (by simp [μ₀, Measure.real_def, Real.volume_Icc])
      rw [hint_eq, div_self ht.ne']
    have htend : Tendsto (fun t : ℝ ↦ ((0 : Lp ℝ 2 μ₀), t)) (𝓝[>] (0 : ℝ))
        (𝓝 0 ×ˢ 𝓝[>] (0 : ℝ)) := tendsto_const_nhds.prodMk tendsto_id
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ (J (0 + t • p₀) - J 0) / t := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht; exact (hJt ht).ge
    exact Filter.le_limsup_of_frequently_le
      (fun hnot_ev ↦ hev.frequently (htend.eventually hnot_ev))
      (isBoundedUnder_le_clarkeDirDeriv isOpen_univ hlip1.locallyLipschitz.locallyLipschitzOn
        (mem_univ 0) p₀)
  exact ⟨hlip1, le_antisymm hle hge, hrhs⟩

end Witnesses
end VariationalAnalysis
