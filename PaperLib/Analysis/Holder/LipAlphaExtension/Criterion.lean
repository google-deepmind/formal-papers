/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.LipAlphaExtension.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.Harmonic.GradientDistance
import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed

/-!
# The Gehring--Martio Criterion and Gradient-to-Global-Hölder Bounds

This module proves the Gehring--Martio characterization of $\mathrm{Lip}_\alpha$-extension
domains ($0 < \alpha < 1$) in finite-dimensional real normed spaces, the gradient-to-global-Hölder
estimate on $\mathrm{Lip}_\alpha$-extension domains and domains satisfying the Gehring--Martio
curve bound, and positive and negative witnesses on $\mathbb{R}$:

- **Frontier-distance continuity** (`PaperLib.Metric.continuousOn_infDist_frontier_rpow`): for any
  open subset $D \subseteq E$ of a real normed space with nonempty frontier and any exponent
  $p \in \mathbb{R}$, $z \mapsto \mathrm{infDist}(z, \partial D)^p$ is continuous on $D$.
- **Gehring--Martio equivalence**
  (`PaperLib.Metric.isLipAlphaExtensionDomain_iff_exists_hasGehringMartioCurveBound`):
  for an open connected set $D \subseteq E$ in a real normed space with nonempty frontier and
  $0 < \alpha < 1$, $D$ is a $\mathrm{Lip}_\alpha$-extension domain if and only if there exists
  $C_D \ge 0$ satisfying `PaperLib.Metric.HasGehringMartioCurveBound D α C_D`. Sufficiency
  ($\Leftarrow$) proceeds via a finite greedy partition along the unit-speed arclength
  parameterization $\tilde{\gamma}$; necessity ($\Rightarrow$) tests the local-to-global seminorm
  inequality against the infimal density-integral potential
  $u_x(y) = \inf_\gamma \int_\gamma \mathrm{infDist}(z, \partial D)^{\alpha - 1}\,ds$.
- **Gradient-to-global-Hölder bounds**
  (`PaperLib.Metric.norm_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le`,
  `PaperLib.Metric.abs_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le`,
  `PaperLib.Metric.abs_sub_le_of_isLipAlphaExtensionDomain_of_norm_gradient_le`): any map
  differentiable on $D$ whose Fréchet derivative (or gradient $\nabla f$ in an inner product space)
  obeys $\|Df(z)\| \le C_f\,\mathrm{infDist}(z, \partial D)^{\alpha - 1}$ satisfies the global
  $\alpha$-Hölder bound $\|f(x) - f(y)\| \le C_D C_f\,\mathrm{dist}(x, y)^\alpha$ for all
  $x, y \in D$.
- **Witnesses** (`PaperLib.Metric.hasGehringMartioCurveBound_Ioi_zero`,
  `PaperLib.Metric.isLipAlphaExtensionDomain_Ioi_zero`,
  `PaperLib.Metric.not_isLipAlphaExtensionDomain_union_Ioo`,
  `PaperLib.Metric.not_local_to_global_seminorm_union_Ioo`,
  `PaperLib.Metric.not_hasGehringMartioCurveBound_union_Ioo`): positive verification that
  $(0, \infty) \subset \mathbb{R}$ is a $\mathrm{Lip}_\alpha$-extension domain with
  $C_D = 1/\alpha$, and negative verification that the disconnected open set
  $(0, 1) \cup (2, 3) \subset \mathbb{R}$ fails the local-to-global seminorm inequality,
  `PaperLib.Metric.IsLipAlphaExtensionDomain`, and `PaperLib.Metric.HasGehringMartioCurveBound`.

## Main declarations

- `PaperLib.Metric.continuousOn_infDist_frontier_rpow`: continuity of real powers of the frontier
  distance on open sets with nonempty frontier.
- `PaperLib.Metric.exists_isCurveJoining_boundedVariationOn_of_isOpen_isConnected`,
  `PaperLib.Metric.isLipAlphaExtensionDomain_iff_exists_hasGehringMartioCurveBound`:
  Gehring--Martio characterization of $\mathrm{Lip}_\alpha$-extension domains.
- `PaperLib.Metric.norm_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le`,
  `PaperLib.Metric.abs_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le`,
  `PaperLib.Metric.isGlobalHolderOn_of_hasGehringMartioCurveBound_of_norm_fderiv_le`,
  `PaperLib.Metric.abs_sub_le_of_isLipAlphaExtensionDomain_of_norm_gradient_le`:
  gradient-to-global-Hölder estimates for Fréchet derivatives and inner-product gradients.
- `PaperLib.Metric.hasGehringMartioCurveBound_Ioi_zero`,
  `PaperLib.Metric.isLipAlphaExtensionDomain_Ioi_zero`,
  `PaperLib.Metric.not_isLipAlphaExtensionDomain_union_Ioo`,
  `PaperLib.Metric.not_local_to_global_seminorm_union_Ioo`,
  `PaperLib.Metric.not_hasGehringMartioCurveBound_union_Ioo`: positive and negative witnesses on
  $\mathbb{R}$.

## References

* Marijan Markovic, *A condition equivalent to the Hölder continuity of harmonic functions on
  unbounded Lipschitz domains*, arXiv:2507.14511 (2025) (source licensed under CC BY 4.0).
-/

namespace PaperLib.Metric

public section

open Filter MeasureTheory Set
open _root_.Metric (continuous_infDist_pt infDist infDist_le_dist_of_mem infDist_nonneg
  infDist_singleton lipschitz_infDist_pt mem_ball mem_ball_self)
open scoped ENNReal Gradient NNReal

/-! ### Frontier-distance and ball containment helpers -/

section FrontierDistance

variable {E : Type*} [NormedAddCommGroup E]

private lemma abs_infDist_frontier_sub_le (D : Set E) (x y : E) :
    |infDist x (frontier D) - infDist y (frontier D)| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitz_infDist_pt (frontier D)).dist_le_mul x y

/-- On an open subset $D$ with nonempty frontier in a real normed space,
$z \mapsto \mathrm{infDist}(z, \partial D)^p$ is continuous on $D$ for every exponent
$p \in \mathbb{R}$. -/
lemma continuousOn_infDist_frontier_rpow {D : Set E} (hD : IsOpen D)
    (hfront : (frontier D).Nonempty) (p : ℝ) :
    ContinuousOn (fun z ↦ infDist z (frontier D) ^ p) D :=
  (continuous_infDist_pt (frontier D)).continuousOn.rpow_const fun _ hz ↦
    Or.inl (_root_.Metric.infDist_frontier_pos_of_isOpen hD hfront hz).ne'

end FrontierDistance

/-! ### Gehring--Martio characterization of $\mathrm{Lip}_\alpha$-extension domains -/

section GehringMartioCriterion

private lemma boundedVariationOn_const_Icc {X : Type*} [PseudoMetricSpace X] (x : X) :
    BoundedVariationOn (fun _ : ℝ ↦ x) (Icc 0 1) := by
  rw [BoundedVariationOn, eVariationOn.constant_on]
  · simp
  · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    rfl

private lemma isCurveJoining_and_bv_lineMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u v : E) :
    TauCeti.IsCurveJoining (AffineMap.lineMap (k := ℝ) u v) u v ∧
      BoundedVariationOn (AffineMap.lineMap (k := ℝ) u v) (Icc 0 1) := by
  have hseg := TauCeti.isGeodesicSegment_lineMap (V := E) (P := E) u v
  refine ⟨hseg.isCurveJoining, ?_⟩
  rw [BoundedVariationOn, hseg.eVariationOn_eq]
  exact edist_ne_top u v

/-- Every pair of points in an open connected subset $D$ of a real normed space can be joined by a
continuous curve of bounded variation on $[0, 1]$ taking values in $D$. -/
theorem exists_isCurveJoining_boundedVariationOn_of_isOpen_isConnected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} (hD_open : IsOpen D)
    (hD_conn : IsConnected D) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ∃ γ : ℝ → E, TauCeti.IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1) ∧
      MapsTo γ (Icc 0 1) D := by
  let S : Set E := {z ∈ D | ∃ γ : ℝ → E,
    TauCeti.IsCurveJoining γ x z ∧ BoundedVariationOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) D}
  have hxS : x ∈ S := ⟨hx, fun _ ↦ x, ⟨continuousOn_const, rfl, rfl⟩,
    boundedVariationOn_const_Icc x, fun _ _ ↦ hx⟩
  have hS_open : IsOpen S := by
    rw [_root_.Metric.isOpen_iff]
    rintro z ⟨hzD, γ, hγ, hbv, hmaps⟩
    obtain ⟨r, hr, hball⟩ := _root_.Metric.isOpen_iff.mp hD_open z hzD
    refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
    obtain ⟨hseg_join, hseg_bv⟩ := isCurveJoining_and_bv_lineMap z w
    have hseg_maps : MapsTo (AffineMap.lineMap (k := ℝ) z w) (Icc 0 1) D := fun t ht ↦
      hball ((convex_ball z r).mapsTo_lineMap (mem_ball_self hr) hw ht)
    refine ⟨curveConcat γ (AffineMap.lineMap (k := ℝ) z w),
      isCurveJoining_curveConcat hγ hseg_join, ?_, mapsTo_curveConcat hmaps hseg_maps⟩
    exact (boundedVariationOn_and_rectifiableDensityIntegral_curveConcat hγ hseg_join hbv hseg_bv
      (continuousOn_const (c := (0 : ℝ))) (continuousOn_const (c := (0 : ℝ)))).1
  have hDS_open : IsOpen (D \ S) := by
    rw [_root_.Metric.isOpen_iff]
    rintro z ⟨hzD, hzS⟩
    obtain ⟨r, hr, hball⟩ := _root_.Metric.isOpen_iff.mp hD_open z hzD
    refine ⟨r, hr, fun w hw ↦ ⟨hball hw, fun ⟨_, γ, hγ, hbv, hmaps⟩ ↦ hzS ⟨hzD, ?_⟩⟩⟩
    obtain ⟨hseg_join, hseg_bv⟩ := isCurveJoining_and_bv_lineMap w z
    have hseg_maps : MapsTo (AffineMap.lineMap (k := ℝ) w z) (Icc 0 1) D := fun t ht ↦
      hball ((convex_ball z r).mapsTo_lineMap hw (mem_ball_self hr) ht)
    refine ⟨curveConcat γ (AffineMap.lineMap (k := ℝ) w z),
      isCurveJoining_curveConcat hγ hseg_join, ?_, mapsTo_curveConcat hmaps hseg_maps⟩
    exact (boundedVariationOn_and_rectifiableDensityIntegral_curveConcat hγ hseg_join hbv hseg_bv
      (continuousOn_const (c := (0 : ℝ))) (continuousOn_const (c := (0 : ℝ)))).1
  have hsub : D ⊆ S :=
    hD_conn.isPreconnected.subset_left_of_subset_union hS_open hDS_open disjoint_sdiff_self_right
      (fun z hz ↦ by by_cases hzS : z ∈ S; exacts [Or.inl hzS, Or.inr ⟨hz, hzS⟩])
      ⟨x, hx, hxS⟩
  exact (hsub hy).2

private noncomputable def greedySeq (L : ℝ) (g : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => min L (greedySeq L g k + g (greedySeq L g k) / 4)

private lemma exists_greedy_partition_eq {E : Type*} [NormedAddCommGroup E]
    {D : Set E} (hD_open : IsOpen D) (hfront : (frontier D).Nonempty) {γnp : ℝ → E} {L : ℝ}
    (hL_nn : 0 ≤ L) (hγnp_cont : ContinuousOn γnp (Icc 0 L))
    (hγnp_maps : MapsTo γnp (Icc 0 L) D) :
    let δ : E → ℝ := fun z ↦ infDist z (frontier D)
    let t : ℕ → ℝ := greedySeq L (fun s ↦ δ (γnp s))
    (∀ k, t k ∈ Icc 0 L) ∧ (∀ k, t k ≤ t (k + 1)) ∧
      (∀ k, t (k + 1) - t k ≤ δ (γnp (t k)) / 4) ∧
      (∀ k, t (k + 1) < L → t (k + 1) = t k + δ (γnp (t k)) / 4) ∧
      ∃ N : ℕ, t N = L := by
  intro δ t
  have hmem : ∀ k, t k ∈ Icc 0 L := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hL_nn⟩
    | succ k ih =>
      refine ⟨le_min hL_nn ?_, min_le_left _ _⟩
      exact le_add_of_le_of_nonneg ih.1 (div_nonneg infDist_nonneg (by norm_num))
  have hmono : ∀ k, t k ≤ t (k + 1) := fun k ↦
    le_min (hmem k).2 (le_add_of_nonneg_right (div_nonneg infDist_nonneg (by norm_num)))
  have hstep_le : ∀ k, t (k + 1) - t k ≤ δ (γnp (t k)) / 4 := fun k ↦
    sub_le_iff_le_add'.mpr (min_le_right _ _)
  have hstep_eq : ∀ k, t (k + 1) < L → t (k + 1) = t k + δ (γnp (t k)) / 4 := fun k hk ↦ by
    change min L (t k + δ (γnp (t k)) / 4) = _
    rcases min_choice L (t k + δ (γnp (t k)) / 4) with hL_eq | hR_eq
    · exact absurd (hL_eq ▸ hk) (lt_irrefl L)
    · exact hR_eq
  have hK_comp : IsCompact (γnp '' Icc 0 L) := isCompact_Icc.image_of_continuousOn hγnp_cont
  have hK_ne : (γnp '' Icc 0 L).Nonempty := ⟨γnp 0, 0, ⟨le_rfl, hL_nn⟩, rfl⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_comp.exists_isMinOn hK_ne
    (continuous_infDist_pt (frontier D)).continuousOn
  have hz₀_D : z₀ ∈ D := by
    rcases hz₀_mem with ⟨s, hs, rfl⟩
    exact hγnp_maps hs
  have hδ_min_pos : 0 < δ z₀ :=
    _root_.Metric.infDist_frontier_pos_of_isOpen hD_open hfront hz₀_D
  have hδ_min : ∀ s ∈ Icc 0 L, δ z₀ ≤ δ (γnp s) := fun s hs ↦
    hz₀_min (mem_image_of_mem γnp hs)
  have hlt_ge : ∀ k, t k < L → (k : ℝ) * (δ z₀ / 4) ≤ t k := by
    intro k
    induction k with
    | zero => intro _; simp [t, greedySeq]
    | succ k ih =>
      intro hk1
      have hk : t k < L := (hmono k).trans_lt hk1
      have heq := hstep_eq k hk1
      have hih := ih hk
      have hδk : δ z₀ ≤ δ (γnp (t k)) := hδ_min (t k) (hmem k)
      push_cast
      linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / (δ z₀ / 4))
  have hN₀_ge : L < (N₀ : ℝ) * (δ z₀ / 4) := (div_lt_iff₀ (by positivity)).mp hN₀
  have htN₀ : t N₀ = L := by
    refine le_antisymm (hmem N₀).2 ?_
    by_contra hlt
    push Not at hlt
    have hge := hlt_ge N₀ hlt
    linarith
  exact ⟨hmem, hmono, hstep_le, hstep_eq, N₀, htN₀⟩

private lemma interval_step_rpow_le_integral {E : Type*} [NormedAddCommGroup E]
    {D : Set E} (hD_open : IsOpen D) (hfront : (frontier D).Nonempty) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) {γnp : ℝ → E} {L t₁ t₂ : ℝ}
    (hγnp_lip : LipschitzOnWith 1 γnp (Icc 0 L)) (hγnp_maps : MapsTo γnp (Icc 0 L) D)
    (ht₁ : t₁ ∈ Icc 0 L) (ht₂ : t₂ ∈ Icc 0 L)
    (ht_eq : t₂ = t₁ + infDist (γnp t₁) (frontier D) / 4) :
    (t₂ - t₁) ^ α ≤
      5 * ∫ s in t₁..t₂, infDist (γnp s) (frontier D) ^ (α - 1) := by
  let δ : E → ℝ := fun z ↦ infDist z (frontier D)
  have hδ₁ : 0 < δ (γnp t₁) :=
    _root_.Metric.infDist_frontier_pos_of_isOpen hD_open hfront (hγnp_maps ht₁)
  have hh_pos : 0 < t₂ - t₁ := by rw [ht_eq, add_sub_cancel_left]; exact div_pos hδ₁ (by norm_num)
  have ht₁₂ : t₁ ≤ t₂ := sub_nonneg.mp hh_pos.le
  have hδ_eq : δ (γnp t₁) = 4 * (t₂ - t₁) := by linarith [ht_eq]
  have hsub_mem : Icc t₁ t₂ ⊆ Icc 0 L := Icc_subset_Icc ht₁.1 ht₂.2
  have hcont_int : ContinuousOn (fun s ↦ δ (γnp s) ^ (α - 1)) (Icc t₁ t₂) :=
    (continuousOn_infDist_frontier_rpow hD_open hfront (α - 1)).comp
      (hγnp_lip.continuousOn.mono hsub_mem) (hγnp_maps.mono_left hsub_mem)
  have hint : IntervalIntegrable (fun s ↦ δ (γnp s) ^ (α - 1)) volume t₁ t₂ := by
    rw [← uIcc_of_le ht₁₂] at hcont_int
    exact hcont_int.intervalIntegrable
  have hpt : ∀ s ∈ Icc t₁ t₂, (5 * (t₂ - t₁)) ^ (α - 1) ≤ δ (γnp s) ^ (α - 1) := by
    intro s hs
    have hdist : dist (γnp s) (γnp t₁) ≤ t₂ - t₁ := by
      have h1 := hγnp_lip.dist_le_mul s (hsub_mem hs) t₁ ht₁
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
      exact h1.trans (sub_le_sub_right hs.2 t₁)
    have hδs_pos : 0 < δ (γnp s) :=
      _root_.Metric.infDist_frontier_pos_of_isOpen hD_open hfront (hγnp_maps (hsub_mem hs))
    have hδs_le : δ (γnp s) ≤ 5 * (t₂ - t₁) := by
      have hosc := abs_infDist_frontier_sub_le D (γnp s) (γnp t₁)
      have hle : δ (γnp s) - δ (γnp t₁) ≤ t₂ - t₁ := (le_abs_self _).trans (hosc.trans hdist)
      linarith [hδ_eq]
    exact Real.rpow_le_rpow_of_nonpos hδs_pos hδs_le (sub_nonpos.mpr hα₁.le)
  have hconst_int : ∫ _ in t₁..t₂, (5 * (t₂ - t₁)) ^ (α - 1) ≤
      ∫ s in t₁..t₂, δ (γnp s) ^ (α - 1) :=
    intervalIntegral.integral_mono_on ht₁₂ intervalIntegrable_const hint hpt
  have hpow_eq : (t₂ - t₁) * (5 * (t₂ - t₁)) ^ (α - 1) = 5 ^ (α - 1) * (t₂ - t₁) ^ α := by
    rw [Real.mul_rpow (by norm_num) hh_pos.le, ← mul_assoc, mul_comm (t₂ - t₁) (5 ^ (α - 1)),
      mul_assoc, ← Real.rpow_one_add' hh_pos.le (by linarith [hα₀])]
    ring_nf
  have h5_ge : (1 / 5 : ℝ) ≤ 5 ^ (α - 1) := by
    have h1 : (5 : ℝ) ^ (-1 : ℝ) ≤ (5 : ℝ) ^ (α - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα₀])
    simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)] using h1
  have hmul : (1 / 5 : ℝ) * (t₂ - t₁) ^ α ≤ ∫ s in t₁..t₂, δ (γnp s) ^ (α - 1) := by
    calc
      (1 / 5 : ℝ) * (t₂ - t₁) ^ α ≤ 5 ^ (α - 1) * (t₂ - t₁) ^ α :=
        mul_le_mul_of_nonneg_right h5_ge (Real.rpow_nonneg hh_pos.le α)
      _ = (t₂ - t₁) * (5 * (t₂ - t₁)) ^ (α - 1) := hpow_eq.symm
      _ = ∫ _ in t₁..t₂, (5 * (t₂ - t₁)) ^ (α - 1) := by simp
      _ ≤ ∫ s in t₁..t₂, δ (γnp s) ^ (α - 1) := hconst_int
  linarith

private lemma isLipAlphaExtensionDomain_of_hasGehringMartioCurveBound {E : Type*}
    [NormedAddCommGroup E] {D : Set E} (hD_open : IsOpen D)
    (hD_conn : IsConnected D) (hfront : (frontier D).Nonempty) {α C_D : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hGM : HasGehringMartioCurveBound D α C_D) :
    IsLipAlphaExtensionDomain D α := by
  classical
  refine isLipAlphaExtensionDomain_iff.mpr ⟨hD_open, hD_conn, hfront, 1 + 12 * C_D,
    by linarith [hGM.nonneg], fun f hf_loc ↦ ?_⟩
  let K : ℝ := localHolderSeminormOn α f D
  have hK_nn : 0 ≤ K := localHolderSeminormOn_nonneg α f D
  refine holderSeminormOn_le_of_forall (mul_nonneg (by linarith [hGM.nonneg]) hK_nn)
    fun x hx y hy hne ↦ ?_
  refine (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne) α)).mpr ?_
  obtain ⟨γ, hγ, hbv, hmaps, hint_bound⟩ := (hasGehringMartioCurveBound_iff.mp hGM).2 x hx y hy
  let L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  let γnp : ℝ → E := naturalParameterization γ (Icc 0 1) 0
  have hspec := naturalParameterization_curveJoining_spec hγ hbv
  have hγnp_lip : LipschitzOnWith 1 γnp (Icc 0 L) := hspec.1
  have hγnp0 : γnp 0 = x := hspec.2.1
  have hγnpL : γnp L = y := hspec.2.2.1
  have hγnp_maps : MapsTo γnp (Icc 0 L) D := hspec.2.2.2.mono_right hmaps.image_subset
  have hL_pos : 0 < L := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ hne ?_
    rw [← hγnp0, ← hγnpL, ← h0]
  let δ : E → ℝ := fun z ↦ infDist z (frontier D)
  let t : ℕ → ℝ := greedySeq L (fun s ↦ δ (γnp s))
  obtain ⟨ht_mem, ht_mono, ht_step_le, ht_step_eq, N₀, htN₀⟩ :=
    exists_greedy_partition_eq hD_open hfront hL_pos.le hγnp_lip.continuousOn hγnp_maps
  have hex : ∃ n : ℕ, t n = L := ⟨N₀, htN₀⟩
  let N : ℕ := @Nat.find (fun n ↦ t n = L) (Classical.decPred _) hex
  have htN : t N = L := @Nat.find_spec (fun n ↦ t n = L) (Classical.decPred _) hex
  have ht_lt : ∀ k < N, t k < L := fun k hk ↦
    lt_of_le_of_ne (ht_mem k).2 (@Nat.find_min (fun n ↦ t n = L) (Classical.decPred _) hex k hk)
  have hstep_loc : ∀ k, |f (γnp (t k)) - f (γnp (t (k + 1)))| ≤ K * (t (k + 1) - t k) ^ α := by
    intro k
    rcases eq_or_ne (γnp (t k)) (γnp (t (k + 1))) with heq | hne_k
    · simp only [heq, sub_self, abs_zero]
      exact mul_nonneg hK_nn (Real.rpow_nonneg (sub_nonneg.mpr (ht_mono k)) α)
    · have hdist_le : dist (γnp (t k)) (γnp (t (k + 1))) ≤ t (k + 1) - t k := by
        have h1 := hγnp_lip.dist_le_mul (t k) (ht_mem k) (t (k + 1)) (ht_mem (k + 1))
        rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (ht_mono k))] at h1
        exact h1
      have hδk_pos : 0 < δ (γnp (t k)) :=
        _root_.Metric.infDist_frontier_pos_of_isOpen hD_open hfront (hγnp_maps (ht_mem k))
      have hdist_loc : dist (γnp (t k)) (γnp (t (k + 1))) < δ (γnp (t k)) / 2 :=
        (hdist_le.trans (ht_step_le k)).trans_lt (by linarith)
      have hloc := abs_sub_le_localHolderSeminormOn_mul_dist_rpow hf_loc
        (hγnp_maps (ht_mem k)) (hγnp_maps (ht_mem (k + 1))) hdist_loc
      exact hloc.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hdist_le hα₀.le) hK_nn)
  rcases Nat.lt_trichotomy N 1 with hN0 | hN1 | hN2
  · have hN_zero : N = 0 := by omega
    have ht0 : t 0 = 0 := rfl
    exact absurd (ht0 ▸ htN ▸ hN_zero ▸ rfl : (0 : ℝ) = L) hL_pos.ne
  · have hdist_xy : dist x y ≤ L := by
      rw [← hγnp0, ← hγnpL]
      have h1 := hγnp_lip.dist_le_mul 0 ⟨le_rfl, hL_pos.le⟩ L ⟨hL_pos.le, le_rfl⟩
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg hL_pos.le] using h1
    have hL_le : L ≤ δ x / 4 := by
      have h1 := ht_step_le 0
      change t 1 - t 0 ≤ δ (γnp (t 0)) / 4 at h1
      have ht0 : t 0 = 0 := rfl
      have ht1 : t 1 = L := hN1 ▸ htN
      rw [ht1, ht0, sub_zero, hγnp0] at h1
      exact h1
    have hδx_pos : 0 < δ x :=
      _root_.Metric.infDist_frontier_pos_of_isOpen hD_open hfront hx
    have hloc := abs_sub_le_localHolderSeminormOn_mul_dist_rpow hf_loc hx hy
      ((hdist_xy.trans hL_le).trans_lt (by linarith))
    have h1_le : (1 : ℝ) ≤ 1 + 12 * C_D := by linarith [hGM.nonneg]
    calc
      |f x - f y| ≤ K * dist x y ^ α := hloc
      _ = 1 * K * dist x y ^ α := by ring
      _ ≤ (1 + 12 * C_D) * K * dist x y ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le hK_nn)
          (Real.rpow_nonneg dist_nonneg α)
  · have htele : |f x - f y| ≤ ∑ k ∈ Finset.range N, |f (γnp (t k)) - f (γnp (t (k + 1)))| := by
      have hsum_sub : ∑ k ∈ Finset.range N, (f (γnp (t k)) - f (γnp (t (k + 1)))) =
          f (γnp (t 0)) - f (γnp (t N)) := Finset.sum_range_sub' (fun k ↦ f (γnp (t k))) N
      have ht0 : t 0 = 0 := rfl
      rw [← hγnp0, ← hγnpL, ← ht0, ← htN]
      rw [← hsum_sub]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsum_loc : ∑ k ∈ Finset.range N, |f (γnp (t k)) - f (γnp (t (k + 1)))| ≤
        K * ∑ k ∈ Finset.range N, (t (k + 1) - t k) ^ α := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hstep_loc k
    have hN_pos : 0 < N := by omega
    have hsplit_sum : ∑ k ∈ Finset.range N, (t (k + 1) - t k) ^ α =
        (∑ k ∈ Finset.range (N - 1), (t (k + 1) - t k) ^ α) + (t N - t (N - 1)) ^ α := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
      congr 1
      rw [show N - 1 + 1 = N by omega]
    have hlast_le : t N - t (N - 1) ≤ (5 / 4 : ℝ) * (t (N - 1) - t (N - 2)) := by
      have hNm1_lt : t (N - 1) < L := ht_lt (N - 1) (by omega)
      have hNm1_lt' : t (N - 2 + 1) < L := by rwa [show N - 2 + 1 = N - 1 by omega]
      have hNm2_eq : t (N - 1) = t (N - 2) + δ (γnp (t (N - 2))) / 4 := by
        have heq := ht_step_eq (N - 2) hNm1_lt'
        rwa [show N - 2 + 1 = N - 1 by omega] at heq
      have hδ_Nm2_eq : δ (γnp (t (N - 2))) = 4 * (t (N - 1) - t (N - 2)) := by linarith
      have hdist_last : dist (γnp (t (N - 1))) (γnp (t (N - 2))) ≤ t (N - 1) - t (N - 2) := by
        have h1 := hγnp_lip.dist_le_mul (t (N - 1)) (ht_mem (N - 1)) (t (N - 2)) (ht_mem (N - 2))
        have hle_t : t (N - 2) ≤ t (N - 1) := by
          have := ht_mono (N - 2)
          rwa [show N - 2 + 1 = N - 1 by omega] at this
        simpa only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_t)]
          using h1
      have hδ_Nm1_le : δ (γnp (t (N - 1))) ≤ 5 * (t (N - 1) - t (N - 2)) := by
        have h1 := (le_abs_self _).trans
          ((abs_infDist_frontier_sub_le D (γnp (t (N - 1))) (γnp (t (N - 2)))).trans hdist_last)
        linarith [hδ_Nm2_eq]
      have hN_step : t N - t (N - 1) ≤ δ (γnp (t (N - 1))) / 4 := by
        have h1 := ht_step_le (N - 1)
        rwa [show N - 1 + 1 = N by omega] at h1
      linarith
    have hle_Nm2 : t (N - 2) ≤ t (N - 1) := by
      have := ht_mono (N - 2)
      rwa [show N - 2 + 1 = N - 1 by omega] at this
    have hlast_rpow : (t N - t (N - 1)) ^ α ≤
        (5 / 4 : ℝ) * ∑ k ∈ Finset.range (N - 1), (t (k + 1) - t k) ^ α := by
      have h1 : (t N - t (N - 1)) ^ α ≤ ((5 / 4 : ℝ) * (t (N - 1) - t (N - 2))) ^ α :=
        Real.rpow_le_rpow (sub_nonneg.mpr (by rw [show N = N - 1 + 1 by omega]; exact ht_mono _))
          hlast_le hα₀.le
      have h2 : (5 / 4 : ℝ) ^ α ≤ 5 / 4 := by
        calc
          (5 / 4 : ℝ) ^ α ≤ (5 / 4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₁.le
          _ = 5 / 4 := Real.rpow_one _
      have h3 : (t (N - 1) - t (N - 2)) ^ α ≤
          ∑ k ∈ Finset.range (N - 1), (t (k + 1) - t k) ^ α := by
        have hmem_Nm2 : N - 2 ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
        have hsum_single := Finset.single_le_sum (f := fun k ↦ (t (k + 1) - t k) ^ α)
          (fun k _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (ht_mono k)) α) hmem_Nm2
        rwa [show N - 2 + 1 = N - 1 by omega] at hsum_single
      calc
        (t N - t (N - 1)) ^ α ≤ ((5 / 4 : ℝ) * (t (N - 1) - t (N - 2))) ^ α := h1
        _ = (5 / 4 : ℝ) ^ α * (t (N - 1) - t (N - 2)) ^ α :=
          Real.mul_rpow (by norm_num) (sub_nonneg.mpr hle_Nm2)
        _ ≤ (5 / 4 : ℝ) * ∑ k ∈ Finset.range (N - 1), (t (k + 1) - t k) ^ α :=
          mul_le_mul h2 h3 (Real.rpow_nonneg (sub_nonneg.mpr hle_Nm2) α) (by norm_num)
    have hcont_full : ContinuousOn (fun s ↦ δ (γnp s) ^ (α - 1)) (Icc 0 L) :=
      (continuousOn_infDist_frontier_rpow hD_open hfront (α - 1)).comp hγnp_lip.continuousOn
        hγnp_maps
    have hint_full : IntervalIntegrable (fun s ↦ δ (γnp s) ^ (α - 1)) volume 0 L := by
      rw [← uIcc_of_le hL_pos.le] at hcont_full
      exact hcont_full.intervalIntegrable
    have hsum_int : ∑ k ∈ Finset.range (N - 1), (t (k + 1) - t k) ^ α ≤
        5 * ∑ k ∈ Finset.range (N - 1), ∫ s in (t k)..(t (k + 1)), δ (γnp s) ^ (α - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < N - 1 := Finset.mem_range.mp hk
      exact interval_step_rpow_le_integral hD_open hfront hα₀ hα₁ hγnp_lip hγnp_maps
        (ht_mem k) (ht_mem (k + 1)) (ht_step_eq k (ht_lt (k + 1) (by omega)))
    have hsum_adj : ∑ k ∈ Finset.range (N - 1), ∫ s in (t k)..(t (k + 1)), δ (γnp s) ^ (α - 1) =
        ∫ s in (t 0)..(t (N - 1)), δ (γnp s) ^ (α - 1) := by
      refine intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ ?_
      exact hint_full.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hL_pos.le ▸ ht_mem k) (uIcc_of_le hL_pos.le ▸ ht_mem (k + 1)))
    have hint_le_full : ∫ s in (t 0)..(t (N - 1)), δ (γnp s) ^ (α - 1) ≤
        ∫ s in (0 : ℝ)..L, δ (γnp s) ^ (α - 1) := by
      have ht0_eq : t 0 = 0 := rfl
      rw [ht0_eq]
      exact intervalIntegral.integral_mono_interval le_rfl (ht_mem (N - 1)).1 (ht_mem (N - 1)).2
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg infDist_nonneg _) hint_full
    have hint_eq_rdi : ∫ s in (0 : ℝ)..L, δ (γnp s) ^ (α - 1) =
        rectifiableDensityIntegral (fun z ↦ infDist z (frontier D) ^ (α - 1)) γ 0 1 :=
      (rectifiableDensityIntegral_eq_integral (fun z ↦ infDist z (frontier D) ^ (α - 1))
        zero_le_one hbv).symm
    have htotal_rpow : ∑ k ∈ Finset.range N, (t (k + 1) - t k) ^ α ≤
        (45 / 4 : ℝ) * (C_D * dist x y ^ α) := by
      calc
        ∑ k ∈ Finset.range N, (t (k + 1) - t k) ^ α
            ≤ (9 / 4 : ℝ) * ∑ k ∈ Finset.range (N - 1), (t (k + 1) - t k) ^ α := by
              rw [hsplit_sum]; linarith
        _ ≤ (9 / 4 : ℝ) * (5 * ∫ s in (0 : ℝ)..L, δ (γnp s) ^ (α - 1)) := by
              gcongr
              exact hsum_int.trans
                (mul_le_mul_of_nonneg_left (hsum_adj ▸ hint_le_full) (by norm_num))
        _ = (45 / 4 : ℝ) *
              rectifiableDensityIntegral (fun z ↦ infDist z (frontier D) ^ (α - 1)) γ 0 1 := by
              rw [hint_eq_rdi]; ring
        _ ≤ (45 / 4 : ℝ) * (C_D * dist x y ^ α) := by gcongr
    have hconst_le : (45 / 4 : ℝ) * C_D ≤ 1 + 12 * C_D := by linarith [hGM.nonneg]
    calc
      |f x - f y| ≤ K * ∑ k ∈ Finset.range N, (t (k + 1) - t k) ^ α := htele.trans hsum_loc
      _ ≤ K * ((45 / 4 : ℝ) * (C_D * dist x y ^ α)) :=
          mul_le_mul_of_nonneg_left htotal_rpow hK_nn
      _ = ((45 / 4 : ℝ) * C_D) * K * dist x y ^ α := by ring
      _ ≤ (1 + 12 * C_D) * K * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hK_nn)
            (Real.rpow_nonneg dist_nonneg α)

private lemma exists_hasGehringMartioCurveBound_of_isLipAlphaExtensionDomain {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {α : ℝ} (hα₁ : α < 1)
    (hD : IsLipAlphaExtensionDomain D α) :
    ∃ C_D : ℝ, HasGehringMartioCurveBound D α C_D := by
  obtain ⟨hD_open, hD_conn, hfront, M, hM_pos, hM_bound⟩ := isLipAlphaExtensionDomain_iff.mp hD
  let ρ : E → ℝ := fun z ↦ infDist z (frontier D) ^ (α - 1)
  have hρ_cont : ContinuousOn ρ D := continuousOn_infDist_frontier_rpow hD_open hfront (α - 1)
  have hρ_nn : ∀ z, 0 ≤ ρ z := fun z ↦ Real.rpow_nonneg infDist_nonneg _
  refine ⟨2 * M, hasGehringMartioCurveBound_iff.mpr ⟨by linarith, fun x hx y hy ↦ ?_⟩⟩
  rcases eq_or_ne x y with rfl | hne
  · refine ⟨fun _ ↦ x, ⟨continuousOn_const, rfl, rfl⟩, boundedVariationOn_const_Icc x,
      fun _ _ ↦ hx, ?_⟩
    rw [rectifiableDensityIntegral_eq_integral ρ zero_le_one (boundedVariationOn_const_Icc x)]
    have hvar0 : eVariationOn (fun _ : ℝ ↦ x) (Icc 0 1) = 0 :=
      eVariationOn.constant_on fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ ha.symm.trans hb
    rw [hvar0, ENNReal.toReal_zero, intervalIntegral.integral_same, dist_self]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl α)
  · let adm (z : E) : Set ℝ := {r | ∃ γ : ℝ → E,
      TauCeti.IsCurveJoining γ x z ∧ BoundedVariationOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) D ∧
        r = rectifiableDensityIntegral ρ γ 0 1}
    let u : E → ℝ := fun z ↦ sInf (adm z)
    have hadm_ne : ∀ z ∈ D, (adm z).Nonempty := fun z hz ↦ by
      obtain ⟨γ, hγ, hbv, hmaps⟩ :=
        exists_isCurveJoining_boundedVariationOn_of_isOpen_isConnected hD_open hD_conn hx hz
      exact ⟨_, γ, hγ, hbv, hmaps, rfl⟩
    have hadm_bdd : ∀ z, BddBelow (adm z) := fun z ↦
      ⟨0, fun r hr ↦ by
        rcases hr with ⟨γ, _, _, _, rfl⟩
        exact rectifiableDensityIntegral_nonneg hρ_nn γ 0 1⟩
    have hu_nn : ∀ z, 0 ≤ u z := fun z ↦ Real.sInf_nonneg fun r hr ↦ by
      rcases hr with ⟨γ, _, _, _, rfl⟩
      exact rectifiableDensityIntegral_nonneg hρ_nn γ 0 1
    have hux_zero : u x = 0 := by
      refine le_antisymm ?_ (hu_nn x)
      have h0_mem : (0 : ℝ) ∈ adm x := by
        refine ⟨fun _ ↦ x, ⟨continuousOn_const, rfl, rfl⟩, boundedVariationOn_const_Icc x,
          fun _ _ ↦ hx, ?_⟩
        rw [rectifiableDensityIntegral_eq_integral ρ zero_le_one (boundedVariationOn_const_Icc x)]
        have hvar0 : eVariationOn (fun _ : ℝ ↦ x) (Icc 0 1) = 0 :=
          eVariationOn.constant_on fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ ha.symm.trans hb
        rw [hvar0, ENNReal.toReal_zero, intervalIntegral.integral_same]
      exact csInf_le (hadm_bdd x) h0_mem
    have hseg_bound : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → dist p q < infDist p (frontier D) / 2 →
        u q ≤ u p + dist p q ^ α ∧ u p ≤ u q + dist p q ^ α := by
      intro p hp q hq hpq hdist_pq
      have hδp_pos : 0 < infDist p (frontier D) :=
        _root_.Metric.infDist_frontier_pos_of_isOpen hD_open hfront hp
      have hp_ball : p ∈ _root_.Metric.ball p (infDist p (frontier D)) := mem_ball_self hδp_pos
      have hq_ball : q ∈ _root_.Metric.ball p (infDist p (frontier D)) := by
        rw [mem_ball, dist_comm]
        exact hdist_pq.trans (half_lt_self hδp_pos)
      have hseg_pq_maps : MapsTo (AffineMap.lineMap (k := ℝ) p q) (Icc 0 1) D := fun t ht ↦
        _root_.Metric.ball_infDist_frontier_subset_of_isOpen hD_open hp
          ((convex_ball p (infDist p (frontier D))).mapsTo_lineMap hp_ball hq_ball ht)
      have hseg_qp_maps : MapsTo (AffineMap.lineMap (k := ℝ) q p) (Icc 0 1) D := fun t ht ↦
        _root_.Metric.ball_infDist_frontier_subset_of_isOpen hD_open hp
          ((convex_ball p (infDist p (frontier D))).mapsTo_lineMap hq_ball hp_ball ht)
      have hseg_pq_int :
          rectifiableDensityIntegral ρ (AffineMap.lineMap (k := ℝ) p q) 0 1 ≤ dist p q ^ α := by
        have hseg := TauCeti.isGeodesicSegment_lineMap (V := E) (P := E) p q
        have hbv_seg : BoundedVariationOn (AffineMap.lineMap (k := ℝ) p q) (Icc 0 1) :=
          (isCurveJoining_and_bv_lineMap p q).2
        have hρ_le : ∀ w ∈ AffineMap.lineMap (k := ℝ) p q '' Icc 0 1, ρ w ≤ dist p q ^ (α - 1) := by
          rintro w ⟨t, ht, rfl⟩
          have hdw : dist p (AffineMap.lineMap (k := ℝ) p q t) < infDist p (frontier D) / 2 := by
            rw [hseg.dist_source_apply ht]
            exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hdist_pq
          have hδw : dist p q < infDist (AffineMap.lineMap (k := ℝ) p q t) (frontier D) := by
            have hosc := abs_infDist_frontier_sub_le D p (AffineMap.lineMap (k := ℝ) p q t)
            have hsub : infDist p (frontier D) -
                infDist (AffineMap.lineMap (k := ℝ) p q t) (frontier D) ≤
                dist p (AffineMap.lineMap (k := ℝ) p q t) := (le_abs_self _).trans hosc
            linarith
          exact Real.rpow_le_rpow_of_nonpos (dist_pos.mpr hpq) hδw.le (sub_nonpos.mpr hα₁.le)
        calc
          rectifiableDensityIntegral ρ (AffineMap.lineMap (k := ℝ) p q) 0 1
              ≤ dist p q ^ (α - 1) *
                  (eVariationOn (AffineMap.lineMap (k := ℝ) p q) (Icc 0 1)).toReal :=
            rectifiableDensityIntegral_le_const_mul_length zero_le_one
              hseg.isCurveJoining.continuousOn hbv_seg
              (hρ_cont.mono hseg_pq_maps.image_subset) hρ_le
          _ = dist p q ^ (α - 1) * dist p q := by
            rw [hseg.eVariationOn_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
          _ = dist p q ^ α := by
            rw [← Real.rpow_add_one (dist_pos.mpr hpq).ne' (α - 1)]
            ring_nf
      have hseg_qp_int :
          rectifiableDensityIntegral ρ (AffineMap.lineMap (k := ℝ) q p) 0 1 ≤ dist p q ^ α := by
        have hseg_pq := TauCeti.isGeodesicSegment_lineMap (V := E) (P := E) p q
        have hbv_pq : BoundedVariationOn (AffineMap.lineMap (k := ℝ) p q) (Icc 0 1) :=
          (isCurveJoining_and_bv_lineMap p q).2
        have hcomp : AffineMap.lineMap (k := ℝ) q p =
            AffineMap.lineMap (k := ℝ) p q ∘ (fun t : ℝ ↦ 1 - t) := by
          ext t
          simp [AffineMap.lineMap_apply_module']
          module
        have hcont_rev : ContinuousOn (fun t : ℝ ↦ 1 - t) (Icc 0 1) :=
          continuousOn_const.sub continuousOn_id
        rw [hcomp, rectifiableDensityIntegral_comp_of_antitoneOn ρ zero_le_one zero_le_one
          hseg_pq.isCurveJoining.continuousOn hbv_pq hcont_rev
          (fun _ _ _ _ hst ↦ by linarith) (by norm_num) (by norm_num)]
        exact hseg_pq_int
      have hadm_concat : ∀ (a b : E), a ∈ D →
          MapsTo (AffineMap.lineMap (k := ℝ) a b) (Icc 0 1) D →
          rectifiableDensityIntegral ρ (AffineMap.lineMap (k := ℝ) a b) 0 1 ≤ dist p q ^ α →
          u b ≤ u a + dist p q ^ α := by
        intro a b ha hseg_maps hseg_int_ab
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨r, ⟨γ, hγ, hbv, hmaps, rfl⟩, hr_lt⟩ :=
          (csInf_lt_iff (hadm_bdd a) (hadm_ne a ha)).mp (lt_add_of_pos_right (u a) hε)
        obtain ⟨hseg_join, hbv_seg⟩ := isCurveJoining_and_bv_lineMap a b
        obtain ⟨hbv_cat, hint_cat⟩ := boundedVariationOn_and_rectifiableDensityIntegral_curveConcat
          hγ hseg_join hbv hbv_seg (hρ_cont.mono hmaps.image_subset)
          (hρ_cont.mono hseg_maps.image_subset)
        have hmem_b :
            rectifiableDensityIntegral ρ (curveConcat γ (AffineMap.lineMap (k := ℝ) a b)) 0 1 ∈
              adm b :=
          ⟨curveConcat γ (AffineMap.lineMap (k := ℝ) a b),
            isCurveJoining_curveConcat hγ hseg_join, hbv_cat,
            mapsTo_curveConcat hmaps hseg_maps, rfl⟩
        calc
          u b ≤ rectifiableDensityIntegral ρ
              (curveConcat γ (AffineMap.lineMap (k := ℝ) a b)) 0 1 :=
            csInf_le (hadm_bdd b) hmem_b
          _ = rectifiableDensityIntegral ρ γ 0 1 +
                rectifiableDensityIntegral ρ (AffineMap.lineMap (k := ℝ) a b) 0 1 := hint_cat
          _ < (u a + ε) + dist p q ^ α := add_lt_add_of_lt_of_le hr_lt hseg_int_ab
          _ = u a + dist p q ^ α + ε := by ring
      exact ⟨hadm_concat p q hp hseg_pq_maps hseg_pq_int,
        hadm_concat q p hq hseg_qp_maps hseg_qp_int⟩
    have hu_loc : IsLocalHolderOn α u D ∧ localHolderSeminormOn α u D ≤ 1 := by
      refine localHolderSeminormOn_le_of_forall zero_le_one fun p hp q hq hpq hdist_pq ↦ ?_
      obtain ⟨h1, h2⟩ := hseg_bound p hp q hq hpq hdist_pq
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hpq) α)).mpr
        (by rw [one_mul]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    obtain ⟨hu_glob, hu_bound⟩ := hM_bound u hu_loc.1
    have huy_le : u y ≤ M * dist x y ^ α := by
      have h1 := abs_sub_le_holderSeminormOn_mul_dist_rpow hu_glob hx hy
      rw [hux_zero, zero_sub, abs_neg, abs_of_nonneg (hu_nn y)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (hu_bound.trans (mul_le_of_le_one_right hM_pos.le hu_loc.2))
        (Real.rpow_nonneg dist_nonneg α))
    have hlt_2M : u y < 2 * M * dist x y ^ α := by
      have hpos : 0 < M * dist x y ^ α :=
        mul_pos hM_pos (Real.rpow_pos_of_pos (dist_pos.mpr hne) α)
      linarith
    obtain ⟨r, ⟨γ, hγ, hbv, hmaps, rfl⟩, hr_lt⟩ :=
      (csInf_lt_iff (hadm_bdd y) (hadm_ne y hy)).mp hlt_2M
    exact ⟨γ, hγ, hbv, hmaps, hr_lt.le⟩

/-- **Gehring--Martio equivalence**: for an open connected subset $D \subseteq E$ with nonempty
frontier in a real normed space $E$ and $0 < \alpha < 1$, $D$ is a $\mathrm{Lip}_\alpha$-extension
domain if and only if there exists $C_D \ge 0$ such that
`PaperLib.Metric.HasGehringMartioCurveBound D α C_D`. -/
theorem isLipAlphaExtensionDomain_iff_exists_hasGehringMartioCurveBound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hfront : (frontier D).Nonempty) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsLipAlphaExtensionDomain D α ↔ ∃ C_D : ℝ, HasGehringMartioCurveBound D α C_D :=
  ⟨exists_hasGehringMartioCurveBound_of_isLipAlphaExtensionDomain hα₁,
    fun ⟨_, hGM⟩ ↦ isLipAlphaExtensionDomain_of_hasGehringMartioCurveBound hD_open hD_conn
      hfront hα₀ hα₁ hGM⟩

end GehringMartioCriterion

/-! ### Gradient-to-Global-Hölder proposition -/

section GradientToHolder

/-- **Normed-space gradient-to-global-Hölder proposition**: if an open set $D \subseteq E$ in a
finite-dimensional real normed space has nonempty frontier and satisfies
`PaperLib.Metric.HasGehringMartioCurveBound D α C_D` with $0 < \alpha < 1$, and $f : E \to F$ into
a real normed space $F$ is differentiable on $D$ with
$\|Df(z)\| \le C_f\,\mathrm{infDist}(z, \partial D)^{\alpha - 1}$ for all $z \in D$, then
$\|f(x) - f(y)\| \le C_D C_f\,\mathrm{dist}(x, y)^\alpha$ for all $x, y \in D$. -/
theorem norm_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} (hD_open : IsOpen D)
    (hfront : (frontier D).Nonempty) {α C_D : ℝ} (hGM : HasGehringMartioCurveBound D α C_D)
    (hα₀ : 0 < α) (hα₁ : α < 1) {f : E → F} {C_f : ℝ} (hf_diff : DifferentiableOn ℝ f D)
    (hCf : 0 ≤ C_f)
    (hf_bound : ∀ z ∈ D, ‖fderiv ℝ f z‖ ≤ C_f * infDist z (frontier D) ^ (α - 1)) :
    ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ C_D * C_f * dist x y ^ α := by
  intro x hx y hy
  obtain ⟨γ, hγ, hbv, hmaps, hint_bound⟩ := (hasGehringMartioCurveBound_iff.mp hGM).2 x hx y hy
  let L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  let γnp : ℝ → E := naturalParameterization γ (Icc 0 1) 0
  have hspec := naturalParameterization_curveJoining_spec hγ hbv
  have hγnp_lip : LipschitzOnWith 1 γnp (Icc 0 L) := hspec.1
  have hγnp0 : γnp 0 = x := hspec.2.1
  have hγnpL : γnp L = y := hspec.2.2.1
  have hγnp_maps : MapsTo γnp (Icc 0 L) D := hspec.2.2.2.mono_right hmaps.image_subset
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hxy : x = y := by rw [← hγnp0, ← hγnpL, ← hL0]
    subst hxy
    simp only [sub_self, norm_zero, dist_self]
    exact mul_nonneg (mul_nonneg hGM.nonneg hCf) (Real.rpow_nonneg le_rfl α)
  · have hK_comp : IsCompact (γnp '' Icc 0 L) :=
      isCompact_Icc.image_of_continuousOn hγnp_lip.continuousOn
    have hK_ne : (γnp '' Icc 0 L).Nonempty := ⟨γnp 0, 0, ⟨le_rfl, hL_nn⟩, rfl⟩
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_comp.exists_isMinOn hK_ne
      (continuous_infDist_pt (frontier D)).continuousOn
    have hz₀_D : z₀ ∈ D := by
      rcases hz₀_mem with ⟨s, hs, rfl⟩
      exact hγnp_maps hs
    let δ₀ : ℝ := infDist z₀ (frontier D)
    have hδ₀_pos : 0 < δ₀ :=
      _root_.Metric.infDist_frontier_pos_of_isOpen hD_open hfront hz₀_D
    let r : ℝ := δ₀ / 2
    have hr_pos : 0 < r := half_pos hδ₀_pos
    let M : ℝ := C_f * r ^ (α - 1)
    have hM_nn : 0 ≤ M := mul_nonneg hCf (Real.rpow_nonneg hr_pos.le _)
    have hloc_lip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, |s - t| < r →
        ‖f (γnp t) - f (γnp s)‖ ≤ M * |t - s| := by
      intro s hs t ht hst
      have hdist_st : dist (γnp s) (γnp t) < r := by
        have h1 := hγnp_lip.dist_le_mul s hs t ht
        simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
        exact h1.trans_lt hst
      have hδs : δ₀ ≤ infDist (γnp s) (frontier D) := hz₀_min (mem_image_of_mem γnp hs)
      have hr_le_δs : r ≤ infDist (γnp s) (frontier D) := by
        dsimp only [r]
        linarith [hδs, hδ₀_pos]
      have hr_lt_δs : r < infDist (γnp s) (frontier D) := by
        dsimp only [r]
        linarith [hδs, hδ₀_pos]
      have hball_sub : _root_.Metric.ball (γnp s) r ⊆ D := fun w hw ↦
        _root_.Metric.ball_infDist_frontier_subset_of_isOpen hD_open (hγnp_maps hs)
          (mem_ball.mpr ((mem_ball.mp hw).trans_le hr_lt_δs.le))
      have hdiff_ball : ∀ w ∈ _root_.Metric.ball (γnp s) r, DifferentiableAt ℝ f w := fun w hw ↦
        hf_diff.differentiableAt (hD_open.mem_nhds (hball_sub hw))
      have hbound_ball : ∀ w ∈ _root_.Metric.ball (γnp s) r, ‖fderiv ℝ f w‖ ≤ M := fun w hw ↦ by
        have hwD : w ∈ D := hball_sub hw
        have hδw : r ≤ infDist w (frontier D) := by
          have hosc := abs_infDist_frontier_sub_le D (γnp s) w
          have hsub : infDist (γnp s) (frontier D) - infDist w (frontier D) ≤ dist (γnp s) w :=
            (le_abs_self _).trans hosc
          have hdw : dist (γnp s) w < r := by simpa only [mem_ball, dist_comm] using hw
          dsimp only [r] at *
          linarith
        have hrpow_le : infDist w (frontier D) ^ (α - 1) ≤ r ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hr_pos hδw (sub_nonpos.mpr hα₁.le)
        exact (hf_bound w hwD).trans (mul_le_mul_of_nonneg_left hrpow_le hCf)
      have hmv := (convex_ball (γnp s) r).norm_image_sub_le_of_norm_fderiv_le hdiff_ball hbound_ball
        (mem_ball_self hr_pos) (mem_ball.mpr (by rwa [dist_comm]))
      have hdist_ts : ‖γnp t - γnp s‖ ≤ |t - s| := by
        rw [← dist_eq_norm]
        simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hγnp_lip.dist_le_mul t ht s hs
      exact hmv.trans (mul_le_mul_of_nonneg_left hdist_ts hM_nn)
    have hcomp_lip : LipschitzOnWith ⟨M, hM_nn⟩ (f ∘ γnp) (Icc 0 L) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      wlog hst : s ≤ t generalizing s t
      · rw [dist_comm, Real.dist_eq, abs_sub_comm]
        simpa only [Real.dist_eq] using this t ht s hs (le_of_not_ge hst)
      rcases eq_or_lt_of_le hst with rfl | hst_lt
      · simp
      · let k : ℕ := Nat.floor ((t - s) / r) + 1
        have hk_pos : 0 < (k : ℝ) := by positivity
        have hk_gt : (t - s) / r < (k : ℝ) := by
          simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((t - s) / r)
        have hstep_lt : (t - s) / (k : ℝ) < r := (div_lt_comm₀ hr_pos hk_pos).mp hk_gt
        let u : ℕ → ℝ := fun i ↦ s + (i : ℝ) / (k : ℝ) * (t - s)
        have hu_mem : ∀ i ≤ k, u i ∈ Icc 0 L := fun i hi ↦ by
          have hi0 : 0 ≤ (i : ℝ) / (k : ℝ) := by positivity
          have hi1 : (i : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hi)
          have hus : s ≤ u i := le_add_of_nonneg_right (mul_nonneg hi0 (sub_nonneg.mpr hst))
          have hut : u i ≤ t := by
            dsimp only [u]
            nlinarith [sub_nonneg.mpr hst]
          exact ⟨hs.1.trans hus, hut.trans ht.2⟩
        have hu0 : u 0 = s := by simp [u]
        have huk : u k = t := by
          dsimp only [u]
          rw [div_self hk_pos.ne', one_mul, add_sub_cancel]
        have hsum_sub : ∑ i ∈ Finset.range k, (f (γnp (u (i + 1))) - f (γnp (u i))) =
            f (γnp t) - f (γnp s) := by
          rw [← huk, ← hu0]
          exact Finset.sum_range_sub (fun i ↦ f (γnp (u i))) k
        have hsum_step : ∑ i ∈ Finset.range k, (u (i + 1) - u i) = t - s := by
          rw [← huk, ← hu0]
          exact Finset.sum_range_sub u k
        have hterm : ∀ i ∈ Finset.range k,
            ‖f (γnp (u (i + 1))) - f (γnp (u i))‖ ≤ M * (u (i + 1) - u i) := by
          intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          have hdiff_eq : u (i + 1) - u i = (t - s) / (k : ℝ) := by
            dsimp only [u]
            push_cast
            ring
          have hdiff_nn : 0 ≤ u (i + 1) - u i := by rw [hdiff_eq]; positivity
          have h1 := hloc_lip (u i) (hu_mem i hik.le) (u (i + 1)) (hu_mem (i + 1) hik)
            (by rw [abs_sub_comm, abs_of_nonneg hdiff_nn, hdiff_eq]; exact hstep_lt)
          rwa [abs_of_nonneg hdiff_nn] at h1
        rw [dist_comm, dist_eq_norm, Function.comp_apply, Function.comp_apply, ← hsum_sub,
          Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
        calc
          ‖∑ i ∈ Finset.range k, (f (γnp (u (i + 1))) - f (γnp (u i)))‖
              ≤ ∑ i ∈ Finset.range k, ‖f (γnp (u (i + 1))) - f (γnp (u i))‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range k, M * (u (i + 1) - u i) := Finset.sum_le_sum hterm
          _ = M * (t - s) := by rw [← Finset.mul_sum, hsum_step]
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (f (γnp L) - f (γnp 0))
    change φ (f (γnp L) - f (γnp 0)) = ‖f (γnp L) - f (γnp 0)‖ at hφ_eq
    let g : ℝ → ℝ := φ ∘ f ∘ γnp
    have hg_lip : LipschitzOnWith ⟨M, hM_nn⟩ g (Icc 0 L) := by
      have hφ_lip : LipschitzWith 1 φ := by
        refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
        exact (φ.le_opNorm (a - b)).trans (mul_le_of_le_one_left (norm_nonneg _) hφ_norm)
      exact (one_mul (⟨M, hM_nn⟩ : ℝ≥0)) ▸ hφ_lip.comp_lipschitzOnWith hcomp_lip
    have hg_ac : AbsolutelyContinuousOnInterval g 0 L := by
      rw [← uIcc_of_le hL_nn] at hg_lip
      exact hg_lip.absolutelyContinuousOnInterval
    have hg_ftc : ∫ s in (0 : ℝ)..L, deriv g s = g L - g 0 := hg_ac.integral_deriv_eq_sub
    have hnorm_eq_int : ‖f y - f x‖ = ∫ s in Ioc 0 L, deriv g s := by
      rw [← hγnp0, ← hγnpL, ← hφ_eq, map_sub]
      change g L - g 0 = ∫ s in Ioc 0 L, deriv g s
      rw [← hg_ftc, intervalIntegral.integral_of_le hL_nn]
    have hunit : HasUnitSpeedOn γnp (uIcc 0 L) := by
      rw [uIcc_of_le hL_nn]
      exact hbv.hasUnitSpeedOn_naturalParameterization hγ.continuousOn zero_le_one
    have hae_γnp : ∀ᵐ s ∂volume.restrict (Ioc 0 L),
        DifferentiableAt ℝ γnp s ∧ ‖deriv γnp s‖ = 1 := by
      have h1 := hunit.ae_norm_deriv_eq
      rw [uIcc_of_le hL_nn, ← restrict_Ioc_eq_restrict_Icc] at h1
      simpa only [NNReal.coe_one] using h1
    have hae_bound : ∀ᵐ s ∂volume.restrict (Ioc 0 L),
        deriv g s ≤ C_f * infDist (γnp s) (frontier D) ^ (α - 1) := by
      filter_upwards [hae_γnp, ae_restrict_mem measurableSet_Ioc] with s ⟨hs_diff, hs_norm⟩ hs_mem
      have hs_Icc : s ∈ Icc 0 L := Ioc_subset_Icc_self hs_mem
      have hf_at : DifferentiableAt ℝ f (γnp s) :=
        hf_diff.differentiableAt (hD_open.mem_nhds (hγnp_maps hs_Icc))
      have hfg_at : HasDerivAt g (φ (fderiv ℝ f (γnp s) (deriv γnp s))) s := by
        have h1 : HasFDerivAt (fun v ↦ φ (f v)) (φ.comp (fderiv ℝ f (γnp s))) (γnp s) :=
          φ.hasFDerivAt.comp (γnp s) hf_at.hasFDerivAt
        exact h1.comp_hasDerivAt s hs_diff.hasDerivAt
      rw [hfg_at.deriv]
      calc
        φ (fderiv ℝ f (γnp s) (deriv γnp s))
            ≤ ‖φ (fderiv ℝ f (γnp s) (deriv γnp s))‖ := Real.le_norm_self _
        _ ≤ ‖φ‖ * ‖fderiv ℝ f (γnp s) (deriv γnp s)‖ := φ.le_opNorm _
        _ ≤ 1 * (‖fderiv ℝ f (γnp s)‖ * ‖deriv γnp s‖) :=
          mul_le_mul hφ_norm ((fderiv ℝ f (γnp s)).le_opNorm (deriv γnp s))
            (norm_nonneg _) zero_le_one
        _ = ‖fderiv ℝ f (γnp s)‖ := by rw [hs_norm, mul_one, one_mul]
        _ ≤ C_f * infDist (γnp s) (frontier D) ^ (α - 1) := hf_bound _ (hγnp_maps hs_Icc)
    have hint_g : IntegrableOn (deriv g) (Ioc 0 L) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hL_nn).mp hg_ac.intervalIntegrable_deriv
    have hint_rhs :
        IntegrableOn (fun s ↦ C_f * infDist (γnp s) (frontier D) ^ (α - 1)) (Ioc 0 L) := by
      have hcont_rhs : ContinuousOn (fun s ↦ C_f * infDist (γnp s) (frontier D) ^ (α - 1))
          (Icc 0 L) :=
        continuousOn_const.mul
          ((continuousOn_infDist_frontier_rpow hD_open hfront (α - 1)).comp hγnp_lip.continuousOn
            hγnp_maps)
      exact hcont_rhs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_mono : ∫ s in Ioc 0 L, deriv g s ≤
        ∫ s in Ioc 0 L, C_f * infDist (γnp s) (frontier D) ^ (α - 1) :=
      MeasureTheory.integral_mono_ae hint_g hint_rhs hae_bound
    have hrhs_eq : ∫ s in Ioc 0 L, C_f * infDist (γnp s) (frontier D) ^ (α - 1) =
        C_f * rectifiableDensityIntegral (fun z ↦ infDist z (frontier D) ^ (α - 1)) γ 0 1 := by
      rw [← intervalIntegral.integral_of_le hL_nn, intervalIntegral.integral_const_mul,
        rectifiableDensityIntegral_eq_integral _ zero_le_one hbv]
    rw [norm_sub_rev]
    calc
      ‖f y - f x‖ = ∫ s in Ioc 0 L, deriv g s := hnorm_eq_int
      _ ≤ C_f * rectifiableDensityIntegral (fun z ↦ infDist z (frontier D) ^ (α - 1)) γ 0 1 :=
          hint_mono.trans_eq hrhs_eq
      _ ≤ C_f * (C_D * dist x y ^ α) := mul_le_mul_of_nonneg_left hint_bound hCf
      _ = C_D * C_f * dist x y ^ α := by ring

/-- **Real-valued gradient-to-global-Hölder proposition** under the Gehring--Martio curve bound:
if an open set $D \subseteq E$ in a finite-dimensional real normed space has nonempty frontier and
satisfies `PaperLib.Metric.HasGehringMartioCurveBound D α C_D` ($0 < \alpha < 1$), and
$f : E \to \mathbb{R}$ is differentiable on $D$ with
$\|Df(z)\| \le C_f\,\mathrm{infDist}(z, \partial D)^{\alpha - 1}$ on $D$, then
$|f(x) - f(y)| \le C_D C_f\,\mathrm{dist}(x, y)^\alpha$ for all $x, y \in D$. -/
theorem abs_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E}
    (hD_open : IsOpen D) (hfront : (frontier D).Nonempty) {α C_D : ℝ}
    (hGM : HasGehringMartioCurveBound D α C_D) (hα₀ : 0 < α) (hα₁ : α < 1) {f : E → ℝ}
    {C_f : ℝ} (hf_diff : DifferentiableOn ℝ f D) (hCf : 0 ≤ C_f)
    (hf_bound : ∀ z ∈ D, ‖fderiv ℝ f z‖ ≤ C_f * infDist z (frontier D) ^ (α - 1)) :
    ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ C_D * C_f * dist x y ^ α := by
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using
    norm_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le hD_open hfront hGM hα₀ hα₁
      hf_diff hCf hf_bound x hx y hy

/-- Global $\alpha$-Hölder seminorm consequence of
`PaperLib.Metric.abs_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le`. -/
theorem isGlobalHolderOn_of_hasGehringMartioCurveBound_of_norm_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E}
    (hD_open : IsOpen D) (hfront : (frontier D).Nonempty) {α C_D : ℝ}
    (hGM : HasGehringMartioCurveBound D α C_D) (hα₀ : 0 < α) (hα₁ : α < 1) {f : E → ℝ}
    {C_f : ℝ} (hf_diff : DifferentiableOn ℝ f D) (hCf : 0 ≤ C_f)
    (hf_bound : ∀ z ∈ D, ‖fderiv ℝ f z‖ ≤ C_f * infDist z (frontier D) ^ (α - 1)) :
    IsGlobalHolderOn α f D ∧ holderSeminormOn α f D ≤ C_D * C_f := by
  refine holderSeminormOn_le_of_forall (mul_nonneg hGM.nonneg hCf) fun x hx y hy hne ↦ ?_
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne) α)).mpr
    (abs_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le hD_open hfront hGM hα₀ hα₁
      hf_diff hCf hf_bound x hx y hy)

/-- **Gradient-to-global-Hölder proposition on $\mathrm{Lip}_\alpha$-extension domains**:
if $D \subseteq E$ is a $\mathrm{Lip}_\alpha$-extension domain ($0 < \alpha < 1$)
in a finite-dimensional real inner product space $E$, and $f : E \to \mathbb{R}$ is differentiable
on $D$ with $\|\nabla f(z)\| \le C_f\,\mathrm{infDist}(z, \partial D)^{\alpha - 1}$ for all
$z \in D$, then there exists $C_D \ge 0$ satisfying
`PaperLib.Metric.HasGehringMartioCurveBound D α C_D` such that
$|f(x) - f(y)| \le C_D C_f\,\mathrm{dist}(x, y)^\alpha$ for all $x, y \in D$ (and in particular
`PaperLib.Metric.IsGlobalHolderOn α f D`). -/
theorem abs_sub_le_of_isLipAlphaExtensionDomain_of_norm_gradient_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E}
    {α : ℝ} (hD : IsLipAlphaExtensionDomain D α) (hα₀ : 0 < α) (hα₁ : α < 1) {f : E → ℝ}
    {C_f : ℝ} (hf_diff : DifferentiableOn ℝ f D) (hCf : 0 ≤ C_f)
    (hgrad : ∀ z ∈ D, ‖∇ f z‖ ≤ C_f * infDist z (frontier D) ^ (α - 1)) :
    ∃ C_D : ℝ, HasGehringMartioCurveBound D α C_D ∧
      ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ C_D * C_f * dist x y ^ α := by
  obtain ⟨C_D, hGM⟩ := exists_hasGehringMartioCurveBound_of_isLipAlphaExtensionDomain hα₁ hD
  have hf_bound : ∀ z ∈ D, ‖fderiv ℝ f z‖ ≤ C_f * infDist z (frontier D) ^ (α - 1) := by
    intro z hz
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    exact hgrad z hz
  exact ⟨C_D, hGM, abs_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le hD.isOpen
    hD.frontier_nonempty hGM hα₀ hα₁ hf_diff hCf hf_bound⟩

end GradientToHolder

/-! ### Positive and negative witnesses on $\mathbb{R}$ -/

section Witnesses

private lemma rectifiableDensityIntegral_lineMap_Ioi_le {x y α : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    rectifiableDensityIntegral (fun z : ℝ ↦ infDist z (frontier (Ioi (0 : ℝ))) ^ (α - 1))
      (AffineMap.lineMap x y) 0 1 ≤ (1 / α) * dist x y ^ α := by
  let γ := AffineMap.lineMap (k := ℝ) x y
  have hseg := TauCeti.isGeodesicSegment_lineMap (V := ℝ) (P := ℝ) x y
  have hbv : BoundedVariationOn γ (Icc 0 1) := (isCurveJoining_and_bv_lineMap x y).2
  have hL : (eVariationOn γ (Icc 0 1)).toReal = y - x := by
    rw [hseg.eVariationOn_eq, edist_dist, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy), ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  have hnp : EqOn (fun s ↦ x + s) (naturalParameterization γ (Icc 0 1) 0) (Icc 0 (y - x)) := by
    rw [← hL]
    refine hbv.eqOn_naturalParameterization hseg.isCurveJoining.continuousOn zero_le_one
      fun t ht ↦ ?_
    have hvar : variationOnFromTo γ (Icc 0 1) 0 t = t * (y - x) := by
      have hsub : Icc 0 1 ∩ Icc 0 t = Icc 0 t := inter_eq_right.mpr (Icc_subset_Icc_right ht.2)
      rw [variationOnFromTo.eq_of_le _ _ ht.1, hsub,
        hseg.eVariationOn_eq_edist (left_mem_Icc.mpr zero_le_one) ht ht.1,
        hseg.source, edist_dist, hseg.dist_source_apply ht, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hxy),
        ENNReal.toReal_ofReal (mul_nonneg ht.1 (sub_nonneg.mpr hxy))]
    rw [Function.comp_apply, hvar]
    dsimp only [γ]
    rw [AffineMap.lineMap_apply_ring']
    ring
  rw [rectifiableDensityIntegral_eq_integral _ zero_le_one hbv, hL]
  have hcongr : ∫ s in (0 : ℝ)..(y - x),
      infDist (naturalParameterization γ (Icc 0 1) 0 s) (frontier (Ioi (0 : ℝ))) ^ (α - 1) =
      ∫ s in (0 : ℝ)..(y - x), (x + s) ^ (α - 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (sub_nonneg.mpr hxy)] at hs
    rw [← hnp hs, frontier_Ioi, infDist_singleton, Real.dist_eq, sub_zero,
      abs_of_pos (by linarith [hs.1])]
  have hderiv : ∀ s ∈ uIcc 0 (y - x),
      HasDerivAt (fun τ : ℝ ↦ (x + τ) ^ α / α) ((x + s) ^ (α - 1)) s := by
    intro s hs
    rw [uIcc_of_le (sub_nonneg.mpr hxy)] at hs
    have hpos : 0 < x + s := by linarith [hs.1]
    have h1 := ((hasDerivAt_id s).const_add x).rpow_const (p := α) (Or.inl hpos.ne')
    have h2 := h1.div_const α
    simpa [mul_div_cancel_left₀ _ hα₀.ne'] using h2
  have hint : IntervalIntegrable (fun s : ℝ ↦ (x + s) ^ (α - 1)) volume 0 (y - x) := by
    have hcont : ContinuousOn (fun s : ℝ ↦ (x + s) ^ (α - 1)) (uIcc 0 (y - x)) := by
      rw [uIcc_of_le (sub_nonneg.mpr hxy)]
      exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
        Or.inl (by change x + s ≠ 0; linarith [hs.1])
    exact hcont.intervalIntegrable
  have hftc : ∫ s in (0 : ℝ)..(y - x), (x + s) ^ (α - 1) = (y ^ α - x ^ α) / α := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [sub_div]
  have hrpow_sub : y ^ α - x ^ α ≤ (y - x) ^ α := by
    have h1 := Real.rpow_add_le_add_rpow hx.le (sub_nonneg.mpr hxy) hα₀.le hα₁.le
    rw [add_sub_cancel] at h1
    linarith
  rw [hcongr, hftc, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), one_div,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hrpow_sub hα₀.le

/-- Positive witness on $\mathbb{R}$: for every $0 < \alpha < 1$, the open half-line $(0, \infty)$
satisfies `PaperLib.Metric.HasGehringMartioCurveBound (Ioi 0) α (1 / α)`. -/
theorem hasGehringMartioCurveBound_Ioi_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    HasGehringMartioCurveBound (Ioi (0 : ℝ)) α (1 / α) := by
  rw [hasGehringMartioCurveBound_iff]
  refine ⟨div_nonneg zero_le_one hα₀.le, fun x hx y hy ↦ ?_⟩
  rw [mem_Ioi] at hx hy
  let ρ : ℝ → ℝ := fun z ↦ infDist z (frontier (Ioi (0 : ℝ))) ^ (α - 1)
  rcases le_total x y with hxy | hyx
  · obtain ⟨hseg_join, hbv⟩ := isCurveJoining_and_bv_lineMap x y
    exact ⟨AffineMap.lineMap (k := ℝ) x y, hseg_join, hbv,
      (convex_Ioi (0 : ℝ)).mapsTo_lineMap hx hy,
      rectifiableDensityIntegral_lineMap_Ioi_le hx hxy hα₀ hα₁⟩
  · have hseg_yx := TauCeti.isGeodesicSegment_lineMap (V := ℝ) (P := ℝ) y x
    have hbv_yx : BoundedVariationOn (AffineMap.lineMap (k := ℝ) y x) (Icc 0 1) :=
      (isCurveJoining_and_bv_lineMap y x).2
    obtain ⟨hseg_xy_join, hbv_xy⟩ := isCurveJoining_and_bv_lineMap x y
    have hcomp_eq : AffineMap.lineMap (k := ℝ) x y =
        AffineMap.lineMap (k := ℝ) y x ∘ (fun t : ℝ ↦ 1 - t) := by
      ext t
      simp [AffineMap.lineMap_apply_ring']
      ring
    have hint_eq : rectifiableDensityIntegral ρ (AffineMap.lineMap (k := ℝ) x y) 0 1 =
        rectifiableDensityIntegral ρ (AffineMap.lineMap (k := ℝ) y x) 0 1 := by
      rw [hcomp_eq]
      exact rectifiableDensityIntegral_comp_of_antitoneOn ρ zero_le_one zero_le_one
        hseg_yx.isCurveJoining.continuousOn hbv_yx (continuous_const.sub continuous_id).continuousOn
        (fun _ _ _ _ hst ↦ by linarith) (by norm_num) (by norm_num)
    refine ⟨AffineMap.lineMap (k := ℝ) x y, hseg_xy_join, hbv_xy,
      (convex_Ioi (0 : ℝ)).mapsTo_lineMap hx hy, ?_⟩
    rw [hint_eq, dist_comm]
    exact rectifiableDensityIntegral_lineMap_Ioi_le hy hyx hα₀ hα₁

/-- Positive witness on $\mathbb{R}$: for every $0 < \alpha < 1$, the open half-line $(0, \infty)$
is a $\mathrm{Lip}_\alpha$-extension domain. -/
theorem isLipAlphaExtensionDomain_Ioi_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsLipAlphaExtensionDomain (Ioi (0 : ℝ)) α :=
  isLipAlphaExtensionDomain_of_hasGehringMartioCurveBound isOpen_Ioi isConnected_Ioi
    ⟨0, by simp⟩ hα₀ hα₁ (hasGehringMartioCurveBound_Ioi_zero hα₀ hα₁)

/-- Negative witness on $\mathbb{R}$: the disconnected open set $(0, 1) \cup (2, 3)$ fails
`PaperLib.Metric.IsLipAlphaExtensionDomain` for every $\alpha \in \mathbb{R}$. -/
theorem not_isLipAlphaExtensionDomain_union_Ioo (α : ℝ) :
    ¬ IsLipAlphaExtensionDomain (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) α := by
  intro hD
  have hpre := hD.isConnected.isPreconnected (Iio (3 / 2 : ℝ)) (Ioi (3 / 2 : ℝ))
    isOpen_Iio isOpen_Ioi (fun z hz ↦ by
      rcases hz with ⟨hz0, hz1⟩ | ⟨hz2, hz3⟩
      · exact Or.inl (by change z < 3 / 2; linarith)
      · exact Or.inr (by change 3 / 2 < z; linarith))
    ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩, by change (1 / 2 : ℝ) < 3 / 2; norm_num⟩
    ⟨5 / 2, Or.inr ⟨by norm_num, by norm_num⟩, by change (3 / 2 : ℝ) < 5 / 2; norm_num⟩
  rcases hpre with ⟨z, _, hz_lt, hz_gt⟩
  exact absurd (hz_lt.trans hz_gt) (lt_irrefl _)

/-- Negative seminorm-inequality witness on $\mathbb{R}$: on $D = (0, 1) \cup (2, 3)$, the local
indicator function $\mathbf{1}_{(2, 3)}$ has local $\alpha$-Hölder seminorm $0$ yet strictly
positive global $\alpha$-Hölder seminorm, refuting the local-to-global seminorm inequality for
every $M > 0$ and $\alpha \in \mathbb{R}$. -/
theorem not_local_to_global_seminorm_union_Ioo (α : ℝ) :
    ¬ (∃ M : ℝ, 0 < M ∧ ∀ f : ℝ → ℝ,
      IsLocalHolderOn α f (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) →
        IsGlobalHolderOn α f (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) ∧
          holderSeminormOn α f (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) ≤
            M * localHolderSeminormOn α f (Ioo (0 : ℝ) 1 ∪ Ioo 2 3)) := by
  rintro ⟨M, _, hM⟩
  let D : Set ℝ := Ioo 0 1 ∪ Ioo 2 3
  let f : ℝ → ℝ := Set.indicator (Ioo 2 3) 1
  have hD_open : IsOpen D := isOpen_Ioo.union isOpen_Ioo
  have hfront : (frontier D).Nonempty := by
    refine ⟨0, ?_⟩
    rw [frontier, hD_open.interior_eq]
    refine ⟨?_, fun h ↦ by rcases h with ⟨h0, _⟩ | ⟨h2, _⟩ <;> linarith⟩
    exact closure_mono subset_union_left (by simp)
  have hf_loc : IsLocalHolderOn α f D ∧ localHolderSeminormOn α f D ≤ 0 := by
    refine localHolderSeminormOn_le_of_forall le_rfl fun x hx y hy hxy hdist ↦ ?_
    have hinf_le : ∀ z ∈ Ioo 0 1, infDist z (frontier D) ≤ 1 - z := fun z hz1 ↦ by
      have h1_notMem : (1 : ℝ) ∉ D := fun h ↦ by rcases h with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
      rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl (Or.inl hz1)]
      exact (infDist_le_dist_of_mem h1_notMem).trans_eq (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hz1.2])])
    have hinf_le' : ∀ z ∈ Ioo 2 3, infDist z (frontier D) ≤ z - 2 := fun z hz2 ↦ by
      have h2_notMem : (2 : ℝ) ∉ D := fun h ↦ by rcases h with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
      rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl (Or.inr hz2)]
      exact (infDist_le_dist_of_mem h2_notMem).trans_eq (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hz2.1])])
    have hfeq : f x = f y := by
      rcases hx with hx1 | hx2
      · have hd := hdist.trans_le (div_le_div_of_nonneg_right (hinf_le x hx1) zero_le_two)
        rw [Real.dist_eq, abs_sub_lt_iff] at hd
        have hy1 : y ∉ Ioo 2 3 := fun hy2 ↦ by linarith [hx1.1, hx1.2, hy2.1, hd.1, hd.2]
        have hx1' : x ∉ Ioo 2 3 := fun hx2 ↦ by linarith [hx1.2, hx2.1]
        simp [f, Set.indicator_of_notMem, hx1', hy1]
      · have hd := hdist.trans_le (div_le_div_of_nonneg_right (hinf_le' x hx2) zero_le_two)
        rw [Real.dist_eq, abs_sub_lt_iff] at hd
        have hy2 : y ∈ Ioo 2 3 := by
          rcases hy with hy1 | hy2
          · exfalso; linarith [hy1.2, hx2.1, hd.1, hd.2]
          · exact hy2
        simp [f, Set.indicator_of_mem, hx2, hy2]
    simp [hfeq]
  obtain ⟨hf_glob, hsem_le⟩ := hM f hf_loc.1
  have hloc_zero : localHolderSeminormOn α f D = 0 :=
    le_antisymm hf_loc.2 (localHolderSeminormOn_nonneg α f D)
  rw [hloc_zero, mul_zero] at hsem_le
  have hx_mem : (1 / 2 : ℝ) ∈ D := Or.inl ⟨by norm_num, by norm_num⟩
  have hy_mem : (5 / 2 : ℝ) ∈ D := Or.inr ⟨by norm_num, by norm_num⟩
  have h1 := abs_sub_le_holderSeminormOn_mul_dist_rpow hf_glob hx_mem hy_mem
  have hf_half : f (1 / 2 : ℝ) = 0 := by
    apply Set.indicator_of_notMem
    intro h
    linarith [h.1]
  have hf_five_half : f (5 / 2 : ℝ) = 1 :=
    Set.indicator_of_mem (by norm_num : (5 / 2 : ℝ) ∈ Ioo 2 3) _
  rw [hf_half, hf_five_half, zero_sub, abs_neg, abs_one] at h1
  have h0 : (1 : ℝ) ≤ 0 := h1.trans (by
    calc
      holderSeminormOn α f D * dist (1 / 2 : ℝ) (5 / 2) ^ α
          ≤ 0 * dist (1 / 2 : ℝ) (5 / 2) ^ α :=
        mul_le_mul_of_nonneg_right hsem_le (Real.rpow_nonneg dist_nonneg α)
      _ = 0 := zero_mul _)
  norm_num at h0

/-- Negative witness on $\mathbb{R}$: the disconnected open set $(0, 1) \cup (2, 3)$ fails
`PaperLib.Metric.HasGehringMartioCurveBound` for all $\alpha, C_D \in \mathbb{R}$. -/
theorem not_hasGehringMartioCurveBound_union_Ioo (α C_D : ℝ) :
    ¬ HasGehringMartioCurveBound (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) α C_D := by
  intro hGM
  obtain ⟨γ, hγ, _, hmaps, _⟩ :=
    (hasGehringMartioCurveBound_iff.mp hGM).2 (1 / 2) (Or.inl ⟨by norm_num, by norm_num⟩)
      (5 / 2) (Or.inr ⟨by norm_num, by norm_num⟩)
  have hivt : (3 / 2 : ℝ) ∈ γ '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one hγ.continuousOn ?_
    rw [hγ.source, hγ.target]
    norm_num
  rcases hivt with ⟨t, ht, hγt⟩
  have hmem := hmaps ht
  rw [hγt] at hmem
  rcases hmem with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith

end Witnesses

end

end PaperLib.Metric
