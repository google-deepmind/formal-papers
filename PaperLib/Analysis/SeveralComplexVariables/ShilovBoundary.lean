/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax

/-!
# Analytic Boundaries and the Shilov Boundary in Several Complex Variables

This module develops the theory of analytic boundaries and the Shilov boundary for subsets of
$\mathbb{C}^\iota$ (`ι → ℂ`). An analytic boundary of $X \subseteq \mathbb{C}^\iota$ is a
compact subset $K \subseteq X$ on which every function complex differentiable on an open
neighborhood of $X$ attains its supremum modulus over $X$. The Shilov boundary
`Complex.shilovBoundary X` is the intersection of all analytic boundaries of $X$.

Using Zorn's lemma and an inductive coordinate-peaking construction (Rudin, *Functional Analysis*,
Theorem 11.17), we prove that for every finite index type $\iota$ and every compact set
$X \subseteq \mathbb{C}^\iota$, `Complex.shilovBoundary X` is itself the unique minimal analytic
boundary of $X$. We deduce the Shilov boundary maximum modulus principle, the supremum modulus
identity, and concrete identifications for the empty set, the closed unit disc in `Fin 1 → ℂ`,
and closed unit polydiscs in `ι → ℂ`.

## Main declarations

* `Complex.IsAnalyticBoundary`, `Complex.isAnalyticBoundary_def`,
  `Complex.isAnalyticBoundary_iff`: analytic boundary predicate on `ι → ℂ` and its definitional /
  `@[simp, grind =]` characterizations.
* `Complex.shilovBoundary`, `Complex.shilovBoundary_def`, `Complex.mem_shilovBoundary_iff`: the
  Shilov boundary of a subset of `ι → ℂ` and its membership characterization.
* `Complex.isAnalyticBoundary_self`, `Complex.shilovBoundary_subset`,
  `Complex.isClosed_shilovBoundary`, `Complex.isCompact_shilovBoundary`,
  `Complex.shilovBoundary_subset_of_isAnalyticBoundary`: basic inclusion, closedness, compactness,
  and minimality bounds.
* `Complex.isAnalyticBoundary_shilovBoundary`: Rudin's existence and minimality theorem showing that
  `Complex.shilovBoundary X` is an analytic boundary of every compact `X : Set (ι → ℂ)` when
  `[Finite ι]`.
* `Complex.norm_le_of_forall_mem_shilovBoundary`, `Complex.sSup_norm_image_shilovBoundary`:
  the Shilov boundary maximum modulus principle and supremum norm identity.
* `Complex.shilovBoundary_empty`, `Complex.isAnalyticBoundary_closedBall_sphere_fin_one`,
  `Complex.shilovBoundary_closedBall_fin_one`, `Complex.isAnalyticBoundary_closedBall_pi_sphere`,
  `Complex.shilovBoundary_closedBall_eq_pi_sphere`,
  `Complex.shilovBoundary_closedBall_fin_two_ne_sphere`: concrete witnesses on the empty set, the
  closed unit disc in `Fin 1 → ℂ`, and closed unit polydiscs in `ι → ℂ`.

## References

* Soumyadip Dey, Rajeev Gupta, Surjit Kumar, *von Neumann Inequality for a class of Doubly
  Contractive Weighted Shifts*, arXiv:2604.06978 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Definitions and Basic Topological Properties -/

section DefsAndBasic

variable {ι : Type*}

/-- A subset `K ⊆ ι → ℂ` is an *analytic boundary* of `X ⊆ ι → ℂ` if `K` is compact, `K ⊆ X`,
and every function `f : (ι → ℂ) → ℂ` complex differentiable on an open neighborhood `U ⊇ X`
attains at least the modulus `‖f z‖` at some point `v ∈ K` for every `z ∈ X`. -/
def IsAnalyticBoundary (X K : Set (ι → ℂ)) : Prop :=
  IsCompact K ∧ K ⊆ X ∧ ∀ (U : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ),
    IsOpen U → X ⊆ U → DifferentiableOn ℂ f U → ∀ z ∈ X, ∃ v ∈ K, ‖f z‖ ≤ ‖f v‖

/-- Definitional unfolding of `Complex.IsAnalyticBoundary`. -/
theorem isAnalyticBoundary_def (X K : Set (ι → ℂ)) :
    IsAnalyticBoundary X K ↔ IsCompact K ∧ K ⊆ X ∧ ∀ (U : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ),
      IsOpen U → X ⊆ U → DifferentiableOn ℂ f U → ∀ z ∈ X, ∃ v ∈ K, ‖f z‖ ≤ ‖f v‖ :=
  Iff.rfl

/-- Characterization of `Complex.IsAnalyticBoundary`. -/
@[simp, grind =]
theorem isAnalyticBoundary_iff {X K : Set (ι → ℂ)} :
    IsAnalyticBoundary X K ↔ IsCompact K ∧ K ⊆ X ∧ ∀ (U : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ),
      IsOpen U → X ⊆ U → DifferentiableOn ℂ f U → ∀ z ∈ X, ∃ v ∈ K, ‖f z‖ ≤ ‖f v‖ :=
  Iff.rfl

/-- The *Shilov boundary* of `X ⊆ ι → ℂ`, defined as the intersection of all analytic
boundaries of `X`. -/
def shilovBoundary (X : Set (ι → ℂ)) : Set (ι → ℂ) :=
  ⋂₀ {K : Set (ι → ℂ) | IsAnalyticBoundary X K}

/-- Definitional unfolding of `Complex.shilovBoundary`. -/
theorem shilovBoundary_def (X : Set (ι → ℂ)) :
    shilovBoundary X = ⋂₀ {K : Set (ι → ℂ) | IsAnalyticBoundary X K} :=
  rfl

/-- Membership characterization of `Complex.shilovBoundary`. -/
@[simp, grind =]
theorem mem_shilovBoundary_iff {X : Set (ι → ℂ)} {z : ι → ℂ} :
    z ∈ shilovBoundary X ↔ ∀ K : Set (ι → ℂ), IsAnalyticBoundary X K → z ∈ K :=
  mem_sInter

/-- Every compact subset `X ⊆ ι → ℂ` is an analytic boundary of itself. -/
theorem isAnalyticBoundary_self {X : Set (ι → ℂ)} (hX : IsCompact X) :
    IsAnalyticBoundary X X :=
  ⟨hX, Subset.rfl, fun _ _ _ _ _ z hz ↦ ⟨z, hz, le_rfl⟩⟩

/-- For any compact `X ⊆ ι → ℂ`, `Complex.shilovBoundary X` is a subset of `X`. -/
theorem shilovBoundary_subset {X : Set (ι → ℂ)} (hX : IsCompact X) :
    shilovBoundary X ⊆ X :=
  sInter_subset_of_mem (isAnalyticBoundary_self hX)

/-- `Complex.shilovBoundary X` is closed in `ι → ℂ` for every `X : Set (ι → ℂ)`. -/
theorem isClosed_shilovBoundary (X : Set (ι → ℂ)) :
    IsClosed (shilovBoundary X) :=
  isClosed_sInter fun _ hK ↦ hK.1.isClosed

/-- For any compact `X ⊆ ι → ℂ`, `Complex.shilovBoundary X` is compact. -/
theorem isCompact_shilovBoundary {X : Set (ι → ℂ)} (hX : IsCompact X) :
    IsCompact (shilovBoundary X) :=
  hX.of_isClosed_subset (isClosed_shilovBoundary X) (shilovBoundary_subset hX)

/-- Every analytic boundary `K` of `X` contains `Complex.shilovBoundary X`. -/
theorem shilovBoundary_subset_of_isAnalyticBoundary {X K : Set (ι → ℂ)}
    (hK : IsAnalyticBoundary X K) :
    shilovBoundary X ⊆ K :=
  sInter_subset_of_mem hK

/-- The Shilov boundary of the empty set is empty. -/
theorem shilovBoundary_empty :
    shilovBoundary (∅ : Set (ι → ℂ)) = ∅ :=
  Subset.antisymm (shilovBoundary_subset isCompact_empty) (empty_subset _)

end DefsAndBasic

/-! ### Existence and Minimality of the Shilov Boundary -/

section ExistenceAndMinimality

private lemma norm_eq_one_of_norm_add_one_div_two_eq_one {z : ℂ}
    (hz : ‖z‖ ≤ 1) (havg : ‖(1 + z) / 2‖ = 1) : z = 1 := by
  have hsum : ‖(1 : ℂ) + z‖ = 2 := by
    have hmul : ‖(1 + z) / 2‖ * 2 = 2 := by rw [havg, one_mul]
    rwa [norm_div, Complex.norm_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hmul
  have hnorm1 : ‖z‖ = ‖(1 : ℂ)‖ := by
    rw [norm_one]
    linarith [norm_add_le (1 : ℂ) z, norm_one (α := ℂ)]
  have hadd : ‖(1 : ℂ) + z‖ = ‖(1 : ℂ)‖ + ‖z‖ := by
    rw [hsum, hnorm1, norm_one]
    norm_num
  exact (eq_of_norm_eq_of_norm_add_eq hnorm1.symm hadd).symm

private lemma isAnalyticBoundary_sInter_of_isChain {ι : Type*} {X : Set (ι → ℂ)}
    (hX : IsCompact X) {c : Set (Set (ι → ℂ))}
    (hc_sub : c ⊆ {K : Set (ι → ℂ) | IsAnalyticBoundary X K})
    (hc_chain : IsChain (· ⊆ ·) c) (hc_ne : c.Nonempty) :
    IsAnalyticBoundary X (⋂₀ c) := by
  obtain ⟨K₁, hK₁⟩ := hc_ne
  have hclosed : IsClosed (⋂₀ c) := isClosed_sInter fun K hK ↦ (hc_sub hK).1.isClosed
  have hsubX : ⋂₀ c ⊆ X := (sInter_subset_of_mem hK₁).trans (hc_sub hK₁).2.1
  refine ⟨hX.of_isClosed_subset hclosed hsubX, hsubX, fun U f hU hXU hf z hz ↦ ?_⟩
  have : Nonempty c := ⟨⟨K₁, hK₁⟩⟩
  let E : c → Set (ι → ℂ) := fun K ↦ K.val ∩ (fun v ↦ ‖f v‖) ⁻¹' Ici ‖f z‖
  have hE_closed : ∀ K : c, IsClosed (E K) := by
    intro K
    have hcont : ContinuousOn (fun v ↦ ‖f v‖) K.val :=
      (hf.continuousOn.mono ((hc_sub K.property).2.1.trans hXU)).norm
    exact hcont.preimage_isClosed_of_isClosed (hc_sub K.property).1.isClosed isClosed_Ici
  have hE_compact : ∀ K : c, IsCompact (E K) := fun K ↦
    (hc_sub K.property).1.of_isClosed_subset (hE_closed K) inter_subset_left
  have hdir : Directed (· ⊇ ·) E := by
    intro A B
    rcases eq_or_ne A B with rfl | hne
    · exact ⟨A, Subset.rfl, Subset.rfl⟩
    · rcases hc_chain A.property B.property (Subtype.coe_ne_coe.mpr hne) with hAB | hBA
      · exact ⟨A, Subset.rfl, fun _ hv ↦ ⟨hAB hv.1, hv.2⟩⟩
      · exact ⟨B, fun _ hv ↦ ⟨hBA hv.1, hv.2⟩, Subset.rfl⟩
  have hne_E : ∀ K : c, (E K).Nonempty := by
    intro K
    obtain ⟨v, hvK, hfv⟩ := (hc_sub K.property).2.2 U f hU hXU hf z hz
    exact ⟨v, hvK, hfv⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    E hdir hne_E hE_compact hE_closed
  rw [mem_iInter] at hv
  exact ⟨v, mem_sInter.mpr fun K hK ↦ (hv ⟨K, hK⟩).1, (hv ⟨K₁, hK₁⟩).2⟩

private lemma exists_minimal_isAnalyticBoundary {ι : Type*} {X : Set (ι → ℂ)}
    (hX : IsCompact X) :
    ∃ K₀ : Set (ι → ℂ), Minimal (· ∈ {K : Set (ι → ℂ) | IsAnalyticBoundary X K}) K₀ := by
  obtain ⟨K₀, _, hmin⟩ := zorn_superset_nonempty {K : Set (ι → ℂ) | IsAnalyticBoundary X K}
    (fun c hc_sub hc_chain hc_ne ↦
      ⟨⋂₀ c, isAnalyticBoundary_sInter_of_isChain hX hc_sub hc_chain hc_ne,
        fun _ hK ↦ sInter_subset_of_mem hK⟩)
    X (isAnalyticBoundary_self hX)
  exact ⟨K₀, hmin⟩

private def HasShrinkingPeaks {ι : Type*} (X U P : Set (ι → ℂ)) (p : ι → ℂ) : Prop :=
  p ∈ P ∧ P ⊆ X ∧ IsCompact P ∧ IsOpen U ∧ X ⊆ U ∧
    ∀ (ε : ℝ) (W : Set (ι → ℂ)), 0 < ε → IsCompact W → W ⊆ X \ P →
      ∃ F : (ι → ℂ) → ℂ, DifferentiableOn ℂ F U ∧
        (∀ z ∈ P, ‖F z‖ = 1) ∧
        (∀ z ∈ X, ‖F z‖ ≤ 1 + ε) ∧
        (∀ z ∈ W, ‖F z‖ ≤ 1 / 2)

private lemma HasShrinkingPeaks.inter_nonempty_of_isAnalyticBoundary {ι : Type*}
    {X U P K : Set (ι → ℂ)} {p : ι → ℂ}
    (hP : HasShrinkingPeaks X U P p) (hK : IsAnalyticBoundary X K) :
    (P ∩ K).Nonempty := by
  rcases hP with ⟨hpP, hPX, _, hU, hXU, hpeaks⟩
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hKW : K ⊆ X \ P := fun z hzK ↦ ⟨hK.2.1 hzK, fun hzP ↦ by
    have : z ∈ P ∩ K := ⟨hzP, hzK⟩
    rw [hdisj] at this
    exact this⟩
  obtain ⟨F, hF_diff, hF_P, _, hF_W⟩ := hpeaks 1 K zero_lt_one hK.1 hKW
  obtain ⟨v, hvK, hfv⟩ := hK.2.2 U F hU hXU hF_diff p (hPX hpP)
  have hp1 : ‖F p‖ = 1 := hF_P p hpP
  have hv_half : ‖F v‖ ≤ 1 / 2 := hF_W v hvK
  linarith

private lemma hasShrinkingPeaks_of_norm_eq {ι : Type*} [Finite ι] {X U : Set (ι → ℂ)}
    (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U)
    {g : (ι → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ z ∈ X, ‖g z‖ ≤ M) {p : ι → ℂ} (hpX : p ∈ X) (hgp : ‖g p‖ = M) :
    HasShrinkingPeaks X U (X ∩ (fun z ↦ ‖g z‖) ⁻¹' {M}) p := by
  have := Fintype.ofFinite ι
  let P : Set (ι → ℂ) := X ∩ (fun z ↦ ‖g z‖) ⁻¹' {M}
  have hP_closed : IsClosed P := by
    have hcont : ContinuousOn (fun z ↦ ‖g z‖) X := (hg.continuousOn.mono hXU).norm
    exact hcont.preimage_isClosed_of_isClosed hX.isClosed isClosed_singleton
  have hP_compact : IsCompact P := hX.of_isClosed_subset hP_closed inter_subset_left
  refine ⟨⟨hpX, hgp⟩, inter_subset_left, hP_compact, hU, hXU, fun ε W hε hW hWP ↦ ?_⟩
  let ψ : (ι → ℂ) → ℂ := (M : ℂ)⁻¹ • g
  have hψ_diff : DifferentiableOn ℂ ψ U := hg.const_smul ((M : ℂ)⁻¹)
  have hψ_norm : ∀ z, ‖ψ z‖ = ‖g z‖ / M := fun z ↦ by
    simp [ψ, Pi.smul_apply, Complex.norm_real, Real.norm_of_nonneg hM.le, div_eq_inv_mul]
  have hψ_P : ∀ z ∈ P, ‖ψ z‖ = 1 := fun z hz ↦ by
    have hgz : ‖g z‖ = M := hz.2
    rw [hψ_norm, hgz, div_self hM.ne']
  have hψ_X : ∀ z ∈ X, ‖ψ z‖ ≤ 1 := fun z hz ↦ by
    rw [hψ_norm, div_le_one hM]
    exact hbound z hz
  rcases W.eq_empty_or_nonempty with rfl | hW_ne
  · refine ⟨ψ, hψ_diff, hψ_P, fun z hz ↦ (hψ_X z hz).trans (by linarith), fun _ h ↦ False.elim h⟩
  · have hψ_contW : ContinuousOn (fun z ↦ ‖ψ z‖) W :=
      (hψ_diff.continuousOn.mono ((hWP.trans sdiff_subset).trans hXU)).norm
    obtain ⟨w₀, hw₀W, hw₀_max⟩ := hW.exists_isMaxOn hW_ne hψ_contW
    have hr_lt : ‖ψ w₀‖ < 1 := by
      have hw₀X : w₀ ∈ X := (hWP hw₀W).1
      have hw₀_notP : w₀ ∉ P := (hWP hw₀W).2
      rw [hψ_norm, div_lt_one hM]
      exact lt_of_le_of_ne (hbound w₀ hw₀X) fun h_eq ↦ hw₀_notP ⟨hw₀X, h_eq⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hr_lt
    refine ⟨fun z ↦ ψ z ^ N, hψ_diff.pow N, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp [hψ_P z hz]
    · rw [norm_pow]
      exact (pow_le_one₀ (norm_nonneg _) (hψ_X z hz)).trans (by linarith)
    · rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hw₀_max hz) N).trans hN.le

private lemma HasShrinkingPeaks.inter_coord_eq {ι : Type*} [Finite ι] {X U P : Set (ι → ℂ)}
    {p : ι → ℂ} (hX : IsCompact X) (hP : HasShrinkingPeaks X U P p) (i : ι) :
    ∃ (P' : Set (ι → ℂ)) (p' : ι → ℂ),
      P' ⊆ P ∧ (∀ z ∈ P', ∀ w ∈ P', z i = w i) ∧ HasShrinkingPeaks X U P' p' := by
  have := Fintype.ofFinite ι
  rcases hP with ⟨hpP, hPX, hP_comp, hU, hXU, hpeaks⟩
  have hcoord_cont : ContinuousOn (fun z : ι → ℂ ↦ ‖z i‖) P :=
    ((continuous_apply i).norm).continuousOn
  obtain ⟨q, hqP, hq_max⟩ := hP_comp.exists_isMaxOn ⟨p, hpP⟩ hcoord_cont
  by_cases hq0 : ‖q i‖ = 0
  · refine ⟨P, p, Subset.rfl, ?_, hpP, hPX, hP_comp, hU, hXU, hpeaks⟩
    intro z hz w hw
    have hzi : z i = 0 := norm_le_zero_iff.mp ((hq_max hz).out.trans_eq hq0)
    have hwi : w i = 0 := norm_le_zero_iff.mp ((hq_max hw).out.trans_eq hq0)
    rw [hzi, hwi]
  · have hq_pos : 0 < ‖q i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0)
    have hqi_ne : q i ≠ 0 := norm_pos_iff.mp hq_pos
    let P' : Set (ι → ℂ) := {z ∈ P | z i = q i}
    have hP'_closed : IsClosed P' :=
      hP_comp.isClosed.inter (isClosed_eq (continuous_apply i) continuous_const)
    have hP'_comp : IsCompact P' := hP_comp.of_isClosed_subset hP'_closed (fun _ hz ↦ hz.1)
    refine ⟨P', q, fun _ hz ↦ hz.1, fun z hz w hw ↦ hz.2.trans hw.2.symm,
      ⟨hqP, rfl⟩, fun _ hz ↦ hPX hz.1, hP'_comp, hU, hXU, fun ε W hε hW hWP' ↦ ?_⟩
    let h : (ι → ℂ) → ℂ := (2 : ℂ)⁻¹ • (1 + (q i)⁻¹ • fun z : ι → ℂ ↦ z i)
    have hh_diff : Differentiable ℂ h :=
      ((differentiable_const (1 : ℂ)).add
        ((differentiable_apply i).const_smul (q i)⁻¹)).const_smul (2 : ℂ)⁻¹
    have hh_apply : ∀ z : ι → ℂ, h z = (1 + (q i)⁻¹ * z i) / 2 := fun z ↦ by
      simp only [h, Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, div_eq_inv_mul]
    have hh_P' : ∀ z ∈ P', h z = 1 := fun z hz ↦ by
      rw [hh_apply, hz.2, inv_mul_cancel₀ hqi_ne]
      norm_num
    have hh_P_le : ∀ z ∈ P, ‖h z‖ ≤ 1 := by
      intro z hz
      have hratio : ‖(q i)⁻¹ * z i‖ ≤ 1 := by
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ hq_pos, mul_one]
        exact hq_max hz
      calc ‖h z‖ = ‖(1 : ℂ) + (q i)⁻¹ * z i‖ / 2 := by rw [hh_apply]; simp
        _ ≤ (‖(1 : ℂ)‖ + ‖(q i)⁻¹ * z i‖) / 2 := by gcongr; exact norm_add_le _ _
        _ ≤ (1 + 1) / 2 := by rw [norm_one]; linarith
        _ = 1 := by norm_num
    have hh_P_lt : ∀ z ∈ P \ P', ‖h z‖ < 1 := by
      intro z hz
      refine lt_of_le_of_ne (hh_P_le z hz.1) fun h_eq ↦ hz.2 ⟨hz.1, ?_⟩
      have hratio : ‖(q i)⁻¹ * z i‖ ≤ 1 := by
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ hq_pos, mul_one]
        exact hq_max hz.1
      have h1 : (q i)⁻¹ * z i = 1 :=
        norm_eq_one_of_norm_add_one_div_two_eq_one hratio (by rwa [hh_apply] at h_eq)
      exact ((inv_mul_eq_one₀ hqi_ne).mp h1).symm
    let W₁ : Set (ι → ℂ) := W ∩ P
    have hW₁_comp : IsCompact W₁ := hW.inter_right hP_comp.isClosed
    obtain ⟨M, hM_ge1, hM_W₁⟩ : ∃ M : ℕ, 1 ≤ M ∧ ∀ z ∈ W₁, ‖h z ^ M‖ ≤ 1 / 4 := by
      rcases W₁.eq_empty_or_nonempty with hW₁_eq | hW₁_ne
      · exact ⟨1, le_rfl, fun z hz ↦ by rw [hW₁_eq] at hz; exact False.elim hz⟩
      · obtain ⟨w₁, hw₁, hw₁_max⟩ :=
          hW₁_comp.exists_isMaxOn hW₁_ne hh_diff.continuous.norm.continuousOn
        have hw₁_lt : ‖h w₁‖ < 1 := hh_P_lt w₁ ⟨hw₁.2, fun hw₁P' ↦ (hWP' hw₁.1).2 hw₁P'⟩
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hw₁_lt
        refine ⟨M + 1, Nat.le_add_left 1 M, fun z hz ↦ ?_⟩
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hw₁_max hz) (M + 1)).trans
          ((pow_le_pow_of_le_one (norm_nonneg _) hw₁_lt.le (Nat.le_succ M)).trans hM.le)
    have hpowM_diff : Differentiable ℂ (h ^ M) := hh_diff.pow M
    let δ : ℝ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    let V₁ : Set (ι → ℂ) := {z | ‖h z ^ M‖ < 1 / 3}
    have hV₁_open : IsOpen V₁ := isOpen_lt (hpowM_diff.continuous.norm) continuous_const
    let W₂ : Set (ι → ℂ) := W \ V₁
    have hW₂_comp : IsCompact W₂ := hW.diff hV₁_open
    have hW₂_sub : W₂ ⊆ X \ P := by
      intro z hz
      refine ⟨(hWP' hz.1).1, fun hzP ↦ hz.2 ?_⟩
      have hle := hM_W₁ z ⟨hz.1, hzP⟩
      change ‖h z ^ M‖ < 1 / 3
      linarith
    let V₂ : Set (ι → ℂ) := {z | ‖h z ^ M‖ < 1 + δ / 3}
    have hV₂_open : IsOpen V₂ := isOpen_lt (hpowM_diff.continuous.norm) continuous_const
    let W₃ : Set (ι → ℂ) := X \ V₂
    have hW₃_comp : IsCompact W₃ := hX.diff hV₂_open
    have hW₃_sub : W₃ ⊆ X \ P := by
      intro z hz
      refine ⟨hz.1, fun hzP ↦ hz.2 ?_⟩
      change ‖h z ^ M‖ < 1 + δ / 3
      rw [norm_pow]
      have hpow1 : ‖h z‖ ^ M ≤ 1 := pow_le_one₀ (norm_nonneg _) (hh_P_le z hzP)
      linarith
    obtain ⟨B, hB_ge1, hB_X⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ X, ‖h z ^ M‖ ≤ B := by
      rcases X.eq_empty_or_nonempty with rfl | hX_ne
      · exact ⟨1, le_rfl, fun _ h ↦ False.elim h⟩
      · obtain ⟨x₀, _, hx₀_max⟩ :=
          hX.exists_isMaxOn hX_ne hpowM_diff.continuous.norm.continuousOn
        refine ⟨max 1 ‖h x₀ ^ M‖, le_max_left 1 _, fun z hz ↦ ?_⟩
        exact (hx₀_max hz).out.trans (le_max_right 1 _)
    obtain ⟨K₀', hK₀'⟩ :=
      exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < B))
        (by norm_num : (1 / 2 : ℝ) < 1)
    let K : ℕ := K₀' + 1
    have hK_bound : (1 / 2 : ℝ) ^ K * B ≤ 1 / 2 := by
      have hpow_le : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ K₀' :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ K₀')
      calc (1 / 2 : ℝ) ^ K * B ≤ (1 / 2 : ℝ) ^ K₀' * B :=
            mul_le_mul_of_nonneg_right hpow_le (by linarith)
        _ ≤ ((1 / 2) / B) * B := mul_le_mul_of_nonneg_right hK₀'.le (by linarith)
        _ = 1 / 2 := div_mul_cancel₀ _ (by linarith : B ≠ 0)
    have hcont_pow : Continuous (fun t : ℝ ↦ t ^ K) := continuous_pow K
    have ht1 : Filter.Tendsto (fun t : ℝ ↦ t ^ K) (𝓝 1) (𝓝 1) := by
      simpa using hcont_pow.tendsto 1
    have hev_a : ∀ᶠ t in 𝓝 (1 : ℝ), t ^ K * (1 + δ / 3) < 1 + ε := by
      have hlim : Filter.Tendsto (fun t : ℝ ↦ t ^ K * (1 + δ / 3)) (𝓝 1) (𝓝 (1 + δ / 3)) := by
        simpa using ht1.mul_const (1 + δ / 3)
      refine hlim.eventually (gt_mem_nhds ?_)
      have : δ ≤ ε := min_le_left ε 1
      linarith
    have hev_b : ∀ᶠ t in 𝓝 (1 : ℝ), t ^ K * (1 / 3) < 1 / 2 := by
      have hlim : Filter.Tendsto (fun t : ℝ ↦ t ^ K * (1 / 3)) (𝓝 1) (𝓝 (1 / 3)) := by
        simpa using ht1.mul_const (1 / 3 : ℝ)
      exact hlim.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (hev_a.and hev_b)
    let ε' : ℝ := η / 2
    have hε'_pos : 0 < ε' := half_pos hη_pos
    have h1ε'_dist : dist (1 + ε') 1 < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε'_pos]
      linarith [show ε' = η / 2 from rfl]
    have hε'_a : (1 + ε') ^ K * (1 + δ / 3) ≤ 1 + ε := (hη h1ε'_dist).1.le
    have hε'_b : (1 + ε') ^ K * (1 / 3) ≤ 1 / 2 := (hη h1ε'_dist).2.le
    obtain ⟨F₀, hF₀_diff, hF₀_P, hF₀_X, hF₀_W⟩ :=
      hpeaks ε' (W₂ ∪ W₃) hε'_pos (hW₂_comp.union hW₃_comp) (union_subset hW₂_sub hW₃_sub)
    refine ⟨fun z ↦ F₀ z ^ K * h z ^ M, (hF₀_diff.pow K).mul hpowM_diff.differentiableOn,
      fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp [hF₀_P z hz.1, hh_P' z hz]
    · by_cases hzW₃ : z ∈ W₃
      · have hF₀_half : ‖F₀ z‖ ≤ 1 / 2 := hF₀_W z (Or.inr hzW₃)
        calc ‖F₀ z ^ K * h z ^ M‖ = ‖F₀ z‖ ^ K * ‖h z ^ M‖ := by rw [norm_mul, norm_pow]
          _ ≤ (1 / 2) ^ K * B := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hF₀_half K)
              (hB_X z hz) (norm_nonneg _) (by positivity)
          _ ≤ 1 / 2 := hK_bound
          _ ≤ 1 + ε := by linarith
      · have hzV₂ : ‖h z ^ M‖ < 1 + δ / 3 := by
          by_contra hnot
          exact hzW₃ ⟨hz, hnot⟩
        calc ‖F₀ z ^ K * h z ^ M‖ = ‖F₀ z‖ ^ K * ‖h z ^ M‖ := by rw [norm_mul, norm_pow]
          _ ≤ (1 + ε') ^ K * (1 + δ / 3) := mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg _) (hF₀_X z hz) K) hzV₂.le (norm_nonneg _)
              (by positivity)
          _ ≤ 1 + ε := hε'_a
    · by_cases hzW₂ : z ∈ W₂
      · have hF₀_half : ‖F₀ z‖ ≤ 1 / 2 := hF₀_W z (Or.inl hzW₂)
        calc ‖F₀ z ^ K * h z ^ M‖ = ‖F₀ z‖ ^ K * ‖h z ^ M‖ := by rw [norm_mul, norm_pow]
          _ ≤ (1 / 2) ^ K * B := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hF₀_half K)
              (hB_X z (hWP' hz).1) (norm_nonneg _) (by positivity)
          _ ≤ 1 / 2 := hK_bound
      · have hzV₁ : ‖h z ^ M‖ < 1 / 3 := by
          by_contra hnot
          exact hzW₂ ⟨hz, hnot⟩
        calc ‖F₀ z ^ K * h z ^ M‖ = ‖F₀ z‖ ^ K * ‖h z ^ M‖ := by rw [norm_mul, norm_pow]
          _ ≤ (1 + ε') ^ K * (1 / 3) := mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg _) (hF₀_X z (hWP' hz).1) K) hzV₁.le (norm_nonneg _)
              (by positivity)
          _ ≤ 1 / 2 := hε'_b

private lemma HasShrinkingPeaks.exists_mem_inter_of_forall_isAnalyticBoundary {ι : Type*} [Finite ι]
    {X U P₀ : Set (ι → ℂ)} {p₀ : ι → ℂ} (hX : IsCompact X)
    (hP₀ : HasShrinkingPeaks X U P₀ p₀) {K₀ K : Set (ι → ℂ)}
    (hK₀ : IsAnalyticBoundary X K₀) (hK : IsAnalyticBoundary X K) :
    ∃ y ∈ P₀, y ∈ K₀ ∧ y ∈ K := by
  have := Fintype.ofFinite ι
  let n := Fintype.card ι
  let σ : Fin n ≃ ι := (Fintype.equivFin ι).symm
  have hind : ∀ m : ℕ, m ≤ n → ∃ (P : Set (ι → ℂ)) (p : ι → ℂ),
      P ⊆ P₀ ∧ (∀ z ∈ P, ∀ w ∈ P, ∀ j : Fin n, j.val < m → z (σ j) = w (σ j)) ∧
      HasShrinkingPeaks X U P p := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨P₀, p₀, Subset.rfl, fun _ _ _ _ _ hj ↦ (Nat.not_lt_zero _ hj).elim, hP₀⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, p, hPP₀, hagree, hP⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨P', p', hP'P, hcoord, hP'⟩ := hP.inter_coord_eq hX (σ ⟨m, hm⟩)
      refine ⟨P', p', hP'P.trans hPP₀, fun z hz w hw j hj ↦ ?_, hP'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hagree z (hP'P hz) w (hP'P hw) j hlt
      · have hj_eq : j = ⟨m, hm⟩ := Fin.ext heq
        rw [hj_eq]
        exact hcoord z hz w hw
  obtain ⟨Pn, pn, hPnP₀, hagree_n, hPn⟩ := hind n le_rfl
  obtain ⟨y₀, hy₀Pn, hy₀K₀⟩ := hPn.inter_nonempty_of_isAnalyticBoundary hK₀
  obtain ⟨y, hyPn, hyK⟩ := hPn.inter_nonempty_of_isAnalyticBoundary hK
  have hy_eq : y = y₀ := by
    ext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact hagree_n y hyPn y₀ hy₀Pn j j.isLt
  subst hy_eq
  exact ⟨y, hPnP₀ hyPn, hy₀K₀, hyK⟩

private lemma minimal_isAnalyticBoundary_subset {ι : Type*} [Finite ι] {X K₀ K : Set (ι → ℂ)}
    (hX : IsCompact X)
    (hmin : Minimal (· ∈ {L : Set (ι → ℂ) | IsAnalyticBoundary X L}) K₀)
    (hK : IsAnalyticBoundary X K) :
    K₀ ⊆ K := by
  have := Fintype.ofFinite ι
  by_contra hnot_sub
  obtain ⟨w₀, hw₀K₀, hw₀_notK⟩ := not_subset.mp hnot_sub
  obtain ⟨δ, hδ_pos, hball_sub⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (hK.1.isClosed.isOpen_compl.mem_nhds hw₀_notK)
  let V : Set (ι → ℂ) := ball w₀ δ
  let K₁ : Set (ι → ℂ) := K₀ \ V
  have hK₁_comp : IsCompact K₁ := hmin.prop.1.diff isOpen_ball
  have hK₁_subK₀ : K₁ ⊆ K₀ := sdiff_subset
  have hK₁_ne : K₁ ≠ K₀ := fun h_eq ↦ by
    have : w₀ ∈ K₁ := h_eq.symm ▸ hw₀K₀
    exact this.2 (mem_ball_self hδ_pos)
  have hnot_K₁ : ¬ IsAnalyticBoundary X K₁ := fun hK₁_ab ↦
    hK₁_ne (hmin.eq_of_subset hK₁_ab hK₁_subK₀)
  rcases K₁.eq_empty_or_nonempty with hK₁_empty | hK₁_ne_pts
  · have hK₀_sub_V : K₀ ⊆ V := sdiff_eq_empty.mp hK₁_empty
    have hpeaks :=
      hasShrinkingPeaks_of_norm_eq hX isOpen_univ (subset_univ X) (differentiableOn_const 1)
        zero_lt_one (fun _ _ ↦ by simp) (hmin.prop.2.1 hw₀K₀) (by simp)
    obtain ⟨y, _, hyK₀, hyK⟩ :=
      hpeaks.exists_mem_inter_of_forall_isAnalyticBoundary hX hmin.prop hK
    exact hball_sub (hK₀_sub_V hyK₀) hyK
  · have hK₁_subX : K₁ ⊆ X := hK₁_subK₀.trans hmin.prop.2.1
    rw [isAnalyticBoundary_iff] at hnot_K₁
    push Not at hnot_K₁
    obtain ⟨U, f, hU, hXU, hf, z₀, hz₀X, hz₀_gt⟩ := hnot_K₁ hK₁_comp hK₁_subX
    obtain ⟨x_max, hx_maxX, hx_max⟩ :=
      hX.exists_isMaxOn ⟨z₀, hz₀X⟩ (hf.continuousOn.mono hXU).norm
    obtain ⟨v₁, hv₁K₁⟩ := hK₁_ne_pts
    have hM_pos : 0 < ‖f x_max‖ :=
      lt_of_le_of_lt (norm_nonneg _) ((hz₀_gt v₁ hv₁K₁).trans_le (hx_max hz₀X))
    have hpeaks :=
      hasShrinkingPeaks_of_norm_eq hX hU hXU hf hM_pos (fun z hz ↦ hx_max hz) hx_maxX rfl
    obtain ⟨y, hyP₀, hyK₀, hyK⟩ :=
      hpeaks.exists_mem_inter_of_forall_isAnalyticBoundary hX hmin.prop hK
    have hyV : y ∈ V := by
      by_contra hy_notV
      have hyK₁ : y ∈ K₁ := ⟨hyK₀, hy_notV⟩
      have hlt : ‖f y‖ < ‖f x_max‖ := (hz₀_gt y hyK₁).trans_le (hx_max hz₀X)
      exact hlt.ne hyP₀.2
    exact hball_sub hyV hyK

/-- **Existence and minimality of the Shilov boundary** (Rudin, *Functional Analysis*,
Theorem 11.17): for every finite index type `ι` and every compact subset `X ⊆ ι → ℂ`,
`Complex.shilovBoundary X` is itself an analytic boundary of `X` (and hence the unique
minimal analytic boundary of `X`). -/
theorem isAnalyticBoundary_shilovBoundary {ι : Type*} [Finite ι] {X : Set (ι → ℂ)}
    (hX : IsCompact X) :
    IsAnalyticBoundary X (shilovBoundary X) := by
  obtain ⟨K₀, hmin⟩ := exists_minimal_isAnalyticBoundary hX
  have heq : shilovBoundary X = K₀ :=
    Subset.antisymm (shilovBoundary_subset_of_isAnalyticBoundary hmin.prop)
      (subset_sInter fun _ hK ↦ minimal_isAnalyticBoundary_subset hX hmin hK)
  rw [heq]
  exact hmin.prop

end ExistenceAndMinimality

/-! ### Shilov Boundary Maximum Modulus Principle and Supremum Identity -/

section MaximumPrinciple

variable {ι : Type*} [Finite ι]

/-- **Shilov boundary maximum modulus principle**: if `X ⊆ ι → ℂ` is compact and
`f : (ι → ℂ) → ℂ` is complex differentiable on an open set `U ⊇ X`, then any modulus bound
`‖f v‖ ≤ M` holding on `Complex.shilovBoundary X` propagates to every `z ∈ X`. -/
theorem norm_le_of_forall_mem_shilovBoundary {X : Set (ι → ℂ)} (hX : IsCompact X)
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → ℂ} (hU : IsOpen U) (hXU : X ⊆ U)
    (hf : DifferentiableOn ℂ f U) {M : ℝ}
    (hM : ∀ v ∈ shilovBoundary X, ‖f v‖ ≤ M) {z : ι → ℂ} (hz : z ∈ X) :
    ‖f z‖ ≤ M := by
  obtain ⟨v, hv, hfv⟩ := (isAnalyticBoundary_shilovBoundary hX).2.2 U f hU hXU hf z hz
  exact hfv.trans (hM v hv)

/-- For any compact `X ⊆ ι → ℂ` and any function `f : (ι → ℂ) → ℂ` complex differentiable on an
open neighborhood `U ⊇ X`, the supremum of `‖f ·‖` over `Complex.shilovBoundary X` equals its
supremum over `X`. -/
theorem sSup_norm_image_shilovBoundary {X : Set (ι → ℂ)} (hX : IsCompact X)
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → ℂ} (hU : IsOpen U) (hXU : X ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    sSup ((fun z ↦ ‖f z‖) '' shilovBoundary X) = sSup ((fun z ↦ ‖f z‖) '' X) := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp [shilovBoundary_empty]
  · have hcont : ContinuousOn (fun z ↦ ‖f z‖) X := (hf.continuousOn.mono hXU).norm
    have hbdd_X : BddAbove ((fun z ↦ ‖f z‖) '' X) := (hX.image_of_continuousOn hcont).bddAbove
    have hS_ne : ((fun z ↦ ‖f z‖) '' shilovBoundary X).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hX_ne
      obtain ⟨v, hv, _⟩ := (isAnalyticBoundary_shilovBoundary hX).2.2 U f hU hXU hf z₀ hz₀
      exact ⟨‖f v‖, v, hv, rfl⟩
    refine le_antisymm
      (csSup_le_csSup hbdd_X hS_ne (image_mono (shilovBoundary_subset hX)))
      (csSup_le (hX_ne.image _) ?_)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, hfv⟩ := (isAnalyticBoundary_shilovBoundary hX).2.2 U f hU hXU hf z hz
    exact hfv.trans (le_csSup (hbdd_X.mono (image_mono (shilovBoundary_subset hX))) ⟨v, hv, rfl⟩)

end MaximumPrinciple

/-! ### Concrete Witnesses: Discs and Polydiscs -/

section Witnesses

/-- The unit sphere `Metric.sphere (0 : Fin 1 → ℂ) 1` is an analytic boundary of the closed unit
disc `Metric.closedBall (0 : Fin 1 → ℂ) 1`. -/
theorem isAnalyticBoundary_closedBall_sphere_fin_one :
    IsAnalyticBoundary (Metric.closedBall (0 : Fin 1 → ℂ) 1) (Metric.sphere (0 : Fin 1 → ℂ) 1) := by
  refine ⟨isCompact_sphere (0 : Fin 1 → ℂ) 1, sphere_subset_closedBall, fun U f hU hXU hf z hz ↦ ?_⟩
  have hS_ne : (sphere (0 : Fin 1 → ℂ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : ContinuousOn (fun w ↦ ‖f w‖) (sphere (0 : Fin 1 → ℂ) 1) :=
    (hf.continuousOn.mono (sphere_subset_closedBall.trans hXU)).norm
  obtain ⟨v, hvS, hv_max⟩ := (isCompact_sphere (0 : Fin 1 → ℂ) 1).exists_isMaxOn hS_ne hcont
  refine ⟨v, hvS, ?_⟩
  have hdiff_cl : DiffContOnCl ℂ f (ball (0 : Fin 1 → ℂ) 1) := by
    refine ⟨hf.mono (ball_subset_closedBall.trans hXU), ?_⟩
    rw [closure_ball (0 : Fin 1 → ℂ) one_ne_zero]
    exact hf.continuousOn.mono hXU
  have hz_cl : z ∈ closure (ball (0 : Fin 1 → ℂ) 1) := by
    rwa [closure_ball (0 : Fin 1 → ℂ) one_ne_zero]
  exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl
    (fun w hw ↦ hv_max (by rwa [frontier_ball (0 : Fin 1 → ℂ) one_ne_zero] at hw)) hz_cl

/-- The Shilov boundary of the closed unit disc `Metric.closedBall (0 : Fin 1 → ℂ) 1` equals the
unit circle `Metric.sphere (0 : Fin 1 → ℂ) 1`. -/
theorem shilovBoundary_closedBall_fin_one :
    shilovBoundary (Metric.closedBall (0 : Fin 1 → ℂ) 1) = Metric.sphere (0 : Fin 1 → ℂ) 1 := by
  refine Subset.antisymm
    (shilovBoundary_subset_of_isAnalyticBoundary isAnalyticBoundary_closedBall_sphere_fin_one) ?_
  intro w hwS
  rw [mem_shilovBoundary_iff]
  intro K hK
  have hw_norm : ‖w 0‖ = 1 := by
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hwS
    refine le_antisymm ((norm_le_pi_norm w 0).trans_eq hw1) ?_
    rw [← hw1, pi_norm_le_iff_of_nonneg (norm_nonneg (w 0))]
    intro j
    fin_cases j
    exact le_rfl
  have hw0_ne : w 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  let g : (Fin 1 → ℂ) → ℂ := fun z ↦ (1 + (w 0)⁻¹ * z 0) / 2
  have hg_diff : DifferentiableOn ℂ g univ := by
    have heq : g = fun z : Fin 1 → ℂ ↦ (2 : ℂ)⁻¹ • ((1 : ℂ) + (w 0)⁻¹ • z (0 : Fin 1)) := by
      ext z
      simp [g, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact (((differentiable_const (1 : ℂ)).fun_add
      ((differentiable_apply (0 : Fin 1)).const_smul (w 0)⁻¹)).const_smul
      (2 : ℂ)⁻¹).differentiableOn
  have hgw : ‖g w‖ = 1 := by
    have : g w = 1 := by
      simp only [g, inv_mul_cancel₀ hw0_ne]
      norm_num
    rw [this, norm_one]
  obtain ⟨v, hvK, hgv⟩ :=
    hK.2.2 univ g isOpen_univ (subset_univ _) hg_diff w (sphere_subset_closedBall hwS)
  have hv_le1 : ‖(w 0)⁻¹ * v 0‖ ≤ 1 := by
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (hK.2.1 hvK)
    have hv0 : ‖v 0‖ ≤ 1 := (norm_le_pi_norm v 0).trans hv1
    rw [norm_mul, norm_inv, hw_norm, inv_one, one_mul]
    exact hv0
  have hgv_le1 : ‖g v‖ ≤ 1 := by
    calc ‖g v‖ = ‖(1 : ℂ) + (w 0)⁻¹ * v 0‖ / 2 := by simp [g]
      _ ≤ (‖(1 : ℂ)‖ + ‖(w 0)⁻¹ * v 0‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (1 + 1) / 2 := by rw [norm_one]; linarith
      _ = 1 := by norm_num
  have hgv_eq1 : ‖g v‖ = 1 := le_antisymm hgv_le1 (hgw ▸ hgv)
  have hv_eq_w : v = w := by
    ext j
    fin_cases j
    have h1 : (w 0)⁻¹ * v 0 = 1 := norm_eq_one_of_norm_add_one_div_two_eq_one hv_le1 hgv_eq1
    exact ((inv_mul_eq_one₀ hw0_ne).mp h1).symm
  rwa [← hv_eq_w]

private lemma norm_le_of_forall_mem_pi_sphere :
    ∀ {n : ℕ} {f : (Fin n → ℂ) → ℂ} {M : ℝ},
      DifferentiableOn ℂ f (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1) →
      (∀ ζ ∈ univ.pi (fun _ : Fin n ↦ sphere (0 : ℂ) 1), ‖f ζ‖ ≤ M) →
      ∀ w ∈ univ.pi (fun _ : Fin n ↦ closedBall (0 : ℂ) 1), ‖f w‖ ≤ M
  | 0, f, M, _, hM, w, _ => hM w (mem_univ_pi.mpr fun j ↦ Fin.elim0 j)
  | n + 1, f, M, hf, hM, w, hw => by
    have hcons : ∀ x ∈ closedBall (0 : ℂ) 1,
        ∀ y ∈ univ.pi (fun _ : Fin n ↦ closedBall (0 : ℂ) 1),
        (Fin.cons x y : Fin (n + 1) → ℂ) ∈
          univ.pi fun _ : Fin (n + 1) ↦ closedBall (0 : ℂ) 1 := by
      intro x hx y hy
      rw [mem_univ_pi, Fin.forall_fin_succ]
      exact ⟨hx, fun j ↦ mem_univ_pi.mp hy j⟩
    have hcons_diff : ∀ x : ℂ,
        Differentiable ℂ (fun y : Fin n → ℂ ↦ (Fin.cons x y : Fin (n + 1) → ℂ)) := by
      intro x
      refine differentiable_pi.mpr fun j ↦ ?_
      refine Fin.cases ?_ ?_ j
      · simp [differentiable_const]
      · intro k
        simp [differentiable_apply]
    have hcons_diff₀ : ∀ y : Fin n → ℂ,
        Differentiable ℂ (fun x : ℂ ↦ (Fin.cons x y : Fin (n + 1) → ℂ)) := by
      intro y
      refine differentiable_pi.mpr fun j ↦ ?_
      refine Fin.cases ?_ ?_ j
      · simp
      · intro k
        simp [differentiable_const]
    have hwt : Fin.tail w ∈ univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1 :=
      mem_univ_pi.mpr fun j ↦ mem_univ_pi.mp hw j.succ
    have hslice : ∀ ζ₀ ∈ sphere (0 : ℂ) 1, ‖f (Fin.cons ζ₀ (Fin.tail w))‖ ≤ M := fun ζ₀ hζ₀ ↦ by
      refine norm_le_of_forall_mem_pi_sphere
        (hf.comp (hcons_diff ζ₀).differentiableOn fun y hy ↦
          hcons ζ₀ (sphere_subset_closedBall hζ₀) y hy)
        (fun ζ' hζ' ↦ hM (Fin.cons ζ₀ ζ') ?_) _ hwt
      rw [mem_univ_pi, Fin.forall_fin_succ]
      exact ⟨hζ₀, fun j ↦ mem_univ_pi.mp hζ' j⟩
    let g : ℂ → ℂ := fun x ↦ f (Fin.cons x (Fin.tail w))
    have hg_diff : DiffContOnCl ℂ g (ball (0 : ℂ) 1) := by
      refine ⟨hf.comp (hcons_diff₀ (Fin.tail w)).differentiableOn fun x hx ↦
          hcons x (ball_subset_closedBall hx) _ hwt, ?_⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact (hf.comp (hcons_diff₀ (Fin.tail w)).differentiableOn fun x hx ↦
        hcons x hx _ hwt).continuousOn
    have hw₀ : w 0 ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact mem_univ_pi.mp hw 0
    simpa only [g, Fin.cons_self_tail] using norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg_diff (fun x hx ↦ hslice x (by rwa [frontier_ball (0 : ℂ) one_ne_zero] at hx)) hw₀

/-- For every finite index type `ι`, the unit polytorus
`Set.univ.pi (fun _ : ι ↦ Metric.sphere 0 1)` is an analytic boundary of the closed unit
polydisc `Metric.closedBall (0 : ι → ℂ) 1`. -/
theorem isAnalyticBoundary_closedBall_pi_sphere {ι : Type*} [Fintype ι] :
    IsAnalyticBoundary (Metric.closedBall (0 : ι → ℂ) 1)
      (Set.univ.pi fun _ : ι ↦ Metric.sphere (0 : ℂ) 1) := by
  let T : Set (ι → ℂ) := Set.univ.pi fun _ : ι ↦ Metric.sphere (0 : ℂ) 1
  have hT_comp : IsCompact T := isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1
  have hT_sub : T ⊆ Metric.closedBall (0 : ι → ℂ) 1 := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact (mem_sphere_zero_iff_norm.mp (mem_univ_pi.mp hζ i)).le
  refine ⟨hT_comp, hT_sub, fun U f hU hXU hf z hz ↦ ?_⟩
  have hT_ne : T.Nonempty := ⟨fun _ ↦ 1, mem_univ_pi.mpr fun _ ↦ by simp⟩
  obtain ⟨v, hvT, hv_max⟩ :=
    hT_comp.exists_isMaxOn hT_ne (hf.continuousOn.mono (hT_sub.trans hXU)).norm
  refine ⟨v, hvT, ?_⟩
  let n := Fintype.card ι
  let σ : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let e : (Fin n → ℂ) → (ι → ℂ) := fun y i ↦ y (σ.symm i)
  have he_diff : Differentiable ℂ e :=
    differentiable_pi.mpr fun i ↦ differentiable_apply (σ.symm i)
  have hclosed_pi : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1) ⊆ e ⁻¹' U := by
    intro y hy
    refine hXU (mem_closedBall_zero_iff.mpr ?_)
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact mem_closedBall_zero_iff.mp (mem_univ_pi.mp hy (σ.symm i))
  let y₀ : Fin n → ℂ := fun j ↦ z (σ j)
  have hy₀_mem : y₀ ∈ univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1 := by
    refine mem_univ_pi.mpr fun j ↦ mem_closedBall_zero_iff.mpr ?_
    exact (norm_le_pi_norm z (σ j)).trans (mem_closedBall_zero_iff.mp hz)
  have hey₀ : e y₀ = z := by
    ext i
    simp [e, y₀]
  have hbound : ‖(f ∘ e) y₀‖ ≤ ‖f v‖ := by
    refine norm_le_of_forall_mem_pi_sphere
      ((hf.comp he_diff.differentiableOn (mapsTo_preimage _ _)).mono hclosed_pi)
      (fun ζ hζ ↦ hv_max (mem_univ_pi.mpr fun i ↦ ?_)) _ hy₀_mem
    exact mem_univ_pi.mp hζ (σ.symm i)
  simpa [hey₀] using hbound

/-- For every finite index type `ι`, the Shilov boundary of the closed unit polydisc
`Metric.closedBall (0 : ι → ℂ) 1` equals the unit polytorus
`Set.univ.pi (fun _ : ι ↦ Metric.sphere 0 1)`. -/
theorem shilovBoundary_closedBall_eq_pi_sphere {ι : Type*} [Fintype ι] :
    shilovBoundary (Metric.closedBall (0 : ι → ℂ) 1) =
      Set.univ.pi fun _ : ι ↦ Metric.sphere (0 : ℂ) 1 := by
  classical
  refine Subset.antisymm
    (shilovBoundary_subset_of_isAnalyticBoundary isAnalyticBoundary_closedBall_pi_sphere) ?_
  intro w hwT
  rw [mem_shilovBoundary_iff]
  intro K hK
  have hw_norm : ∀ i : ι, ‖w i‖ = 1 := fun i ↦ mem_sphere_zero_iff_norm.mp (mem_univ_pi.mp hwT i)
  have hw_ne : ∀ i : ι, w i ≠ 0 := fun i ↦ norm_pos_iff.mp (by linarith [hw_norm i])
  let g : (ι → ℂ) → ℂ := fun z ↦ ∏ i : ι, (1 + (w i)⁻¹ * z i) / 2
  have hg_prod : ∀ s : Finset ι,
      Differentiable ℂ fun z : ι → ℂ ↦ ∏ i ∈ s, (1 + (w i)⁻¹ * z i) / 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differentiable_const]
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      have hfac_diff : Differentiable ℂ fun z : ι → ℂ ↦ (1 + (w a)⁻¹ * z a) / 2 := by
        have heq : (fun z : ι → ℂ ↦ (1 + (w a)⁻¹ * z a) / 2) =
            fun z : ι → ℂ ↦ (2 : ℂ)⁻¹ • ((1 : ℂ) + (w a)⁻¹ • z a) := by
          ext z
          simp [smul_eq_mul, div_eq_inv_mul]
        rw [heq]
        exact ((differentiable_const (1 : ℂ)).fun_add
          ((differentiable_apply a).const_smul (w a)⁻¹)).const_smul (2 : ℂ)⁻¹
      exact hfac_diff.fun_mul ih
  have hg_diff : DifferentiableOn ℂ g univ := (hg_prod Finset.univ).differentiableOn
  have hgw : ‖g w‖ = 1 := by
    have : g w = 1 := Finset.prod_eq_one fun i _ ↦ by
      simp only [inv_mul_cancel₀ (hw_ne i)]
      norm_num
    rw [this, norm_one]
  have hw_ball : w ∈ Metric.closedBall (0 : ι → ℂ) 1 :=
    isAnalyticBoundary_closedBall_pi_sphere.2.1 hwT
  obtain ⟨v, hvK, hgv⟩ := hK.2.2 univ g isOpen_univ (subset_univ _) hg_diff w hw_ball
  have hv_le1 : ∀ i : ι, ‖(w i)⁻¹ * v i‖ ≤ 1 := by
    intro i
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (hK.2.1 hvK)
    have hvi : ‖v i‖ ≤ 1 := (norm_le_pi_norm v i).trans hv1
    rw [norm_mul, norm_inv, hw_norm i, inv_one, one_mul]
    exact hvi
  have hfac_le1 : ∀ i : ι, ‖(1 + (w i)⁻¹ * v i) / 2‖ ≤ 1 := by
    intro i
    calc ‖(1 + (w i)⁻¹ * v i) / 2‖ = ‖(1 : ℂ) + (w i)⁻¹ * v i‖ / 2 := by simp
      _ ≤ (‖(1 : ℂ)‖ + ‖(w i)⁻¹ * v i‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (1 + 1) / 2 := by rw [norm_one]; linarith [hv_le1 i]
      _ = 1 := by norm_num
  have hprod_le1 : ∀ s : Finset ι, ∏ j ∈ s, ‖(1 + (w j)⁻¹ * v j) / 2‖ ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : ‖(1 + (w a)⁻¹ * v a) / 2‖ ≤ 1 := hfac_le1 a
      have h2 : 0 ≤ ∏ j ∈ s, ‖(1 + (w j)⁻¹ * v j) / 2‖ :=
        Finset.prod_nonneg fun j _ ↦ norm_nonneg _
      nlinarith [norm_nonneg ((1 + (w a)⁻¹ * v a) / 2)]
  have hgv_le1 : ‖g v‖ ≤ 1 := by
    rw [norm_prod]
    exact hprod_le1 Finset.univ
  have hgv_eq1 : ‖g v‖ = 1 := le_antisymm hgv_le1 (hgw ▸ hgv)
  have hv_eq_w : v = w := by
    ext i
    have hfac_eq1 : ‖(1 + (w i)⁻¹ * v i) / 2‖ = 1 := by
      by_contra hne1
      have hlt1 : ‖(1 + (w i)⁻¹ * v i) / 2‖ < 1 := lt_of_le_of_ne (hfac_le1 i) hne1
      have hprod_lt : ∏ j ∈ Finset.univ.erase i, ‖(1 + (w j)⁻¹ * v j) / 2‖ ≤ 1 :=
        hprod_le1 (Finset.univ.erase i)
      have hmul_lt : ‖g v‖ < 1 := by
        rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        nlinarith [norm_nonneg ((1 + (w i)⁻¹ * v i) / 2),
          Finset.prod_nonneg (s := Finset.univ.erase i)
            (fun j _ ↦ norm_nonneg ((1 + (w j)⁻¹ * v j) / 2))]
      linarith
    have h1 : (w i)⁻¹ * v i = 1 := norm_eq_one_of_norm_add_one_div_two_eq_one (hv_le1 i) hfac_eq1
    exact ((inv_mul_eq_one₀ (hw_ne i)).mp h1).symm
  rwa [← hv_eq_w]

/-- In dimension `2`, the Shilov boundary of the closed unit polydisc
`Metric.closedBall (0 : Fin 2 → ℂ) 1` is strictly smaller than the topological sphere
`Metric.sphere (0 : Fin 2 → ℂ) 1`. -/
theorem shilovBoundary_closedBall_fin_two_ne_sphere :
    shilovBoundary (Metric.closedBall (0 : Fin 2 → ℂ) 1) ≠ Metric.sphere (0 : Fin 2 → ℂ) 1 := by
  intro heq
  let p : Fin 2 → ℂ := ![1, 0]
  have hp_sphere : p ∈ Metric.sphere (0 : Fin 2 → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ?_ ((norm_le_pi_norm p 0).trans_eq' (by simp [p]))
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j <;> simp [p]
  rw [← heq, shilovBoundary_closedBall_eq_pi_sphere] at hp_sphere
  have hp1 := mem_univ_pi.mp hp_sphere 1
  simp [p] at hp1

end Witnesses

end Complex
