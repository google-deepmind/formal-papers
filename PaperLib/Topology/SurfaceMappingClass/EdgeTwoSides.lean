module

public import PaperLib.Topology.SurfaceMappingClass.CubicSurfaceGraph
public import PaperLib.Topology.SurfaceMappingClass.PlanarRails
public import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Path.Basic

/-!
# Single-Edge Subdivision and Open-Edge Two-Sided Neighborhoods

This module provides:
1. `subdivideEdgeAt`: subdivides a single edge `e₀` of an `EmbeddedSurfaceGraph S` at an interior
   parameter `t₀ ∈ (0, 1)`, preserving the carrier and vertex degrees.
2. `exists_open_edge_two_sides_of_isOpen` (and its `ball 0 3` specialization
   `exists_open_edge_two_sides`): every interior point of an edge in the image `φ '' U` of an
   open set `U ⊆ ℂ` under an open chart embedding has an open neighborhood split by the edge
   into two disjoint Schoenflies open disks inside `G.carrierᶜ`.
3. Face-boundary helpers including `exists_face_connecting_components` and
   `exists_edge_interior_on_face_boundary_of_subset_range`.
-/

public section

noncomputable section

open Set Topology Metric Real TauCeti unitInterval

namespace TopologicalSpace

/-! ### 1. Edge Subdivision at a Point and Open-Edge Two-Sided Neighborhood -/

section EdgeTwoSides

private lemma isOpenEmbedding_shift_scale {S : Type*} [TopologicalSpace S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (fun z : ℂ ↦ φ (z₀ + (r : ℂ) * z)) :=
  hφ.comp ((Homeomorph.addLeft z₀).isOpenEmbedding.comp
    (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')).isOpenEmbedding)

/-- Subdivide a single edge `e₀` of `G` at an interior parameter `t₀ ∈ (0, 1)`. -/
@[expose] def subdivideEdgeAt {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e₀ : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    EmbeddedSurfaceGraph S where
  verts := insert (G.edge e₀ t₀) G.verts
  numEdges := G.numEdges + 1
  edge i :=
    Sum.elim (fun e ↦ if e = e₀ then (G.edge e₀).comp (segParam 0 t₀) else G.edge e)
      (fun _ : Fin 1 ↦ (G.edge e₀).comp (segParam t₀ 1)) (finSumFinEquiv.symm i)
  edge_injective i := by
    cases finSumFinEquiv.symm i with
    | inl e =>
      dsimp only [Sum.elim]; split_ifs with he
      · exact (G.edge_injective e₀).comp (segParam_injective ht₀.1.ne)
      · exact G.edge_injective e
    | inr _ => exact (G.edge_injective e₀).comp (segParam_injective ht₀.2.ne)
  edge_endpoints i := by
    cases finSumFinEquiv.symm i with
    | inl e =>
      dsimp only [Sum.elim]; split_ifs with he
      · simp only [ContinuousMap.comp_apply, segParam_zero, segParam_one]
        exact ⟨Finset.mem_insert_of_mem (G.edge_endpoints e₀).1, Finset.mem_insert_self _ _⟩
      · exact ⟨Finset.mem_insert_of_mem (G.edge_endpoints e).1,
          Finset.mem_insert_of_mem (G.edge_endpoints e).2⟩
    | inr _ =>
      simp only [Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero, segParam_one]
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (G.edge_endpoints e₀).2⟩
  edge_open_disjoint_verts i t ht hV := by
    rcases Finset.mem_insert.mp hV with hpt | hVg
    · cases h : finSumFinEquiv.symm i with
      | inl e =>
        rw [h] at hpt; dsimp only [Sum.elim] at hpt; split_ifs at hpt with he
        · exact (segParam_mem_Ioo ht₀.1 ht).2.ne (G.edge_injective e₀ hpt)
        · exact G.edge_open_disjoint_edge e e₀ he t ht t₀ hpt
      | inr _ =>
        rw [h] at hpt; exact (segParam_mem_Ioo ht₀.2 ht).1.ne' (G.edge_injective e₀ hpt)
    · cases h : finSumFinEquiv.symm i with
      | inl e =>
        rw [h] at hVg; dsimp only [Sum.elim] at hVg; split_ifs at hVg with he
        · have hm := segParam_mem_Ioo ht₀.1 ht
          exact G.edge_open_disjoint_verts e₀ _ ⟨hm.1, lt_trans hm.2 ht₀.2⟩ hVg
        · exact G.edge_open_disjoint_verts e t ht hVg
      | inr _ =>
        rw [h] at hVg; have hm := segParam_mem_Ioo ht₀.2 ht
        exact G.edge_open_disjoint_verts e₀ _ ⟨lt_trans ht₀.1 hm.1, hm.2⟩ hVg
  edge_open_disjoint_edge i₁ i₂ hne t₁ ht₁ t₂ heq := by
    have hne' : finSumFinEquiv.symm i₁ ≠ finSumFinEquiv.symm i₂ :=
      fun h ↦ hne (finSumFinEquiv.symm.injective h)
    cases h₁ : finSumFinEquiv.symm i₁ with
    | inl e₁ =>
      cases h₂ : finSumFinEquiv.symm i₂ with
      | inl e₂ =>
        rw [h₁, h₂] at heq hne'; dsimp only [Sum.elim] at heq
        have hne_e : e₁ ≠ e₂ := fun h ↦ hne' (congrArg Sum.inl h)
        by_cases he1 : e₁ = e₀
        · by_cases he2 : e₂ = e₀
          · exact hne_e (he1.trans he2.symm)
          · simp only [he1, he2, ↓reduceIte] at heq
            have hm := segParam_mem_Ioo ht₀.1 ht₁
            exact G.edge_open_disjoint_edge e₀ e₂ (he1 ▸ hne_e) _
              ⟨hm.1, lt_trans hm.2 ht₀.2⟩ t₂ heq
        · by_cases he2 : e₂ = e₀
          · simp only [he1, he2, ↓reduceIte] at heq
            exact G.edge_open_disjoint_edge e₁ e₀ (he2 ▸ hne_e) t₁ ht₁ _ heq
          · simp only [he1, he2, ↓reduceIte] at heq
            exact G.edge_open_disjoint_edge e₁ e₂ hne_e t₁ ht₁ t₂ heq
      | inr _ =>
        rw [h₁, h₂] at heq; dsimp only [Sum.elim] at heq; split_ifs at heq with he1
        · exact (lt_of_lt_of_le (segParam_mem_Ioo ht₀.1 ht₁).2
            (segParam_range ht₀.2 ▸ mem_range_self t₂).1).ne (G.edge_injective e₀ heq)
        · exact G.edge_open_disjoint_edge e₁ e₀ he1 t₁ ht₁ _ heq
    | inr _ =>
      cases h₂ : finSumFinEquiv.symm i₂ with
      | inl e₂ =>
        rw [h₁, h₂] at heq; dsimp only [Sum.elim] at heq; split_ifs at heq with he2
        · exact (lt_of_le_of_lt (segParam_range ht₀.1 ▸ mem_range_self t₂).2
            (segParam_mem_Ioo ht₀.2 ht₁).1).ne' (G.edge_injective e₀ heq)
        · have hm := segParam_mem_Ioo ht₀.2 ht₁
          exact G.edge_open_disjoint_edge e₀ e₂ (Ne.symm he2) _
            ⟨lt_trans ht₀.1 hm.1, hm.2⟩ t₂ heq
      | inr _ =>
        rw [h₁, h₂] at hne'; exact hne' (congrArg Sum.inr (Subsingleton.elim _ _))

@[simp] theorem subdivideEdgeAt_carrier {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e₀ : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    (subdivideEdgeAt G e₀ ht₀).carrier = G.carrier := by
  ext x; simp only [EmbeddedSurfaceGraph.mem_carrier_iff, subdivideEdgeAt]
  constructor
  · rintro (hV | ⟨i, t, rfl⟩)
    · rcases Finset.mem_insert.mp hV with rfl | hVg
      · exact Or.inr ⟨e₀, t₀, rfl⟩
      · exact Or.inl hVg
    · cases h : finSumFinEquiv.symm i with
      | inl e =>
        dsimp only [Sum.elim]; split_ifs with he
        · exact Or.inr ⟨e₀, segParam 0 t₀ t, rfl⟩
        · exact Or.inr ⟨e, t, rfl⟩
      | inr _ => exact Or.inr ⟨e₀, segParam t₀ 1 t, rfl⟩
  · rintro (hV | ⟨e, s, rfl⟩)
    · exact Or.inl (Finset.mem_insert_of_mem hV)
    · by_cases he : e = e₀
      · subst he
        by_cases hs : s ≤ t₀
        · obtain ⟨u, hu⟩ := (segParam_range ht₀.1).symm.subset ⟨s.property.1, hs⟩
          exact Or.inr ⟨finSumFinEquiv (Sum.inl e), u, by
            simp only [Equiv.symm_apply_apply, Sum.elim_inl, ↓reduceIte,
              ContinuousMap.comp_apply, hu]⟩
        · push Not at hs
          obtain ⟨u, hu⟩ := (segParam_range ht₀.2).symm.subset ⟨hs.le, s.property.2⟩
          exact Or.inr ⟨finSumFinEquiv (Sum.inr 0), u, by
            simp only [Equiv.symm_apply_apply, Sum.elim_inr, ContinuousMap.comp_apply, hu]⟩
      · exact Or.inr ⟨finSumFinEquiv (Sum.inl e), s, by
          simp only [Equiv.symm_apply_apply, Sum.elim_inl, he, ↓reduceIte]⟩

theorem subdivideEdgeAt_incEdges_new {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e₀ : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    (subdivideEdgeAt G e₀ ht₀).incEdges (G.edge e₀ t₀) =
      ({finSumFinEquiv (Sum.inl e₀), finSumFinEquiv (Sum.inr 0)} :
        Finset (Fin (subdivideEdgeAt G e₀ ht₀).numEdges)) := by
  have hp_notV : G.edge e₀ t₀ ∉ G.verts := G.edge_open_disjoint_verts e₀ t₀ ht₀
  refine Finset.ext fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · rw [EmbeddedSurfaceGraph.mem_incEdges_iff] at hi; dsimp only [subdivideEdgeAt] at hi
    cases h : finSumFinEquiv.symm i with
    | inl e =>
      rw [h] at hi; dsimp only [Sum.elim] at hi; split_ifs at hi with he
      · subst he
        exact ((Equiv.symm_apply_eq _).mp h) ▸ Finset.mem_insert_self _ _
      · rcases hi with h0 | h1
        · exact (hp_notV (h0 ▸ (G.edge_endpoints e).1)).elim
        · exact (hp_notV (h1 ▸ (G.edge_endpoints e).2)).elim
    | inr j =>
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      exact ((Equiv.symm_apply_eq _).mp h) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rw [EmbeddedSurfaceGraph.mem_incEdges_iff]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · right; dsimp only [subdivideEdgeAt]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, ↓reduceIte,
        ContinuousMap.comp_apply, segParam_one]
    · rcases Finset.mem_singleton.mp hi with rfl
      left; dsimp only [subdivideEdgeAt]
      simp only [Equiv.symm_apply_apply, Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero]

theorem subdivideEdgeAt_card_incEdges_old {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e₀ : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1)
    {v : S} (hv : v ∈ G.verts) :
    ((subdivideEdgeAt G e₀ ht₀).incEdges v).card = (G.incEdges v).card := by
  have hp_ne : G.edge e₀ t₀ ≠ v := fun h ↦ G.edge_open_disjoint_verts e₀ t₀ ht₀ (h ▸ hv)
  let G' := subdivideEdgeAt G e₀ ht₀
  let f : Fin G.numEdges → Fin G'.numEdges := fun e ↦
    if e = e₀ ∧ G.edge e₀ 1 = v then finSumFinEquiv (Sum.inr 0) else finSumFinEquiv (Sum.inl e)
  refine (Finset.card_bij (fun e _ ↦ f e) ?_ ?_ ?_).symm
  · intro e he
    rw [EmbeddedSurfaceGraph.mem_incEdges_iff] at he ⊢
    dsimp only [G', subdivideEdgeAt, f]
    split_ifs with h1
    · right; simp only [Equiv.symm_apply_apply, Sum.elim_inr, ContinuousMap.comp_apply,
        segParam_one, h1.2]
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl]; split_ifs with he0
      · subst he0; left; simp only [ContinuousMap.comp_apply, segParam_zero]
        exact he.resolve_right (fun h ↦ h1 ⟨rfl, h⟩)
      · exact he
  · intro e₁ _ e₂ _ hfeq
    dsimp only [f, G', subdivideEdgeAt] at hfeq
    split_ifs at hfeq with h1 h2 h2
    · exact h1.1.trans h2.1.symm
    · exact (Sum.inr_ne_inl (finSumFinEquiv.injective hfeq)).elim
    · exact (Sum.inl_ne_inr (finSumFinEquiv.injective hfeq)).elim
    · exact Sum.inl.inj (finSumFinEquiv.injective hfeq)
  · intro i hi
    rw [EmbeddedSurfaceGraph.mem_incEdges_iff] at hi; dsimp only [G', subdivideEdgeAt] at hi
    cases h : finSumFinEquiv.symm i with
    | inl e =>
      rw [h] at hi; dsimp only [Sum.elim] at hi; split_ifs at hi with he0
      · subst he0; simp only [ContinuousMap.comp_apply, segParam_zero, segParam_one] at hi
        have h0 : G.edge e 0 = v := hi.resolve_right hp_ne
        have h1ne : G.edge e 1 ≠ v := fun h1 ↦ G.edge_zero_ne_one e (h0.trans h1.symm)
        refine ⟨e, (G.mem_incEdges_iff v e).mpr (Or.inl h0), ?_⟩
        dsimp only [f, G', subdivideEdgeAt]
        rw [ite_eq_right_iff.mpr fun hc ↦ (h1ne hc.2).elim, ← h]
        exact finSumFinEquiv.apply_symm_apply i
      · refine ⟨e, (G.mem_incEdges_iff v e).mpr hi, ?_⟩
        dsimp only [f, G', subdivideEdgeAt]
        rw [ite_eq_right_iff.mpr fun hc ↦ (he0 hc.1).elim, ← h]
        exact finSumFinEquiv.apply_symm_apply i
    | inr j =>
      rw [h] at hi; simp only [Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero,
        segParam_one] at hi
      have h1 : G.edge e₀ 1 = v := hi.resolve_left hp_ne
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      refine ⟨e₀, (G.mem_incEdges_iff v e₀).mpr (Or.inr h1), ?_⟩
      dsimp only [f, G', subdivideEdgeAt]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨rfl, h1⟩).elim, ← h]
      exact finSumFinEquiv.apply_symm_apply i


@[simp] theorem subdivideEdgeAt_verts {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e₀ : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    (subdivideEdgeAt G e₀ ht₀).verts = insert (G.edge e₀ t₀) G.verts := rfl

@[simp] theorem subdivideEdgeAt_numEdges {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e₀ : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    (subdivideEdgeAt G e₀ ht₀).numEdges = G.numEdges + 1 := rfl

theorem subdivideEdgeAt_edge_inl_self {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e₀ : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    (subdivideEdgeAt G e₀ ht₀).edge (finSumFinEquiv (Sum.inl e₀)) =
      (G.edge e₀).comp (segParam 0 t₀) := by
  dsimp only [subdivideEdgeAt]; simp

theorem subdivideEdgeAt_edge_inl_ne {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e₀ : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1)
    {e : Fin G.numEdges} (he : e ≠ e₀) :
    (subdivideEdgeAt G e₀ ht₀).edge (finSumFinEquiv (Sum.inl e)) = G.edge e := by
  dsimp only [subdivideEdgeAt]; simp [he]

theorem subdivideEdgeAt_edge_inr {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e₀ : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    (subdivideEdgeAt G e₀ ht₀).edge (finSumFinEquiv (Sum.inr 0)) =
      (G.edge e₀).comp (segParam t₀ 1) := by
  dsimp only [subdivideEdgeAt]; simp

/-- **Open-edge two-sided neighborhood theorem**: around any interior point `G.edge e t₀` lying
in `φ '' U` for an open set `U ⊆ ℂ`, there is a sub-interval `(a, b) ∋ t₀`, an open neighborhood
`W ⊆ φ '' U` of `G.edge e t₀`, and two planar Schoenflies homeomorphisms `h₁, h₂ : ℂ ≃ₜ ℂ` such
that `W \ G.carrier` is the disjoint union of the two open disks `φ '' h₁ '' ball 0 1` and
`φ '' h₂ '' ball 0 1`, each bounded in `G.carrier` by `G.edge e '' Icc a b`. -/
theorem exists_open_edge_two_sides_of_isOpen
    {S : Type*} [TopologicalSpace S] [T2Space S]
    (G : EmbeddedSurfaceGraph S) {φ : ℂ → S} (hφ : IsOpenEmbedding φ)
    {U : Set ℂ} (hU : IsOpen U)
    (e : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1)
    (hmem : G.edge e t₀ ∈ φ '' U) :
    ∃ (a b : I) (W : Set S) (h₁ h₂ : ℂ ≃ₜ ℂ),
      (0 : I) < a ∧ a < t₀ ∧ t₀ < b ∧ b < 1 ∧
      IsOpen W ∧ G.edge e t₀ ∈ W ∧ W ⊆ φ '' U ∧
      W ∩ G.carrier = G.edge e '' Ioo a b ∧
      W \ G.carrier = (φ '' (h₁ '' ball (0 : ℂ) 1)) ∪ (φ '' (h₂ '' ball (0 : ℂ) 1)) ∧
      Disjoint (φ '' (h₁ '' ball (0 : ℂ) 1)) (φ '' (h₂ '' ball (0 : ℂ) 1)) ∧
      h₁ '' closedBall (0 : ℂ) 1 ⊆ U ∧
      h₂ '' closedBall (0 : ℂ) 1 ⊆ U ∧
      φ '' (h₁ '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a b ∧
      φ '' (h₂ '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a b := by
  classical
  obtain ⟨z₀, hz₀_U, hz₀_eq⟩ := hmem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀_U
  let ρ : ℝ := r / 2
  have hρ_pos : (0 : ℝ) < ρ := half_pos hr_pos
  let ψ : ℂ → S := fun z ↦ φ (z₀ + (ρ : ℂ) * z)
  have hψ : IsOpenEmbedding ψ := isOpenEmbedding_shift_scale hφ z₀ hρ_pos
  have hψ0 : ψ 0 = G.edge e t₀ := by simp [ψ, hz₀_eq]
  have hψ_sub_U : ∀ z ∈ closedBall (0 : ℂ) 1, z₀ + (ρ : ℂ) * z ∈ U := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    refine hr_sub ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le]
    calc ρ * ‖z‖ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hzn hρ_pos.le
      _ = r / 2 := mul_one ρ
      _ < r := half_lt_self hr_pos
  let Gp := subdivideEdgeAt G e ht₀
  have hv_p : G.edge e t₀ ∈ Gp.verts := Finset.mem_insert_self _ _
  obtain ⟨δ, hδ_pos, hδ_le1, Γ, m, hΓ_J, hΓ_ball, h0_in, hv_avoid, he_avoid, hm_cross⟩ :=
    exists_vertex_crossing_curve Gp hv_p hψ hψ0
  let A : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ ((ρ * δ : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (mul_pos hρ_pos hδ_pos).ne')).trans (Homeomorph.addLeft z₀)
  have hA_apply : ∀ z : ℂ, A z = z₀ + ((ρ * δ : ℝ) : ℂ) * z := fun _ ↦ rfl
  have hφA : ∀ z : ℂ, φ (A z) = ψ ((δ : ℂ) * z) := fun z ↦ by
    rw [hA_apply]; dsimp only [ψ]; push_cast; ring_nf
  have hA_cb : A '' closedBall (0 : ℂ) 1 ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have hdz : (δ : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp hz]
    have heq : A z = z₀ + (ρ : ℂ) * ((δ : ℂ) * z) := by rw [hA_apply]; push_cast; ring
    rw [heq]; exact hψ_sub_U _ hdz
  have hΓ_fill_cb : filledHull Γ ⊆ closedBall (0 : ℂ) 1 := by
    have henc : JordanStrictlyEncloses Γ (sphere (0 : ℂ) (1 / 2)) := by
      rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (by norm_num)]; exact hΓ_ball
    have hsub := henc.filledHull_subset_jordanInside hΓ_J (isJordanCurve_sphere 0 (by norm_num))
    rw [jordanInside_sphere 0 (by norm_num)] at hsub
    exact hsub.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  -- Identify the two incident edges `iL`, `iR` at `G.edge e t₀` in `Gp`.
  let iL : Fin Gp.numEdges := finSumFinEquiv (Sum.inl e)
  let iR : Fin Gp.numEdges := finSumFinEquiv (Sum.inr 0)
  have hiL_mem : iL ∈ Gp.incEdges (G.edge e t₀) := by
    rw [subdivideEdgeAt_incEdges_new]; exact Finset.mem_insert_self _ _
  have hiR_mem : iR ∈ Gp.incEdges (G.edge e t₀) := by
    rw [subdivideEdgeAt_incEdges_new]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let eHomeo : I ≃ₜ range (G.edge e) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun t ↦ (⟨G.edge e t, mem_range_self t⟩ : range (G.edge e)))
        ⟨fun _ _ h ↦ G.edge_injective e (congrArg Subtype.val h),
          fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩)
      ((G.edge e).continuous.subtype_mk _)
  have heHomeo_val : ∀ u : range (G.edge e), G.edge e (eHomeo.symm u) = u.val := fun u ↦
    congrArg Subtype.val (eHomeo.apply_symm_apply u)
  have hiL_rng : range (Gp.orientFrom (G.edge e t₀) iL) = G.edge e '' Icc 0 t₀ := by
    rw [Gp.range_orientFrom]
    have heq : Gp.edge iL = (G.edge e).comp (segParam 0 t₀) := by
      dsimp only [Gp, subdivideEdgeAt, iL]; simp
    rw [heq, ContinuousMap.coe_comp, range_comp, segParam_range ht₀.1]
  have hiR_rng : range (Gp.orientFrom (G.edge e t₀) iR) = G.edge e '' Icc t₀ 1 := by
    rw [Gp.range_orientFrom]
    have heq : Gp.edge iR = (G.edge e).comp (segParam t₀ 1) := by
      dsimp only [Gp, subdivideEdgeAt, iR]; simp
    rw [heq, ContinuousMap.coe_comp, range_comp, segParam_range ht₀.2]
  let fL : I → I := fun s ↦
    eHomeo.symm ⟨Gp.orientFrom (G.edge e t₀) iL s, by
      have hm : Gp.orientFrom (G.edge e t₀) iL s ∈ G.edge e '' Icc 0 t₀ :=
        hiL_rng ▸ mem_range_self s
      obtain ⟨u, _, hu⟩ := hm; exact ⟨u, hu⟩⟩
  let fR : I → I := fun s ↦
    eHomeo.symm ⟨Gp.orientFrom (G.edge e t₀) iR s, by
      have hm : Gp.orientFrom (G.edge e t₀) iR s ∈ G.edge e '' Icc t₀ 1 :=
        hiR_rng ▸ mem_range_self s
      obtain ⟨u, _, hu⟩ := hm; exact ⟨u, hu⟩⟩
  have hfL_eq : ∀ s : I, G.edge e (fL s) = Gp.orientFrom (G.edge e t₀) iL s := fun s ↦
    heHomeo_val _
  have hfR_eq : ∀ s : I, G.edge e (fR s) = Gp.orientFrom (G.edge e t₀) iR s := fun s ↦
    heHomeo_val _
  have hfL_cont : Continuous fL :=
    eHomeo.symm.continuous.comp ((Gp.orientFrom (G.edge e t₀) iL).continuous.subtype_mk _)
  have hfR_cont : Continuous fR :=
    eHomeo.symm.continuous.comp ((Gp.orientFrom (G.edge e t₀) iR).continuous.subtype_mk _)
  have hfL_inj : Function.Injective fL := fun _ _ h ↦
    Gp.orientFrom_injective (G.edge e t₀) iL (by rw [← hfL_eq, ← hfL_eq, h])
  have hfR_inj : Function.Injective fR := fun _ _ h ↦
    Gp.orientFrom_injective (G.edge e t₀) iR (by rw [← hfR_eq, ← hfR_eq, h])
  have hfL_0 : fL 0 = t₀ := G.edge_injective e ((hfL_eq 0).trans (Gp.orientFrom_zero hiL_mem))
  have hfR_0 : fR 0 = t₀ := G.edge_injective e ((hfR_eq 0).trans (Gp.orientFrom_zero hiR_mem))
  have hfL_mem : ∀ s : I, fL s ∈ Icc 0 t₀ := fun s ↦ by
    obtain ⟨u, hu, heq⟩ := hiL_rng ▸ mem_range_self s
    exact (G.edge_injective e ((hfL_eq s).trans heq.symm)) ▸ hu
  have hfR_mem : ∀ s : I, fR s ∈ Icc t₀ 1 := fun s ↦ by
    obtain ⟨u, hu, heq⟩ := hiR_rng ▸ mem_range_self s
    exact (G.edge_injective e ((hfR_eq s).trans heq.symm)) ▸ hu
  have hfL_1_lt : fL 1 < fL 0 :=
    lt_of_le_of_ne (hfL_0 ▸ (hfL_mem 1).2) (fun h ↦ one_ne_zero (hfL_inj h))
  have hfR_0_lt : fR 0 < fR 1 :=
    lt_of_le_of_ne (hfR_0 ▸ (hfR_mem 1).1) (fun h ↦ zero_ne_one (hfR_inj h))
  have hfL_anti : StrictAnti fL :=
    (hfL_cont.strictMono_of_inj hfL_inj).resolve_left fun hm ↦
      not_lt_of_gt hfL_1_lt (hm zero_lt_one)
  have hfR_mono : StrictMono fR := hfR_cont.strictMono_of_inj_boundedOrder hfR_0_lt.le hfR_inj
  let mL : I := m ⟨iL, hiL_mem⟩
  let mR : I := m ⟨iR, hiR_mem⟩
  let a : I := fL mL
  let b : I := fR mR
  have ha_Ioo : (0 : I) < a ∧ a < t₀ :=
    ⟨lt_of_le_of_lt (hfL_mem 1).1 (hfL_anti (hm_cross ⟨iL, hiL_mem⟩).1.2),
      hfL_0 ▸ hfL_anti (hm_cross ⟨iL, hiL_mem⟩).1.1⟩
  have hb_Ioo : t₀ < b ∧ b < 1 :=
    ⟨hfR_0 ▸ hfR_mono (hm_cross ⟨iR, hiR_mem⟩).1.1,
      lt_of_lt_of_le (hfR_mono (hm_cross ⟨iR, hiR_mem⟩).1.2) (hfR_mem 1).2⟩
  have hab : a < b := lt_trans ha_Ioo.2 hb_Ioo.1
  have hcar_in_fill : ∀ x ∈ G.carrier, x ∈ (fun z ↦ ψ ((δ : ℂ) * z)) '' filledHull Γ →
      x ∈ G.edge e '' Icc a b := by
    intro x hxG hx_fill
    have hxGp : x ∈ Gp.carrier := (subdivideEdgeAt_carrier G e ht₀).symm ▸ hxG
    have hx_cb : x ∈ (fun z ↦ ψ ((δ : ℂ) * z)) '' closedBall (0 : ℂ) 1 :=
      image_mono hΓ_fill_cb hx_fill
    rcases (Gp.mem_carrier_iff x).mp hxGp with hxV | ⟨j, t, rfl⟩
    · by_cases hxp : x = G.edge e t₀
      · exact hxp ▸ ⟨t₀, ⟨ha_Ioo.2.le, hb_Ioo.1.le⟩, rfl⟩
      · exact (hv_avoid x (Finset.mem_erase.mpr ⟨hxp, hxV⟩) hx_cb).elim
    · by_cases hj : j ∈ Gp.incEdges (G.edge e t₀)
      · obtain ⟨s, hs⟩ := (Gp.range_orientFrom (G.edge e t₀) j).symm ▸ mem_range_self t
        have hs_le : s ≤ m ⟨j, hj⟩ := by
          by_contra hgt; push Not at hgt
          exact (hm_cross ⟨j, hj⟩).2.2.2 s hgt (hs ▸ hx_fill)
        have hj_cases : j = iL ∨ j = iR := by
          rw [subdivideEdgeAt_incEdges_new] at hj
          exact (Finset.mem_insert.mp hj).imp id Finset.mem_singleton.mp
        rcases hj_cases with rfl | rfl
        · rw [← hs, ← hfL_eq]
          exact ⟨fL s, ⟨hfL_anti.antitone hs_le, (hfL_mem s).2.trans hb_Ioo.1.le⟩, rfl⟩
        · rw [← hs, ← hfR_eq]
          exact ⟨fR s, ⟨ha_Ioo.2.le.trans (hfR_mem s).1, hfR_mono.monotone hs_le⟩, rfl⟩
      · exact (Set.disjoint_left.mp (he_avoid j hj) (mem_range_self t) hx_cb).elim
  have hIoo_in_inside : ∀ u ∈ Ioo a b,
      G.edge e u ∈ (fun z ↦ ψ ((δ : ℂ) * z)) '' jordanInside Γ := by
    intro u hu
    rcases lt_trichotomy u t₀ with hlt | rfl | hgt
    · obtain ⟨s, hs⟩ := hiL_rng.symm.subset ⟨u, ⟨u.property.1, hlt.le⟩, rfl⟩
      have hfu : fL s = u := G.edge_injective e ((hfL_eq s).trans hs)
      have hsm : s < mL := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hu.1 (hfu ▸ hfL_anti.antitone hge)
      exact hs ▸ (hm_cross ⟨iL, hiL_mem⟩).2.2.1 s hsm
    · exact ⟨0, h0_in, by simp [hψ0]⟩
    · obtain ⟨s, hs⟩ := hiR_rng.symm.subset ⟨u, ⟨hgt.le, u.property.2⟩, rfl⟩
      have hfu : fR s = u := G.edge_injective e ((hfR_eq s).trans hs)
      have hsm : s < mR := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hu.2 (hfu ▸ hfR_mono.monotone hge)
      exact hs ▸ (hm_cross ⟨iR, hiR_mem⟩).2.2.1 s hsm
  have ha_mem_Γ : G.edge e a ∈ (fun z ↦ ψ ((δ : ℂ) * z)) '' Γ := by
    rw [hfL_eq]; exact (hm_cross ⟨iL, hiL_mem⟩).2.1
  have hb_mem_Γ : G.edge e b ∈ (fun z ↦ ψ ((δ : ℂ) * z)) '' Γ := by
    rw [hfR_eq]; exact (hm_cross ⟨iR, hiR_mem⟩).2.1
  let Γφ : Set ℂ := A '' Γ
  have hΓφ_J : IsJordanCurve Γφ := hΓ_J.image_homeomorph A
  have hΓφ_inside : jordanInside Γφ = A '' jordanInside Γ := by
    ext z; constructor
    · intro hz
      refine ⟨A.symm z, ?_, A.apply_symm_apply z⟩
      have := (mem_jordanInside_image_homeomorph_iff A (K := Γ) (z := A.symm z)).mp
      rw [A.apply_symm_apply] at this; exact this hz
    · rintro ⟨w, hw, rfl⟩
      exact (mem_jordanInside_image_homeomorph_iff A (K := Γ) (z := w)).mpr hw
  have hΓφ_fill : filledHull Γφ = A '' filledHull Γ := by
    ext z
    have hsplit : ∀ K : Set ℂ, filledHull K = jordanInside K ∪ K := fun K ↦ by
      ext w; simp only [mem_union, mem_jordanInside_iff]
      exact ⟨fun hw ↦ by by_cases hK : w ∈ K <;> [exact Or.inr hK; exact Or.inl ⟨hw, hK⟩],
        fun h ↦ h.elim And.left fun hK ↦ subset_filledHull hK⟩
    rw [hsplit Γφ, hsplit Γ, image_union, hΓφ_inside]
  have hΓφ_fill_U : filledHull Γφ ⊆ U := by
    rw [hΓφ_fill]; exact (image_mono hΓ_fill_cb).trans hA_cb
  have hα_in_rng : ∀ t : I, G.edge e (segParam a b t) ∈ range φ := fun t ↦ by
    by_cases ht0 : t = 0
    · rw [ht0, segParam_zero]; obtain ⟨z, _, hz⟩ := ha_mem_Γ; exact ⟨A z, (hφA z).trans hz⟩
    · by_cases ht1 : t = 1
      · rw [ht1, segParam_one]; obtain ⟨z, _, hz⟩ := hb_mem_Γ; exact ⟨A z, (hφA z).trans hz⟩
      · obtain ⟨z, _, hz⟩ := hIoo_in_inside _ (segParam_mem_Ioo hab
          ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩)
        exact ⟨A z, (hφA z).trans hz⟩
  let φHomeo : ℂ ≃ₜ range φ := hφ.isEmbedding.toHomeomorph
  let αC : C(I, ℂ) :=
    ⟨fun t ↦ φHomeo.symm ⟨G.edge e (segParam a b t), hα_in_rng t⟩,
      φHomeo.symm.continuous.comp
        (((G.edge e).continuous.comp (segParam a b).continuous).subtype_mk _)⟩
  have hφ_αC : ∀ t : I, φ (αC t) = G.edge e (segParam a b t) := fun t ↦
    congrArg Subtype.val (φHomeo.apply_symm_apply ⟨G.edge e (segParam a b t), hα_in_rng t⟩)
  have hαC_inj : Function.Injective αC := fun _ _ h ↦
    segParam_injective hab.ne (G.edge_injective e (by rw [← hφ_αC, ← hφ_αC, h]))
  let pa : ℂ := αC 0; let pb : ℂ := αC 1
  have hpab : pa ≠ pb := fun h ↦ zero_ne_one (hαC_inj h)
  have hpa_Γφ : pa ∈ Γφ := by
    obtain ⟨z, hzΓ, hzeq⟩ := ha_mem_Γ
    have hEq : φ pa = φ (A z) := by
      dsimp only [pa]; rw [hφ_αC, segParam_zero, hφA]; exact hzeq.symm
    exact hφ.injective hEq ▸ ⟨z, hzΓ, rfl⟩
  have hpb_Γφ : pb ∈ Γφ := by
    obtain ⟨z, hzΓ, hzeq⟩ := hb_mem_Γ
    have hEq : φ pb = φ (A z) := by
      dsimp only [pb]; rw [hφ_αC, segParam_one, hφA]; exact hzeq.symm
    exact hφ.injective hEq ▸ ⟨z, hzΓ, rfl⟩
  let γ : Path pa pb := ⟨αC, rfl, rfl⟩
  have hγ_Ioo : γ '' Ioo (0 : I) 1 ⊆ filledHull Γφ \ Γφ := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz_in, hzeq⟩ := hIoo_in_inside _ (segParam_mem_Ioo hab ht)
    have hEq : φ (γ t) = φ (A z) := by
      change φ (αC t) = φ (A z); rw [hφ_αC, hφA]; exact hzeq.symm
    rw [hφ.injective hEq]
    exact mem_jordanInside_iff.mp (hΓφ_inside ▸ ⟨z, hz_in, rfl⟩)
  obtain ⟨Γ₁, Γ₂, hΓ₁_inj, hΓ₂_inj, hΓ_U, hΓ_I⟩ :=
    exists_two_arcs_of_isJordanCurve hΓφ_J hpa_Γφ hpb_Γφ hpab
  have hγ_inter_Γφ : range γ ∩ Γφ = {pa, pb} := by
    ext w; constructor
    · rintro ⟨⟨t, rfl⟩, hwΓ⟩
      by_cases ht0 : t = 0
      · exact Or.inl (ht0 ▸ γ.source)
      · by_cases ht1 : t = 1
        · exact Or.inr (ht1 ▸ γ.target)
        · exact (hγ_Ioo ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
            lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩).2 hwΓ |>.elim
    · rintro (rfl | rfl)
      · exact ⟨⟨0, γ.source⟩, hpa_Γφ⟩
      · exact ⟨⟨1, γ.target⟩, hpb_Γφ⟩
  have htriad : IsThetaTriad Γ₁ γ Γ₂ := by
    rw [isThetaTriad_def]
    refine ⟨hΓ₁_inj, hαC_inj, hΓ₂_inj, ?_, ?_, hΓ_I⟩
    · ext w; constructor
      · rintro ⟨h1, hγ⟩; exact hγ_inter_Γφ ▸ ⟨hγ, hΓ_U ▸ Or.inl h1⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, Γ₁.source⟩, ⟨0, γ.source⟩⟩
        · exact ⟨⟨1, Γ₁.target⟩, ⟨1, γ.target⟩⟩
    · ext w; constructor
      · rintro ⟨hγ, h2⟩; exact hγ_inter_Γφ ▸ ⟨hγ, hΓ_U ▸ Or.inr h2⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, γ.source⟩, ⟨0, Γ₂.source⟩⟩
        · exact ⟨⟨1, γ.target⟩, ⟨1, Γ₂.target⟩⟩
  have hcross : γ '' Ioo (0 : I) 1 ⊆
      filledHull (range Γ₁ ∪ range Γ₂) \ (range Γ₁ ∪ range Γ₂) := hΓ_U.symm ▸ hγ_Ioo
  obtain ⟨h₁, hh₁_S, hh₁_B, hh₁_D⟩ := htriad.isJordanCurve_union_left.exists_homeomorph_image_sphere
  obtain ⟨h₂, hh₂_S, hh₂_B, hh₂_D⟩ :=
    htriad.symm₂₃.isJordanCurve_union_mid.exists_homeomorph_image_sphere
  have hD₁_sub : filledHull (range Γ₁ ∪ range γ) ⊆ filledHull Γφ := by
    rw [← hΓ_U, htriad.filledHull_eq_union_of_crosscut hcross]; exact subset_union_left
  have hD₂_sub : filledHull (range Γ₂ ∪ range γ) ⊆ filledHull Γφ := by
    rw [← hΓ_U, htriad.filledHull_eq_union_of_crosscut hcross]; exact subset_union_right
  have hsplit_inside := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
  have hdisj_inside := htriad.disjoint_inside_of_crosscut hcross
  rw [hΓ_U] at hsplit_inside
  have hφ_range_γ : φ '' range γ = G.edge e '' Icc a b := by
    rw [← segParam_range hab]
    ext y; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨segParam a b t, ⟨t, rfl⟩, (hφ_αC t).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨γ t, ⟨t, rfl⟩, hφ_αC t⟩
  have hφ_Ioo_γ : φ '' (γ '' Ioo (0 : I) 1) = G.edge e '' Ioo a b := by
    rw [← segParam_image_Ioo hab]
    ext y; simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨segParam a b t, ⟨t, ht, rfl⟩, (hφ_αC t).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨γ t, ⟨t, ht, rfl⟩, hφ_αC t⟩
  have hW_inter_G : (φ '' jordanInside Γφ) ∩ G.carrier = G.edge e '' Ioo a b := by
    ext x; constructor
    · rintro ⟨⟨z, hz_in, rfl⟩, hxG⟩
      have hz_fill : φ z ∈ (fun w ↦ ψ ((δ : ℂ) * w)) '' filledHull Γ := by
        obtain ⟨w, hw_in, rfl⟩ := hΓφ_inside ▸ hz_in
        exact ⟨w, jordanInside_subset_filledHull Γ hw_in, (hφA w).symm⟩
      obtain ⟨u, hu_Icc, hueq⟩ := hcar_in_fill (φ z) hxG hz_fill
      refine ⟨u, ⟨?_, ?_⟩, hueq⟩
      · refine lt_of_le_of_ne hu_Icc.1 fun hEq ↦ ?_
        have hpa : φ z = φ pa := by
          dsimp only [pa]; rw [hφ_αC, segParam_zero, hEq, hueq]
        exact (mem_jordanInside_iff.mp hz_in).2 (hφ.injective hpa ▸ hpa_Γφ)
      · refine lt_of_le_of_ne hu_Icc.2 fun hEq ↦ ?_
        have hpb : φ z = φ pb := by
          dsimp only [pb]; rw [hφ_αC, segParam_one, ← hEq, hueq]
        exact (mem_jordanInside_iff.mp hz_in).2 (hφ.injective hpb ▸ hpb_Γφ)
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨z, hz_in, hzeq⟩ := hIoo_in_inside u hu
      exact ⟨⟨A z, hΓφ_inside ▸ ⟨z, hz_in, rfl⟩, (hφA z).trans hzeq⟩,
        (G.mem_carrier_iff _).mpr (Or.inr ⟨e, u, rfl⟩)⟩
  have hΓ_car : ∀ k : Set ℂ, k ⊆ Γφ →
      φ '' (k ∪ range γ) ∩ G.carrier = G.edge e '' Icc a b := by
    intro k hk
    ext x; constructor
    · rintro ⟨⟨z, hz, rfl⟩, hxG⟩
      have hz_fill : z ∈ filledHull Γφ := by
        rcases hz with hzk | hzγ
        · exact subset_filledHull (hk hzk)
        · exact hD₁_sub (subset_filledHull (Or.inr hzγ))
      obtain ⟨w, hw_fill, rfl⟩ := hΓφ_fill ▸ hz_fill
      exact hcar_in_fill (φ (A w)) hxG ⟨w, hw_fill, (hφA w).symm⟩
    · intro hx
      have hx' : x ∈ φ '' range γ := hφ_range_γ.symm ▸ hx
      obtain ⟨z, hzγ, rfl⟩ := hx'
      obtain ⟨u, _, hu⟩ := hx
      exact ⟨⟨z, Or.inr hzγ, rfl⟩, hu ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e, u, rfl⟩)⟩
  refine ⟨a, b, φ '' jordanInside Γφ, h₁, h₂, ha_Ioo.1, ha_Ioo.2, hb_Ioo.1, hb_Ioo.2,
    hφ.isOpenMap _ hΓφ_J.isOpen_jordanInside,
    ⟨A 0, hΓφ_inside ▸ ⟨0, h0_in, rfl⟩, by rw [hφA]; simp [hψ0]⟩,
    image_mono ((jordanInside_subset_filledHull Γφ).trans hΓφ_fill_U),
    hW_inter_G, ?_, ?_,
    hh₁_D.symm ▸ hD₁_sub.trans hΓφ_fill_U,
    hh₂_D.symm ▸ hD₂_sub.trans hΓφ_fill_U,
    hh₁_S.symm ▸ hΓ_car (range Γ₁) (hΓ_U ▸ subset_union_left),
    hh₂_S.symm ▸ hΓ_car (range Γ₂) (hΓ_U ▸ subset_union_right)⟩
  · rw [hh₁_B, hh₂_B, ← image_union, ← hsplit_inside]
    have hW_diff : φ '' jordanInside Γφ \ G.carrier =
        φ '' jordanInside Γφ \ (φ '' jordanInside Γφ ∩ G.carrier) := by
      ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
    rw [hW_diff, hW_inter_G, ← hφ_Ioo_γ, ← image_sdiff hφ.injective]
    congr 1; ext z; simp only [mem_sdiff, mem_jordanInside_iff]
    constructor
    · rintro ⟨⟨hzH, hzΓ⟩, hz_not_Ioo⟩
      refine ⟨⟨hzH, hzΓ⟩, fun ⟨t, ht⟩ ↦ ?_⟩
      by_cases ht0 : t = 0
      · exact hzΓ (ht ▸ ht0 ▸ γ.source.symm ▸ hpa_Γφ)
      · by_cases ht1 : t = 1
        · exact hzΓ (ht ▸ ht1 ▸ γ.target.symm ▸ hpb_Γφ)
        · exact hz_not_Ioo ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
            lt_of_le_of_ne t.property.2 ht1⟩, ht⟩
    · rintro ⟨⟨hzH, hzΓ⟩, hz_not_γ⟩
      exact ⟨⟨hzH, hzΓ⟩, fun ⟨t, _, ht⟩ ↦ hz_not_γ ⟨t, ht⟩⟩
  · rw [hh₁_B, hh₂_B]; exact disjoint_image_of_injective hφ.injective hdisj_inside

/-- **Open-edge two-sided neighborhood theorem** (specialized to `ball (0 : ℂ) 3`):
around any interior point `G.edge e t₀` lying in `φ '' ball 0 3`, there is a sub-interval
`(a, b) ∋ t₀`, an open neighborhood `W ⊆ φ '' ball 0 3` of `G.edge e t₀`, and two planar
Schoenflies homeomorphisms `h₁, h₂ : ℂ ≃ₜ ℂ` such that `W \ G.carrier` is the disjoint union of
the two open disks `φ '' h₁ '' ball 0 1` and `φ '' h₂ '' ball 0 1`, each bounded in `G.carrier`
by `G.edge e '' Icc a b`. -/
theorem exists_open_edge_two_sides
    {S : Type*} [TopologicalSpace S] [T2Space S]
    (G : EmbeddedSurfaceGraph S) {φ : ℂ → S} (hφ : IsOpenEmbedding φ)
    (e : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1)
    (hmem : G.edge e t₀ ∈ φ '' ball (0 : ℂ) 3) :
    ∃ (a b : I) (W : Set S) (h₁ h₂ : ℂ ≃ₜ ℂ),
      (0 : I) < a ∧ a < t₀ ∧ t₀ < b ∧ b < 1 ∧
      IsOpen W ∧ G.edge e t₀ ∈ W ∧ W ⊆ φ '' ball (0 : ℂ) 3 ∧
      W ∩ G.carrier = G.edge e '' Ioo a b ∧
      W \ G.carrier = (φ '' (h₁ '' ball (0 : ℂ) 1)) ∪ (φ '' (h₂ '' ball (0 : ℂ) 1)) ∧
      Disjoint (φ '' (h₁ '' ball (0 : ℂ) 1)) (φ '' (h₂ '' ball (0 : ℂ) 1)) ∧
      h₁ '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 3 ∧
      h₂ '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 3 ∧
      φ '' (h₁ '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a b ∧
      φ '' (h₂ '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a b :=
  exists_open_edge_two_sides_of_isOpen G hφ isOpen_ball e ht₀ hmem

end EdgeTwoSides

section FaceBoundaryHelpers

private lemma right_mem_closure_Ico_I {t₀ : I} (ht₀ : (0 : I) < t₀) :
    t₀ ∈ closure (Ico (0 : I) t₀) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  let s : I := ⟨max 0 ((t₀ : ℝ) - ε / 2), le_max_left _ _,
    max_le zero_le_one (by linarith [t₀.property.2])⟩
  have hst : s < t₀ := show max _ _ < (t₀ : ℝ) from max_lt ht₀ (by linarith)
  have hst' : (s : ℝ) < (t₀ : ℝ) := hst
  refine ⟨s, ⟨le_max_left _ _, hst⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hst')]
  linarith [le_max_right (0 : ℝ) ((t₀ : ℝ) - ε / 2)]

theorem isOpen_connectedComponentIn_of_atlas
    {S : Type*} [TopologicalSpace S] [T2Space S] (G : EmbeddedSurfaceGraph S) {x : S}
    (hcov : ∀ y ∈ connectedComponentIn G.carrierᶜ x,
      ∃ (φ : ℂ → S), IsOpenEmbedding φ ∧ y ∈ range φ) :
    IsOpen (connectedComponentIn G.carrierᶜ x) := by
  rw [isOpen_iff_mem_nhds]; intro y hy
  obtain ⟨φ, hφ, z, rfl⟩ := hcov y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (G.isClosed_carrier.isOpen_compl.preimage hφ.continuous) z
    (connectedComponentIn_subset G.carrierᶜ x hy)
  refine mem_nhds_iff.mpr ⟨φ '' ball z r, ?_, hφ.isOpenMap _ isOpen_ball,
    ⟨z, mem_ball_self hr, rfl⟩⟩
  rw [connectedComponentIn_eq hy]
  exact (((convex_ball z r).isConnected ⟨z, mem_ball_self hr⟩).image _
    hφ.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
    ⟨z, mem_ball_self hr, rfl⟩ (image_subset_iff.mpr hball)

private lemma connectedComponentIn_carrier_eq_vert
    {S : Type*} [TopologicalSpace S] (G : EmbeddedSurfaceGraph S) {x : S}
    (hx : x ∈ G.carrier) :
    ∃ v ∈ G.verts, connectedComponentIn G.carrier x = connectedComponentIn G.carrier v := by
  rcases (G.mem_carrier_iff x).mp hx with hv | ⟨e, t, rfl⟩
  · exact ⟨x, hv, rfl⟩
  · refine ⟨G.edge e 0, (G.edge_endpoints e).1, ?_⟩
    have hconn : IsConnected (range (G.edge e)) := isConnected_range (G.edge e).continuous
    have hsub : range (G.edge e) ⊆ G.carrier := fun _ ⟨s, hs⟩ ↦
      hs ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e, s, rfl⟩)
    exact (connectedComponentIn_eq
      (hconn.isPreconnected.subset_connectedComponentIn ⟨0, rfl⟩ hsub ⟨t, rfl⟩)).symm

private lemma exists_vert_of_chartEscape
    {S : Type*} [TopologicalSpace S] [Nonempty S] {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hesc : G.ChartEscape φ) :
    G.verts.Nonempty := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨i₀, -⟩ := mem_iUnion.mp (hφ_cov.symm ▸ mem_univ s₀)
  obtain ⟨C, hCG, hC_J, -⟩ := hesc i₀
  obtain ⟨hCirc⟩ := isJordanCurve_iff.mp hC_J
  have hxC : (hCirc.symm 1 : S) ∈ C := (hCirc.symm 1).property
  obtain ⟨v, hv, _⟩ := connectedComponentIn_carrier_eq_vert G (hCG hxC)
  exact ⟨v, hv⟩

theorem exists_face_connecting_components
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hfid : G.FaceInDisks φ) (hesc : G.ChartEscape φ)
    (hnc : ¬ IsConnected G.carrier) :
    ∃ (v₀ : S) (_ : v₀ ∈ G.verts) (x₀ : S) (_ : x₀ ∈ G.carrierᶜ) (i : Fin N),
      closure (connectedComponentIn G.carrierᶜ x₀) ⊆ φ i '' ball (0 : ℂ) 3 ∧
      (closure (connectedComponentIn G.carrierᶜ x₀) ∩
        connectedComponentIn G.carrier v₀).Nonempty ∧
      (closure (connectedComponentIn G.carrierᶜ x₀) ∩
        (G.carrier \ connectedComponentIn G.carrier v₀)).Nonempty := by
  classical
  have hface_open : ∀ x : S, IsOpen (connectedComponentIn G.carrierᶜ x) := fun x ↦
    isOpen_connectedComponentIn_of_atlas G fun y _ ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hφ_cov.symm ▸ mem_univ y)
      obtain ⟨z, -, rfl⟩ := hi
      exact ⟨φ i, hφ_open i, z, rfl⟩
  obtain ⟨v₀, hv₀⟩ := exists_vert_of_chartEscape hφ_cov G hesc
  let K₁ : Set S := connectedComponentIn G.carrier v₀
  let K₂ : Set S := G.carrier \ K₁
  have hK₁_sub : K₁ ⊆ G.carrier := connectedComponentIn_subset G.carrier v₀
  have hK₁_ne : K₁.Nonempty :=
    ⟨v₀, mem_connectedComponentIn ((G.mem_carrier_iff _).mpr (Or.inl hv₀))⟩
  have hK₂_ne : K₂.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hEq : G.carrier = K₁ := Subset.antisymm (fun x hx ↦ by
      by_contra hx1; exact (hemp.subset ⟨hx, hx1⟩).elim) hK₁_sub
    exact hnc (hEq ▸ ⟨hK₁_ne, isPreconnected_connectedComponentIn⟩)
  have hK₁_closed : IsClosed K₁ := G.isClosed_carrier.connectedComponentIn
  have hK₂_closed : IsClosed K₂ := by
    have hK₂_eq : K₂ =
        ⋃ v ∈ G.verts.filter (fun v ↦ connectedComponentIn G.carrier v ≠ K₁),
          connectedComponentIn G.carrier v := by
      ext x; simp only [mem_iUnion, Finset.mem_filter]; constructor
      · rintro ⟨hxG, hx1⟩
        obtain ⟨v, hv, hcv⟩ := connectedComponentIn_carrier_eq_vert G hxG
        refine ⟨v, ⟨hv, fun hEq ↦ hx1 (hEq ▸ hcv ▸ mem_connectedComponentIn hxG)⟩, ?_⟩
        exact hcv ▸ mem_connectedComponentIn hxG
      · rintro ⟨v, ⟨-, hne⟩, hx⟩
        refine ⟨connectedComponentIn_subset G.carrier v hx, fun hx1 ↦ hne ?_⟩
        exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx1).symm
    rw [hK₂_eq]
    exact (Finset.finite_toSet _).isClosed_biUnion fun v _ ↦
      G.isClosed_carrier.connectedComponentIn
  by_contra hnone; push Not at hnone
  have hsep_face : ∀ x ∈ G.carrierᶜ,
      ¬ ((closure (connectedComponentIn G.carrierᶜ x) ∩ K₁).Nonempty ∧
         (closure (connectedComponentIn G.carrierᶜ x) ∩ K₂).Nonempty) := by
    intro x hx ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := hfid x hx
    exact h2.ne_empty (hnone v₀ hv₀ x hx i hi h1)
  let A₁ : Set S := K₁ ∪ ⋃ (x : S) (_ : x ∈ G.carrierᶜ)
    (_ : (closure (connectedComponentIn G.carrierᶜ x) ∩ K₁).Nonempty),
    connectedComponentIn G.carrierᶜ x
  let A₂ : Set S := K₂ ∪ ⋃ (x : S) (_ : x ∈ G.carrierᶜ)
    (_ : closure (connectedComponentIn G.carrierᶜ x) ∩ K₁ = ∅),
    connectedComponentIn G.carrierᶜ x
  have hhit_in_ball : ∀ (K K' : Set S) (y : S), K ∪ K' = G.carrier → Disjoint K K' →
      IsClosed K' → y ∈ K →
      ∃ W : Set S, IsOpen W ∧ y ∈ W ∧
        ∀ p ∈ W, p ∈ K ∨ (p ∈ G.carrierᶜ ∧
          (closure (connectedComponentIn G.carrierᶜ p) ∩ K).Nonempty) := by
    intro K K' y hKK' hdisj hK'_cl hyK
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hφ_cov.symm ▸ mem_univ y)
    obtain ⟨z₀, -, rfl⟩ := hi
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (hK'_cl.isOpen_compl.preimage (hφ_open i).continuous) z₀ (Set.disjoint_left.mp hdisj hyK)
    refine ⟨φ i '' ball z₀ r, (hφ_open i).isOpenMap _ isOpen_ball,
      ⟨z₀, mem_ball_self hr, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    by_cases hp : φ i w ∈ G.carrier
    · left; rw [← hKK'] at hp; exact hp.resolve_right (hball hw)
    · right; refine ⟨hp, ?_⟩
      let γ : C(I, S) :=
        ⟨fun t ↦ φ i ((1 - (t : ℝ)) • w + (t : ℝ) • z₀),
          (hφ_open i).continuous.comp (by fun_prop)⟩
      let T : Set I := γ ⁻¹' G.carrier
      have hT_ne : T.Nonempty := ⟨1, by
        have : γ 1 = φ i z₀ := by simp [γ]
        rw [mem_preimage, this, ← hKK']; exact Or.inl hyK⟩
      let t₀ : I := sInf T
      have ht₀_mem : t₀ ∈ T :=
        (G.isClosed_carrier.preimage γ.continuous).csInf_mem hT_ne (OrderBot.bddBelow T)
      have ht₀_pos : (0 : I) < t₀ := lt_of_le_of_ne t₀.property.1 fun h0 ↦
        hp ((show γ 0 = φ i w by simp [γ]) ▸ h0 ▸ ht₀_mem)
      have hIco_sub : γ '' Ico (0 : I) t₀ ⊆ connectedComponentIn G.carrierᶜ (φ i w) := by
        have hconn : IsConnected (γ '' Ico (0 : I) t₀) :=
          IsConnected.image (s := Ico (0 : I) t₀) ⟨⟨0, le_rfl, ht₀_pos⟩, isPreconnected_Ico⟩ _
            γ.continuous.continuousOn
        refine hconn.isPreconnected.subset_connectedComponentIn
          ⟨0, ⟨le_rfl, ht₀_pos⟩, by simp [γ]⟩ ?_
        rintro _ ⟨s, hs, rfl⟩ hsG
        exact not_le_of_gt hs.2 (csInf_le (OrderBot.bddBelow T) hsG)
      have hγt_cl : γ t₀ ∈ closure (connectedComponentIn G.carrierᶜ (φ i w)) :=
        (closure_mono hIco_sub) (image_closure_subset_closure_image γ.continuous
          ⟨t₀, right_mem_closure_Ico_I ht₀_pos, rfl⟩)
      have hγt_ball : (1 - (t₀ : ℝ)) • w + (t₀ : ℝ) • z₀ ∈ ball z₀ r :=
        (convex_ball z₀ r) hw (mem_ball_self hr) (by linarith [t₀.property.2]) t₀.property.1
            (by ring)
      have hγt_K : γ t₀ ∈ K := by
        have hγt_G : γ t₀ ∈ G.carrier := ht₀_mem
        rw [← hKK'] at hγt_G; exact hγt_G.resolve_right (hball hγt_ball)
      exact ⟨γ t₀, hγt_cl, hγt_K⟩
  have hA₁_open : IsOpen A₁ := by
    rw [isOpen_iff_mem_nhds]; intro y hy
    rcases hy with hyK | hyU
    · obtain ⟨W, hW_open, hyW, hW_sub⟩ := hhit_in_ball K₁ K₂ y
        (union_sdiff_cancel hK₁_sub) disjoint_sdiff_self_right hK₂_closed hyK
      refine mem_nhds_iff.mpr ⟨W, fun p hp ↦ ?_, hW_open, hyW⟩
      rcases hW_sub p hp with hpK | ⟨hpC, hpcl⟩
      · exact Or.inl hpK
      · exact Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hpC, mem_iUnion.mpr
          ⟨hpcl, mem_connectedComponentIn hpC⟩⟩⟩)
    · obtain ⟨x, hx⟩ := mem_iUnion.mp hyU; obtain ⟨hxC, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hcl, hyU'⟩ := mem_iUnion.mp hx
      exact mem_nhds_iff.mpr ⟨connectedComponentIn G.carrierᶜ x, fun p hp ↦ Or.inr
        (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxC, mem_iUnion.mpr ⟨hcl, hp⟩⟩⟩),
        hface_open x, hyU'⟩
  have hA₂_open : IsOpen A₂ := by
    rw [isOpen_iff_mem_nhds]; intro y hy
    rcases hy with hyK | hyU
    · obtain ⟨W, hW_open, hyW, hW_sub⟩ := hhit_in_ball K₂ K₁ y
        (by rw [union_comm, union_sdiff_cancel hK₁_sub]) disjoint_sdiff_self_left hK₁_closed hyK
      refine mem_nhds_iff.mpr ⟨W, fun p hp ↦ ?_, hW_open, hyW⟩
      rcases hW_sub p hp with hpK | ⟨hpC, hpcl⟩
      · exact Or.inl hpK
      · have hemp : closure (connectedComponentIn G.carrierᶜ p) ∩ K₁ = ∅ := by
          by_contra hne; exact hsep_face p hpC ⟨ne_empty_iff_nonempty.mp hne, hpcl⟩
        exact Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hpC, mem_iUnion.mpr
          ⟨hemp, mem_connectedComponentIn hpC⟩⟩⟩)
    · obtain ⟨x, hx⟩ := mem_iUnion.mp hyU; obtain ⟨hxC, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hcl, hyU'⟩ := mem_iUnion.mp hx
      exact mem_nhds_iff.mpr ⟨connectedComponentIn G.carrierᶜ x, fun p hp ↦ Or.inr
        (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxC, mem_iUnion.mpr ⟨hcl, hp⟩⟩⟩),
        hface_open x, hyU'⟩
  have hcov : (univ : Set S) ⊆ A₁ ∪ A₂ := fun x _ ↦ by
    by_cases hxG : x ∈ G.carrier
    · by_cases hx1 : x ∈ K₁
      · exact Or.inl (Or.inl hx1)
      · exact Or.inr (Or.inl ⟨hxG, hx1⟩)
    · by_cases hne : (closure (connectedComponentIn G.carrierᶜ x) ∩ K₁).Nonempty
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxG, mem_iUnion.mpr
          ⟨hne, mem_connectedComponentIn hxG⟩⟩⟩))
      · rw [not_nonempty_iff_eq_empty] at hne
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxG, mem_iUnion.mpr
          ⟨hne, mem_connectedComponentIn hxG⟩⟩⟩))
  obtain ⟨p, -, hp1, hp2⟩ := isPreconnected_univ A₁ A₂ hA₁_open hA₂_open hcov
    ⟨hK₁_ne.some, mem_univ _, Or.inl hK₁_ne.some_mem⟩
    ⟨hK₂_ne.some, mem_univ _, Or.inl hK₂_ne.some_mem⟩
  rcases hp1 with hpK1 | hpU1 <;> rcases hp2 with hpK2 | hpU2
  · exact hpK2.2 hpK1
  · obtain ⟨x, hx⟩ := mem_iUnion.mp hpU2; obtain ⟨-, hx⟩ := mem_iUnion.mp hx
    obtain ⟨-, hpU⟩ := mem_iUnion.mp hx
    exact connectedComponentIn_subset G.carrierᶜ x hpU (hK₁_sub hpK1)
  · obtain ⟨x, hx⟩ := mem_iUnion.mp hpU1; obtain ⟨-, hx⟩ := mem_iUnion.mp hx
    obtain ⟨-, hpU⟩ := mem_iUnion.mp hx
    exact connectedComponentIn_subset G.carrierᶜ x hpU hpK2.1
  · obtain ⟨x₁, hx₁⟩ := mem_iUnion.mp hpU1; obtain ⟨-, hx₁⟩ := mem_iUnion.mp hx₁
    obtain ⟨hne1, hp1'⟩ := mem_iUnion.mp hx₁
    obtain ⟨x₂, hx₂⟩ := mem_iUnion.mp hpU2; obtain ⟨-, hx₂⟩ := mem_iUnion.mp hx₂
    obtain ⟨hemp2, hp2'⟩ := mem_iUnion.mp hx₂
    have heq : connectedComponentIn G.carrierᶜ x₁ = connectedComponentIn G.carrierᶜ x₂ :=
      (connectedComponentIn_eq hp1').trans (connectedComponentIn_eq hp2').symm
    rw [heq, hemp2] at hne1; exact hne1.ne_empty rfl

/-- If the closure of a complementary face `connectedComponentIn G.carrierᶜ x₀` lies in the range
of a chart `φ : ℂ → S` and meets an edge-saturated subset `K ⊆ G.carrier`, then it meets the
interior of some edge contained in `K`. -/
theorem exists_edge_interior_on_face_boundary_of_subset_range
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ)
    (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover)
    {x₀ : S} (hU_sub : closure (connectedComponentIn G.carrierᶜ x₀) ⊆ range φ)
    {K : Set S} (hK_sub : K ⊆ G.carrier)
    (hK_edge : ∀ e : Fin G.numEdges, (range (G.edge e) ∩ K).Nonempty → range (G.edge e) ⊆ K)
    (hmeet : (closure (connectedComponentIn G.carrierᶜ x₀) ∩ K).Nonempty) :
    ∃ (e : Fin G.numEdges) (t₀ : I), t₀ ∈ Ioo (0 : I) 1 ∧
      G.edge e t₀ ∈ closure (connectedComponentIn G.carrierᶜ x₀) ∧ range (G.edge e) ⊆ K := by
  classical
  let U := connectedComponentIn G.carrierᶜ x₀
  obtain ⟨p, hp_cl, hpK⟩ := hmeet
  by_cases hv : p ∈ G.verts
  · obtain ⟨z₀, hz₀_eq⟩ := hU_sub hp_cl
    have hv_deg : 2 ≤ (G.incEdges p).card := two_le_card_incEdges_of_cycleCover G hcc hv
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.incEdges p).card)
    let w₀ : S := G.orientFrom p e₀ 1
    have hw₀_ne : w₀ ≠ p := (Finset.mem_erase.mp (G.orientFrom_one_mem_erase he₀)).1
    let F : Set S := (G.verts.erase p : Set S) ∪
      (⋃ e ∈ (Finset.univ \ G.incEdges p : Finset (Fin G.numEdges)), range (G.edge e)) ∪ {w₀}
    have hF_cl : IsClosed F :=
      ((G.verts.erase p).finite_toSet.isClosed.union
        ((Finset.finite_toSet _).isClosed_biUnion fun e _ ↦
          (isCompact_range (G.edge e).continuous).isClosed)).union isClosed_singleton
    have hp_notF : p ∉ F := by
      rintro ((hv' | he') | hw')
      · exact (Finset.mem_erase.mp hv').1 rfl
      · obtain ⟨e, he, t, ht⟩ := mem_iUnion₂.mp he'
        have he_not : e ∉ G.incEdges p := (Finset.mem_sdiff.mp he).2
        by_cases ht0 : t = 0
        · exact he_not ((G.mem_incEdges_iff p e).mpr (Or.inl (ht0 ▸ ht)))
        · by_cases ht1 : t = 1
          · exact he_not ((G.mem_incEdges_iff p e).mpr (Or.inr (ht1 ▸ ht)))
          · exact G.edge_open_disjoint_verts e t
              ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
                  (ht.symm ▸ hv)
      · exact hw₀_ne (mem_singleton_iff.mp hw').symm
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (hF_cl.isOpen_compl.preimage hφ.continuous) z₀ (show φ z₀ ∉ F from hz₀_eq.symm ▸ hp_notF)
    have hU_meet : ((φ '' ball z₀ (r / 2)) ∩ U).Nonempty :=
      mem_closure_iff.mp hp_cl _ (hφ.isOpenMap _ isOpen_ball)
        ⟨z₀, mem_ball_self (half_pos hr), hz₀_eq⟩
    obtain ⟨_, ⟨w, hw_b, rfl⟩, hyU⟩ := hU_meet
    have hw_ne : w ≠ z₀ := fun h ↦
      connectedComponentIn_subset G.carrierᶜ x₀ hyU (h ▸ hz₀_eq ▸ hK_sub hpK)
    let ρ : ℝ := dist w z₀
    have hρ_pos : 0 < ρ := dist_pos.mpr hw_ne
    have hρ_lt : ρ < r / 2 := mem_ball.mp hw_b
    let Cρ : Set ℂ := sphere z₀ ρ
    have hCρ_sub : Cρ ⊆ ball z₀ r := fun z hz ↦ by
      rw [mem_ball]; rw [mem_sphere] at hz; linarith
    have hCρ_conn : IsConnected (φ '' Cρ) := by
      let circ : ℝ → ℂ := fun θ ↦ z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hcirc_cont : Continuous circ := continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
      have hcirc_rng : range circ = Cρ := by
        ext z; simp only [Cρ, mem_sphere, dist_eq_norm, mem_range]
        constructor
        · rintro ⟨θ, rfl⟩
          simp [circ, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
            Complex.norm_exp_ofReal_mul_I]
        · intro hz
          refine ⟨Complex.arg (z - z₀), ?_⟩
          have hpol := Complex.norm_mul_exp_arg_mul_I (z - z₀)
          dsimp only [circ]; rw [← hz, hpol]; ring
      rw [← hcirc_rng, ← range_comp]
      exact isConnected_range (hφ.continuous.comp hcirc_cont)
    have hCρ_meet_G : (φ '' Cρ ∩ G.carrier).Nonempty := by
      let α : C(I, S) := G.orientFrom p e₀
      let E : Set I := {t : I | α t ∉ φ '' ball z₀ (r / 2)}
      have hE_cl : IsClosed E := (hφ.isOpenMap _ isOpen_ball).isClosed_compl.preimage α.continuous
      have hE_ne : E.Nonempty := ⟨1, fun ⟨z, hz, hEq⟩ ↦
        hball (ball_subset_ball (by linarith) hz) (hEq.symm ▸ Or.inr rfl)⟩
      let t_ex : I := sInf E
      have ht_ex_mem : t_ex ∈ E := hE_cl.csInf_mem hE_ne (OrderBot.bddBelow E)
      have ht_ex_pos : (0 : I) < t_ex := lt_of_le_of_ne t_ex.property.1 fun h0 ↦
        ht_ex_mem (h0 ▸ ⟨z₀, mem_ball_self (half_pos hr),
          hz₀_eq.trans (G.orientFrom_zero he₀).symm⟩)
      have hIcc_in : ∀ t : I, α (segParam 0 t_ex t) ∈ range φ := fun t ↦ by
        have ht_le : segParam 0 t_ex t ≤ t_ex := (segParam_range ht_ex_pos ▸ mem_range_self t).2
        rcases eq_or_lt_of_le ht_le with heq | hlt
        · have hsub_cb : α '' Ico (0 : I) t_ex ⊆ φ '' closedBall z₀ (r / 2) := by
            rintro _ ⟨s, hs, rfl⟩
            have hs_in : α s ∈ φ '' ball z₀ (r / 2) := by
              by_contra hns; exact not_le_of_gt hs.2 (csInf_le (OrderBot.bddBelow E) hns)
            exact image_mono ball_subset_closedBall hs_in
          have hcl_cb : IsClosed (φ '' closedBall z₀ (r / 2)) :=
            ((isCompact_closedBall z₀ (r / 2)).image hφ.continuous).isClosed
          have hmem_cb : α t_ex ∈ φ '' closedBall z₀ (r / 2) :=
            hcl_cb.closure_subset_iff.mpr hsub_cb
              (image_closure_subset_closure_image α.continuous
                ⟨t_ex, right_mem_closure_Ico_I ht_ex_pos, rfl⟩)
          obtain ⟨z, -, hz⟩ := hmem_cb; exact ⟨z, hz.trans (congrArg α heq.symm)⟩
        · have hs_in : α (segParam 0 t_ex t) ∈ φ '' ball z₀ (r / 2) := by
            by_contra hns; exact not_le_of_gt hlt (csInf_le (OrderBot.bddBelow E) hns)
          obtain ⟨z, -, hz⟩ := hs_in; exact ⟨z, hz⟩
      let φH : ℂ ≃ₜ range φ := hφ.isEmbedding.toHomeomorph
      let dFun : I → ℝ := fun t ↦
        dist (φH.symm ⟨α (segParam 0 t_ex t), hIcc_in t⟩) z₀
      have hdFun_cont : Continuous dFun :=
        (φH.symm.continuous.comp
          ((α.continuous.comp (segParam 0 t_ex).continuous).subtype_mk _)).dist continuous_const
      have hd0 : dFun 0 = 0 := by
        have h0 : φH.symm ⟨α (segParam 0 t_ex 0), hIcc_in 0⟩ = z₀ :=
          φH.injective (Subtype.ext (by
            simpa [φH, segParam_zero, α, G.orientFrom_zero he₀] using hz₀_eq.symm))
        dsimp only [dFun]; rw [h0]; exact dist_self (x := z₀)
      have hd1 : r / 2 ≤ dFun 1 := by
        by_contra hlt; push Not at hlt
        let z1 := φH.symm ⟨α (segParam 0 t_ex 1), hIcc_in 1⟩
        have hz1_eq : φ z1 = α t_ex := by
          have h1 := congrArg Subtype.val (φH.apply_symm_apply ⟨α (segParam 0 t_ex 1), hIcc_in 1⟩)
          exact h1.trans (congrArg α (segParam_one 0 t_ex))
        exact ht_ex_mem ⟨z1, mem_ball.mpr hlt, hz1_eq⟩
      obtain ⟨s, -, hds⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
        hdFun_cont.continuousOn ⟨hd0 ▸ hρ_pos.le, hρ_lt.le.trans hd1⟩
      let z_s := φH.symm ⟨α (segParam 0 t_ex s), hIcc_in s⟩
      have hφzs : φ z_s = α (segParam 0 t_ex s) :=
        congrArg Subtype.val (φH.apply_symm_apply _)
      have hα_car : α (segParam 0 t_ex s) ∈ G.carrier :=
        (G.mem_carrier_iff _).mpr (Or.inr ⟨e₀, G.range_orientFrom p e₀ ▸ mem_range_self _⟩)
      exact ⟨φ z_s, ⟨z_s, mem_sphere.mpr hds, rfl⟩, hφzs ▸ hα_car⟩
    have hU_open : IsOpen U := isOpen_connectedComponentIn_of_atlas G fun u hu ↦ by
      obtain ⟨zu, rfl⟩ := hU_sub (subset_closure hu); exact ⟨φ, hφ, zu, rfl⟩
    have hfront_ne : (φ '' Cρ ∩ frontier U).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hcov : φ '' Cρ ⊆ U ∪ (closure U)ᶜ := fun q hq ↦ by
        by_cases hqU : q ∈ U
        · exact Or.inl hqU
        · right; intro hqcl
          exact (hemp.subset ⟨hq, hqcl, by rwa [hU_open.interior_eq]⟩).elim
      obtain ⟨z_g, hz_gC, hz_gG⟩ := hCρ_meet_G
      have hz_g_notCl : z_g ∉ closure U := fun h ↦
        (hemp.subset ⟨hz_gC, h, by
          rw [hU_open.interior_eq]
          exact fun hU ↦ connectedComponentIn_subset G.carrierᶜ x₀ hU hz_gG⟩).elim
      obtain ⟨q, -, hq1, hq2⟩ := hCρ_conn.isPreconnected U (closure U)ᶜ
        hU_open isClosed_closure.isOpen_compl hcov
        ⟨φ w, ⟨w, mem_sphere.mpr rfl, rfl⟩, hyU⟩ ⟨z_g, hz_gC, hz_g_notCl⟩
      exact hq2 (subset_closure hq1)
    obtain ⟨q, ⟨zq, hzq_C, rfl⟩, hq_cl, hq_notInt⟩ := hfront_ne
    have hq_car : φ zq ∈ G.carrier := by
      by_contra hqC
      obtain ⟨rq, hrq, hbq⟩ := Metric.isOpen_iff.mp
        (G.isClosed_carrier.isOpen_compl.preimage hφ.continuous) zq hqC
      obtain ⟨u, hu_b, huU⟩ := mem_closure_iff.mp hq_cl _ (hφ.isOpenMap _ isOpen_ball)
        ⟨zq, mem_ball_self hrq, rfl⟩
      have hsubU : φ '' ball zq rq ⊆ U := by
        dsimp only [U]; rw [connectedComponentIn_eq huU]
        exact (((convex_ball zq rq).isConnected ⟨zq, mem_ball_self hrq⟩).image _
          hφ.continuous.continuousOn).isPreconnected.subset_connectedComponentIn hu_b
          (image_subset_iff.mpr hbq)
      rw [hU_open.interior_eq] at hq_notInt
      exact hq_notInt (hsubU ⟨zq, mem_ball_self hrq, rfl⟩)
    have hq_notF : φ zq ∉ F := hball (hCρ_sub hzq_C)
    have hq_ne_p : φ zq ≠ p := fun h ↦
      hρ_pos.ne' (by rw [← mem_sphere.mp hzq_C, hφ.injective (h.trans hz₀_eq.symm), dist_self])
    rcases (G.mem_carrier_iff _).mp hq_car with hqv | ⟨e, t₀, ht₀_eq⟩
    · exact (hq_notF (Or.inl (Or.inl (Finset.mem_erase.mpr ⟨hq_ne_p, hqv⟩)))).elim
    · have he_inc : e ∈ G.incEdges p := by
        by_contra hnot
        exact hq_notF (Or.inl (Or.inr (mem_iUnion₂.mpr
          ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩, t₀, ht₀_eq⟩)))
      have ht₀_Ioo : t₀ ∈ Ioo (0 : I) 1 := by
        refine ⟨lt_of_le_of_ne t₀.property.1 fun h0 ↦ ?_, lt_of_le_of_ne t₀.property.2 fun h1 ↦ ?_⟩
        · exact hq_notF (Or.inl (Or.inl (Finset.mem_erase.mpr
            ⟨hq_ne_p, ht₀_eq ▸ h0 ▸ (G.edge_endpoints e).1⟩)))
        · exact hq_notF (Or.inl (Or.inl (Finset.mem_erase.mpr
            ⟨hq_ne_p, ht₀_eq ▸ h1 ▸ (G.edge_endpoints e).2⟩)))
      refine ⟨e, t₀, ht₀_Ioo, ht₀_eq.symm ▸ hq_cl, hK_edge e ⟨p, ?_, hpK⟩⟩
      rcases (G.mem_incEdges_iff p e).mp he_inc with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  · rcases (G.mem_carrier_iff p).mp (hK_sub hpK) with hpV | ⟨e, t₀, rfl⟩
    · exact (hv hpV).elim
    · have ht₀_Ioo : t₀ ∈ Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_ne t₀.property.1 fun h0 ↦ hv (h0 ▸ (G.edge_endpoints e).1),
         lt_of_le_of_ne t₀.property.2 fun h1 ↦ hv (h1 ▸ (G.edge_endpoints e).2)⟩
      exact ⟨e, t₀, ht₀_Ioo, hp_cl, hK_edge e ⟨G.edge e t₀, ⟨t₀, rfl⟩, hpK⟩⟩

/-- Specialization of `exists_edge_interior_on_face_boundary_of_subset_range` to
`φ '' ball (0 : ℂ) 3`. -/
theorem exists_edge_interior_on_face_boundary
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ)
    (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover)
    {x₀ : S} (hU_sub : closure (connectedComponentIn G.carrierᶜ x₀) ⊆ φ '' ball (0 : ℂ) 3)
    {K : Set S} (hK_sub : K ⊆ G.carrier)
    (hK_edge : ∀ e : Fin G.numEdges, (range (G.edge e) ∩ K).Nonempty → range (G.edge e) ⊆ K)
    (hmeet : (closure (connectedComponentIn G.carrierᶜ x₀) ∩ K).Nonempty) :
    ∃ (e : Fin G.numEdges) (t₀ : I), t₀ ∈ Ioo (0 : I) 1 ∧
      G.edge e t₀ ∈ closure (connectedComponentIn G.carrierᶜ x₀) ∧ range (G.edge e) ⊆ K :=
  exists_edge_interior_on_face_boundary_of_subset_range hφ G hcc
    (hU_sub.trans (image_subset_range _ _)) hK_sub hK_edge hmeet

theorem injective_path_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    {γ₁ : Path a b} {γ₂ : Path b c} (h1 : Function.Injective γ₁) (h2 : Function.Injective γ₂)
    (hinter : range γ₁ ∩ range γ₂ ⊆ {b}) : Function.Injective (γ₁.trans γ₂) :=
  Path.injective_trans h1 h2
    (Subset.antisymm hinter (singleton_subset_iff.mpr ⟨⟨1, γ₁.target⟩, ⟨0, γ₂.source⟩⟩))

theorem exists_face_side_disk
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) (G : EmbeddedSurfaceGraph S)
    {x₀ : S} (hU_sub : closure (connectedComponentIn G.carrierᶜ x₀) ⊆ φ '' ball (0 : ℂ) 3)
    {e : Fin G.numEdges} {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1)
    (he_cl : G.edge e t₀ ∈ closure (connectedComponentIn G.carrierᶜ x₀)) :
    ∃ (h : ℂ ≃ₜ ℂ) (w₀ : ℂ) (r : ℝ),
      w₀ ∈ sphere (0 : ℂ) 1 ∧ 0 < r ∧ φ (h w₀) = G.edge e t₀ ∧
      h '' ball (0 : ℂ) 1 ⊆ φ ⁻¹' connectedComponentIn G.carrierᶜ x₀ ∧
      h '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 3 ∧
      ∀ w ∈ ball w₀ r ∩ sphere (0 : ℂ) 1, φ (h w) ∈ G.edge e '' Ioo (0 : I) 1 := by
  let U := connectedComponentIn G.carrierᶜ x₀
  obtain ⟨a, b, W, h₁, h₂, ha0, hat, htb, hb1, hW_open, hW_mem, -, hW_G, hW_split,
    hdisj, hD₁, hD₂, hS₁, hS₂⟩ := exists_open_edge_two_sides G hφ e ht₀ (hU_sub he_cl)
  obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.mp he_cl W hW_open hW_mem
  have hy_sdiff : y ∈ W \ G.carrier := ⟨hyW, connectedComponentIn_subset G.carrierᶜ x₀ hyU⟩
  rw [hW_split] at hy_sdiff
  have hpick : ∀ (h h' : ℂ ≃ₜ ℂ),
      y ∈ φ '' (h '' ball (0 : ℂ) 1) →
      W \ G.carrier = φ '' (h '' ball (0 : ℂ) 1) ∪ φ '' (h' '' ball (0 : ℂ) 1) →
      Disjoint (φ '' (h '' ball (0 : ℂ) 1)) (φ '' (h' '' ball (0 : ℂ) 1)) →
      h '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 3 →
      φ '' (h '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a b →
      ∃ (w₀ : ℂ) (r : ℝ), w₀ ∈ sphere (0 : ℂ) 1 ∧ 0 < r ∧ φ (h w₀) = G.edge e t₀ ∧
        h '' ball (0 : ℂ) 1 ⊆ φ ⁻¹' U ∧ h '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 3 ∧
        ∀ w ∈ ball w₀ r ∩ sphere (0 : ℂ) 1, φ (h w) ∈ G.edge e '' Ioo (0 : I) 1 := by
    intro h h' hyD hsp hdj hD hS
    have hD_compl : φ '' (h '' ball (0 : ℂ) 1) ⊆ G.carrierᶜ := fun p hp ↦
      (hsp.symm ▸ Or.inl hp : p ∈ W \ G.carrier).2
    have hD_U : φ '' (h '' ball (0 : ℂ) 1) ⊆ U := by
      have hconn : IsConnected (φ '' (h '' ball (0 : ℂ) 1)) :=
        (((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩).image _
          h.continuous.continuousOn).image _ hφ.continuous.continuousOn
      dsimp only [U]; rw [connectedComponentIn_eq hyU]
      exact hconn.isPreconnected.subset_connectedComponentIn hyD hD_compl
    have ht₀_S : G.edge e t₀ ∈ φ '' (h '' sphere (0 : ℂ) 1) := by
      have hm : G.edge e t₀ ∈ G.edge e '' Icc a b := ⟨t₀, ⟨hat.le, htb.le⟩, rfl⟩
      exact (hS.symm ▸ hm).1
    obtain ⟨_, ⟨w₀, hw₀_S, rfl⟩, hw₀_eq⟩ := ht₀_S
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp
      (hW_open.preimage (hφ.continuous.comp h.continuous)) w₀
      (show φ (h w₀) ∈ W from hw₀_eq.symm ▸ hW_mem)
    refine ⟨w₀, r, hw₀_S, hr, hw₀_eq, image_subset_iff.mp hD_U, hD, fun w ⟨hw_b, hw_S⟩ ↦ ?_⟩
    have hwW : φ (h w) ∈ W := hbr hw_b
    have hw_not_D : φ (h w) ∉ φ '' (h '' ball (0 : ℂ) 1) := by
      rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
      exact (mem_ball_zero_iff.mp hu).ne (by
        rw [h.injective (hφ.injective heq), mem_sphere_zero_iff_norm.mp hw_S])
    have hw_not_D' : φ (h w) ∉ φ '' (h' '' ball (0 : ℂ) 1) := by
      intro hwD'
      have hD'_open : IsOpen (φ '' (h' '' ball (0 : ℂ) 1)) :=
        hφ.isOpenMap _ (h'.isOpenMap _ isOpen_ball)
      have hw_cl : φ (h w) ∈ closure (φ '' (h '' ball (0 : ℂ) 1)) := by
        have hcl_ball : w ∈ closure (ball (0 : ℂ) 1) := by
          rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall hw_S
        rw [← image_comp]
        exact image_closure_subset_closure_image (hφ.continuous.comp h.continuous)
          ⟨w, hcl_ball, rfl⟩
      obtain ⟨p, hpD', hpD⟩ := mem_closure_iff.mp hw_cl _ hD'_open hwD'
      exact Set.disjoint_left.mp hdj hpD hpD'
    have hwG : φ (h w) ∈ G.carrier := by
      by_contra hnot
      have hmem : φ (h w) ∈ W \ G.carrier := ⟨hwW, hnot⟩
      rw [hsp] at hmem; exact hmem.elim hw_not_D hw_not_D'
    have hwIoo : φ (h w) ∈ G.edge e '' Ioo a b := hW_G ▸ ⟨hwW, hwG⟩
    obtain ⟨s, hs, hseq⟩ := hwIoo
    exact ⟨s, ⟨lt_trans ha0 hs.1, lt_trans hs.2 hb1⟩, hseq⟩
  rcases hy_sdiff with hy1 | hy2
  · obtain ⟨w₀, r, hw₀, hr, heq, hsub, hcb, harc⟩ := hpick h₁ h₂ hy1 hW_split hdisj hD₁ hS₁
    exact ⟨h₁, w₀, r, hw₀, hr, heq, hsub, hcb, harc⟩
  · obtain ⟨w₀, r, hw₀, hr, heq, hsub, hcb, harc⟩ :=
      hpick h₂ h₁ hy2 (hW_split.trans (union_comm _ _)) hdisj.symm hD₂ hS₂
    exact ⟨h₂, w₀, r, hw₀, hr, heq, hsub, hcb, harc⟩

theorem exists_subdivide_at_two {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (e : Fin G.numEdges) {s₁ s₂ : I}
    (hs₁ : s₁ ∈ Ioo (0 : I) 1) (hs₂ : s₂ ∈ Ioo (0 : I) 1) (hne : s₁ ≠ s₂) :
    ∃ G' : EmbeddedSurfaceGraph S,
      G'.verts = insert (G.edge e s₁) (insert (G.edge e s₂) G.verts) ∧
      G'.carrier = G.carrier ∧
      (G'.incEdges (G.edge e s₁)).card = 2 ∧
      (G'.incEdges (G.edge e s₂)).card = 2 ∧
      (∀ v ∈ G.verts, (G'.incEdges v).card = (G.incEdges v).card) ∧
      (∀ e' : Fin G.numEdges, e' ≠ e → ∃ i : Fin G'.numEdges, G'.edge i = G.edge e') := by
  have hord : ∀ (a b : I), a ∈ Ioo (0 : I) 1 → b ∈ Ioo (0 : I) 1 → a < b →
      ∃ G' : EmbeddedSurfaceGraph S,
        G'.verts = insert (G.edge e b) (insert (G.edge e a) G.verts) ∧
        G'.carrier = G.carrier ∧
        (G'.incEdges (G.edge e a)).card = 2 ∧
        (G'.incEdges (G.edge e b)).card = 2 ∧
        (∀ v ∈ G.verts, (G'.incEdges v).card = (G.incEdges v).card) ∧
        (∀ e' : Fin G.numEdges, e' ≠ e → ∃ i : Fin G'.numEdges, G'.edge i = G.edge e') := by
    intro a b ha hb hab
    let G₁ := subdivideEdgeAt G e ha
    let iR : Fin G₁.numEdges := finSumFinEquiv (Sum.inr 0)
    have h1ma : (0 : ℝ) < 1 - (a : ℝ) := sub_pos.mpr ha.2
    have hab' : (a : ℝ) < (b : ℝ) := hab
    have hb1' : (b : ℝ) < 1 := hb.2
    let u : I := ⟨((b : ℝ) - (a : ℝ)) / (1 - (a : ℝ)),
      div_nonneg (sub_nonneg.mpr hab'.le) h1ma.le,
      (div_le_one h1ma).mpr (by linarith)⟩
    have hu : u ∈ Ioo (0 : I) 1 :=
      ⟨show (0 : ℝ) < (u : ℝ) from div_pos (sub_pos.mpr hab') h1ma,
       show (u : ℝ) < 1 from (div_lt_one h1ma).mpr (by linarith)⟩
    have hseg_u : segParam a 1 u = b := Subtype.ext (by
      change (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * 1 = (b : ℝ)
      dsimp only [u]; field_simp [h1ma.ne']; ring)
    have hG₁_u : G₁.edge iR u = G.edge e b := by
      dsimp only [G₁, iR]; rw [subdivideEdgeAt_edge_inr]; exact congrArg (G.edge e) hseg_u
    let G₂ := subdivideEdgeAt G₁ iR hu
    refine ⟨G₂,
      by dsimp only [G₂, G₁]; rw [subdivideEdgeAt_verts, subdivideEdgeAt_verts, hG₁_u],
      by dsimp only [G₂, G₁]; rw [subdivideEdgeAt_carrier, subdivideEdgeAt_carrier],
      by dsimp only [G₂]
         rw [subdivideEdgeAt_card_incEdges_old G₁ iR hu (Finset.mem_insert_self _ _)]
         dsimp only [G₁]; rw [subdivideEdgeAt_incEdges_new]
         exact Finset.card_pair (fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)),
      by dsimp only [G₂]; rw [← hG₁_u, subdivideEdgeAt_incEdges_new]
         exact Finset.card_pair (fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)),
      fun v hv ↦ by
        dsimp only [G₂]
        rw [subdivideEdgeAt_card_incEdges_old G₁ iR hu (Finset.mem_insert_of_mem hv)]
        exact subdivideEdgeAt_card_incEdges_old G e ha hv,
      fun e' he' ↦ by
        let j₁ : Fin G₁.numEdges := finSumFinEquiv (Sum.inl e')
        refine ⟨finSumFinEquiv (Sum.inl j₁), ?_⟩
        dsimp only [G₂]
        rw [subdivideEdgeAt_edge_inl_ne G₁ iR hu
          (fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h))]
        exact subdivideEdgeAt_edge_inl_ne G e ha he'⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨G', hv, hc, h1, h2, hold, he'⟩ := hord s₁ s₂ hs₁ hs₂ hlt
    exact ⟨G', hv.trans (Finset.insert_comm _ _ _), hc, h1, h2, hold, he'⟩
  · obtain ⟨G', hv, hc, h2, h1, hold, he'⟩ := hord s₂ s₁ hs₂ hs₁ hgt
    exact ⟨G', hv, hc, h1, h2, hold, he'⟩


end FaceBoundaryHelpers

end TopologicalSpace
