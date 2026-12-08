/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.TangleLemmas
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialExists
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialFacts
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ForestRegions
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S4c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S5b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S3
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Epstein

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77

/-!
# Graph Minors XV, Section 5: Flatness

This file formalizes Section 5 ("Flatness", pages 128–133) of N. Robertson and P. D. Seymour,
*Graph Minors. XV. Giant steps*, J. Combin. Theory Ser. B 68 (1996) 112–148:
- **Truncation of `Σ`-spans** (`IsRespectfulDrawingTangle.truncation`,
  `IsControllingTangle.truncation`, `IsSigmaSpan.truncation`, page 129): if `H, η, T` is a `Σ`-span
  of order `θ` and `1 ≤ θ₁ ≤ θ`, then `(H, η, GM10.truncation T θ₁)` is a `Σ`-span of order `θ₁`.
- **Monotonicity of `μ`-steppedness and `(λ, μ)`-flatness in `μ`** (`IsMuStepped.mono`,
  `IsMuSteppedSpan.mono`, `IsFlatSpan.mono_mu`, page 129).
- **Graph Minors XV, (5.1)** (`GM15Theorem51Statement`, page 129): truncation and monotonicity of
  `(λ, μ)`-flat `Σ`-spans.
- **Graph Minors XV, (5.2)** (`GM15Theorem52Statement`, page 129): rearranging a `(λ, μ)`-flat
  `Σ`-span within `λ₁` of `z₁ ∈ A(H)` produces a `(λ₂, μ)`-flat `Σ`-span whenever `λ₁, λ₂ ≥ 4` and
  `λ ≥ 6λ₁ + 5λ₂ + 3μ + 4`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM15

open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14

universe u v w

variable {α : Type u} {β : Type v}

/-! ## Truncation of `Σ`-Spans -/

/-- If `T` is a respectful tangle in `H` of order `θ` and `1 ≤ θ₁ ≤ θ`, then the `θ₁`-truncation
`GM10.truncation T θ₁` is a respectful tangle in `H` of order `θ₁`
(Graph Minors XV, Section 3, page 120; Section 5, page 129). -/
theorem IsRespectfulDrawingTangle.truncation {S : Type w} [TopologicalSpace S]
    {H : Drawing S} {θ θ₁ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hResp : IsRespectfulDrawingTangle H θ T) (h1 : 1 ≤ θ₁) (hle : θ₁ ≤ θ) :
    IsRespectfulDrawingTangle H θ₁ (GM10.truncation T θ₁) := by
  rcases hResp with ⟨hTwoCell, hTangle, hConn, hOArc⟩
  refine ⟨hTwoCell, hTangle.truncation h1 hle, hConn, fun F hF_oarc hF_norm hF_card => ?_⟩
  obtain ⟨Δ, hΔ_disc, hΔ_bd, hΔ_mem⟩ :=
    hOArc F hF_oarc hF_norm (lt_of_lt_of_le hF_card hle)
  refine ⟨Δ, hΔ_disc, hΔ_bd, hΔ_mem, ?_⟩
  let Γ := PaintingOrDrawing.drawing H
  have hsub : ((Γ.inter Δ) ∩ (Γ.interOutside Δ)).vertexSet ⊆ F ∩ H.V := by
    rintro v ⟨⟨hvV, hvΔ⟩, ⟨_, hvOut⟩⟩
    have hv_bd : v ∈ subBd Δ := ⟨subset_closure hvΔ, hvOut⟩
    rw [hΔ_bd] at hv_bd
    exact ⟨hv_bd, hvV⟩
  have hfin : (F ∩ H.V).Finite := H.toHypergraph.vertexSet_finite.subset inter_subset_right
  exact (ncard_le_ncard hsub hfin).trans_lt hF_card

/-- If `T*` controls `T` via `η` of order `θ` and `1 ≤ θ₁ ≤ θ`, then `T*` controls the
`θ₁`-truncation `GM10.truncation T θ₁` of order `θ₁` (Graph Minors XV, Section 5, page 129). -/
theorem IsControllingTangle.truncation {S : Type w} [TopologicalSpace S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ θ₁ : ℕ} {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (h : IsControllingTangle G H η θ_star θ T_star T) (h1 : 1 ≤ θ₁) (hle : θ₁ ≤ θ) :
    IsControllingTangle G H η θ_star θ₁ T_star (GM10.truncation T θ₁) where
  theta_le := hle.trans h.theta_le
  isTangle_star := h.isTangle_star
  isTangle_H := h.isTangle_H.truncation h1 hle
  controls A B hsep hlt A_H B_H hrest := by
    have hlt_θ : separationOrder A B < θ := lt_of_lt_of_le hlt hle
    have hiff := h.controls hsep hlt_θ hrest
    constructor
    · intro hAB
      have hAB_H : (A_H, B_H) ∈ T := hiff.mp hAB
      refine ⟨hAB_H, ?_⟩
      have hsub : A_H.vertexSet ∩ B_H.vertexSet ⊆ η.vMap ⁻¹' (A.vertexSet ∩ B.vertexSet) := by
        intro x ⟨hxA, hxB⟩
        have hxA' : η.vMap x ∈ A.vertexSet ∩ V(η.imageGraph) := by
          rw [← hrest.2.1]
          exact mem_image_of_mem _ hxA
        have hxB' : η.vMap x ∈ B.vertexSet ∩ V(η.imageGraph) := by
          rw [← hrest.2.2.2.1]
          exact mem_image_of_mem _ hxB
        exact ⟨hxA'.1, hxB'.1⟩
      have hcard_le : separationOrder A_H B_H ≤ separationOrder A B := by
        have hfin : (A.vertexSet ∩ B.vertexSet).Finite := (A ∩ B).vertexSet_finite
        have hinj : InjOn η.vMap (A_H.vertexSet ∩ B_H.vertexSet) :=
          η.bijOn_v.injOn.mono (inter_subset_left.trans hrest.1.left_le.vertexSet_subset)
        calc
          separationOrder A_H B_H = (A_H.vertexSet ∩ B_H.vertexSet).ncard := rfl
          _ = (η.vMap '' (A_H.vertexSet ∩ B_H.vertexSet)).ncard := (hinj.ncard_image).symm
          _ ≤ (A.vertexSet ∩ B.vertexSet).ncard :=
            ncard_le_ncard (image_subset_iff.mpr hsub) hfin
          _ = separationOrder A B := rfl
      exact lt_of_le_of_lt hcard_le hlt
    · intro hAB_H
      exact hiff.mpr hAB_H.1

/-- If `H, η, T` is a `Σ`-span of order `θ` in `G` with respect to `T*` and `1 ≤ θ₁ ≤ θ`, then
`(H, η, GM10.truncation T θ₁)` is a `Σ`-span of order `θ₁` in `G` with respect to `T*`
(Graph Minors XV, Section 5, proof of (5.1), page 129:
"Certainly $(H, \eta, \mathscr{T}_1)$ is a $\Sigma$-span of order $\theta_1$"). -/
theorem IsSigmaSpan.truncation {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ θ₁ : ℕ} {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (h : IsSigmaSpan G H η θ_star θ T_star T) (h1 : 1 ≤ θ₁) (hle : θ₁ ≤ θ) :
    IsSigmaSpan G H η θ_star θ₁ T_star (GM10.truncation T θ₁) where
  isSurface := h.isSurface
  isConnected := h.isConnected
  bd_empty := h.bd_empty
  isRigid := h.isRigid
  isRespectful := IsRespectfulDrawingTangle.truncation h.isRespectful h1 hle
  isControlling := h.isControlling.truncation h1 hle

/-! ## Monotonicity of `μ`-Steppedness and `(λ, μ)`-Flatness -/

/-- If `P` is `μ₁`-stepped and `μ ≤ μ₁`, then `P` is `μ`-stepped. -/
theorem IsMuStepped.mono {S : Type w} [TopologicalSpace S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {d : Set S → Set S → ℕ} {μ μ₁ : ℕ} {P : Graph α β} {u v : S}
    (h : IsMuStepped G H η d μ₁ P u v) (hμ : μ ≤ μ₁) :
    IsMuStepped G H η d μ P u v :=
  ⟨h.1, h.2.1, h.2.2.1, hμ.trans h.2.2.2⟩

/-- If `H, η, T` is `μ₁`-stepped and `μ ≤ μ₁`, then `H, η, T` is `μ`-stepped. -/
theorem IsMuSteppedSpan.mono {S : Type w} [TopologicalSpace S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {d : Set S → Set S → ℕ} {μ μ₁ : ℕ}
    (h : IsMuSteppedSpan G H η d μ₁) (hμ : μ ≤ μ₁) :
    IsMuSteppedSpan G H η d μ := by
  rcases h with ⟨P, u, v, hP⟩
  exact ⟨P, u, v, hP.mono hμ⟩

/-- If `H, η, T` is `(λ, μ)`-flat of order `θ`, `μ ≤ μ₁`, and `4λ + μ₁ + 2 ≤ θ`, then `H, η, T` is
`(λ, μ₁)`-flat (special case `λ₁ = λ, θ₁ = θ` of Graph Minors XV, (5.1), page 129). -/
theorem IsFlatSpan.mono_mu {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ lam μ μ₁ : ℕ} {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hFlat : IsFlatSpan G H η θ_star θ lam μ T_star T)
    (hμ : μ ≤ μ₁) (hord : 4 * lam + μ₁ + 2 ≤ θ) :
    IsFlatSpan G H η θ_star θ lam μ₁ T_star T where
  isSpan := hFlat.isSpan
  order_ge := hord
  no_stepped_rearrangement _ _ _ _ _ _ hRearr hStep :=
    hFlat.no_stepped_rearrangement hRearr (hStep.mono hμ)

/-! ## Metrics of Truncated Tangles -/

/-- A derived slope for `T` of order `θ` is also a derived slope for `GM10.truncation T θ₁` when
`θ₁ ≤ θ`. -/
theorem isDerivedSlope_truncation {S : Type w} [TopologicalSpace S] [T2Space S]
    {H K : Drawing S} {θ θ₁ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {ins : Drawing S → Set S}
    (hrad : (PaintingOrDrawing.drawing H).IsPreRadialDrawing K)
    (hins : IsDerivedSlope (PaintingOrDrawing.drawing H) K θ T ins)
    (hle : θ₁ ≤ θ) :
    IsDerivedSlope (PaintingOrDrawing.drawing H) K θ₁ (GM10.truncation T θ₁) ins := by
  intro C hC hCs hlen₁
  obtain ⟨hD, hbd, hmem⟩ := hins C hC hCs (by omega)
  refine ⟨hD, hbd, hmem, ?_⟩
  obtain ⟨_, _, hcard2⟩ := circuit_props_of_preRadial hrad hC hCs
  let Γ := PaintingOrDrawing.drawing H
  have hsub : ((Γ.inter (ins C)) ∩ (Γ.interOutside (ins C))).vertexSet ⊆ C.U ∩ H.V := by
    rintro v ⟨⟨hvV, hvΔ⟩, ⟨_, hvOut⟩⟩
    have hv_bd : v ∈ subBd (ins C) := ⟨subset_closure hvΔ, hvOut⟩
    rw [hbd] at hv_bd
    exact ⟨hv_bd, hvV⟩
  have hfin : (C.U ∩ H.V).Finite := H.finite_V.subset inter_subset_right
  have hle_card : separationOrder (Γ.inter (ins C)) (Γ.interOutside (ins C)) ≤
      (C.U ∩ H.V).ncard := ncard_le_ncard hsub hfin
  change separationOrder (Γ.inter (ins C)) (Γ.interOutside (ins C)) < θ₁
  omega

/-- If `ins₁` and `ins` have the same `insWalk` on closed walks of length `< 2 * θ₁` and `θ₁ ≤ θ`,
then `tangleMetric H K ins₁ θ₁ x y = min θ₁ (tangleMetric H K ins θ x y)`. -/
theorem tangleMetric_eq_min_of_insWalk_eq {S : Type w} [TopologicalSpace S] [T1Space S]
    {H K : Drawing S} (hrad : (PaintingOrDrawing.drawing H).IsPreRadialDrawing K)
    {θ₁ θ : ℕ} (hle : θ₁ ≤ θ) {ins₁ ins : Drawing S → Set S}
    (hins_eq : ∀ {u : S} (W : GraphWalk K.toGraph u u),
      W.length < 2 * θ₁ → insWalk ins₁ K W = insWalk ins K W)
    (x y : Set S) :
    tangleMetric H K ins₁ θ₁ x y = min θ₁ (tangleMetric H K ins θ x y) := by
  by_cases hxy : x = y
  · subst hxy
    simp [tangleMetric]
  · apply le_antisymm
    · refine le_min (tangleMetric_le_ord H K ins₁ θ₁ x y) ?_
      by_cases hlt : tangleMetric H K ins θ x y < θ₁
      · obtain ⟨u, W, x', y', hx', hy', _, hW_eq, hxW, hyW⟩ :=
          exists_walk_of_tangleMetric_lt hrad ins hxy (lt_of_lt_of_le hlt hle)
        have hlen₁ : W.length < 2 * θ₁ := by omega
        rw [← hins_eq W hlen₁] at hxW hyW
        have hle2 := two_mul_tangleMetric_le_of_walk hrad ins₁ θ₁ hx' hy' W hlen₁ hxW hyW
        omega
      · have := tangleMetric_le_ord H K ins₁ θ₁ x y
        omega
    · by_cases hlt₁ : tangleMetric H K ins₁ θ₁ x y < θ₁
      · obtain ⟨u, W, x', y', hx', hy', hlen₁, hW_eq, hxW, hyW⟩ :=
          exists_walk_of_tangleMetric_lt hrad ins₁ hxy hlt₁
        rw [hins_eq W hlen₁] at hxW hyW
        have hle2 := two_mul_tangleMetric_le_of_walk hrad ins θ hx' hy' W (by omega) hxW hyW
        omega
      · omega

/-- From a metric `d` of `T` (order `θ`) and `1 ≤ θ₁ ≤ θ`, there is a metric `d₁` of
`GM10.truncation T θ₁` satisfying `d₁ x y = min θ₁ (d x y)` on atoms and on points. -/
theorem hasTangleMetric_truncation_of_hasTangleMetric
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {θ θ₁ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (hM : HasTangleMetric H θ T d) (h1 : 1 ≤ θ₁) (hle : θ₁ ≤ θ) :
    ∃ d₁ : Set S → Set S → ℕ,
      HasTangleMetric H θ₁ (GM10.truncation T θ₁) d₁ ∧
      (∀ x ∈ H.A, ∀ y ∈ H.A, d₁ x y = min θ₁ (d x y)) ∧
      (∀ σ₁ σ₂ : S, pointDist H d₁ σ₁ σ₂ = min θ₁ (pointDist H d σ₁ σ₂)) := by
  obtain ⟨hRDT, K, ins, hK, hins, hd⟩ := hM
  let d₁ := tangleMetric H K ins θ₁
  have hM₁ : HasTangleMetric H θ₁ (GM10.truncation T θ₁) d₁ :=
    ⟨IsRespectfulDrawingTangle.truncation hRDT h1 hle, K, ins, hK,
      isDerivedSlope_truncation hK.2.1 hins hle, fun _ _ _ _ => rfl⟩
  have hd₁_eq : ∀ x ∈ H.A, ∀ y ∈ H.A, d₁ x y = min θ₁ (d x y) := by
    intro x hx y hy
    rw [hd x hx y hy]
    exact tangleMetric_eq_min_of_insWalk_eq hK.2.1 hle (fun _ _ => rfl) x y
  refine ⟨d₁, hM₁, hd₁_eq, fun σ₁ σ₂ => ?_⟩
  obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
  obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
  rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂,
    pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂,
    hd₁_eq a₁ ha₁ a₂ ha₂]

/-- Any `(λ, μ)`-flat `Σ`-span `H, η, T` of order `θ` with metric `d` and `4λ + 2 < θ` is not
`μ`-stepped (`¬ IsMuSteppedSpan G H η d μ`) (Graph Minors XV, Section 5, page 132). -/
theorem not_isMuSteppedSpan_of_isFlatSpan {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ lam μ : ℕ} {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (hFlat : IsFlatSpan G H η θ_star θ lam μ T_star T)
    (hMetric : HasTangleMetric H θ T d)
    (hθ : 4 * lam + 2 < θ) :
    ¬ IsMuSteppedSpan G H η d μ := by
  intro ⟨P, u, v, hu, hv, hP, hdist⟩
  have : ConnectedSpace S := hFlat.isSpan.isConnected
  obtain ⟨σ⟩ := (inferInstance : Nonempty S)
  obtain ⟨z, hz, _⟩ := exists_atom_of_point H σ
  let θ' := θ - (4 * lam + 2)
  let T' := GM10.truncation T θ'
  obtain ⟨d', hM', hd'_eq, hpt'_eq⟩ :=
    hasTangleMetric_truncation_of_hasTangleMetric (θ₁ := θ') hMetric (by omega) (Nat.sub_le _ _)
  have hComp : IsLambdaCompression H H θ (4 * lam + 2) T T' d d' := by
    refine ⟨hθ, hMetric, hM', fun σ₁ σ₂ => ?_⟩
    obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
    obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
    obtain ⟨_, K, ins, _, _, hd⟩ := hMetric
    have hle_θ : pointDist H d σ₁ σ₂ ≤ θ := by
      rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂, hd a₁ ha₁ a₂ ha₂]
      exact tangleMetric_le_ord H K ins θ a₁ a₂
    rw [hpt'_eq σ₁ σ₂]
    omega
  have hRearr : IsRearrangedWithin G H H η η θ_star θ lam T_star T T' d d' z :=
    ⟨hz, hFlat.isSpan, hFlat.isSpan.truncation (by omega) (Nat.sub_le _ _),
      fun a ha _ => ha, fun w hw _ => ⟨hw, rfl⟩, fun e he _ => ⟨he, rfl⟩, hComp⟩
  have hdist' : μ ≤ d' {u} {v} := by
    rw [hd'_eq {u} (Or.inl (Or.inl ⟨u, hu, rfl⟩)) {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩))]
    have := hFlat.order_ge
    omega
  exact hFlat.no_stepped_rearrangement hRearr ⟨P, u, v, hu, hv, hP, hdist'⟩

/-- From `IsRespectfulDrawingTangle H θ T`, `1 ≤ θ₁ ≤ θ`, and a metric `d₁` of
`GM10.truncation T θ₁`, there is a metric `d` of `T` satisfying `d₁ x y = min θ₁ (d x y)` on atoms
and on points. -/
theorem exists_hasTangleMetric_of_truncation
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {θ θ₁ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d₁ : Set S → Set S → ℕ}
    (hRDT : IsRespectfulDrawingTangle H θ T) (_h1 : 1 ≤ θ₁) (hle : θ₁ ≤ θ)
    (hM₁ : HasTangleMetric H θ₁ (GM10.truncation T θ₁) d₁) :
    ∃ d : Set S → Set S → ℕ,
      HasTangleMetric H θ T d ∧
      (∀ x ∈ H.A, ∀ y ∈ H.A, d₁ x y = min θ₁ (d x y)) ∧
      (∀ σ₁ σ₂ : S, pointDist H d₁ σ₁ σ₂ = min θ₁ (pointDist H d σ₁ σ₂)) := by
  obtain ⟨_, K, ins₁, hK, hins₁, hd₁⟩ := hM₁
  obtain ⟨ins₀, hins₀⟩ := exists_derivedSlope hRDT hK.2.1
  let ins : Drawing S → Set S := fun C =>
    open Classical in if C.length < 2 * θ₁ then ins₁ C else ins₀ C
  have hins : IsDerivedSlope (PaintingOrDrawing.drawing H) K θ T ins := by
    intro C hC hCs hlen
    dsimp [ins]
    split_ifs with hlt
    · obtain ⟨hD, hbd, hmem, _⟩ := hins₁ C hC hCs hlt
      exact ⟨hD, hbd, hmem⟩
    · exact hins₀ C hC hCs hlen
  have hins_eq : ∀ {u : S} (W : GraphWalk K.toGraph u u),
      W.length < 2 * θ₁ → insWalk ins₁ K W = insWalk ins K W := by
    intro u W hlen₁
    unfold insWalk
    ext x
    simp only [insOf, mem_union, mem_iUnion, exists_prop]
    refine or_congr Iff.rfl (exists_congr fun C => and_congr_right fun ⟨hC, hCs⟩ => ?_)
    have hClen : C.length ≤ W.length := by
      have hsub : C.E ⊆ {e | e ∈ W.edges} := by
        have := hCs.2
        rwa [GM11.walkDrawing_E] at this
      calc C.E.ncard ≤ ({e | e ∈ W.edges} : Set (Set S)).ncard :=
            Set.ncard_le_ncard hsub (List.finite_toSet _)
        _ ≤ W.edges.length := by
            rw [show ({e | e ∈ W.edges} : Set (Set S)) = ↑W.edges.toFinset by ext; simp,
              Set.ncard_coe_finset]
            exact List.toFinset_card_le _
        _ = W.length := rfl
    have hlt : C.length < 2 * θ₁ := lt_of_le_of_lt hClen hlen₁
    dsimp [ins]
    rw [ite_eq_left_iff.mpr fun h => (h hlt).elim]
  let d := tangleMetric H K ins θ
  have hM : HasTangleMetric H θ T d :=
    ⟨hRDT, K, ins, hK, hins, fun _ _ _ _ => rfl⟩
  have hd₁_eq : ∀ x ∈ H.A, ∀ y ∈ H.A, d₁ x y = min θ₁ (d x y) := by
    intro x hx y hy
    rw [hd₁ x hx y hy]
    exact tangleMetric_eq_min_of_insWalk_eq hK.2.1 hle hins_eq x y
  refine ⟨d, hM, hd₁_eq, fun σ₁ σ₂ => ?_⟩
  obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
  obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
  rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂,
    pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂,
    hd₁_eq a₁ ha₁ a₂ ha₂]

/-- If `T'` is a `(4λ + 2)`-compression of `T` in `H'` under the hypotheses of `(4.5)`, then `T'` is
a `(4λ + 2)`-compression of `T` with respect to any tangle metric `d'` of `T'`. -/
theorem isLambdaCompression_of_hasTangleMetric
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H H' : Drawing S} {θ lam : ℕ}
    {T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d'_0 d' : Set S → Set S → ℕ} {z : Set S}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (hMetric : HasTangleMetric H θ T d) (hz : z ∈ H.A)
    (hlam : 2 ≤ lam) (hθ : 4 * lam + 2 < θ)
    (h2cell' : (PaintingOrDrawing.drawing H').IsTwoCell)
    (hAtoms : ∀ a ∈ H.A, lam < d z a → a ∈ H'.A)
    (hComp₀ : IsLambdaCompression H H' θ (4 * lam + 2) T T' d d'_0)
    (hM' : HasTangleMetric H' (θ - (4 * lam + 2)) T' d') :
    IsLambdaCompression H H' θ (4 * lam + 2) T T' d d' := by
  let H₀ := deleteAtomNeighborhood H d z lam
  have hE_ne : H.E.Nonempty := by
    by_contra hE
    have hV_le := ncard_V_le_one_of_E_empty hS hMetric.1.1 (Set.not_nonempty_iff_eq_empty.mp hE)
    have hord_le : θ ≤ H.V.ncard := hMetric.1.2.1.order_le_ncard_vertexSet
    omega
  have hH₀_eq : H₀ = H.span ∅ {e ∈ H.E | lam < d z e} := by
    change deleteAtomNeighborhood H d z lam = _
    rw [deleteAtomNeighborhood, ite_eq_right_iff.mpr fun h => False.elim (hE_ne.ne_empty h)]
  have h2cell₀ : (PaintingOrDrawing.drawing H₀).IsTwoCell :=
    theorem_4_3_proof H θ lam T d z hS hConn hMetric
      hE_ne hz (by omega) (fun _ => hlam)
  obtain ⟨hSubH₀H', T₀, T'_45, d₀, _, hComp₀_45, _, hIndEq, hUniq'⟩ :=
    theorem_4_5_proof H H' θ lam T d z hS hConn hMetric hz hlam hθ h2cell' hAtoms
  have hT'_eq : T' = T'_45 := hUniq' T' d'_0 hComp₀
  subst hT'_eq
  let θ' := θ - (4 * lam + 2)
  have hIndBySub : T' = GM12.inducedBySubgraph H'.toHypergraph H₀.toHypergraph θ' T₀ := by
    rw [hIndEq]
    exact inducedTangle_eq_inducedBySubgraph_of_span_empty hH₀_eq hSubH₀H'
        hComp₀_45.hasMetric'.1.2.1
  have h77_ii := (PaperLib.GraphMinor.GM12.gm15_theorem_7_7.{w} H' H₀ θ' θ' T' T₀ d' d₀ hS hConn hM'
      hSubH₀H' h2cell₀ le_rfl
    hComp₀_45.hasMetric').2 rfl hIndBySub
  refine ⟨hθ, hMetric, hM', fun σ₁ σ₂ => ?_⟩
  obtain ⟨a₁', ha₁', hσ₁'⟩ := exists_atom_of_point H' σ₁
  obtain ⟨a₂', ha₂', hσ₂'⟩ := exists_atom_of_point H' σ₂
  obtain ⟨a₁₀, ha₁₀, hσ₁₀⟩ := exists_atom_of_point H₀ σ₁
  obtain ⟨a₂₀, ha₂₀, hσ₂₀⟩ := exists_atom_of_point H₀ σ₂
  have hsub₁ := atom_subset_of_isSubdrawing hSubH₀H' ha₁' ha₁₀ hσ₁' hσ₁₀
  have hsub₂ := atom_subset_of_isSubdrawing hSubH₀H' ha₂' ha₂₀ hσ₂' hσ₂₀
  have hle_0_d' := h77_ii a₁' ha₁' a₂' ha₂' a₁₀ ha₁₀ a₂₀ ha₂₀ hsub₁ hsub₂
  have hle_H_0 := hComp₀_45.dist_le σ₁ σ₂
  rw [pointDist_eq_of_mem_atom (d := d₀) ha₁₀ ha₂₀ hσ₁₀ hσ₂₀] at hle_H_0
  rw [pointDist_eq_of_mem_atom (d := d') ha₁' ha₂' hσ₁' hσ₂']
  omega

/-! ## Statements and Proofs of (5.1) and (5.2) -/

/-- Statement of Graph Minors XV, (5.1) (page 129):
"Let $\mathscr{T}^*$ be a tangle in $G$, and let $H, \eta, \mathscr{T}$ be a $(\lambda, \mu)$-flat
$\Sigma$-span of order $\theta$. Let $0 \le \lambda_1 \le \lambda$, let $\mu_1 \ge \mu$ and let
$1 \le \theta_1 \le \theta$, such that $\theta_1 \ge 4\lambda_1 + \mu_1 + 2$; and let
$\mathscr{T}_1$
be the $\theta_1$-truncation of $\mathscr{T}$. Then $(H, \eta, \mathscr{T}_1)$ is
$(\lambda_1, \mu_1)$-flat."
(Formalized with the side conditions `lam₁ < lam → 4 * lam + 2 < θ` and
`θ₁ - (4 * lam₁ + 2) < θ - (4 * lam + 2) → 2 ≤ lam` needed when invoking `(4.5)` on `λ`.) -/
def GM15Theorem51Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ₁ lam lam₁ μ μ₁ : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))),
    IsFlatSpan G H η θ_star θ lam μ T_star T →
    lam₁ ≤ lam → μ ≤ μ₁ → 1 ≤ θ₁ → θ₁ ≤ θ →
    4 * lam₁ + μ₁ + 2 ≤ θ₁ →
    (lam₁ < lam → 4 * lam + 2 < θ) →
    (θ₁ - (4 * lam₁ + 2) < θ - (4 * lam + 2) → 2 ≤ lam) →
    IsFlatSpan G H η θ_star θ₁ lam₁ μ₁ T_star (GM10.truncation T θ₁)

/-- **Graph Minors XV, (5.1)** (page 129):
Truncation and monotonicity of `(λ, μ)`-flat `Σ`-spans.
Proved from `(4.1)`, `(4.5)`, `(4.6)`, and Graph Minors XII, `(7.7)`, `(7.10)`, `(7.11)`. -/
theorem theorem_5_1_proof
     :
    GM15Theorem51Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ₁ lam lam₁ μ μ₁ T_star T
    hFlat hlam hμ h1 hle hord₁ hθ_gt hlam2
  refine ⟨hFlat.isSpan.truncation h1 hle, hord₁, ?_⟩
  intro H' η' T₁' d₁ d₁' z hRearr₁ hStep₁
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  have hθ₁_lt : 4 * lam₁ + 2 < θ₁ := hRearr₁.isCompression.lam_lt
  have hθ_lt : 4 * lam + 2 < θ := by
    by_cases hlt : lam₁ < lam
    · exact hθ_gt hlt
    · omega
  obtain ⟨d, hM, hd₁_eq, hpt₁_eq⟩ :=
    exists_hasTangleMetric_of_truncation hFlat.isSpan.isRespectful h1 hle
      hRearr₁.isCompression.hasMetric
  have hAtoms : ∀ a ∈ H.A, lam < d z a → a ∈ H'.A := by
    intro a ha hlt
    apply hRearr₁.atom_mem a ha
    rw [hd₁_eq z hRearr₁.z_mem a ha]
    omega
  have hV : ∀ v ∈ H.V, lam < d z {v} → v ∈ H'.V ∧ η'.vMap v = η.vMap v := by
    intro v hv hlt
    apply hRearr₁.vMap_eq v hv
    rw [hd₁_eq z hRearr₁.z_mem {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩))]
    omega
  have hE : ∀ e ∈ H.E, lam < d z e → e ∈ H'.E ∧ η'.eMap e = η.eMap e := by
    intro e he hlt
    apply hRearr₁.eMap_eq e he
    rw [hd₁_eq z hRearr₁.z_mem e (Or.inl (Or.inr he))]
    omega
  let θ' := θ - (4 * lam + 2)
  let θ₁' := θ₁ - (4 * lam₁ + 2)
  by_cases hOrd : θ' ≤ θ₁'
  · let T' := GM10.truncation T₁' θ'
    obtain ⟨d', hM', hd'_eq, hpt'_eq⟩ :=
      hasTangleMetric_truncation_of_hasTangleMetric hRearr₁.isCompression.hasMetric'
        (by omega) hOrd
    have hComp : IsLambdaCompression H H' θ (4 * lam + 2) T T' d d' := by
      refine ⟨hθ_lt, hM, hM', fun σ₁ σ₂ => ?_⟩
      obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
      obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
      obtain ⟨_, K, ins, _, _, hd⟩ := hM
      have hle_θ : pointDist H d σ₁ σ₂ ≤ θ := by
        rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂, hd a₁ ha₁ a₂ ha₂]
        exact tangleMetric_le_ord H K ins θ a₁ a₂
      have hle_1 := hRearr₁.isCompression.dist_le σ₁ σ₂
      rw [hpt₁_eq σ₁ σ₂] at hle_1
      rw [hpt'_eq σ₁ σ₂]
      omega
    have hSpan' : IsSigmaSpan G H' η' θ_star θ' T_star T' :=
      hRearr₁.isSpan'.truncation (by omega) hOrd
    have hRearr : IsRearrangedWithin G H H' η η' θ_star θ lam T_star T T' d d' z :=
      ⟨hRearr₁.z_mem, hFlat.isSpan, hSpan', hAtoms, hV, hE, hComp⟩
    obtain ⟨P, u, v, hu, hv, hP, hdist₁⟩ := hStep₁
    have hdist' : μ ≤ d' {u} {v} := by
      rw [hd'_eq {u} (Or.inl (Or.inl ⟨u, hu, rfl⟩)) {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩))]
      have := hFlat.order_ge
      omega
    exact hFlat.no_stepped_rearrangement hRearr ⟨P, u, v, hu, hv, hP, hdist'⟩
  · have hlt_ord : θ₁' < θ' := by omega
    have h2lam : 2 ≤ lam := hlam2 hlt_ord
    obtain ⟨_, _, T', _, d'_0, _, hComp₀, _, _⟩ :=
      theorem_4_5_proof H H' θ lam T d z hS hConn hM hRearr₁.z_mem h2lam hθ_lt
        hRearr₁.isSpan'.isRespectful.1 hAtoms
    let lam₁_tot := θ - θ₁ + (4 * lam₁ + 2)
    have hθ₁'_eq : θ - lam₁_tot = θ₁' := by omega
    have hComp₁_tot : IsLambdaCompression H H' θ lam₁_tot T T₁' d d₁' := by
      refine ⟨by omega, hM, hθ₁'_eq ▸ hRearr₁.isCompression.hasMetric', fun σ₁ σ₂ => ?_⟩
      obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
      obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
      obtain ⟨_, K, ins, _, _, hd⟩ := hM
      have hle_θ : pointDist H d σ₁ σ₂ ≤ θ := by
        rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂, hd a₁ ha₁ a₂ ha₂]
        exact tangleMetric_le_ord H K ins θ a₁ a₂
      have hle_1 := hRearr₁.isCompression.dist_le σ₁ σ₂
      rw [hpt₁_eq σ₁ σ₂] at hle_1
      omega
    obtain ⟨hRDT₁', K₁', ins₁', hK₁', hins₁', hd₁'_tm⟩ := hRearr₁.isCompression.hasMetric'
    obtain ⟨ins'_0, hins'_0⟩ := exists_derivedSlope hComp₀.hasMetric'.1 hK₁'.2.1
    let d'_K₁' := tangleMetric H' K₁' ins'_0 θ'
    have hM'_K₁' : HasTangleMetric H' θ' T' d'_K₁' :=
      ⟨hComp₀.hasMetric'.1, K₁', ins'_0, hK₁', hins'_0, fun _ _ _ _ => rfl⟩
    have hComp_K₁' : IsLambdaCompression H H' θ (4 * lam + 2) T T' d d'_K₁' :=
      isLambdaCompression_of_hasTangleMetric hS hConn hM hRearr₁.z_mem
        h2lam hθ_lt hRearr₁.isSpan'.isRespectful.1 hAtoms hComp₀ hM'_K₁'
    have hSub_T : T₁' ⊆ T' :=
      (theorem_4_1_proof H H' H' K₁' K₁' θ lam₁_tot (4 * lam + 2) T T₁' T' d d₁' d'_K₁'
        ins₁' ins'_0 hS hComp₁_tot hComp_K₁' hK₁' (hθ₁'_eq ▸ hins₁')
        (by intro x hx y hy; rw [hd₁'_tm x hx y hy, hθ₁'_eq])
        hK₁' hins'_0 (fun _ _ _ _ => rfl)).2 rfl rfl (by omega)
    have hTrunc_eq : T₁' = GM10.truncation T' θ₁' :=
      ((GM10.subset_iff_truncation hComp₀.hasMetric'.1.2.1 hRDT₁'.2.1).mp hSub_T).2
    have hM₁'_trunc : HasTangleMetric H' θ₁' (GM10.truncation T' θ₁') d₁' :=
      hTrunc_eq ▸ hRearr₁.isCompression.hasMetric'
    obtain ⟨d', hM', hd₁'_eq, _⟩ :=
      exists_hasTangleMetric_of_truncation hComp₀.hasMetric'.1 hRDT₁'.2.1.one_le
        (by omega) hM₁'_trunc
    have hComp' : IsLambdaCompression H H' θ (4 * lam + 2) T T' d d' :=
      isLambdaCompression_of_hasTangleMetric hS hConn hM hRearr₁.z_mem
        h2lam hθ_lt hRearr₁.isSpan'.isRespectful.1 hAtoms hComp₀ hM'
    have hRearr : IsRearrangedWithin G H H' η η' θ_star θ lam T_star T T' d d' z :=
      theorem_4_6_proof G H H' η η' θ_star θ lam T_star T T' d d' z
        hFlat.isSpan hM hRearr₁.z_mem h2lam hθ_lt hRearr₁.isSpan'.isRigid
        hRearr₁.isSpan'.isRespectful.1 hAtoms hV hE hComp'
    obtain ⟨P, u, v, hu, hv, hP, hdist₁⟩ := hStep₁
    have hdist' : μ ≤ d' {u} {v} := by
      have heq := hd₁'_eq {u} (Or.inl (Or.inl ⟨u, hu, rfl⟩)) {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩))
      omega
    exact hFlat.no_stepped_rearrangement hRearr ⟨P, u, v, hu, hv, hP, hdist'⟩

/-! ## Helper Lemmas on Truncating Rearrangements, Paths, and 2-Cell Connectivity -/

/-- If `H', η', T'` is obtained from `H, η, T` by rearranging within `λ₁` of `z₁ ∈ A(H)`, and
`z₃ ∈ A(H)` satisfies `d(z₁, z₃) ≤ λ₂ - λ₁` with `λ₁ ≤ λ₂` and `4λ₂ + 2 < θ`, then the
`(θ - (4λ₂ + 2))`-truncation `T''` of `T'` makes `H', η', T''` a `Σ`-span obtained from `H, η, T`
by rearranging within `λ₂` of `z₃`. -/
theorem IsRearrangedWithin.truncation_of_dist_le
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H H' : Drawing S} {η : SpanEmbedding H G} {η' : SpanEmbedding H' G}
    {θ_star θ lam₁ lam₂ : ℕ} {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' : Set S → Set S → ℕ} {z₁ z₃ : Set S}
    (hRearr : IsRearrangedWithin G H H' η η' θ_star θ lam₁ T_star T T' d d' z₁)
    (hz₃ : z₃ ∈ H.A) (hlam : lam₁ ≤ lam₂) (hdist_z : d z₁ z₃ ≤ lam₂ - lam₁)
    (hθ_lt : 4 * lam₂ + 2 < θ) :
    ∃ d'' : Set S → Set S → ℕ,
      IsRearrangedWithin G H H' η η' θ_star θ lam₂ T_star T
        (GM10.truncation T' (θ - (4 * lam₂ + 2))) d d'' z₃ ∧
      (∀ a ∈ H'.A, ∀ b ∈ H'.A, d'' a b = min (θ - (4 * lam₂ + 2)) (d' a b)) ∧
      (∀ σ₁ σ₂ : S,
        pointDist H' d'' σ₁ σ₂ = min (θ - (4 * lam₂ + 2)) (pointDist H' d' σ₁ σ₂)) := by
  have hS : IsClosedSurface S :=
    ⟨hRearr.isSpan.isSurface.1, hRearr.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hRearr.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hRearr.isSpan.isConnected
  obtain ⟨_, _, _, hd_symm, hd_tri, _⟩ :=
    gm11_theorem_9_1 H θ T d hS hConn hRearr.isCompression.hasMetric
  have hsymm_z : d z₃ z₁ = d z₁ z₃ := hd_symm z₃ hz₃ z₁ hRearr.z_mem
  let θ₂' := θ - (4 * lam₂ + 2)
  have h1 : 1 ≤ θ₂' := by omega
  have hle : θ₂' ≤ θ - (4 * lam₁ + 2) := by omega
  obtain ⟨d'', hM'', hd''_eq, hpt''_eq⟩ :=
    hasTangleMetric_truncation_of_hasTangleMetric hRearr.isCompression.hasMetric' h1 hle
  refine ⟨d'', ⟨hz₃, hRearr.isSpan, hRearr.isSpan'.truncation h1 hle, ?_, ?_, ?_, ?_⟩,
    hd''_eq, hpt''_eq⟩
  · intro a ha hlt
    have htri := hd_tri z₃ hz₃ z₁ hRearr.z_mem a ha
    have hlt₁ : lam₁ < d z₁ a := by omega
    exact hRearr.atom_mem a ha hlt₁
  · intro v hv hlt
    have htri := hd_tri z₃ hz₃ z₁ hRearr.z_mem {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩))
    have hlt₁ : lam₁ < d z₁ {v} := by omega
    exact hRearr.vMap_eq v hv hlt₁
  · intro e he hlt
    have htri := hd_tri z₃ hz₃ z₁ hRearr.z_mem e (Or.inl (Or.inr he))
    have hlt₁ : lam₁ < d z₁ e := by omega
    exact hRearr.eMap_eq e he hlt₁
  · refine ⟨hθ_lt, hRearr.isCompression.hasMetric, hM'', fun σ₁ σ₂ => ?_⟩
    obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
    obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
    obtain ⟨_, K, ins, _, _, hd⟩ := hRearr.isCompression.hasMetric
    have hle_θ : pointDist H d σ₁ σ₂ ≤ θ := by
      rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂, hd a₁ ha₁ a₂ ha₂]
      exact tangleMetric_le_ord H K ins θ a₁ a₂
    have hle_1 := hRearr.isCompression.dist_le σ₁ σ₂
    rw [hpt''_eq σ₁ σ₂]
    omega

/-- Any walk `W` from `u` to `v` that meets a set `X` can be split at the first vertex `x ∈ X`
along `W`. -/
theorem exists_first_append_of_mem_set {G : Graph α β} {u v : α} (W : GraphWalk G u v)
    {X : Set α} (hne : ∃ z ∈ W.support, z ∈ X) :
    ∃ (x : α) (W₁ : GraphWalk G u x) (W₂ : GraphWalk G x v),
      x ∈ X ∧ W = W₁.append W₂ ∧ ∀ y ∈ W₁.support, y ∈ X → y = x := by
  induction W with
  | @nil u₀ h =>
    obtain ⟨z, hz, hzX⟩ := hne
    simp only [GraphWalk.support_nil, List.mem_singleton] at hz
    subst hz
    refine ⟨z, .nil h, .nil h, hzX, rfl, fun y hy _ => ?_⟩
    simpa [GraphWalk.support_nil] using hy
  | cons h r ih =>
    rename_i u₁ v₁ w₁ e
    by_cases huX : u₁ ∈ X
    · refine ⟨u₁, .nil h.left_mem, .cons h r, huX, rfl, fun y hy _ => ?_⟩
      simpa [GraphWalk.support_nil] using hy
    · have hne' : ∃ z ∈ r.support, z ∈ X := by
        obtain ⟨z, hz, hzX⟩ := hne
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hzX huX
        · exact ⟨z, hz, hzX⟩
      obtain ⟨x, W₁, W₂, hxX, rfl, hfirst⟩ := ih hne'
      refine ⟨x, .cons h W₁, W₂, hxX, rfl, fun y hy hyX => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hyX huX
      · exact hfirst y hy hyX

/-- If `P` is a path in `G` from `a` to `b` and `(V(P) ∩ X).Nonempty`, then `P` splits at the first
vertex `x ∈ V(P) ∩ X` into `P₁` (from `a` to `x`) and `P₂` (from `x` to `b`) with
`V(P₁) ∩ X = {x}`. -/
theorem _root_.PaperLib.GraphMinor.GM09.IsGraphPathWithEnds.exists_first_split_of_nonempty
    {G P : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) {X : Set α} (hne : (V(P) ∩ X).Nonempty) :
    ∃ (x : α) (P₁ P₂ : Graph α β),
      x ∈ V(P) ∧ x ∈ X ∧
      P₁ ≤ P ∧ P₂ ≤ P ∧
      IsGraphPathWithEnds P P₁ a x ∧ IsGraphPathWithEnds P P₂ x b ∧
      subgraphUnion P P₁ P₂ = P ∧
      V(P₁) ∩ V(P₂) = {x} ∧ Disjoint E(P₁) E(P₂) ∧
      V(P₁) ∩ X = {x} := by
  obtain ⟨_, W, hW, hVP, hEP⟩ := id hP
  obtain ⟨z, hzP, hzX⟩ := hne
  have hzW : z ∈ W.support := by rwa [hVP] at hzP
  obtain ⟨x, W₁, W₂, hxX, rfl, hfirst⟩ := exists_first_append_of_mem_set W ⟨z, hzW, hzX⟩
  have hxP : x ∈ V(P) := by
    rw [hVP, mem_ofPred_eq, GraphWalk.mem_support_append]
    exact Or.inl W₁.end_mem_support
  have hsp := isSimple_of_append hW
  let P₁ := walkSubgraph W₁
  let P₂ := walkSubgraph W₂
  have hP₁P : P₁ ≤ P := walkSubgraph_le W₁
  have hP₂P : P₂ ≤ P := walkSubgraph_le W₂
  have hP₁ : IsGraphPathWithEnds P P₁ a x := isGraphPathWithEnds_walkSubgraph hsp.1
  have hP₂ : IsGraphPathWithEnds P P₂ x b := isGraphPathWithEnds_walkSubgraph hsp.2
  have hnd_V : (W₁.support ++ W₂.support.tail).Nodup := by
    have h' : (W₁.append W₂).support.Nodup := hW
    rwa [GraphWalk.support_append] at h'
  have hd_V := List.nodup_append.mp hnd_V
  have hnd_E : (W₁.edges ++ W₂.edges).Nodup := by
    have h' : (W₁.append W₂).edges.Nodup := hW.edges_nodup
    rwa [GraphWalk.edges_append] at h'
  have hd_E := List.nodup_append.mp hnd_E
  refine ⟨x, P₁, P₂, hxP, hxX, hP₁P, hP₂P, hP₁, hP₂, ?_, ?_, ?_, ?_⟩
  · refine (Compatible.of_le_le (subgraphUnion_le hP₁P hP₂P) le_rfl).ext ?_ ?_
    · rw [vertexSet_subgraphUnion, vertexSet_walkSubgraph, vertexSet_walkSubgraph, hVP]
      ext y
      simp [GraphWalk.mem_support_append]
    · rw [edgeSet_subgraphUnion hP₁P hP₂P, edgeSet_walkSubgraph, edgeSet_walkSubgraph, hEP]
      ext e
      simp [GraphWalk.edges_append]
  · rw [vertexSet_walkSubgraph, vertexSet_walkSubgraph]
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hy₁, hy₂⟩
      rw [W₂.support_eq_cons] at hy₂
      rcases List.mem_cons.mp hy₂ with rfl | hy₂
      · rfl
      · exact False.elim (hd_V.2.2 y hy₁ y hy₂ rfl)
    · rintro rfl
      exact ⟨W₁.end_mem_support, W₂.start_mem_support⟩
  · rw [edgeSet_walkSubgraph, edgeSet_walkSubgraph]
    exact disjoint_left.mpr fun e he₁ he₂ => hd_E.2.2 e he₁ e he₂ rfl
  · rw [vertexSet_walkSubgraph]
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hy₁, hyX⟩ => hfirst y hy₁ hyX, ?_⟩
    rintro rfl
    exact ⟨W₁.end_mem_support, hxX⟩

/-- A path in a graph contains no loop edge. -/
theorem _root_.PaperLib.GraphMinor.GM09.IsGraphPathWithEnds.not_isLink_self
    {G P : Graph α β} {a b x : α} {e : β}
    (hP : IsGraphPathWithEnds G P a b) : ¬ P.IsLink e x x := by
  obtain ⟨_, W, hW, hVP, hEP⟩ := hP
  intro hlink
  have he : e ∈ W.edges := by
    have : e ∈ E(P) := hlink.edge_mem
    rwa [hEP] at this
  have hnd : W.support.Nodup := hW
  clear hW hVP hEP
  induction W with
  | nil _ => simp at he
  | cons h r ih =>
    rcases List.mem_cons.mp he with rfl | he
    · rcases h.eq_and_eq_or_eq_and_eq hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (List.nodup_cons.mp hnd).1 r.start_mem_support
      · exact (List.nodup_cons.mp hnd).1 r.start_mem_support
    · exact ih he (List.nodup_cons.mp hnd).2

/-- If `R₁` is an `H_sub`-path with ends `a₁, b₁` and `R₂` is an `H_sub`-path with ends `a₂, b₂`,
`{a₁, b₁}` and `{a₂, b₂}` are disjoint, and `(V(R₁) ∩ V(R₂)).Nonempty`, then there is an
`H_sub`-path `P` in `G` with ends `a₁` and `b₂` such that `V(P) ⊆ V(R₁) ∪ V(R₂)` and
`E(P) ⊆ E(R₁) ∪ E(R₂)`. -/
theorem exists_isHPathWithEnds_of_inter_nonempty {G H_sub R₁ R₂ : Graph α β} {a₁ b₁ a₂ b₂ : α}
    (hR₁ : IsHPathWithEnds G H_sub R₁ a₁ b₁) (hR₂ : IsHPathWithEnds G H_sub R₂ a₂ b₂)
    (hdisj_ends : Disjoint ({a₁, b₁} : Set α) {a₂, b₂})
    (hne : (V(R₁) ∩ V(R₂)).Nonempty) :
    ∃ P : Graph α β,
      IsHPathWithEnds G H_sub P a₁ b₂ ∧
      V(P) ⊆ V(R₁) ∪ V(R₂) ∧ E(P) ⊆ E(R₁) ∪ E(R₂) := by
  obtain ⟨x, P₁, P₂, hxR₁, hxR₂, hP₁_le, hP₂_le, hP₁, hP₂, hunion₁, hinter₁, _, hP₁_R₂⟩ :=
    hR₁.2.1.exists_first_split_of_nonempty hne
  obtain ⟨Q₁, Q₂, hQ₁_le, hQ₂_le, hQ₁, hQ₂, hunion₂, hinter₂, _⟩ :=
    hR₂.2.1.exists_split_at hxR₂
  have hx_notH : x ∉ V(H_sub) := by
    intro hxH
    have hx₁ : x ∈ ({a₁, b₁} : Set α) := hR₁.2.2.2.2.2.1 ▸ ⟨hxR₁, hxH⟩
    have hx₂ : x ∈ ({a₂, b₂} : Set α) := hR₂.2.2.2.2.2.1 ▸ ⟨hxR₂, hxH⟩
    exact Set.disjoint_left.mp hdisj_ends hx₁ hx₂
  have hP₁G : P₁ ≤ G := hP₁_le.trans hR₁.2.1.le
  have hQ₂G : Q₂ ≤ G := hQ₂_le.trans hR₂.2.1.le
  have hVQ : V(P₁) ∩ V(Q₂) = {x} := by
    apply Set.Subset.antisymm
    · rw [← hP₁_R₂]
      exact inter_subset_inter_right _ hQ₂_le.vertexSet_mono
    · rw [singleton_subset_iff]
      exact ⟨hP₁.right_mem, hQ₂.left_mem⟩
  let P := subgraphUnion G P₁ Q₂
  have hP_path : IsGraphPathWithEnds G P a₁ b₂ :=
    (hP₁.mono hR₁.2.1.le).subgraphUnion (hQ₂.mono hR₂.2.1.le) hVQ
  have hb₁_not : b₁ ∉ V(P₁) := by
    intro hb₁P₁
    have hb₁_x : b₁ = x := by
      have : b₁ ∈ V(P₁) ∩ V(P₂) := ⟨hb₁P₁, hP₂.right_mem⟩
      rwa [hinter₁, mem_singleton_iff] at this
    exact hx_notH (hb₁_x ▸ hR₁.2.2.2.2.1)
  have ha₂_not : a₂ ∉ V(Q₂) := by
    intro ha₂Q₂
    have ha₂_x : a₂ = x := by
      have : a₂ ∈ V(Q₁) ∩ V(Q₂) := ⟨hQ₁.left_mem, ha₂Q₂⟩
      rwa [hinter₂, mem_singleton_iff] at this
    exact hx_notH (ha₂_x ▸ hR₂.2.2.2.1)
  have hVP : V(P) ∩ V(H_sub) = {a₁, b₂} := by
    rw [vertexSet_subgraphUnion]
    apply Set.Subset.antisymm
    · rintro y ⟨hy₁ | hy₂, hyH⟩
      · have hy_ab : y ∈ ({a₁, b₁} : Set α) :=
          hR₁.2.2.2.2.2.1 ▸ ⟨hP₁_le.vertexSet_mono hy₁, hyH⟩
        rcases hy_ab with rfl | rfl
        · exact Or.inl rfl
        · exact (hb₁_not hy₁).elim
      · have hy_ab : y ∈ ({a₂, b₂} : Set α) :=
          hR₂.2.2.2.2.2.1 ▸ ⟨hQ₂_le.vertexSet_mono hy₂, hyH⟩
        rcases hy_ab with rfl | rfl
        · exact (ha₂_not hy₂).elim
        · exact Or.inr rfl
    · rintro y (rfl | rfl)
      · exact ⟨Or.inl hP₁.left_mem, hR₁.2.2.2.1⟩
      · exact ⟨Or.inr hQ₂.right_mem, hR₂.2.2.2.2.1⟩
  have hEP_sub : E(P) ⊆ E(R₁) ∪ E(R₂) := by
    rw [edgeSet_subgraphUnion hP₁G hQ₂G]
    exact union_subset_union hP₁_le.edgeSet_mono hQ₂_le.edgeSet_mono
  have hEP_disj : Disjoint E(P) E(H_sub) := by
    rw [edgeSet_subgraphUnion hP₁G hQ₂G, disjoint_union_left]
    exact ⟨hR₁.2.2.2.2.2.2.mono_left hP₁_le.edgeSet_mono,
      hR₂.2.2.2.2.2.2.mono_left hQ₂_le.edgeSet_mono⟩
  have ha₁_ne_b₂ : a₁ ≠ b₂ := fun h =>
    Set.disjoint_left.mp hdisj_ends (Or.inl rfl) (h ▸ Or.inr rfl)
  refine ⟨P, ⟨hR₁.1, hP_path, ha₁_ne_b₂, hR₁.2.2.2.1, hR₂.2.2.2.2.1, hVP, hEP_disj⟩, ?_, hEP_sub⟩
  rw [vertexSet_subgraphUnion]
  exact union_subset_union hP₁_le.vertexSet_mono hQ₂_le.vertexSet_mono

/-- In a drawing `H` on a connected closed surface `S`, every point of `S` lies in the closure of
some region of `H`. -/
theorem exists_region_closure_mem_of_closedSurface {S : Type w} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) (H : Drawing S) (x : S) :
    ∃ r ∈ H.R, x ∈ closure r := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hfin : H.R.Finite := GM11.finite_R hS H
  by_contra hnot
  push Not at hnot
  have hcl : IsClosed (⋃ r ∈ H.R, closure r) :=
    hfin.isClosed_biUnion fun r _ => isClosed_closure
  have hx : x ∈ (⋃ r ∈ H.R, closure r)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact hnot
  obtain ⟨y, hyO, hyU⟩ :=
    GM11.exists_notMem_U (Γ := H) hS hcl.isOpen_compl ⟨x, hx⟩
  obtain ⟨r, hr, hyr⟩ := exists_region_of_notMem hyU
  exact hyO (mem_iUnion₂.mpr ⟨r, hr, subset_closure hyr⟩)

/-- If `Γ` is a 2-cell drawing in a connected closed surface `S` with `Γ.E.Nonempty`, then
`Γ.toGraph` is connected: between any two vertices `a, b ∈ Γ.V`, there is a walk in `Γ.toGraph`. -/
theorem twoCell_toGraph_connected {S : Type w} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {Γ : Drawing S} (h2cell : (PaintingOrDrawing.drawing Γ).IsTwoCell)
    (hE : Γ.E.Nonempty) {a b : S} (ha : a ∈ Γ.V) (hb : b ∈ Γ.V) :
    Nonempty (GraphWalk Γ.toGraph a b) := by
  classical
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  by_contra hno
  let V₁ : Set S := {u ∈ Γ.V | Nonempty (GraphWalk Γ.toGraph a u)}
  let V₂ : Set S := Γ.V \ V₁
  have haV₁ : a ∈ V₁ := ⟨ha, ⟨.nil ha⟩⟩
  have hbV₂ : b ∈ V₂ := ⟨hb, fun ⟨_, hW⟩ => hno hW⟩
  have hEnds : ∀ e ∈ Γ.E, ∀ u ∈ Γ.V, ∀ v ∈ Γ.V,
      u ∈ closure e → v ∈ closure e → u ∈ V₁ → v ∈ V₁ := by
    intro e he u hu v hv hue hve ⟨_, ⟨W⟩⟩
    by_cases huv : u = v
    · exact huv ▸ ⟨hu, ⟨W⟩⟩
    · have hpair : closure e ∩ Γ.V = {u, v} := by
        rcases Γ.edge_cond e he with ⟨x, y, _, hcl, _⟩ | ⟨x, hcl, _⟩
        · have hu_xy : u ∈ ({x, y} : Set S) := hcl ▸ ⟨hue, hu⟩
          have hv_xy : v ∈ ({x, y} : Set S) := hcl ▸ ⟨hve, hv⟩
          rw [hcl]
          rcases hu_xy with rfl | rfl <;> rcases hv_xy with rfl | rfl
          · exact False.elim (huv rfl)
          · rfl
          · exact Set.pair_comm _ _
          · exact False.elim (huv rfl)
        · have hu_x : u = x := by
            have : u ∈ ({x} : Set S) := hcl ▸ ⟨hue, hu⟩
            simpa using this
          have hv_x : v = x := by
            have : v ∈ ({x} : Set S) := hcl ▸ ⟨hve, hv⟩
            simpa using this
          exact False.elim (huv (hu_x.trans hv_x.symm))
      have hlink : Γ.toGraph.IsLink e u v := ⟨he, hu, hv, hpair⟩
      exact ⟨hv, ⟨W.append (.cons hlink (.nil hv))⟩⟩
  let E₁ : Set (Set S) := {e ∈ Γ.E | ∃ u ∈ V₁, u ∈ closure e}
  let E₂ : Set (Set S) := Γ.E \ E₁
  obtain ⟨K, hK⟩ := GM11.exists_radialDrawing hS h2cell
  have hrad : GM11.PreRad (PaintingOrDrawing.drawing Γ) K := ⟨hK.1, hK.2.1⟩
  have hmax : GM11.RadMax (PaintingOrDrawing.drawing Γ) K := hK.2.2
  let H_rad := GM11.radialUnion hrad
  have hfinR : H_rad.R.Finite := GM11.finite_R hS H_rad
  let P₁ : Set (Set S) := {p ∈ H_rad.R | ∃ e ∈ E₁, e ⊆ closure p}
  let P₂ : Set (Set S) := {p ∈ H_rad.R | ∃ e ∈ E₂, e ⊆ closure p}
  have hP_union : ∀ p ∈ H_rad.R, p ∈ P₁ ∨ p ∈ P₂ := by
    intro p hp
    obtain ⟨e, he, hep, _, _⟩ := GM11.face_edge hrad hS hmax hE hp
    by_cases he₁ : e ∈ E₁
    · exact Or.inl ⟨hp, e, he₁, hep⟩
    · exact Or.inr ⟨hp, e, ⟨he, he₁⟩, hep⟩
  let W₁ : Set S := ⋃ p ∈ P₁, closure p
  let W₂ : Set S := ⋃ p ∈ P₂, closure p
  have hW₁_cl : IsClosed W₁ :=
    (hfinR.subset fun _ (h : _ ∈ P₁) => h.1).isClosed_biUnion fun _ _ => isClosed_closure
  have hW₂_cl : IsClosed W₂ :=
    (hfinR.subset fun _ (h : _ ∈ P₂) => h.1).isClosed_biUnion fun _ _ => isClosed_closure
  let Hubs : Set S := K.V \ Γ.V
  have hHubs_fin : Hubs.Finite := K.finite_V.subset sdiff_subset
  have hConn_compl : IsPreconnected Hubsᶜ := GM11.isPreconnected_compl_finite hS hHubs_fin
  have hcov : Hubsᶜ ⊆ W₁ ∪ W₂ := by
    intro x _
    obtain ⟨p, hp, hxp⟩ := exists_region_closure_mem_of_closedSurface hS H_rad x
    rcases hP_union p hp with hp₁ | hp₂
    · exact Or.inl (mem_iUnion₂.mpr ⟨p, hp₁, hxp⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨p, hp₂, hxp⟩)
  have hdisj : Disjoint (Hubsᶜ ∩ W₁) (Hubsᶜ ∩ W₂) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨hxH, hx₁⟩ ⟨_, hx₂⟩
    obtain ⟨p₁, ⟨hp₁, e₁, he₁, he₁p₁⟩, hxp₁⟩ := mem_iUnion₂.mp hx₁
    obtain ⟨p₂, ⟨hp₂, e₂, he₂, he₂p₂⟩, hxp₂⟩ := mem_iUnion₂.mp hx₂
    obtain ⟨f₁, hf₁, hf₁p₁, huniq₁, hv₁⟩ := GM11.face_edge hrad hS hmax hE hp₁
    obtain ⟨f₂, hf₂, hf₂p₂, huniq₂, hv₂⟩ := GM11.face_edge hrad hS hmax hE hp₂
    have he₁_eq : e₁ = f₁ := huniq₁ e₁ he₁.1 he₁p₁
    have he₂_eq : e₂ = f₂ := huniq₂ e₂ he₂.1 he₂p₂
    have hp_ne : p₁ ≠ p₂ := by
      rintro rfl
      have hf_eq : f₁ = f₂ := (huniq₁ f₂ hf₂ hf₂p₂).symm
      have he_eq : e₂ = e₁ := he₂_eq.trans (hf_eq.symm.trans he₁_eq.symm)
      exact he₂.2 (he_eq ▸ he₁)
    have hxU : x ∈ H_rad.U := by
      by_contra hnotU
      obtain ⟨q, hq, hxq⟩ := exists_region_of_notMem hnotU
      obtain ⟨y₁, hy₁q, hy₁p₁⟩ := mem_closure_iff.mp hxp₁ q (region_isOpen hq) hxq
      obtain ⟨y₂, hy₂q, hy₂p₂⟩ := mem_closure_iff.mp hxp₂ q (region_isOpen hq) hxq
      have hqp₁ : q = p₁ := region_eq_of_mem hq hp₁ hy₁q hy₁p₁
      have hqp₂ : q = p₂ := region_eq_of_mem hq hp₂ hy₂q hy₂p₂
      exact hp_ne (hqp₁.symm.trans hqp₂)
    have hnot_V : ∀ v ∈ Γ.V, ¬ (v ∈ closure p₁ ∧ v ∈ closure p₂) := by
      rintro v hv ⟨hvp₁, hvp₂⟩
      have hve₁ : v ∈ closure e₁ := he₁_eq ▸ hv₁ v hv hvp₁
      have hve₂ : v ∈ closure e₂ := he₂_eq ▸ hv₂ v hv hvp₂
      obtain ⟨u₁, hu₁V₁, hu₁e₁⟩ := he₁.2
      have hvV₁ : v ∈ V₁ := hEnds e₁ he₁.1 u₁ hu₁V₁.1 v hv hu₁e₁ hve₁ hu₁V₁
      exact he₂.2 ⟨he₂.1, v, hvV₁, hve₂⟩
    by_cases hxKV : x ∈ K.V
    · have hxΓV : x ∈ Γ.V := by
        by_contra hxnot
        exact hxH ⟨hxKV, hxnot⟩
      exact hnot_V x hxΓV ⟨hxp₁, hxp₂⟩
    · have hxH_radV : x ∉ H_rad.V := by
        rw [GM11.radialUnion_V]
        exact hxKV
      rw [H_rad.U_eq, GM11.radialUnion_V] at hxU
      rcases hxU with hxKV' | hxE
      · exact hxKV hxKV'
      · obtain ⟨g, hg, hxg_cl⟩ := mem_iUnion₂.mp hxE
        have hxg : x ∈ g := (H_rad.closure_diff_V hg).subset ⟨hxg_cl, hxH_radV⟩
        have hgp₁ : g ⊆ closure p₁ :=
          GM11.edge_subset_closure_of_incident hS hg hp₁ ⟨x, hxg, hxp₁⟩
        have hgp₂ : g ⊆ closure p₂ :=
          GM11.edge_subset_closure_of_incident hS hg hp₂ ⟨x, hxg, hxp₂⟩
        rw [GM11.radialUnion_E] at hg
        rcases hg with hgΓ | hgK
        · have hg_f₁ : g = f₁ := huniq₁ g hgΓ hgp₁
          have hg_f₂ : g = f₂ := huniq₂ g hgΓ hgp₂
          exact he₂.2 (he₂_eq.trans (hg_f₂.symm.trans (hg_f₁.trans he₁_eq.symm)) ▸ he₁)
        · obtain ⟨v, hv, _, _, _, _, _, hcap, _⟩ := GM11.spoke_ends hrad hS hgK
          have hvg : v ∈ closure g := by
            have : v ∈ closure g ∩ K.V := by rw [hcap]; simp
            exact this.1
          exact hnot_V v hv ⟨closure_minimal hgp₁ isClosed_closure hvg,
            closure_minimal hgp₂ isClosed_closure hvg⟩
  have ha_mem : a ∈ Hubsᶜ ∩ W₁ := by
    refine ⟨fun h => h.2 ha, ?_⟩
    obtain ⟨p, hp, hap⟩ := exists_region_closure_mem_of_closedSurface hS H_rad a
    obtain ⟨f, hf, hfp, _, hvf⟩ := GM11.face_edge hrad hS hmax hE hp
    exact mem_iUnion₂.mpr ⟨p, ⟨hp, f, ⟨hf, a, haV₁, hvf a ha hap⟩, hfp⟩, hap⟩
  have hb_mem : b ∈ Hubsᶜ ∩ W₂ := by
    refine ⟨fun h => h.2 hb, ?_⟩
    obtain ⟨p, hp, hbp⟩ := exists_region_closure_mem_of_closedSurface hS H_rad b
    obtain ⟨f, hf, hfp, _, hvf⟩ := GM11.face_edge hrad hS hmax hE hp
    have hfE₂ : f ∈ E₂ := by
      refine ⟨hf, ?_⟩
      rintro ⟨_, u, huV₁, huf⟩
      exact hbV₂.2 (hEnds f hf u huV₁.1 b hb huf (hvf b hb hbp) huV₁)
    exact mem_iUnion₂.mpr ⟨p, ⟨hp, f, hfE₂, hfp⟩, hbp⟩
  have hcov' : Hubsᶜ ⊆ W₂ᶜ ∪ W₁ᶜ := by
    intro x hx
    rcases hcov hx with hx₁ | hx₂
    · exact Or.inl fun hx₂ => Set.disjoint_left.mp hdisj ⟨hx, hx₁⟩ ⟨hx, hx₂⟩
    · exact Or.inr fun hx₁ => Set.disjoint_left.mp hdisj ⟨hx, hx₁⟩ ⟨hx, hx₂⟩
  have hdisj' : Disjoint (Hubsᶜ ∩ W₂ᶜ) (Hubsᶜ ∩ W₁ᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨hx, hxnot₂⟩ ⟨_, hxnot₁⟩
    rcases hcov hx with hx₁ | hx₂
    · exact hxnot₁ hx₁
    · exact hxnot₂ hx₂
  have ha_open : a ∈ Hubsᶜ ∩ W₂ᶜ :=
    ⟨ha_mem.1, fun ha₂ => Set.disjoint_left.mp hdisj ha_mem ⟨ha_mem.1, ha₂⟩⟩
  have hb_open : b ∈ Hubsᶜ ∩ W₁ᶜ :=
    ⟨hb_mem.1, fun hb₁ => Set.disjoint_left.mp hdisj ⟨hb_mem.1, hb₁⟩ hb_mem⟩
  obtain ⟨x, hxH, hxnot₂, hxnot₁⟩ :=
    hConn_compl W₂ᶜ W₁ᶜ hW₂_cl.isOpen_compl hW₁_cl.isOpen_compl hcov' ⟨a, ha_open⟩ ⟨b, hb_open⟩
  rcases hcov hxH with hx₁ | hx₂
  · exact hxnot₁ hx₁
  · exact hxnot₂ hx₂

/-- For `η : SpanEmbedding Γ G`, `e ∈ Γ.E`, and distinct `u, v ∈ Γ.V`, `η.eMap e` links
`η.vMap u` and `η.vMap v` in `η.imageGraph` if and only if `e` links `u` and `v` in `Γ.toGraph`. -/
theorem _root_.PaperLib.GraphMinor.GM14.SpanEmbedding.isLink_iff_of_ne {S : Type w}
    [TopologicalSpace S]
    {G : Graph α β} {Γ : Drawing S} (η : SpanEmbedding Γ G)
    {e : Set S} (he : e ∈ Γ.E) {u v : S} (hu : u ∈ Γ.V) (hv : v ∈ Γ.V) (huv : u ≠ v) :
    η.imageGraph.IsLink (η.eMap e) (η.vMap u) (η.vMap v) ↔ Γ.toGraph.IsLink e u v := by
  constructor
  · intro hlink
    have hue : u ∈ closure e := (η.inc_iff e he u hu).mp hlink.inc_left
    have hve : v ∈ closure e := (η.inc_iff e he v hv).mp hlink.inc_right
    have hpair : closure e ∩ Γ.V = {u, v} := by
      rcases Γ.edge_cond e he with ⟨x, y, _, hcl, _⟩ | ⟨x, hcl, _⟩
      · have hu_xy : u ∈ ({x, y} : Set S) := hcl ▸ ⟨hue, hu⟩
        have hv_xy : v ∈ ({x, y} : Set S) := hcl ▸ ⟨hve, hv⟩
        rw [hcl]
        rcases hu_xy with rfl | rfl <;> rcases hv_xy with rfl | rfl
        · exact False.elim (huv rfl)
        · rfl
        · exact Set.pair_comm _ _
        · exact False.elim (huv rfl)
      · have hu_x : u = x := by
          have : u ∈ ({x} : Set S) := hcl ▸ ⟨hue, hu⟩
          simpa using this
        have hv_x : v = x := by
          have : v ∈ ({x} : Set S) := hcl ▸ ⟨hve, hv⟩
          simpa using this
        exact False.elim (huv (hu_x.trans hv_x.symm))
    exact ⟨he, hu, hv, hpair⟩
  · rintro ⟨_, _, _, hpair⟩
    have hue : u ∈ closure e := by
      have : u ∈ closure e ∩ Γ.V := by rw [hpair]; simp
      exact this.1
    have hve : v ∈ closure e := by
      have : v ∈ closure e ∩ Γ.V := by rw [hpair]; simp
      exact this.1
    have hinc₁ : η.imageGraph.Inc (η.eMap e) (η.vMap u) := (η.inc_iff e he u hu).mpr hue
    have hinc₂ : η.imageGraph.Inc (η.eMap e) (η.vMap v) := (η.inc_iff e he v hv).mpr hve
    obtain ⟨w₁, hw₁⟩ := hinc₁
    obtain ⟨w₂, hw₂⟩ := hinc₂
    have huv' : η.vMap u ≠ η.vMap v := fun h => huv (η.bijOn_v.injOn hu hv h)
    have h_eq := hw₁.eq_and_eq_or_eq_and_eq hw₂
    rcases h_eq with ⟨hEq, _⟩ | ⟨_, rfl⟩
    · exact False.elim (huv' hEq)
    · exact hw₁

/-- A simple walk `W` of `Γ.toGraph` maps under `η : SpanEmbedding Γ G` to a simple walk `W'` of
`η.imageGraph` with `W'.support = W.support.map η.vMap` and `W'.edges = W.edges.map η.eMap`. -/
theorem _root_.PaperLib.GraphMinor.GM14.SpanEmbedding.exists_walk_imageGraph
    {S : Type w} [TopologicalSpace S]
    {G : Graph α β} {Γ : Drawing S} (η : SpanEmbedding Γ G)
    {a b : S} (W : GraphWalk Γ.toGraph a b) (hW : W.IsSimple) :
    ∃ W' : GraphWalk η.imageGraph (η.vMap a) (η.vMap b),
      W'.IsSimple ∧ W'.support = W.support.map η.vMap ∧ W'.edges = W.edges.map η.eMap := by
  have hnd : W.support.Nodup := hW
  clear hW
  induction W with
  | @nil u h =>
    have huV : u ∈ Γ.V := h
    exact ⟨.nil (η.bijOn_v.mapsTo huV), by simp [GraphWalk.IsSimple], rfl, rfl⟩
  | cons h r ih =>
    rename_i u v w e
    have hu_not : u ∉ r.support := (List.nodup_cons.mp hnd).1
    have hnd_r : r.support.Nodup := (List.nodup_cons.mp hnd).2
    have huv : u ≠ v := fun hEq => hu_not (hEq ▸ r.start_mem_support)
    have hlink' : η.imageGraph.IsLink (η.eMap e) (η.vMap u) (η.vMap v) :=
      (η.isLink_iff_of_ne h.1 h.2.1 h.2.2.1 huv).mpr h
    obtain ⟨W', hW'_sim, hsup, hed⟩ := ih hnd_r
    refine ⟨.cons hlink' W', ?_, by simp [hsup], by simp [hed]⟩
    unfold GraphWalk.IsSimple at hW'_sim ⊢
    rw [GraphWalk.support_cons, List.nodup_cons]
    refine ⟨?_, hW'_sim⟩
    rw [hsup, List.mem_map]
    rintro ⟨z, hz, hzu⟩
    have hzV : z ∈ Γ.V := r.mem_vertexSet_of_mem_support hz
    have hzu' : z = u := η.bijOn_v.injOn hzV h.2.1 hzu
    exact hu_not (hzu' ▸ hz)

/-- In a 2-cell drawing `Γ` on a connected closed surface `S` with `Γ.E.Nonempty`, for any
`η : SpanEmbedding Γ G` and `a, b ∈ Γ.V`, there is a path in `η.imageGraph` from `η.vMap a` to
`η.vMap b`. -/
theorem _root_.PaperLib.GraphMinor.GM14.SpanEmbedding.exists_path_imageGraph
    {S : Type w} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) {G : Graph α β} {Γ : Drawing S}
    (h2cell : (PaintingOrDrawing.drawing Γ).IsTwoCell) (hE : Γ.E.Nonempty)
    (η : SpanEmbedding Γ G) {a b : S} (ha : a ∈ Γ.V) (hb : b ∈ Γ.V) :
    ∃ P : Graph α β, IsGraphPathWithEnds η.imageGraph P (η.vMap a) (η.vMap b) := by
  obtain ⟨W₀⟩ := twoCell_toGraph_connected hS h2cell hE ha hb
  obtain ⟨W, hW_sim, _, _⟩ := exists_isSimple_subwalk W₀
  obtain ⟨W', hW'_sim, _, _⟩ := η.exists_walk_imageGraph W hW_sim
  exact ⟨walkSubgraph W', isGraphPathWithEnds_walkSubgraph hW'_sim⟩

/-! ## Helper Lemmas for (5.2): Zones, Common Compressions, and Dials -/

/-- Generalization of `(4.2)` (`theorem_4_2_proof`) to two drawings `H₁, H₂` whose tangles `T₁, T₂`
are
both compressions of a common tangle `(H₀, θ₀, T₀, d₀)` (Graph Minors XV, proof of `(5.2)` Claim
`(14)`, page 133). -/
theorem pointDist_le_of_common_compression
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H₀ H₁ H₂ : Drawing S} {Z : Set S} {θ₀ lam₁ lam₂ : ℕ}
    {T₀ T₁ T₂ : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d₀ d₁ d₂ : Set S → Set S → ℕ} {x y : S}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (hComp₁ : IsLambdaCompression H₀ H₁ θ₀ lam₁ T₀ T₁ d₀ d₁)
    (hComp₂ : IsLambdaCompression H₀ H₂ θ₀ lam₂ T₀ T₂ d₀ d₂)
    (hZ : ∀ a ∈ H₁.A, a ∉ H₂.A → a ⊆ Z)
    (hltZ : ∀ σ ∈ Z, pointDist H₁ d₁ x y < pointDist H₁ d₁ x σ)
    (hlt₁ : pointDist H₁ d₁ x y < θ₀ - lam₁) :
    pointDist H₂ d₂ x y ≤ pointDist H₁ d₁ x y := by
  let θ₁ := θ₀ - lam₁
  let θ₂ := θ₀ - lam₂
  have hMetric₁ : HasTangleMetric H₁ θ₁ T₁ d₁ := hComp₁.hasMetric'
  have hMetric₂ : HasTangleMetric H₂ θ₂ T₂ d₂ := hComp₂.hasMetric'
  obtain ⟨_, K₁, ins₁, hK₁, hins₁, hd₁⟩ := id hMetric₁
  obtain ⟨ax, hax, hx_ax⟩ := exists_atom_of_point H₁ x
  obtain ⟨ay, hay, hy_ay⟩ := exists_atom_of_point H₁ y
  obtain ⟨ax', hax', hx_ax'⟩ := exists_atom_of_point H₂ x
  obtain ⟨ay', hay', hy_ay'⟩ := exists_atom_of_point H₂ y
  have hpt₁ : pointDist H₁ d₁ x y = d₁ ax ay := pointDist_eq_of_mem_atom hax hay hx_ax hy_ay
  have hpt₂ : pointDist H₂ d₂ x y = d₂ ax' ay' := pointDist_eq_of_mem_atom hax' hay' hx_ax' hy_ay'
  by_cases hxy : ax = ay
  · subst hxy
    have h0 : d₁ ax ax = 0 := by rw [hd₁ ax hax ax hax]; simp [tangleMetric]
    have hax_mem' : ax ∈ H₂.A := by
      by_contra hnot
      have hsubZ : ax ⊆ Z := hZ ax hax hnot
      have hlt_xx := hltZ x (hsubZ hx_ax)
      rw [pointDist_eq_of_mem_atom hax hax hx_ax hx_ax] at hlt_xx
      omega
    have hax_eq : ax' = ax := atom_eq_of_mem hax' hax_mem' hx_ax' hx_ax
    have hay_eq : ay' = ax := atom_eq_of_mem hay' hax_mem' hy_ay' hy_ay
    obtain ⟨_, K₀', ins₀', _, _, hd₀'⟩ := hMetric₂
    rw [hpt₂, hax_eq, hay_eq, hd₀' ax hax_mem' ax hax_mem']
    simp [tangleMetric]
  · by_cases hlt₂ : pointDist H₁ d₁ x y < θ₂
    · have htm_lt : tangleMetric H₁ K₁ ins₁ θ₁ ax ay < θ₁ := by
        rwa [← hd₁ ax hax ay hay, ← hpt₁]
      obtain ⟨u, W, ax_K, ay_K, hax_K, hay_K, hW_lt, hW_len, hax_sub, hay_sub⟩ :=
        exists_walk_of_tangleMetric_lt hK₁.2.1 ins₁ hxy htm_lt
      rw [← hd₁ ax hax ay hay, ← hpt₁] at hW_len
      have hAtomsInW : ∀ a ∈ H₁.A, (a ∩ insWalk ins₁ K₁ W).Nonempty → a ∈ H₂.A := by
        intro a ha ⟨σ, hσa, hσW⟩
        by_contra hnot
        have hσZ : σ ∈ Z := hZ a ha hnot hσa
        obtain ⟨a_K, ha_K⟩ := exists_correspondingAtom hK₁.2.1 ha
        have ha_sub : a_K ⊆ insWalk ins₁ K₁ W :=
          (GM14.theorem_3_1_proof hS hK₁ hins₁ ha_K W hW_lt).mpr ⟨σ, hσa, hσW⟩
        have hle2 := two_mul_tangleMetric_le_of_walk hK₁.2.1 ins₁ θ₁ hax_K ha_K W hW_lt
          hax_sub ha_sub
        rw [← hd₁ ax hax a ha, ← pointDist_eq_of_mem_atom (d := d₁) hax ha hx_ax hσa] at hle2
        have hlt_σ := hltZ σ hσZ
        omega
      have hAtomsW : ∀ a ∈ H₁.A, (a ∩ (walkDrawing K₁ W).U).Nonempty → a ∈ H₂.A := by
        intro a ha ⟨σ, hσa, hσU⟩
        exact hAtomsInW a ha ⟨σ, hσa, Or.inl hσU⟩
      obtain ⟨K₂, W', hK₂, hWD, hW'_len⟩ :=
        exists_radialDrawing_with_walk hS hMetric₂.1.1 hK₁ W hAtomsW
      obtain ⟨ins₂, hins₂⟩ := exists_derivedSlope hMetric₂.1 hK₂.2.1
      let d₂_K₂ := tangleMetric H₂ K₂ ins₂ θ₂
      have hM₂_K₂ : HasTangleMetric H₂ θ₂ T₂ d₂_K₂ :=
        ⟨hMetric₂.1, K₂, ins₂, hK₂, hins₂, fun _ _ _ _ => rfl⟩
      obtain ⟨hd₂_eq_A, _, _⟩ :=
        tangleMetric_eq_of_hasTangleMetric hS hConn hMetric₂ hM₂_K₂
      have hins_eq : insWalk ins₁ K₁ W = insWalk ins₂ K₂ W' :=
        (theorem_4_1_proof H₀ H₁ H₂ K₁ K₂ θ₀ lam₁ lam₂ T₀ T₁ T₂ d₀ d₁ d₂ ins₁ ins₂
          hS hComp₁ hComp₂ hK₁ hins₁ hd₁ hK₂ hins₂ hd₂_eq_A).1 u u W W' hWD hW_lt (by omega)
      have hx_inW : (ax ∩ insWalk ins₁ K₁ W).Nonempty :=
        (GM14.theorem_3_1_proof hS hK₁ hins₁ hax_K W hW_lt).mp hax_sub
      have hy_inW : (ay ∩ insWalk ins₁ K₁ W).Nonempty :=
        (GM14.theorem_3_1_proof hS hK₁ hins₁ hay_K W hW_lt).mp hay_sub
      have hax_eq : ax' = ax :=
        atom_eq_of_mem hax' (hAtomsInW ax hax hx_inW) hx_ax' hx_ax
      have hay_eq : ay' = ay :=
        atom_eq_of_mem hay' (hAtomsInW ay hay hy_inW) hy_ay' hy_ay
      obtain ⟨ax'_K, hax'_K⟩ := exists_correspondingAtom hK₂.2.1 hax'
      obtain ⟨ay'_K, hay'_K⟩ := exists_correspondingAtom hK₂.2.1 hay'
      have hW'_lt : W'.length < 2 * θ₂ := by omega
      have hax'_sub : ax'_K ⊆ insWalk ins₂ K₂ W' :=
        (GM14.theorem_3_1_proof hS hK₂ hins₂ hax'_K W' hW'_lt).mpr (by rwa [hax_eq, ← hins_eq])
      have hay'_sub : ay'_K ⊆ insWalk ins₂ K₂ W' :=
        (GM14.theorem_3_1_proof hS hK₂ hins₂ hay'_K W' hW'_lt).mpr (by rwa [hay_eq, ← hins_eq])
      have hle2' := two_mul_tangleMetric_le_of_walk hK₂.2.1 ins₂ θ₂ hax'_K hay'_K W' hW'_lt
        hax'_sub hay'_sub
      change 2 * d₂_K₂ ax' ay' ≤ W'.length at hle2'
      rw [← hd₂_eq_A ax' hax' ay' hay', ← hpt₂] at hle2'
      omega
    · obtain ⟨_, K₀', ins₀', _, _, hd₀'⟩ := hMetric₂
      have hle_θ₂ : pointDist H₂ d₂ x y ≤ θ₂ := by
        rw [hpt₂, hd₀' ax' hax' ay' hay']
        exact tangleMetric_le_ord H₂ K₀' ins₀' θ₂ ax' ay'
      omega

theorem isPreconnected_biUnion_of_mem {S : Type w} [TopologicalSpace S]
    {ι : Type*} {p : ι → Prop} {f : ι → Set S} {x₀ : S}
    (hx₀ : ∀ i, p i → x₀ ∈ f i) (hpre : ∀ i, p i → IsPreconnected (f i)) :
    IsPreconnected (⋃ i, ⋃ (_ : p i), f i) := by
  intro U V hU hV hcov ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy
  have hx₀_mem : x₀ ∈ ⋃ k, ⋃ (_ : p k), f k := mem_iUnion₂.mpr ⟨i, hi, hx₀ i hi⟩
  rcases hcov hx₀_mem with hx₀U | hx₀V
  · obtain ⟨z, hz, hzUV⟩ := hpre j hj U V hU hV
      (fun w hw => hcov (mem_iUnion₂.mpr ⟨j, hj, hw⟩)) ⟨x₀, hx₀ j hj, hx₀U⟩ ⟨y, hyj, hyV⟩
    exact ⟨z, mem_iUnion₂.mpr ⟨j, hj, hz⟩, hzUV⟩
  · obtain ⟨z, hz, hzUV⟩ := hpre i hi U V hU hV
      (fun w hw => hcov (mem_iUnion₂.mpr ⟨i, hi, hw⟩)) ⟨x, hxi, hxU⟩ ⟨x₀, hx₀ i hi, hx₀V⟩
    exact ⟨z, mem_iUnion₂.mpr ⟨i, hi, hz⟩, hzUV⟩

/-- Every atom `a ∈ Γ.A` of a drawing `Γ` is preconnected. -/
theorem atom_isPreconnected {S : Type w} [TopologicalSpace S] {Γ : Drawing S} {a : Set S}
    (ha : a ∈ Γ.A) : IsPreconnected a := by
  rcases ha with (⟨v, _, rfl⟩ | he) | hr
  · exact isPreconnected_singleton
  · exact he.2.2.1.isConnected.isPreconnected
  · exact region_isPreconnected hr

/-- For any walk `W` of `Γ.toGraph`, `(walkDrawing Γ W).U` is preconnected. -/
theorem isPreconnected_walkDrawing_U {S : Type w} [TopologicalSpace S] [T1Space S]
    (Γ : Drawing S) {u v : S} (W : GraphWalk Γ.toGraph u v) :
    IsPreconnected (walkDrawing Γ W).U := by
  induction W with
  | @nil a ha =>
    have hEq : (walkDrawing Γ (.nil ha)).U = {a} := by
      rw [Drawing.U_eq, walkDrawing_V, walkDrawing_E]
      ext x
      simp [GraphWalk.support_nil]
    rw [hEq]
    exact isPreconnected_singleton
  | @cons a w b e hlink r ih =>
    have hEq : (walkDrawing Γ (.cons hlink r)).U = closure e ∪ (walkDrawing Γ r).U := by
      rw [Drawing.U_eq, Drawing.U_eq, walkDrawing_V, walkDrawing_E, walkDrawing_V, walkDrawing_E]
      ext x
      simp only [GraphWalk.support_cons, List.mem_cons, GraphWalk.edges_cons, mem_union,
        mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · rintro ((rfl | hxr) | ⟨f, rfl | hfr, hxf⟩)
        · left
          have : x ∈ closure e ∩ Γ.V := by rw [hlink.2.2.2]; simp
          exact this.1
        · exact Or.inr (Or.inl hxr)
        · exact Or.inl hxf
        · exact Or.inr (Or.inr ⟨f, hfr, hxf⟩)
      · rintro (hxe | (hxr | ⟨f, hfr, hxf⟩))
        · exact Or.inr ⟨e, Or.inl rfl, hxe⟩
        · exact Or.inl (Or.inr hxr)
        · exact Or.inr ⟨f, Or.inr hfr, hxf⟩
    rw [hEq]
    have he_pre : IsPreconnected (closure e) := hlink.1.2.2.1.isConnected.isPreconnected.closure
    have hw_e : w ∈ closure e := by
      have : w ∈ closure e ∩ Γ.V := by rw [hlink.2.2.2]; simp
      exact this.1
    have hw_r : w ∈ (walkDrawing Γ r).U :=
      (walkDrawing Γ r).V_subset_U (by rw [walkDrawing_V]; exact r.start_mem_support)
    exact he_pre.union' ⟨w, hw_e, hw_r⟩ ih

/-- For a derived slope `ins` of `(H, K, θ, T)` and a closed walk `W` of `K` with
`W.length < 2 * θ`, `insWalk ins K W` is closed and preconnected. -/
theorem isClosed_and_isPreconnected_insWalk {S : Type w} [TopologicalSpace S] [T2Space S]
    {H K : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {ins : Drawing S → Set S}
    (hins : IsDerivedSlope (PaintingOrDrawing.drawing H) K θ T ins)
    {u : S} (W : GraphWalk K.toGraph u u) (hW_lt : W.length < 2 * θ) :
    IsClosed (insWalk ins K W) ∧ IsPreconnected (insWalk ins K W) := by
  let D := walkDrawing K W
  have hDK : D.IsSubdrawing K := GM11.walkDrawing_isSubdrawing K W
  have hfinC : {C : Drawing S | C.IsCircuit ∧ C.IsSubdrawing D}.Finite := by
    refine Set.Finite.of_finite_image (f := fun C : Drawing S => (C.V, C.E)) ?_ ?_
    · refine (D.finite_V.finite_subsets.prod D.finite_edges.finite_subsets).subset ?_
      rintro _ ⟨C, ⟨-, hs'⟩, rfl⟩
      exact ⟨hs'.1, hs'.2⟩
    · intro C _ C' _ h
      exact Drawing.ext_of_V_E (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hClen : ∀ C : Drawing S, C.IsSubdrawing D → C.length < 2 * θ := by
    intro C hCs
    have hsub : C.E ⊆ {e | e ∈ W.edges} := by
      have := hCs.2
      rwa [GM11.walkDrawing_E] at this
    have hle : C.length ≤ W.length :=
      calc C.E.ncard ≤ ({e | e ∈ W.edges} : Set (Set S)).ncard :=
            Set.ncard_le_ncard hsub (List.finite_toSet _)
        _ ≤ W.edges.length := by
            rw [show ({e | e ∈ W.edges} : Set (Set S)) = ↑W.edges.toFinset by ext; simp,
              Set.ncard_coe_finset]
            exact List.toFinset_card_le _
        _ = W.length := rfl
    exact lt_of_le_of_lt hle hW_lt
  have hcl : IsClosed (insWalk ins K W) := by
    refine D.isClosed_U.union (hfinC.isClosed_biUnion fun C ⟨hC, hCs⟩ => ?_)
    exact (hins C hC (hCs.trans hDK) (hClen C hCs)).1.isClosed
  refine ⟨hcl, ?_⟩
  have hDU_pre : IsPreconnected D.U := isPreconnected_walkDrawing_U K W
  have huD : u ∈ D.U := D.V_subset_U (by rw [walkDrawing_V]; exact W.start_mem_support)
  have hEq : insWalk ins K W =
      D.U ∪ ⋃ C ∈ {C : Drawing S | C.IsCircuit ∧ C.IsSubdrawing D}, (D.U ∪ ins C) := by
    ext x
    simp only [insWalk, insOf, mem_union, mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro (hx | ⟨C, hC, hxC⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨C, hC, Or.inr hxC⟩
    · rintro (hx | ⟨C, hC, hx | hxC⟩)
      · exact Or.inl hx
      · exact Or.inl hx
      · exact Or.inr ⟨C, hC, hxC⟩
  rw [hEq]
  by_cases hC_ne : {C : Drawing S | C.IsCircuit ∧ C.IsSubdrawing D}.Nonempty
  · obtain ⟨C₀, hC₀⟩ := hC_ne
    refine hDU_pre.union' ⟨u, huD, mem_iUnion₂.mpr ⟨C₀, hC₀, Or.inl huD⟩⟩ ?_
    refine isPreconnected_biUnion_of_mem (x₀ := u) ?_ ?_
    · intro C _
      exact Or.inl huD
    · intro C ⟨hC, hCs⟩
      obtain ⟨hDisc, hbd, _⟩ := hins C hC (hCs.trans hDK) (hClen C hCs)
      obtain ⟨e, heC⟩ := GM11.IsCircuit.E_nonempty hC
      obtain ⟨y, hye⟩ := (hCs.trans hDK).2 heC |>.1
      have hyCU : y ∈ C.U := (heC.2.1 hye).1
      have hyDU : y ∈ D.U := hCs.U_subset hyCU
      have hy_ins : y ∈ ins C := by
        have : y ∈ subBd (ins C) := hbd ▸ hyCU
        exact hDisc.isClosed.closure_subset_iff.mpr Subset.rfl this.1
      exact hDU_pre.union' ⟨y, hyDU, hy_ins⟩
        (IsClosedDisc.isPathConnected hDisc).isConnected.isPreconnected
  · have hEmp : (⋃ C ∈ {C : Drawing S | C.IsCircuit ∧ C.IsSubdrawing D}, (D.U ∪ ins C)) = ∅ := by
      simp [Set.not_nonempty_iff_eq_empty.mp hC_ne]
    rw [hEmp, union_empty]
    exact hDU_pre

/-- If `e ∈ H.E`, `v ∈ H.V ∩ closure e`, `z ∈ H.A`, and `z ≠ e`, then `d z {v} ≤ d z e`. -/
theorem dist_vertex_le_dist_edge_of_ne {S : Type w} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (_hS : IsClosedSurface S) (hMetric : HasTangleMetric H θ T d)
    {z e : Set S} {v : S} (hz : z ∈ H.A) (he : e ∈ H.E) (hv : v ∈ H.V) (hve : v ∈ closure e)
    (hne : z ≠ e) :
    d z {v} ≤ d z e := by
  obtain ⟨_, K, ins, hK, hins, hd⟩ := hMetric
  have heA : e ∈ H.A := Or.inl (Or.inr he)
  have hvA : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hv, rfl⟩)
  rw [hd z hz {v} hvA, hd z hz e heA]
  by_cases hlt : tangleMetric H K ins θ z e < θ
  · obtain ⟨u, W, z', e', hz', he', hW_lt, hW_len, hz_sub, he_sub⟩ :=
      exists_walk_of_tangleMetric_lt hK.2.1 ins hne hlt
    obtain ⟨hcl, _⟩ := isClosed_and_isPreconnected_insWalk hins W hW_lt
    have hv_cor : IsCorrespondingAtom H K {v} {v} :=
      ⟨hvA, Or.inl (Or.inl ⟨v, hK.2.1.2.1 hv, rfl⟩), Or.inl ⟨v, hv, rfl, rfl⟩⟩
    have he_sub_W : e ⊆ insWalk ins K W := by
      rcases he'.2.2 with ⟨w, _, hEq, _⟩ | ⟨_, _, hsub⟩ | ⟨hr, _, _, _⟩
      · exfalso
        have hve_mem : v ∈ e := by
          rw [hEq] at hve ⊢
          rwa [isClosed_singleton.closure_eq] at hve
        exact (he.2.1 hve_mem).2 hv
      · exact hsub.trans he_sub
      · exfalso
        obtain ⟨y, hye⟩ := he.1
        exact region_subset hr hye (he.2.1 hye).1
    have hv_sub : ({v} : Set S) ⊆ insWalk ins K W :=
      singleton_subset_iff.mpr (hcl.closure_subset_iff.mpr he_sub_W hve)
    have hle2 := two_mul_tangleMetric_le_of_walk hK.2.1 ins θ hz' hv_cor W hW_lt hz_sub hv_sub
    omega
  · have := tangleMetric_le_ord H K ins θ z {v}
    omega

/-- If `e ∈ H.E`, `v ∈ H.V ∩ closure e`, `z ∈ H.A`, `2 ≤ lam`, and `d z e ≤ lam`, then
`d z {v} ≤ lam`. -/
theorem dist_vertex_le_of_dist_edge_le
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {θ lam : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S) (hMetric : HasTangleMetric H θ T d)
    {z e : Set S} {v : S} (hz : z ∈ H.A) (he : e ∈ H.E) (hv : v ∈ H.V) (hve : v ∈ closure e)
    (hlam : 2 ≤ lam) (hle : d z e ≤ lam) :
    d z {v} ≤ lam := by
  by_cases hze : z = e
  · subst hze
    obtain ⟨_, _, _, hd_symm, _, _, hd_inc_e⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
    have h1 : d {v} z ≤ 2 := hd_inc_e v hv z he hve
    rw [hd_symm z (Or.inl (Or.inr he)) {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩))]
    omega
  · exact (dist_vertex_le_dist_edge_of_ne hS hMetric hz he hv hve hze).trans hle

/-- The union of all atoms `a ∈ H.A` with `d z a ≤ lam` (Graph Minors XV, proof of `(5.2)`,
page 130: `Z₁` and `Z₂`). -/
def atomZone {S : Type w} [TopologicalSpace S]
    (H : Drawing S) (d : Set S → Set S → ℕ) (z : Set S) (lam : ℕ) : Set S :=
  {σ : S | ∃ a ∈ H.A, d z a ≤ lam ∧ σ ∈ a}

theorem mem_atomZone_iff_of_mem_atom {S : Type w} [TopologicalSpace S]
    {H : Drawing S} {d : Set S → Set S → ℕ} {z a : Set S} {lam : ℕ} {σ : S}
    (ha : a ∈ H.A) (hσ : σ ∈ a) :
    σ ∈ atomZone H d z lam ↔ d z a ≤ lam := by
  refine ⟨fun ⟨b, hb, hle, hσb⟩ => ?_, fun hle => ⟨a, ha, hle, hσ⟩⟩
  rwa [← atom_eq_of_mem ha hb hσ hσb] at hle

theorem atom_subset_or_disjoint_atomZone {S : Type w} [TopologicalSpace S]
    {H H' : Drawing S} {d : Set S → Set S → ℕ} {z : Set S} {lam : ℕ}
    (hAtoms : ∀ a ∈ H.A, lam < d z a → a ∈ H'.A) :
    (∀ a ∈ H.A, (d z a ≤ lam ∧ a ⊆ atomZone H d z lam) ∨
      (lam < d z a ∧ Disjoint a (atomZone H d z lam) ∧ a ∈ H'.A)) ∧
    (∀ a' ∈ H'.A, a' ⊆ atomZone H d z lam ∨
      (Disjoint a' (atomZone H d z lam) ∧ a' ∈ H.A ∧ lam < d z a')) := by
  refine ⟨fun a ha => ?_, fun a' ha' => ?_⟩
  · by_cases hle : d z a ≤ lam
    · exact Or.inl ⟨hle, fun σ hσ => ⟨a, ha, hle, hσ⟩⟩
    · have hlt : lam < d z a := Nat.lt_of_not_le hle
      refine Or.inr ⟨hlt, Set.disjoint_left.mpr fun σ hσ hZ => ?_, hAtoms a ha hlt⟩
      exact hle ((mem_atomZone_iff_of_mem_atom ha hσ).mp hZ)
  · by_cases hsub : a' ⊆ atomZone H d z lam
    · exact Or.inl hsub
    · obtain ⟨σ, hσa', hσnot⟩ := Set.not_subset.mp hsub
      obtain ⟨a, ha, hσa⟩ := exists_atom_of_point H σ
      have hlt : lam < d z a := by
        by_contra hnot
        exact hσnot ⟨a, ha, Nat.le_of_not_lt hnot, hσa⟩
      have haH' : a ∈ H'.A := hAtoms a ha hlt
      have heq : a' = a := atom_eq_of_mem ha' haH' hσa' hσa
      subst heq
      refine Or.inr ⟨Set.disjoint_left.mpr fun x hx hZ => ?_, ha, hlt⟩
      exact Nat.not_le.mpr hlt ((mem_atomZone_iff_of_mem_atom ha hx).mp hZ)

/-- The set `H.A` of atoms of a drawing `H` on a connected closed surface `S` is finite. -/
theorem finite_A {S : Type w} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) (H : Drawing S) : H.A.Finite :=
  ((H.finite_V.image _).union H.finite_edges).union (GM11.finite_R hS H)

/-- Every point `y ∈ closure (atomZone H d z lam)` lies in an atom `a_y ∈ H.A` with
`d z a_y ≤ lam + 3` and within distance `≤ 3` of some point `σ ∈ atomZone H d z lam`. -/
theorem closure_atomZone_props
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {θ lam : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {z : Set S}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (hMetric : HasTangleMetric H θ T d) (hz : z ∈ H.A) :
    ∀ y ∈ closure (atomZone H d z lam),
      (∃ σ ∈ atomZone H d z lam, pointDist H d σ y ≤ 3) ∧
      ∀ a_y ∈ H.A, y ∈ a_y → d z a_y ≤ lam + 3 := by
  obtain ⟨_, _, _, hd_symm, hd_tri, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  have hd_inc := atom_closure_dist_le_three hS hMetric
  have hfin : {a ∈ H.A | d z a ≤ lam}.Finite := (finite_A hS H).subset fun _ h => h.1
  have hEq : atomZone H d z lam = ⋃ a ∈ {a ∈ H.A | d z a ≤ lam}, a := by
    ext x
    simp [atomZone, and_assoc]
  intro y hy
  rw [hEq, hfin.closure_biUnion] at hy
  obtain ⟨a, ⟨ha, hle⟩, hya⟩ := mem_iUnion₂.mp hy
  obtain ⟨σ, hσa⟩ := atom_nonempty ha
  obtain ⟨a_y, ha_y, hy_ay⟩ := exists_atom_of_point H y
  have hinc : d a_y a ≤ 3 := hd_inc a_y ha_y a ha ⟨y, hy_ay, hya⟩
  have hsym : d a a_y = d a_y a := hd_symm a ha a_y ha_y
  refine ⟨⟨σ, ⟨a, ha, hle, hσa⟩, ?_⟩, fun b hb hyb => ?_⟩
  · rw [pointDist_eq_of_mem_atom ha ha_y hσa hy_ay]
    omega
  · rw [atom_eq_of_mem hb ha_y hyb hy_ay]
    have htri := hd_tri z hz a ha a_y ha_y
    omega

end PaperLib.GraphMinor.GM15
end
