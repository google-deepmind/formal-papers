/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.Hofmeister
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron

/-!
# Merris Vertex Bound and Feng–Yu (2009) Equality Characterization

This module defines Merris's vertex average 2-degree bound `SimpleGraph.merrisVertexBound`, computes
the signless Laplacian spectral radius `q(G) = d₁ + d₂` of arbitrary finite semi-regular bipartite
graphs, and establishes the Feng–Yu (2009) equality characterization: for a connected finite simple
graph `G` on a nontrivial vertex type, `q(G) = sup' u, G.merrisVertexBound u` holds if and only
if `G` is regular or semi-regular bipartite.

## Main declarations

- **Merris vertex bound & semi-regular bipartite signless radius (`SimpleGraph`)**:
  `SimpleGraph.merrisVertexBound`, `SimpleGraph.merrisVertexBound_def`,
  `SimpleGraph.merrisVertexBound_apply`, `SimpleGraph.Iso.merrisVertexBound_eq`,
  `SimpleGraph.IsRegularOfDegree.merrisVertexBound_eq`,
  `SimpleGraph.IsSemiRegularBipartiteWith.merrisVertexBound_eq`,
  `SimpleGraph.IsSemiRegularBipartiteWith.signlessLapSpectralRadius_eq`.
- **Feng–Yu characterization (`SimpleGraph`)**:
  `SimpleGraph.Connected.signlessLapSpectralRadius_le_sup'_merris`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_eq_sup'_merris_iff`.
- **Concrete `[Nontrivial]` and strict-inequality witnesses (`SimpleGraph`)**:
  `SimpleGraph.completeGraph_fin_three_signlessLapSpectralRadius_eq_sup'_merris`,
  `SimpleGraph.signlessLapSpectralRadius_pathGraph_three`,
  `SimpleGraph.pathGraph_three_signlessLapSpectralRadius_eq_sup'_merris`,
  `SimpleGraph.starPlusEdgeGraph_four_signlessLapSpectralRadius_lt_sup'_merris`.

## References

* Zhe Wei, Zhenzhen Lou, Changxiang He, *Signless Laplacian spectral conditions: Forbidden
  $4$-cycle and star embeddings*, arXiv:2601.17726 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

namespace SimpleGraph

/-! ### 1. Merris Vertex Bound and Semi-Regular Bipartite Signless Radius -/

section MerrisVertexBound

variable {V : Type*} [Fintype V]

/-- **Merris's vertex average 2-degree bound**: at a vertex `u` of a finite simple graph `G`,
`G.degree u + (∑ v ∈ G.neighborFinset u, G.degree v) / G.degree u`. -/
noncomputable def merrisVertexBound (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℝ :=
  (G.degree u : ℝ) + (∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) / (G.degree u : ℝ)

/-- Definitional unfolding of `SimpleGraph.merrisVertexBound`. -/
theorem merrisVertexBound_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.merrisVertexBound = fun u : V ↦
      (G.degree u : ℝ) + (∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) / (G.degree u : ℝ) := by
  unfold merrisVertexBound; rfl

/-- Evaluation formula for `SimpleGraph.merrisVertexBound`. -/
@[simp, grind =]
theorem merrisVertexBound_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.merrisVertexBound u =
      (G.degree u : ℝ) + (∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) / (G.degree u : ℝ) := by
  unfold merrisVertexBound; rfl

/-- Graph isomorphisms preserve `SimpleGraph.merrisVertexBound`. -/
theorem Iso.merrisVertexBound_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (u : V) :
    G.merrisVertexBound u = H.merrisVertexBound (e u) := by
  have hsum :
      ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) = ∑ w ∈ H.neighborFinset (e u), (H.degree w : ℝ) :=
    Finset.sum_bij (fun v _ ↦ e v)
      (fun v hv ↦ (H.mem_neighborFinset (e u) (e v)).mpr
        (e.map_adj_iff.mpr ((G.mem_neighborFinset u v).mp hv)))
      (fun _ _ _ _ h ↦ e.injective h)
      (fun w hw ↦ ⟨e.symm w, (G.mem_neighborFinset u (e.symm w)).mpr
        (by simpa [e.apply_symm_apply] using
          e.symm.map_adj_iff.mpr ((H.mem_neighborFinset (e u) w).mp hw)), e.apply_symm_apply w⟩)
      (fun v _ ↦ congrArg Nat.cast (e.degree_eq v).symm)
  rw [merrisVertexBound_apply, merrisVertexBound_apply, ← e.degree_eq u, hsum]

/-- For a `d`-regular finite simple graph with `1 ≤ d`, `G.merrisVertexBound u = 2 * d` at every
vertex `u`. -/
theorem IsRegularOfDegree.merrisVertexBound_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (u : V) :
    G.merrisVertexBound u = 2 * (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hsum : ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) = (d : ℝ) * (d : ℝ) := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [hd.degree_eq v], Finset.sum_const,
      card_neighborFinset_eq_degree, hd.degree_eq u, nsmul_eq_mul]
  rw [merrisVertexBound_apply, hd.degree_eq u, hsum, mul_div_cancel_right₀ _ hd_pos.ne', two_mul]

private lemma merrisVertexBound_eq_of_memA {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Set V} {d₁ d₂ : ℕ} (h : G.IsSemiRegularBipartiteWith A B d₁ d₂)
    (hd₁ : 1 ≤ d₁) {u : V} (huA : u ∈ A) :
    G.merrisVertexBound u = (d₁ : ℝ) + (d₂ : ℝ) := by
  rcases h with ⟨_, _, hdisj, _, hadj, hdegA, hdegB⟩
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd₁
  have hdeg : ∀ v ∈ G.neighborFinset u, G.degree v = d₂ := fun v hv ↦
    hdegB v <| (hadj u v ((G.mem_neighborFinset u v).mp hv)).elim And.right
      fun ⟨huB, _⟩ ↦ absurd huB (Set.disjoint_left.mp hdisj huA)
  have hsum : ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hdeg v hv], Finset.sum_const,
      card_neighborFinset_eq_degree, hdegA u huA, nsmul_eq_mul]
  rw [merrisVertexBound_apply, hdegA u huA, hsum, mul_div_cancel_left₀ _ hd₁_pos.ne']

/-- In a finite semi-regular bipartite graph with part degrees `(d₁, d₂)` (`1 ≤ d₁`, `1 ≤ d₂`),
`G.merrisVertexBound u = d₁ + d₂` at every vertex `u`. -/
theorem IsSemiRegularBipartiteWith.merrisVertexBound_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Set V} {d₁ d₂ : ℕ} (h : G.IsSemiRegularBipartiteWith A B d₁ d₂)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (u : V) :
    G.merrisVertexBound u = (d₁ : ℝ) + (d₂ : ℝ) := by
  have hmem : u ∈ A ∨ u ∈ B := by rw [← Set.mem_union, h.2.2.2.1]; trivial
  rcases hmem with huA | huB
  · exact merrisVertexBound_eq_of_memA h hd₁ huA
  · exact (merrisVertexBound_eq_of_memA h.symm hd₂ huB).trans (add_comm _ _)

/-- In a finite semi-regular bipartite graph with part degrees `(d₁, d₂)` (no connectivity
assumed), `G.signlessLapSpectralRadius = d₁ + d₂`. -/
theorem IsSemiRegularBipartiteWith.signlessLapSpectralRadius_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Set V} {d₁ d₂ : ℕ}
    (h : G.IsSemiRegularBipartiteWith A B d₁ d₂) :
    G.signlessLapSpectralRadius = (d₁ : ℝ) + (d₂ : ℝ) := by
  classical
  have hbal := h.card_mul_degree_eq
  rcases h with ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hdisj, hunion, hadj, hdegA, hdegB⟩
  have : Nonempty V := ⟨a₀⟩
  have hmem : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by rw [← Set.mem_union, hunion]; trivial
  by_cases hd₁ : d₁ = 0
  · have hd₂ : d₂ = 0 := by
      have hBpos : 0 < #(Finset.univ.filter (· ∈ B)) :=
        Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩⟩
      rw [hd₁, mul_zero] at hbal; exact (Nat.mul_eq_zero.mp hbal.symm).resolve_left hBpos.ne'
    have hbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]; intro huv
      have hpos : 0 < G.degree u := G.card_neighborFinset_eq_degree u ▸
        Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      rcases hmem u with huA | huB
      · rw [hdegA u huA, hd₁] at hpos; exact Nat.lt_irrefl 0 hpos
      · rw [hdegB u huB, hd₂] at hpos; exact Nat.lt_irrefl 0 hpos
    subst hbot; rw [signlessLapSpectralRadius_bot, hd₁, hd₂, Nat.cast_zero, add_zero]
  · have hd₂ : d₂ ≠ 0 := fun hd₂ ↦ by
      have hApos : 0 < #(Finset.univ.filter (· ∈ A)) :=
        Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
      rw [hd₂, mul_zero] at hbal; exact hd₁ ((Nat.mul_eq_zero.mp hbal).resolve_left hApos.ne')
    have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd₁)
    have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd₂)
    let w : V → ℝ := fun v ↦ if v ∈ A then (d₁ : ℝ) else (d₂ : ℝ)
    have hw_pos : ∀ v, 0 < w v := fun v ↦ by dsimp only [w]; split_ifs <;> assumption
    have hQw : G.signlessLapMatrix ℝ *ᵥ w = ((d₁ : ℝ) + (d₂ : ℝ)) • w := by
      ext v; rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hvA : v ∈ A
      · have hnbr : ∀ u ∈ G.neighborFinset v, w u = (d₂ : ℝ) := fun u hu ↦ by
          have huB : u ∈ B := (hadj v u ((G.mem_neighborFinset v u).mp hu)).elim And.right
            fun ⟨hvB, _⟩ ↦ absurd hvB (Set.disjoint_left.mp hdisj hvA)
          simp [w, Set.disjoint_right.mp hdisj huB]
        rw [Finset.sum_congr rfl fun u hu ↦ by rw [hnbr u hu], Finset.sum_const,
          card_neighborFinset_eq_degree, hdegA v hvA, nsmul_eq_mul]
        simp only [w, hvA, ↓reduceIte]; ring
      · have hvB : v ∈ B := (hmem v).resolve_left hvA
        have hnbr : ∀ u ∈ G.neighborFinset v, w u = (d₁ : ℝ) := fun u hu ↦ by
          have huA : u ∈ A := (hadj v u ((G.mem_neighborFinset v u).mp hu)).elim
            (fun ⟨hvA', _⟩ ↦ absurd hvA' hvA) And.right
          simp [w, huA]
        rw [Finset.sum_congr rfl fun u hu ↦ by rw [hnbr u hu], Finset.sum_const,
          card_neighborFinset_eq_degree, hdegB v hvB, nsmul_eq_mul]
        simp only [w, hvA, ↓reduceIte]; ring
    rw [G.signlessLapSpectralRadius_def]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      G.signlessLapMatrix_apply_nonneg hw_pos hQw

end MerrisVertexBound

/-! ### 2. Feng–Yu (2009) Equality Characterization -/

section FengYu

variable {V : Type*} [Fintype V]

private lemma connected_degree_pos_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (u : V) : 0 < G.degree u := by
  obtain ⟨v, huv⟩ := exists_ne u; obtain ⟨w⟩ := hG u v
  cases w with
  | nil => exact absurd rfl huv.symm
  | @cons _ b _ hab _ =>
    exact G.card_neighborFinset_eq_degree u ▸
      Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset u b).mpr hab⟩

private lemma connected_edgeFinset_nonempty_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) : G.edgeFinset.Nonempty := by
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨b, hb⟩ := Finset.card_pos.mp
    ((G.card_neighborFinset_eq_degree u).symm ▸ connected_degree_pos_of_nontrivial hG u)
  exact ⟨s(u, b), G.mem_edgeFinset.mpr ((G.mem_neighborFinset u b).mp hb)⟩

/-- **Merris's supremum bound**: for every connected finite simple graph `G` on a nontrivial vertex
type, `G.signlessLapSpectralRadius ≤ Finset.univ.sup' Finset.univ_nonempty G.merrisVertexBound`.
-/
theorem Connected.signlessLapSpectralRadius_le_sup'_merris [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius ≤ Finset.univ.sup' Finset.univ_nonempty G.merrisVertexBound := by
  obtain ⟨v, _, hv⟩ := G.exists_pos_degree_signlessLapSpectralRadius_le_degree_add_avg
    (connected_edgeFinset_nonempty_of_nontrivial hG)
  exact hv.trans (Finset.le_sup' G.merrisVertexBound (Finset.mem_univ v))

omit [Fintype V] in
private lemma walk_mem_of_adj_closed {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u v : V, G.Adj u v → u ∈ S → v ∈ S) :
    ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S
  | _, _, .nil, ha => ha
  | _, _, .cons hab p, ha => walk_mem_of_adj_closed hclosed p (hclosed _ _ hab ha)

/-- **Feng–Yu (2009) equality characterization of Merris's bound**: for a connected finite simple
graph `G` on a nontrivial vertex type,
`G.signlessLapSpectralRadius = Finset.univ.sup' Finset.univ_nonempty G.merrisVertexBound` holds if
and only if `G` is regular or semi-regular bipartite. -/
theorem Connected.signlessLapSpectralRadius_eq_sup'_merris_iff [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius = Finset.univ.sup' Finset.univ_nonempty G.merrisVertexBound ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite := by
  classical
  constructor
  · intro heq
    have hdeg_pos : ∀ u : V, 0 < G.degree u := connected_degree_pos_of_nontrivial hG
    obtain ⟨x, hx_pos, _, hx_eig⟩ := hG.exists_pos_unit_eigenvector_signlessLapSpectralRadius
    let y : V → ℝ := fun u ↦ x u / (G.degree u : ℝ)
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
    let m : ℝ := y u₀
    have hy_le : ∀ u : V, y u ≤ m := fun u ↦ hu₀ u (Finset.mem_univ u)
    have hx_le : ∀ u : V, x u ≤ (G.degree u : ℝ) * m := fun u ↦ by
      have hyu : x u / (G.degree u : ℝ) ≤ m := hy_le u
      exact mul_comm m _ ▸ (div_le_iff₀ (Nat.cast_pos.mpr (hdeg_pos u))).mp hyu
    have hstep : ∀ u : V, y u = m →
        G.merrisVertexBound u = G.signlessLapSpectralRadius ∧
          ∀ v : V, G.Adj u v → y v = m := fun u hu ↦ by
      have hdu_pos : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (hdeg_pos u)
      have hu' : x u / (G.degree u : ℝ) = m := hu
      have hxu_eq : x u = (G.degree u : ℝ) * m :=
        ((div_eq_iff hdu_pos.ne').mp hu').trans (mul_comm _ _)
      have hrow := congrFun hx_eig u
      rw [signlessLapMatrix_mulVec_apply, Finset.sum_add_distrib, Finset.sum_const,
        card_neighborFinset_eq_degree, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul] at hrow
      have hsum_le := Finset.sum_le_sum (s := G.neighborFinset u) fun v _ ↦ hx_le v
      have hmul_eq :
          G.merrisVertexBound u * x u =
            (G.degree u : ℝ) * x u + ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) * m := by
        rw [merrisVertexBound_apply, add_mul]; congr 1
        rw [hxu_eq, ← mul_assoc, div_mul_cancel₀ _ hdu_pos.ne', Finset.sum_mul]
      have hqx_le : G.signlessLapSpectralRadius * x u ≤ G.merrisVertexBound u * x u := by
        linarith
      have hmer_le : G.merrisVertexBound u ≤ G.signlessLapSpectralRadius :=
        heq ▸ Finset.le_sup' G.merrisVertexBound (Finset.mem_univ u)
      have hmer_eq : G.merrisVertexBound u = G.signlessLapSpectralRadius :=
        le_antisymm hmer_le (le_of_mul_le_mul_right hqx_le (hx_pos u))
      have hsum_eq : ∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) * m - x v) = 0 := by
        rw [Finset.sum_sub_distrib]; rw [hmer_eq] at hmul_eq; linarith
      have hdiff_zero := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        sub_nonneg.mpr (hx_le v)).mp hsum_eq
      refine ⟨hmer_eq, fun v huv ↦ ?_⟩
      have hv_eq : x v = (G.degree v : ℝ) * m := by
        linarith [hdiff_zero v ((G.mem_neighborFinset u v).mpr huv)]
      change x v / (G.degree v : ℝ) = m
      rw [hv_eq, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (hdeg_pos v)).ne']
    have hy_const : ∀ u : V, y u = m := fun u ↦ walk_mem_of_adj_closed (S := {w : V | y w = m})
      (fun a b hab ha ↦ (hstep a ha).2 b hab) (hG u₀ u).some rfl
    have hmer_all : ∀ u : V, G.merrisVertexBound u = G.signlessLapSpectralRadius := fun u ↦
      (hstep u (hy_const u)).1
    obtain ⟨u₁, _, hu₁⟩ :=
      Finset.exists_min_image Finset.univ (fun v ↦ G.degree v) Finset.univ_nonempty
    obtain ⟨u₂, _, hu₂⟩ :=
      Finset.exists_max_image Finset.univ (fun v ↦ G.degree v) Finset.univ_nonempty
    set d₁ : ℕ := G.degree u₁
    set d₂ : ℕ := G.degree u₂
    have hmin_le : ∀ v : V, d₁ ≤ G.degree v := fun v ↦ hu₁ v (Finset.mem_univ v)
    have hle_max : ∀ v : V, G.degree v ≤ d₂ := fun v ↦ hu₂ v (Finset.mem_univ v)
    have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr (hdeg_pos u₁)
    have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr (hdeg_pos u₂)
    have hq_le : G.signlessLapSpectralRadius ≤ (d₁ : ℝ) + (d₂ : ℝ) := by
      have hmer1 := hmer_all u₁; rw [merrisVertexBound_apply] at hmer1
      have hsum1 : ∑ v ∈ G.neighborFinset u₁, (G.degree v : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) :=
        (Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (hle_max v)).trans_eq <| by
          rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      calc G.signlessLapSpectralRadius
          = (d₁ : ℝ) + (∑ v ∈ G.neighborFinset u₁, (G.degree v : ℝ)) / (d₁ : ℝ) := hmer1.symm
        _ ≤ (d₁ : ℝ) + ((d₁ : ℝ) * (d₂ : ℝ)) / (d₁ : ℝ) :=
              add_le_add le_rfl (div_le_div_of_nonneg_right hsum1 hd₁_pos.le)
        _ = (d₁ : ℝ) + (d₂ : ℝ) := by rw [mul_div_cancel_left₀ _ hd₁_pos.ne']
    have hle_q : (d₁ : ℝ) + (d₂ : ℝ) ≤ G.signlessLapSpectralRadius := by
      have hmer2 := hmer_all u₂; rw [merrisVertexBound_apply] at hmer2
      have hsum2 : (d₂ : ℝ) * (d₁ : ℝ) ≤ ∑ v ∈ G.neighborFinset u₂, (G.degree v : ℝ) :=
        (by rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] :
          (d₂ : ℝ) * (d₁ : ℝ) = ∑ _ ∈ G.neighborFinset u₂, (d₁ : ℝ)).trans_le
          (Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (hmin_le v))
      calc (d₁ : ℝ) + (d₂ : ℝ)
          = (d₂ : ℝ) + ((d₂ : ℝ) * (d₁ : ℝ)) / (d₂ : ℝ) := by
              rw [mul_div_cancel_left₀ _ hd₂_pos.ne', add_comm]
        _ ≤ (d₂ : ℝ) + (∑ v ∈ G.neighborFinset u₂, (G.degree v : ℝ)) / (d₂ : ℝ) :=
              add_le_add le_rfl (div_le_div_of_nonneg_right hsum2 hd₂_pos.le)
        _ = G.signlessLapSpectralRadius := hmer2
    have hq_eq : G.signlessLapSpectralRadius = (d₁ : ℝ) + (d₂ : ℝ) := le_antisymm hq_le hle_q
    rcases eq_or_lt_of_le (hmin_le u₂) with hd_eq | hd_lt
    · exact Or.inl ⟨d₁, fun v ↦ le_antisymm ((hle_max v).trans hd_eq.symm.le) (hmin_le v)⟩
    · right
      let A : Set V := {v | G.degree v = d₁}
      let B : Set V := {v | G.degree v = d₂}
      have hAB_adj : ∀ u v : V, G.Adj u v → (u ∈ A → v ∈ B) ∧ (u ∈ B → v ∈ A) := by
        intro u v huv
        have hv_mem := (G.mem_neighborFinset u v).mpr huv
        refine ⟨fun huA ↦ ?_, fun huB ↦ ?_⟩
        · have hmer := hmer_all u
          rw [merrisVertexBound_apply, huA, hq_eq, add_left_cancel_iff,
            div_eq_iff hd₁_pos.ne'] at hmer
          have hsum_eq : ∑ w ∈ G.neighborFinset u, ((d₂ : ℝ) - (G.degree w : ℝ)) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree, huA,
              nsmul_eq_mul, mul_comm (d₁ : ℝ) (d₂ : ℝ), hmer, sub_self]
          exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
              sub_nonneg.mpr (Nat.cast_le.mpr (hle_max w))).mp hsum_eq v hv_mem)).symm
        · have hmer := hmer_all u
          rw [merrisVertexBound_apply, huB, hq_eq, add_comm (d₁ : ℝ) (d₂ : ℝ),
            add_left_cancel_iff, div_eq_iff hd₂_pos.ne'] at hmer
          have hsum_eq : ∑ w ∈ G.neighborFinset u, ((G.degree w : ℝ) - (d₁ : ℝ)) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree, huB,
              nsmul_eq_mul, mul_comm (d₂ : ℝ) (d₁ : ℝ), hmer, sub_self]
          exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
              sub_nonneg.mpr (Nat.cast_le.mpr (hmin_le w))).mp hsum_eq v hv_mem))
      have hcover : A ∪ B = Set.univ := Set.ext fun v ↦ ⟨fun _ ↦ Set.mem_univ v, fun _ ↦
        walk_mem_of_adj_closed (S := A ∪ B) (fun a b hab ha ↦
          ha.elim (fun haA ↦ Or.inr ((hAB_adj a b hab).1 haA))
            (fun haB ↦ Or.inl ((hAB_adj a b hab).2 haB))) (hG u₁ v).some (Or.inl rfl)⟩
      have hdisj : Disjoint A B := Set.disjoint_left.mpr fun v hvA hvB ↦ by
        have h1 : G.degree v = d₁ := hvA; have h2 : G.degree v = d₂ := hvB; omega
      refine ⟨A, B, d₁, d₂, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩, hdisj, hcover, fun u v huv ↦ ?_,
        fun _ hv ↦ hv, fun _ hv ↦ hv⟩
      exact (by rw [hcover]; trivial : u ∈ A ∪ B).elim
        (fun huA ↦ Or.inl ⟨huA, (hAB_adj u v huv).1 huA⟩)
        (fun huB ↦ Or.inr ⟨huB, (hAB_adj u v huv).2 huB⟩)
  · rintro (⟨d, hd⟩ | ⟨A, B, d₁, d₂, hsr⟩)
    · obtain ⟨u₀⟩ := hG.nonempty
      have hd1 : 1 ≤ d := hd.degree_eq u₀ ▸ connected_degree_pos_of_nontrivial hG u₀
      rw [hd.signlessLapSpectralRadius_eq]
      exact le_antisymm
        (Finset.le_sup'_of_le G.merrisVertexBound (Finset.mem_univ u₀)
          (hd.merrisVertexBound_eq hd1 u₀).symm.le)
        (Finset.sup'_le _ _ fun u _ ↦ (hd.merrisVertexBound_eq hd1 u).le)
    · obtain ⟨a₀, ha₀⟩ := hsr.1; obtain ⟨b₀, hb₀⟩ := hsr.2.1
      have hd₁ : 1 ≤ d₁ := hsr.2.2.2.2.2.1 a₀ ha₀ ▸ connected_degree_pos_of_nontrivial hG a₀
      have hd₂ : 1 ≤ d₂ := hsr.2.2.2.2.2.2 b₀ hb₀ ▸ connected_degree_pos_of_nontrivial hG b₀
      rw [hsr.signlessLapSpectralRadius_eq]
      exact le_antisymm
        (Finset.le_sup'_of_le G.merrisVertexBound (Finset.mem_univ a₀)
          (hsr.merrisVertexBound_eq hd₁ hd₂ a₀).symm.le)
        (Finset.sup'_le _ _ fun u _ ↦ (hsr.merrisVertexBound_eq hd₁ hd₂ u).le)

end FengYu

/-! ### 3. Concrete `[Nontrivial]` and Strict-Inequality Witnesses -/

section Witnesses

/-- Concrete regular equality witness on `Fin 3`: `K₃ = completeGraph (Fin 3)` attains Merris's
bound `q(K₃) = sup' u, merrisVertexBound(u) = 4`. -/
theorem completeGraph_fin_three_signlessLapSpectralRadius_eq_sup'_merris :
    (completeGraph (Fin 3)).signlessLapSpectralRadius =
      Finset.univ.sup' Finset.univ_nonempty (completeGraph (Fin 3)).merrisVertexBound :=
  (connected_top (V := Fin 3)).signlessLapSpectralRadius_eq_sup'_merris_iff.mpr
    (Or.inl completeGraph_fin_three_isRegular)

/-- On `Fin 3`, the path graph `pathGraph 3` (`P₃ = K_{1, 2}`) has signless Laplacian spectral
radius `3`. -/
theorem signlessLapSpectralRadius_pathGraph_three :
    (pathGraph 3).signlessLapSpectralRadius = 3 := by
  have hsr : (pathGraph 3).IsSemiRegularBipartiteWith {0, 2} {1} 1 2 := by
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro v (rfl | rfl) hv2 <;> simp at hv2
    · ext v
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases v <;> simp
    · intro u v huv; rw [pathGraph_adj] at huv; fin_cases u <;> fin_cases v <;> simp_all
    · rintro v (rfl | rfl) <;> decide
    · rintro v rfl; decide
  rw [hsr.signlessLapSpectralRadius_eq]
  norm_num

/-- Concrete semi-regular bipartite equality witness on `Fin 3`: `P₃ = pathGraph 3` attains
Merris's bound `q(P₃) = sup' u, merrisVertexBound(u) = 3`. -/
theorem pathGraph_three_signlessLapSpectralRadius_eq_sup'_merris :
    (pathGraph 3).signlessLapSpectralRadius =
      Finset.univ.sup' Finset.univ_nonempty (pathGraph 3).merrisVertexBound :=
  (connected_pathGraph_add_one 2).signlessLapSpectralRadius_eq_sup'_merris_iff.mpr
    (Or.inr pathGraph_three_isSemiRegularBipartite)

/-- Concrete strict-inequality witness on `Fin 4`: the unicyclic graph `starPlusEdgeGraph 4`
($S_4^+$) is connected yet neither regular nor semi-regular bipartite, hence satisfies
`q(S_4^+) < sup' u, merrisVertexBound(u)`. -/
theorem starPlusEdgeGraph_four_signlessLapSpectralRadius_lt_sup'_merris :
    (starPlusEdgeGraph 4).signlessLapSpectralRadius <
      Finset.univ.sup' Finset.univ_nonempty (starPlusEdgeGraph 4).merrisVertexBound := by
  have hconn : (starPlusEdgeGraph 4).Connected := connected_starPlusEdgeGraph (by decide)
  refine lt_of_le_of_ne hconn.signlessLapSpectralRadius_le_sup'_merris fun heq ↦ ?_
  rcases hconn.signlessLapSpectralRadius_eq_sup'_merris_iff.mp heq with ⟨d, hd⟩ | hsr
  · have h0 := (degree_starPlusEdgeGraph_zero (n := 4) (by decide)).symm.trans (hd 0)
    have h3 :=
      (degree_starPlusEdgeGraph_of_three_le (n := 4) (v := 3) (by decide)).symm.trans (hd 3)
    omega
  · obtain ⟨c⟩ := hsr.isBipartite
    have h01 : c 0 ≠ c 1 := c.valid (by simp [starPlusEdgeGraph_adj])
    have h02 : c 0 ≠ c 2 := c.valid (by simp [starPlusEdgeGraph_adj])
    have h12 : c 1 ≠ c 2 := c.valid (by simp [starPlusEdgeGraph_adj])
    omega

end Witnesses

end SimpleGraph
