/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S10Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.Defs2
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.TangleLemmas
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S8
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S9
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S10`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S10Part1`.
-/

public section
namespace PaperLib.GraphMinor.GM10
open SimpleGraph Hypergraph
universe u v w
variable {α : Type u} {β : Type v} {Λ : Type w} {ι : Type*}

/-- In a standard tree-decomposition `(T, τ)` of `G` relative to `n` tangles `𝒯₁, …, 𝒯ₙ`,
`n ≤ |V(G)|` (Graph Minors X, Section 10, (10.4), page 184). -/
theorem IsStandardTreeDecomposition.card_le_ncard_vertexSet
    {n : ℕ} {Λ : Type*} [LinearOrder Λ]
    {G : Hypergraph α β} {lam : Hypergraph α β × Hypergraph α β → Λ}
    {θ : Fin n → ℕ} {𝒯 : Fin n → Set (Hypergraph α β × Hypergraph α β)}
    (h𝒯 : ∀ i : Fin n, IsTangle G (θ i) (𝒯 i))
    {T : SimpleGraph (Fin n)} {τ : Fin n → Hypergraph α β}
    (hstd : IsStandardTreeDecomposition G lam 𝒯 T τ) :
    n ≤ G.vertexSet.ncard := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  let r₀ : Fin n := ⟨0, hn⟩
  by_cases hn2 : 2 ≤ n
  · have hTD := hstd.isTreeDecomposition
    -- `V(τ r₀)` is nonempty since `r₀` has a neighbor in `T`:
    have hτ_r₀_ne : (τ r₀).vertexSet.Nonempty := by
      obtain ⟨t₁, hne⟩ : ∃ t₁ : Fin n, r₀ ≠ t₁ :=
        ⟨⟨1, hn2⟩, by simp [r₀, Fin.ext_iff]⟩
      obtain ⟨q, _, _⟩ := hTD.isTree.existsUnique_path r₀ t₁
      cases q with
      | nil => exact (hne rfl).elim
      | @cons _ u _ hadj _ =>
        have hnot := hstd.not_bag_vertexSet_subset_of_adj h𝒯 hadj
        obtain ⟨x, hx, _⟩ := Set.not_subset.1 hnot
        exact ⟨x, hx⟩
    -- For every `t ≠ r₀`, choose the neighbor `p` of `t` on the path from `t` to `r₀`:
    have hparent : ∀ t : Fin n, t ≠ r₀ →
        ∃ p : Fin n, T.Adj t p ∧ (T.deleteEdges {s(t, p)}).Reachable p r₀ := by
      intro t hne
      obtain ⟨q, hq, _⟩ := hTD.isTree.existsUnique_path t r₀
      cases q with
      | nil => exact (hne rfl).elim
      | @cons _ p _ hadj q' =>
        rw [Walk.cons_isPath_iff] at hq
        exact ⟨p, hadj, reachable_deleteEdges_of_notMem_support q' hq.2⟩
    choose parent hadj_parent hreach_parent using hparent
    have hvertex_exists : ∀ t : Fin n,
        ∃ x ∈ (τ t).vertexSet, ∀ h : t ≠ r₀, x ∉ (τ (parent t h)).vertexSet := by
      intro t
      by_cases ht : t = r₀
      · subst ht
        obtain ⟨x, hx⟩ := hτ_r₀_ne
        exact ⟨x, hx, fun h ↦ (h rfl).elim⟩
      · have hnot := hstd.not_bag_vertexSet_subset_of_adj h𝒯 (hadj_parent t ht)
        obtain ⟨x, hxt, hxp⟩ := Set.not_subset.1 hnot
        exact ⟨x, hxt, fun _ ↦ hxp⟩
    choose f hf_mem hf_notMem using hvertex_exists
    have hf_in_G : Set.range f ⊆ G.vertexSet := by
      rintro x ⟨t, rfl⟩
      exact (hTD.le t).vertexSet_subset (hf_mem t)
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ hfeq
      by_contra hne
      -- Helper: if `ht : tᵢ ≠ r₀` and `tⱼ` is in the `parent tᵢ ht`-component of
      -- `T \ s(tᵢ, parent tᵢ ht)`, we get a contradiction from `(T3)`.
      have h_contra : ∀ (a b : Fin n) (ha : a ≠ r₀),
          f a = f b →
          (T.deleteEdges {s(a, parent a ha)}).Reachable (parent a ha) b → False := by
        intro a b ha hfab hr_pb
        have hon : OnTreePath T b a (parent a ha) :=
          onTreePath_of_reachable_deleteEdges hTD.isTree (hadj_parent a ha).symm
            (by simpa [Sym2.eq_swap] using hr_pb)
            (by simp)
        have hmem_p : f a ∈ (τ (parent a ha)).vertexSet :=
          (hTD.inter_le hon).vertexSet_subset ⟨hfab ▸ hf_mem b, hf_mem a⟩
        exact hf_notMem a ha hmem_p
      by_cases ht₁ : t₁ = r₀
      · subst ht₁
        have ht₂ : t₂ ≠ r₀ := Ne.symm hne
        exact h_contra t₂ r₀ ht₂ hfeq.symm (hreach_parent t₂ ht₂)
      · by_cases ht₂ : t₂ = r₀
        · subst ht₂
          exact h_contra t₁ r₀ ht₁ hfeq (hreach_parent t₁ ht₁)
        · rcases reachable_deleteEdges_or hTD.isTree.connected
            (u := t₁) (v := parent t₁ ht₁) t₂ with hr₁ | hr₁
          · rcases reachable_deleteEdges_or hTD.isTree.connected
              (u := t₂) (v := parent t₂ ht₂) t₁ with hr₂ | hr₂
            · -- Neither `parent t₁` nor `parent t₂` separates `t₁` and `t₂`, impossible:
              have hnot₁ : ¬ (T.deleteEdges {s(t₁, parent t₁ ht₁)}).Reachable (parent t₁ ht₁) t₂ :=
                fun h ↦ not_reachable_deleteEdges hTD.isTree (hadj_parent t₁ ht₁)
                  (hr₁.trans h.symm)
              have hr_p₁_r₀ :
                  (T.deleteEdges {s(t₂, parent t₂ ht₂)}).Reachable (parent t₁ ht₁) r₀ :=
                reachable_deleteEdges_of_not_reachable (hreach_parent t₁ ht₁) hnot₁
              have hne_edge : s(t₁, parent t₁ ht₁) ≠ s(t₂, parent t₂ ht₂) := by
                intro heq
                rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, h2⟩
                · exact hne h1
                · subst h2
                  exact not_reachable_deleteEdges hTD.isTree (hadj_parent t₁ ht₁) hr₁
              have hadj₁_in_2 :
                  (T.deleteEdges {s(t₂, parent t₂ ht₂)}).Adj t₁ (parent t₁ ht₁) :=
                deleteEdges_adj.mpr ⟨hadj_parent t₁ ht₁, hne_edge⟩
              have hr_t₂_r₀ : (T.deleteEdges {s(t₂, parent t₂ ht₂)}).Reachable t₂ r₀ :=
                hr₂.trans (hadj₁_in_2.reachable.trans hr_p₁_r₀)
              exact not_reachable_deleteEdges hTD.isTree (hadj_parent t₂ ht₂)
                (hr_t₂_r₀.trans (hreach_parent t₂ ht₂).symm)
            · exact (h_contra t₂ t₁ ht₂ hfeq.symm hr₂).elim
          · exact (h_contra t₁ t₂ ht₁ hfeq hr₁).elim
    have hcard_range : (Set.range f).ncard = n := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← hcard_range]
    exact Set.ncard_le_ncard hf_in_G G.vertexSet_finite
  · have hn1 : n = 1 := by omega
    rw [hn1]
    exact (h𝒯 r₀).one_le.trans (h𝒯 r₀).order_le_ncard_vertexSet

/-- In a standard tree-decomposition `(T, τ)` of `G` relative to `n ≥ 1` tangles `𝒯₁, …, 𝒯ₙ`,
`|E(T)| ≤ |V(G)| - 1` (Graph Minors X, Section 10, proof of (10.4), page 184). -/
theorem IsStandardTreeDecomposition.ncard_edgeSet_le
    {n : ℕ} {Λ : Type*} [LinearOrder Λ]
    {G : Hypergraph α β} {lam : Hypergraph α β × Hypergraph α β → Λ}
    {θ : Fin n → ℕ} {𝒯 : Fin n → Set (Hypergraph α β × Hypergraph α β)}
    (hn : 1 ≤ n) (h𝒯 : ∀ i : Fin n, IsTangle G (θ i) (𝒯 i))
    {T : SimpleGraph (Fin n)} {τ : Fin n → Hypergraph α β}
    (hstd : IsStandardTreeDecomposition G lam 𝒯 T τ) :
    T.edgeSet.ncard ≤ G.vertexSet.ncard - 1 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htree := hstd.isTreeDecomposition.isTree.card_edgeFinset
  rw [Fintype.card_fin] at htree
  rw [Set.ncard_eq_toFinset_card']
  change T.edgeFinset.card ≤ G.vertexSet.ncard - 1
  have hle := hstd.card_le_ncard_vertexSet h𝒯
  omega

/-- Any family of `n` mutually distinguishable tangles in a hypergraph `G` has `n ≤ |V(G)|`
(Graph Minors X, Section 10, (10.4), page 184). -/
theorem card_le_of_mutually_distinguishable {n : ℕ} (G : Hypergraph α β)
    {θ : Fin n → ℕ} {𝒯 : Fin n → Set (Hypergraph α β × Hypergraph α β)}
    (h𝒯 : ∀ i : Fin n, IsTangle G (θ i) (𝒯 i))
    (hdist : ∀ i j : Fin n, i ≠ j → AreDistinguishable (𝒯 i) (𝒯 j)) :
    n ≤ G.vertexSet.ncard := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  obtain ⟨lam, hTB⟩ := theorem_9_2_proof G
  obtain ⟨T, τ, hstd⟩ := theorem_10_3_proof G lam θ 𝒯 hn hTB h𝒯 hdist
  exact hstd.card_le_ncard_vertexSet h𝒯

/-- The set of all maximal tangles in `G` is finite (Graph Minors X, Section 10, (10.4),
page 184). -/
theorem maximalTangles_finite (G : Hypergraph α β) :
    (maximalTangles G).Finite := by
  have hsep_fin : {p : Hypergraph α β × Hypergraph α β | G.IsSeparation p.1 p.2}.Finite :=
    finite_of_forall_isSeparation (G := G) (fun _ h ↦ h)
  refine hsep_fin.finite_subsets.subset ?_
  intro 𝒯 h𝒯 p hp
  obtain ⟨θ, hT⟩ := h𝒯.1
  exact hT.isSeparation hp

/-- **Graph Minors X, (10.4)** (page 184):
"In any hypergraph $G$ there are at most $|V(G)|$ maximal tangles." -/
theorem theorem_10_4_proof (G : Hypergraph α β) :
    (maximalTangles G).ncard ≤ G.vertexSet.ncard := by
  classical
  have hfin := maximalTangles_finite G
  let n := (maximalTangles G).ncard
  have hcard : Fintype.card hfin.toFinset = n := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card (maximalTangles G) hfin]
  let e : Fin n ≃ hfin.toFinset := (Fintype.equivFinOfCardEq hcard).symm
  let 𝒯 : Fin n → Set (Hypergraph α β × Hypergraph α β) := fun i ↦ (e i).val
  have hmax : ∀ i : Fin n, IsMaximalTangle G (𝒯 i) := by
    intro i
    exact (hfin.mem_toFinset).1 (e i).property
  choose θ h𝒯 using fun i ↦ (hmax i).1
  have hdist : ∀ i j : Fin n, i ≠ j → AreDistinguishable (𝒯 i) (𝒯 j) := by
    intro i j hij
    refine (hmax i).areDistinguishable (hmax j) ?_
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  exact card_le_of_mutually_distinguishable G h𝒯 hdist


end PaperLib.GraphMinor.GM10
