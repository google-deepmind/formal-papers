module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Connectivity-Density Thresholds, Mader's Theorem, and Bipartite Halving

This module develops edge-density conditions forcing high vertex and edge connectivity in finite
simple graphs (`SimpleGraph V`), together with Erdős's max-cut bipartite connectivity halving:

1. **Mader's $k$-connected subgraph theorem (1972)**:
   - Density threshold (`SimpleGraph.exists_induce_isVertexConnected_of_mul_sub_lt`): for
     every integer $k \ge 2$, any finite simple graph $G$ on $|V| \ge 2k$ vertices with
     $|E(G)| > 2k(|V| - k + 1)$ contains a nonempty induced $k$-vertex-connected subgraph.
   - Linear density form (`SimpleGraph.exists_induce_isVertexConnected_of_two_mul_le`): for every
     $k \ge 1$, any finite simple graph $G$ on a nonempty vertex type satisfying
     $|E(G)| \ge 2k|V|$ contains a nonempty induced $k$-vertex-connected subgraph.
   - Even-order edge-connected reduction
     (`SimpleGraph.exists_even_card_induce_isEdgeConnected_of_two_mul_le`): for $k \ge 2$ and
     $|E(G)| \ge 2k|V|$ on a nonempty vertex type, $G$ contains a nonempty induced subgraph of
     **even** vertex cardinality that is $(k - 1)$-edge-connected (deleting one vertex from a
     $k$-vertex-connected subgraph if necessary and applying Whitney's inequality).
2. **Erdős max-cut bipartite edge-connectivity halving**:
   - Maximizing $|E_G(A, A^c)|$ over vertex bipartitions yields a spanning bipartite subgraph
     $B \le G$ doubling every cut bound (`SimpleGraph.exists_bipartite_le_edgeBoundaryFinset`),
     so every $m$-edge-connected finite simple graph contains an
     $\lceil m / 2 \rceil$-edge-connected spanning bipartite subgraph
     (`SimpleGraph.IsEdgeConnected.exists_isBipartite_subgraph_isEdgeConnected`).
3. **Concrete examples**:
   - Positive examples on `⊤ : SimpleGraph (Fin 6)` ($k = 1$) and
     `⊤ : SimpleGraph (Fin 9)` ($k = 2$).
   - Negative examples: `cycleGraph 4` has no $3$-vertex-connected induced subgraph, and
     `pathGraph 4` has no $2$-vertex-connected induced subgraph.

## Main declarations

- `SimpleGraph.exists_induce_isVertexConnected_of_mul_sub_lt`
- `SimpleGraph.exists_induce_isVertexConnected_of_two_mul_le`
- `SimpleGraph.exists_even_card_induce_isEdgeConnected_of_two_mul_le`
- `SimpleGraph.exists_bipartite_le_edgeBoundaryFinset`
- `SimpleGraph.IsEdgeConnected.exists_isBipartite_subgraph_isEdgeConnected`
- `SimpleGraph.exists_induce_isVertexConnected_top_fin_six`
- `SimpleGraph.exists_induce_isVertexConnected_top_fin_nine`
- `SimpleGraph.not_exists_induce_isVertexConnected_cycleGraph_four`
- `SimpleGraph.not_exists_induce_isVertexConnected_pathGraph_four`

## References

* Oothan Nweit, Daqing Yang, *On the mod $k$ chromatic index of graphs*, arXiv:2403.03614 (2024)
  (source licensed under CC BY 4.0).
-/

open Finset

namespace SimpleGraph

section MaderDensity

variable {V : Type*}

private lemma card_edgeFinset_induce_erase_add_degree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {u : V} (hu : u ∈ U) :
    #(G.induce ((U.erase u : Finset V) : Set V)).edgeFinset +
      (G.induce (U : Set V)).degree ⟨u, hu⟩ =
      #(G.induce (U : Set V)).edgeFinset := by
  classical
  let H := G.induce (U : Set V)
  let nonInc : Finset (Sym2 (U : Set V)) := H.edgeFinset.filter fun e ↦ ⟨u, hu⟩ ∉ e
  let inc : Finset (Sym2 (U : Set V)) := H.edgeFinset.filter fun e ↦ ⟨u, hu⟩ ∈ e
  have hpart : nonInc.card + inc.card = H.edgeFinset.card := by
    simpa only [inc, not_not] using
      Finset.card_filter_add_card_filter_not (s := H.edgeFinset)
        (p := fun e : Sym2 (U : Set V) ↦ ⟨u, hu⟩ ∉ e)
  let ι : ((U.erase u : Finset V) : Set V) → (U : Set V) :=
    fun x ↦ ⟨x.val, (Finset.mem_erase.mp (Finset.mem_coe.mp x.property)).2⟩
  have hι_inj : Function.Injective ι :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  have hnonInc : #(G.induce ((U.erase u : Finset V) : Set V)).edgeFinset = nonInc.card := by
    refine Finset.card_bij (fun e _ ↦ e.map ι) ?_ (fun _ _ _ _ heq ↦ Sym2.map.injective hι_inj heq)
      ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [mem_edgeFinset, mem_edgeSet, induce_adj] at he
        have hx : x.val ≠ u := (Finset.mem_erase.mp (Finset.mem_coe.mp x.property)).1
        have hy : y.val ≠ u := (Finset.mem_erase.mp (Finset.mem_coe.mp y.property)).1
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, ?_⟩
        simp only [Sym2.mem_map, Sym2.mem_iff, not_exists, not_and]
        rintro z (rfl | rfl) hEq
        · exact hx (congrArg Subtype.val hEq)
        · exact hy (congrArg Subtype.val hEq)
    · intro e he
      obtain ⟨heH, hnot⟩ := Finset.mem_filter.mp he
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet, induce_adj] at heH
        simp only [Sym2.mem_iff, not_or, Subtype.ext_iff] at hnot
        have hx : x.val ∈ ((U.erase u : Finset V) : Set V) :=
          Finset.mem_erase.mpr ⟨Ne.symm hnot.1, x.property⟩
        have hy : y.val ∈ ((U.erase u : Finset V) : Set V) :=
          Finset.mem_erase.mpr ⟨Ne.symm hnot.2, y.property⟩
        exact ⟨s(⟨x.val, hx⟩, ⟨y.val, hy⟩), mem_edgeFinset.mpr heH, rfl⟩
  have hinc : H.degree ⟨u, hu⟩ = inc.card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ s(⟨u, hu⟩, w)) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hw, Sym2.mem_mk_left _ _⟩
    · intro w₁ hw₁ w₂ _ heq
      rw [mem_neighborFinset] at hw₁
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (H.ne_of_adj hw₁ h.symm).elim
    · intro e he
      obtain ⟨heH, hmem⟩ := Finset.mem_filter.mp he
      obtain ⟨w, heq⟩ := Sym2.mem_iff_exists.mp hmem
      rw [heq, mem_edgeFinset, mem_edgeSet] at heH
      exact ⟨w, (mem_neighborFinset H ⟨u, hu⟩ w).mpr heH, heq.symm⟩
  rw [hnonInc, hinc]
  exact hpart

private lemma card_edgeFinset_induce_le_split [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U A B S : Finset V) (hU : U = A ∪ B ∪ S)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    #(G.induce (U : Set V)).edgeFinset ≤
      #(G.induce ((A ∪ S : Finset V) : Set V)).edgeFinset +
      #(G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset := by
  classical
  let map1 : Sym2 ((A ∪ S : Finset V) : Set V) → Sym2 V := Sym2.map Subtype.val
  let map2 : Sym2 ((B ∪ S : Finset V) : Set V) → Sym2 V := Sym2.map Subtype.val
  let mapU : Sym2 (U : Set V) → Sym2 V := Sym2.map Subtype.val
  let E_U := (G.induce (U : Set V)).edgeFinset.image mapU
  let E_1 := (G.induce ((A ∪ S : Finset V) : Set V)).edgeFinset.image map1
  let E_2 := (G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset.image map2
  have hsub : E_U ⊆ E_1 ∪ E_2 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, induce_adj] at he'
      have hx : x.val ∈ A ∪ B ∪ S := hU ▸ Finset.mem_coe.mp x.property
      have hy : y.val ∈ A ∪ B ∪ S := hU ▸ Finset.mem_coe.mp y.property
      simp only [Finset.mem_union] at hx hy
      have hcase : (x.val ∈ A ∪ S ∧ y.val ∈ A ∪ S) ∨ (x.val ∈ B ∪ S ∧ y.val ∈ B ∪ S) := by
        rcases hx with (hxA | hxB) | hxS <;> rcases hy with (hyA | hyB) | hyS
        · exact Or.inl ⟨Finset.mem_union_left _ hxA, Finset.mem_union_left _ hyA⟩
        · exact (hno x.val hxA y.val hyB he').elim
        · exact Or.inl ⟨Finset.mem_union_left _ hxA, Finset.mem_union_right _ hyS⟩
        · exact (hno y.val hyA x.val hxB he'.symm).elim
        · exact Or.inr ⟨Finset.mem_union_left _ hxB, Finset.mem_union_left _ hyB⟩
        · exact Or.inr ⟨Finset.mem_union_left _ hxB, Finset.mem_union_right _ hyS⟩
        · exact Or.inl ⟨Finset.mem_union_right _ hxS, Finset.mem_union_left _ hyA⟩
        · exact Or.inr ⟨Finset.mem_union_right _ hxS, Finset.mem_union_left _ hyB⟩
        · exact Or.inl ⟨Finset.mem_union_right _ hxS, Finset.mem_union_right _ hyS⟩
      rcases hcase with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
      · refine Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨s(⟨x.val, hx1⟩, ⟨y.val, hy1⟩), ?_, rfl⟩)
        exact mem_edgeFinset.mpr he'
      · refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨s(⟨x.val, hx2⟩, ⟨y.val, hy2⟩), ?_, rfl⟩)
        exact mem_edgeFinset.mpr he'
  have hinjU : Function.Injective mapU := Sym2.map.injective Subtype.val_injective
  have hinj1 : Function.Injective map1 := Sym2.map.injective Subtype.val_injective
  have hinj2 : Function.Injective map2 := Sym2.map.injective Subtype.val_injective
  calc #(G.induce (U : Set V)).edgeFinset
      = E_U.card := (Finset.card_image_of_injective _ hinjU).symm
    _ ≤ (E_1 ∪ E_2).card := Finset.card_le_card hsub
    _ ≤ E_1.card + E_2.card := Finset.card_union_le E_1 E_2
    _ = #(G.induce ((A ∪ S : Finset V) : Set V)).edgeFinset +
          #(G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset := by
        rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]

/-- **Mader's $k$-connected subgraph theorem (density threshold, 1972)**: for every integer
`k ≥ 2`, if a finite simple graph `G` has `2 * k ≤ Fintype.card V` vertices and strictly more than
`2 * k * (Fintype.card V - (k - 1))` edges, then `G` contains a nonempty induced subgraph
`G.induce (U : Set V)` that is `k`-vertex-connected. -/
public theorem exists_induce_isVertexConnected_of_mul_sub_lt [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hV : 2 * k ≤ Fintype.card V)
    (he : 2 * k * (Fintype.card V - (k - 1)) < #G.edgeFinset) :
    ∃ U : Finset V, U.Nonempty ∧ (G.induce (U : Set V)).IsVertexConnected k := by
  classical
  let P : Finset V → Prop := fun U ↦
    2 * k ≤ U.card ∧ 2 * k * (U.card - (k - 1)) < #(G.induce (U : Set V)).edgeFinset
  let cands : Finset (Finset V) := Finset.univ.filter P
  have huniv : Finset.univ ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hV, ?_⟩
    have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G := by
      rw [Finset.coe_univ]; exact G.induceUnivIso
    rw [Finset.card_univ, hiso.card_edgeFinset_eq]
    exact he
  obtain ⟨U, hUmem, hUmin⟩ := Finset.exists_min_image cands Finset.card ⟨Finset.univ, huniv⟩
  obtain ⟨-, hU2k, hUe⟩ := Finset.mem_filter.mp hUmem
  have hU_gt : 2 * k < U.card := by
    rcases eq_or_lt_of_le hU2k with hEq | hlt
    · have hch : #(G.induce (U : Set V)).edgeFinset ≤ (2 * k).choose 2 := by
        have h1 := (G.induce (U : Set V)).card_edgeFinset_le_card_choose_two
        simp only [SetLike.coe_sort_coe, Fintype.card_coe] at h1
        rwa [← hEq] at h1
      have h2ch : 2 * (2 * k).choose 2 = 2 * k * (2 * k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * k)).two_dvd
      have hmul : 2 * k * (2 * k - (k - 1)) = 2 * k * (k + 1) := by
        congr 1; omega
      rw [← hEq, hmul] at hUe
      have hsub : 2 * k - 1 ≤ 2 * k := Nat.sub_le _ _
      nlinarith
    · exact hlt
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨U, hU_ne, ?_⟩
  by_contra hnot
  let H := G.induce (U : Set V)
  have hH_card : (k : ℕ∞) + 1 ≤ ENat.card (U : Set V) := by
    rw [ENat.card_eq_coe_fintype_card]
    simp only [SetLike.coe_sort_coe, Fintype.card_coe]
    exact_mod_cast (by omega : k + 1 ≤ U.card)
  have hmin_deg : ∀ u : (U : Set V), 2 * k + 1 ≤ H.degree u := by
    intro ⟨u, hu⟩
    dsimp only [H]
    have hUe' : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem hu
    have hnotP : ¬ P (U.erase u) := fun hP ↦ by
      have hle := hUmin (U.erase u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
      omega
    have h2k_erase : 2 * k ≤ (U.erase u).card := by omega
    have hedge_erase :
        #(G.induce ((U.erase u : Finset V) : Set V)).edgeFinset ≤
          2 * k * ((U.erase u).card - (k - 1)) := by
      by_contra! hlt
      exact hnotP ⟨h2k_erase, hlt⟩
    have hdeg_split := card_edgeFinset_induce_erase_add_degree G U hu
    have hsub_eq : U.card - (k - 1) = ((U.erase u).card - (k - 1)) + 1 := by omega
    rw [hsub_eq, mul_add, mul_one] at hUe
    omega
  rw [isVertexConnected_iff] at hnot
  push Not at hnot
  obtain ⟨Sset, hSenc, hnotPre⟩ := hnot hH_card
  have hSfin : Sset.Finite := Set.encard_lt_top_iff.mp (hSenc.trans (ENat.natCast_lt_top k))
  let S_H : Finset (U : Set V) := hSfin.toFinset
  have hS_card : S_H.card ≤ k - 1 := by
    have hlt : (S_H.card : ℕ∞) < k := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    have hnat : S_H.card < k := by exact_mod_cast hlt
    omega
  have hSset_eq : (S_H : Set (U : Set V)) = Sset := Set.Finite.coe_toFinset hSfin
  have hnotPre' : ¬ (H.induce (S_H : Set (U : Set V))ᶜ).Preconnected :=
    hSset_eq ▸ hnotPre
  rw [Preconnected] at hnotPre'
  push Not at hnotPre'
  obtain ⟨a₀, b₀, hnoReach⟩ := hnotPre'
  let S : Finset V := S_H.image Subtype.val
  have hS_val_card : S.card = S_H.card :=
    Finset.card_image_of_injective S_H Subtype.val_injective
  let A_H : Finset (U : Set V) :=
    Finset.univ.filter fun x ↦
      ∃ hx : x ∉ S_H, (H.induce (S_H : Set (U : Set V))ᶜ).Reachable a₀ ⟨x, hx⟩
  let A : Finset V := A_H.image Subtype.val
  let B : Finset V := (U \ S) \ A
  have hS_sub : S ⊆ U := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.property
  have hA_sub : A ⊆ U \ S := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hyS, _⟩ := (Finset.mem_filter.mp hy).2
    refine Finset.mem_sdiff.mpr ⟨y.property, fun hyimg ↦ hyS ?_⟩
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hyimg
    exact (Subtype.ext hzy) ▸ hz
  have hB_sub : B ⊆ U \ S := Finset.sdiff_subset
  have hdisj_AB : Disjoint A B := disjoint_sdiff_self_right
  have hdisj_AS : Disjoint A S := Finset.disjoint_of_subset_left hA_sub disjoint_sdiff_self_left
  have hdisj_BS : Disjoint B S := Finset.disjoint_of_subset_left hB_sub disjoint_sdiff_self_left
  have hU_eq : U = A ∪ B ∪ S := by
    ext x
    simp only [Finset.mem_union, B, Finset.mem_sdiff]
    constructor
    · intro hxU
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · by_cases hxA : x ∈ A <;> tauto
    · rintro ((hxA | ⟨⟨hxU, _⟩, _⟩) | hxS)
      · exact (Finset.mem_sdiff.mp (hA_sub hxA)).1
      · exact hxU
      · exact hS_sub hxS
  have hno_AB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hadj
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hx'S, hx'r⟩ := (Finset.mem_filter.mp hx').2
    obtain ⟨hyU, hyS⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1
    have hy'S : (⟨y, hyU⟩ : (U : Set V)) ∉ S_H := fun h ↦
      hyS (Finset.mem_image_of_mem Subtype.val h)
    have hadj_ind : (H.induce (S_H : Set (U : Set V))ᶜ).Adj ⟨x', hx'S⟩ ⟨⟨y, hyU⟩, hy'S⟩ :=
      hadj
    have hy'r : (H.induce (S_H : Set (U : Set V))ᶜ).Reachable a₀ ⟨⟨y, hyU⟩, hy'S⟩ :=
      hx'r.trans hadj_ind.reachable
    have hyA : y ∈ A := Finset.mem_image_of_mem Subtype.val
      (show (⟨y, hyU⟩ : (U : Set V)) ∈ A_H from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'S, hy'r⟩)
    exact (Finset.mem_sdiff.mp hy).2 hyA
  have haA : a₀.val.val ∈ A := Finset.mem_image_of_mem Subtype.val
    (show a₀.val ∈ A_H from Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀.property, Reachable.rfl⟩)
  have hbB : b₀.val.val ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨b₀.val.property, fun hbS ↦ ?_⟩, fun hbA ↦ ?_⟩
    · obtain ⟨z, hz, hzb⟩ := Finset.mem_image.mp hbS
      exact b₀.property ((Subtype.ext hzb) ▸ hz)
    · obtain ⟨z, hz, hzb⟩ := Finset.mem_image.mp hbA
      obtain ⟨hzS, hzr⟩ := (Finset.mem_filter.mp hz).2
      have hzeq : z = b₀.val := Subtype.ext hzb
      subst hzeq
      exact hnoReach hzr
  let U₁ : Finset V := A ∪ S
  let U₂ : Finset V := B ∪ S
  have hU₁_sub : U₁ ⊆ U := Finset.union_subset (hA_sub.trans Finset.sdiff_subset) hS_sub
  have hU₂_sub : U₂ ⊆ U := Finset.union_subset (hB_sub.trans Finset.sdiff_subset) hS_sub
  have hU₁_lt : U₁.card < U.card := Finset.card_lt_card
    (Finset.ssubset_iff_of_subset hU₁_sub |>.mpr ⟨b₀.val.val, b₀.val.property, fun h ↦ by
      rcases Finset.mem_union.mp h with hA | hS
      · exact Finset.disjoint_left.mp hdisj_AB hA hbB
      · exact Finset.disjoint_left.mp hdisj_BS hbB hS⟩)
  have hU₂_lt : U₂.card < U.card := Finset.card_lt_card
    (Finset.ssubset_iff_of_subset hU₂_sub |>.mpr ⟨a₀.val.val, a₀.val.property, fun h ↦ by
      rcases Finset.mem_union.mp h with hB | hS
      · exact Finset.disjoint_left.mp hdisj_AB haA hB
      · exact Finset.disjoint_left.mp hdisj_AS haA hS⟩)
  have hU₁_ge : 2 * k ≤ U₁.card := by
    have hsub_nbr : insert a₀.val.val ((H.neighborFinset a₀.val).image Subtype.val) ⊆ U₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_union_left _ haA
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
        have hadj : G.Adj a₀.val.val y.val := (mem_neighborFinset H a₀.val y).mp hy
        have hyU : y.val ∈ A ∪ B ∪ S := hU_eq ▸ (Finset.mem_coe.mp y.property)
        simp only [Finset.mem_union] at hyU
        rcases hyU with (hyA | hyB) | hyS
        · exact Finset.mem_union_left _ hyA
        · exact (hno_AB a₀.val.val haA y.val hyB hadj).elim
        · exact Finset.mem_union_right _ hyS
    have hnotmem : a₀.val.val ∉ (H.neighborFinset a₀.val).image Subtype.val := by
      intro hm
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hm
      have hadj : H.Adj a₀.val y := (mem_neighborFinset H a₀.val y).mp hy
      exact H.ne_of_adj hadj (Subtype.ext hy_eq.symm)
    have hcard_ins : (insert a₀.val.val ((H.neighborFinset a₀.val).image Subtype.val)).card =
        H.degree a₀.val + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree]
    have hdeg := hmin_deg a₀.val
    have hle := Finset.card_le_card hsub_nbr
    omega
  have hU₂_ge : 2 * k ≤ U₂.card := by
    have hsub_nbr : insert b₀.val.val ((H.neighborFinset b₀.val).image Subtype.val) ⊆ U₂ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_union_left _ hbB
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
        have hadj : G.Adj b₀.val.val y.val := (mem_neighborFinset H b₀.val y).mp hy
        have hyU : y.val ∈ A ∪ B ∪ S := hU_eq ▸ (Finset.mem_coe.mp y.property)
        simp only [Finset.mem_union] at hyU
        rcases hyU with (hyA | hyB) | hyS
        · exact (hno_AB y.val hyA b₀.val.val hbB hadj.symm).elim
        · exact Finset.mem_union_left _ hyB
        · exact Finset.mem_union_right _ hyS
    have hnotmem : b₀.val.val ∉ (H.neighborFinset b₀.val).image Subtype.val := by
      intro hm
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hm
      have hadj : H.Adj b₀.val y := (mem_neighborFinset H b₀.val y).mp hy
      exact H.ne_of_adj hadj (Subtype.ext hy_eq.symm)
    have hcard_ins : (insert b₀.val.val ((H.neighborFinset b₀.val).image Subtype.val)).card =
        H.degree b₀.val + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree]
    have hdeg := hmin_deg b₀.val
    have hle := Finset.card_le_card hsub_nbr
    omega
  have hnotP₁ : ¬ P U₁ := fun hP ↦
    Nat.not_lt_of_ge (hUmin U₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)) hU₁_lt
  have hnotP₂ : ¬ P U₂ := fun hP ↦
    Nat.not_lt_of_ge (hUmin U₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)) hU₂_lt
  have he₁ : #(G.induce (U₁ : Set V)).edgeFinset ≤ 2 * k * (U₁.card - (k - 1)) := by
    by_contra! hlt; exact hnotP₁ ⟨hU₁_ge, hlt⟩
  have he₂ : #(G.induce (U₂ : Set V)).edgeFinset ≤ 2 * k * (U₂.card - (k - 1)) := by
    by_contra! hlt; exact hnotP₂ ⟨hU₂_ge, hlt⟩
  have hU_card_sum : U₁.card + U₂.card = U.card + S.card := by
    have hU₁_card : U₁.card = A.card + S.card := Finset.card_union_of_disjoint hdisj_AS
    have hU₂_card : U₂.card = B.card + S.card := Finset.card_union_of_disjoint hdisj_BS
    have hU_card : U.card = A.card + B.card + S.card := by
      rw [hU_eq, Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hdisj_AS, hdisj_BS⟩),
        Finset.card_union_of_disjoint hdisj_AB]
    omega
  have hsub_sum : (U₁.card - (k - 1)) + (U₂.card - (k - 1)) ≤ U.card - (k - 1) := by
    omega
  have hsplit := card_edgeFinset_induce_le_split G U A B S hU_eq hno_AB
  have hfin : #(G.induce (U : Set V)).edgeFinset ≤ 2 * k * (U.card - (k - 1)) := by
    calc #(G.induce (U : Set V)).edgeFinset
        ≤ #(G.induce (U₁ : Set V)).edgeFinset + #(G.induce (U₂ : Set V)).edgeFinset := hsplit
      _ ≤ 2 * k * (U₁.card - (k - 1)) + 2 * k * (U₂.card - (k - 1)) := Nat.add_le_add he₁ he₂
      _ = 2 * k * ((U₁.card - (k - 1)) + (U₂.card - (k - 1))) := (mul_add _ _ _).symm
      _ ≤ 2 * k * (U.card - (k - 1)) := Nat.mul_le_mul_left _ hsub_sum
  exact Nat.not_lt_of_ge hfin hUe

/-- **Mader's $k$-connected subgraph theorem (linear density form)**: if `1 ≤ k`, `V` is nonempty
and finite, and `#G.edgeFinset ≥ 2 * k * Fintype.card V`, then `G` contains a nonempty induced
`k`-vertex-connected subgraph. -/
public theorem exists_induce_isVertexConnected_of_two_mul_le [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (he : 2 * k * Fintype.card V ≤ #G.edgeFinset) :
    ∃ U : Finset V, U.Nonempty ∧ (G.induce (U : Set V)).IsVertexConnected k := by
  classical
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hpos : 0 < #G.edgeFinset := lt_of_lt_of_le (by
      have := Fintype.card_pos (α := V); omega) he
    obtain ⟨e, he_mem⟩ := Finset.card_pos.mp hpos
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he_mem
      refine ⟨{u, v}, ⟨u, Finset.mem_insert_self u _⟩, ?_⟩
      have hcard2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
      rw [Nat.cast_one, isVertexConnected_one]
      have hconn : (G.induce (({u, v} : Finset V) : Set V)).Connected := by
        rw [connected_iff_exists_forall_reachable]
        refine ⟨⟨u, Finset.mem_insert_self _ _⟩, fun w ↦ ?_⟩
        have hw : w.val = u ∨ w.val = v := by simpa using w.property
        rcases hw with hw | hw
        · have hwu : (⟨u, Finset.mem_insert_self _ _⟩ : (({u, v} : Finset V) : Set V)) = w :=
            Subtype.ext hw.symm
          exact hwu ▸ Reachable.rfl
        · exact ((show (G.induce (({u, v} : Finset V) : Set V)).Adj
            ⟨u, Finset.mem_insert_self _ _⟩ w from by simpa [hw] using huv)).reachable
      have hnt : Nontrivial (({u, v} : Finset V) : Set V) :=
        Fintype.one_lt_card_iff_nontrivial.mp
          (by simp only [SetLike.coe_sort_coe, Fintype.card_coe]; omega)
      exact ⟨hconn, hnt⟩
  · have hk_ge : 2 ≤ k := hk2
    have hch := G.card_edgeFinset_le_card_choose_two
    have h2ch : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
    have hVpos : 0 < Fintype.card V := Fintype.card_pos
    have hmul : 4 * k * Fintype.card V ≤ (Fintype.card V - 1) * Fintype.card V := by
      have : 2 * (2 * k * Fintype.card V) ≤ 2 * #G.edgeFinset := Nat.mul_le_mul_left 2 he
      linarith [mul_comm (Fintype.card V) (Fintype.card V - 1)]
    have h4k : 4 * k ≤ Fintype.card V - 1 := Nat.le_of_mul_le_mul_right hmul hVpos
    have h2kV : 2 * k ≤ Fintype.card V := by omega
    have hlt : 2 * k * (Fintype.card V - (k - 1)) < #G.edgeFinset := by
      have hsub : Fintype.card V - (k - 1) < Fintype.card V := by omega
      calc 2 * k * (Fintype.card V - (k - 1))
          < 2 * k * Fintype.card V := Nat.mul_lt_mul_of_pos_left hsub (by omega)
        _ ≤ #G.edgeFinset := he
    exact exists_induce_isVertexConnected_of_mul_sub_lt G hk_ge h2kV hlt

/-- **Even-order edge-connected subgraph extraction**: for `2 ≤ k`, if `V` is finite and nonempty
and `#G.edgeFinset ≥ 2 * k * Fintype.card V`, then `G` contains a nonempty induced subgraph on an
**even** number of vertices that is `(k - 1)`-edge-connected. -/
public theorem exists_even_card_induce_isEdgeConnected_of_two_mul_le [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (he : 2 * k * Fintype.card V ≤ #G.edgeFinset) :
    ∃ U : Finset V, U.Nonempty ∧ Even U.card ∧
      (G.induce (U : Set V)).IsEdgeConnected ((k - 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨U₀, hU₀ne, hU₀vc⟩ := exists_induce_isVertexConnected_of_two_mul_le G (by omega) he
  by_cases heven : Even U₀.card
  · exact ⟨U₀, hU₀ne, heven,
      fun u v ↦ (hU₀vc.isEdgeConnected u v).anti (by exact_mod_cast Nat.sub_le k 1)⟩
  · have hodd : Odd U₀.card := Nat.not_even_iff_odd.mp heven
    have hU₀ge : k + 1 ≤ U₀.card := by
      have hnat := hU₀vc.add_one_le_natCard
      rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hnat
    obtain ⟨u₀, hu₀⟩ := hU₀ne
    let U : Finset V := U₀.erase u₀
    have hU_card : U.card = U₀.card - 1 := Finset.card_erase_of_mem hu₀
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hU_even : Even U.card := by
      rw [Nat.even_iff, hU_card]
      rw [Nat.odd_iff] at hodd
      omega
    let u₀' : (U₀ : Set V) := ⟨u₀, hu₀⟩
    have hdel : ((G.induce (U₀ : Set V)).induce ({u₀'}ᶜ : Set (U₀ : Set V))).IsVertexConnected
        ((k - 1 : ℕ) : ℕ∞) := by
      have h1 := hU₀vc.induce_compl_of_encard_le (s := ({u₀'} : Set (U₀ : Set V)))
        (Set.finite_singleton u₀')
        (by rw [Set.encard_singleton]; exact_mod_cast (by omega : 1 ≤ k))
      have hsub : (k : ℕ∞) - ({u₀'} : Set (U₀ : Set V)).encard = ((k - 1 : ℕ) : ℕ∞) := by
        rw [Set.encard_singleton, ← Nat.cast_one, ← ENat.natCast_sub]
      rwa [hsub] at h1
    let φ : ((G.induce (U₀ : Set V)).induce ({u₀'}ᶜ : Set (U₀ : Set V))) ≃g
        G.induce (U : Set V) :=
      { toFun := fun x ↦ ⟨x.val.val, Finset.mem_erase.mpr
          ⟨fun h ↦ x.property (Subtype.ext h), x.val.property⟩⟩
        invFun := fun y ↦ ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩,
          fun h ↦ (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hUvc : (G.induce (U : Set V)).IsVertexConnected ((k - 1 : ℕ) : ℕ∞) :=
      (φ.isVertexConnected_iff).mpr hdel
    exact ⟨U, hU_ne, hU_even, hUvc.isEdgeConnected⟩

end MaderDensity

section BipartiteHalving

variable {V : Type*}

private lemma edgeBoundaryFinset_symmDiff_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A S : Finset V) :
    ((G.edgeBoundaryFinset A).card : ℤ) + (G.edgeBoundaryFinset S).card -
        2 * ((G.edgeBoundaryFinset A ∩ G.edgeBoundaryFinset S).card : ℤ) =
      (G.edgeBoundaryFinset (symmDiff A S)).card := by
  classical
  have hiff : ∀ e : Sym2 V,
      e ∈ G.edgeBoundaryFinset (symmDiff A S) ↔
        e ∈ symmDiff (G.edgeBoundaryFinset A) (G.edgeBoundaryFinset S) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_symmDiff, sym2_mem_edgeBoundaryFinset_iff]
      by_cases hadj : G.Adj x y
      · simp only [hadj, true_and]
        by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;>
          by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;>
          simp [hxA, hyA, hxS, hyS]
      · simp [hadj]
  have heq : G.edgeBoundaryFinset (symmDiff A S) =
      symmDiff (G.edgeBoundaryFinset A) (G.edgeBoundaryFinset S) := Finset.ext hiff
  rw [heq]
  have hA := Finset.card_sdiff_add_card_inter (G.edgeBoundaryFinset A) (G.edgeBoundaryFinset S)
  have hS := Finset.card_sdiff_add_card_inter (G.edgeBoundaryFinset S) (G.edgeBoundaryFinset A)
  rw [Finset.inter_comm (G.edgeBoundaryFinset S)] at hS
  have hcard : (symmDiff (G.edgeBoundaryFinset A) (G.edgeBoundaryFinset S)).card =
      (G.edgeBoundaryFinset A \ G.edgeBoundaryFinset S).card +
        (G.edgeBoundaryFinset S \ G.edgeBoundaryFinset A).card := by
    rw [symmDiff_def]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  omega

/-- **Max-cut bipartite edge-boundary doubling**: every finite simple graph `G` admits a spanning
bipartite subgraph `B ≤ G` whose edge boundary covers at least half of every edge cut of `G`, i.e.,
`#(G.edgeBoundaryFinset S) ≤ 2 * #(B.edgeBoundaryFinset S)` for all `S : Finset V`. -/
public theorem exists_bipartite_le_edgeBoundaryFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (B : SimpleGraph V) (_ : DecidableRel B.Adj),
      B ≤ G ∧ B.IsBipartite ∧
        ∀ S : Finset V, (G.edgeBoundaryFinset S).card ≤ 2 * (B.edgeBoundaryFinset S).card := by
  classical
  obtain ⟨A, -, hAmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun T ↦ (G.edgeBoundaryFinset T).card) ⟨∅, Finset.mem_univ _⟩
  let B : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ (u ∈ A ↔ v ∉ A)
      symm := ⟨fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, by tauto⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩ }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  have hBip : B.IsBipartite := by
    refine ⟨Coloring.mk (fun v ↦ if v ∈ A then (0 : Fin 2) else 1) fun {u v} ⟨_, h⟩ ↦ ?_⟩
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp_all
  have hBcut : ∀ S : Finset V,
      B.edgeBoundaryFinset S = G.edgeBoundaryFinset A ∩ G.edgeBoundaryFinset S := by
    intro S
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_inter, sym2_mem_edgeBoundaryFinset_iff, B]
      tauto
  let decB : DecidableRel B.Adj := Classical.decRel B.Adj
  refine ⟨B, decB, hBG, hBip, fun S ↦ ?_⟩
  have hmax := hAmax (symmDiff A S) (Finset.mem_univ _)
  have hid := edgeBoundaryFinset_symmDiff_card G A S
  have hcast : ((G.edgeBoundaryFinset (symmDiff A S)).card : ℤ) ≤
      (G.edgeBoundaryFinset A).card := by exact_mod_cast hmax
  have h2le : (G.edgeBoundaryFinset S).card ≤
      2 * (G.edgeBoundaryFinset A ∩ G.edgeBoundaryFinset S).card := by omega
  have hBeq : (@edgeBoundaryFinset V B _ _ decB S).card =
      (G.edgeBoundaryFinset A ∩ G.edgeBoundaryFinset S).card := by
    convert congrArg Finset.card (hBcut S)
  omega

/-- **Bipartite edge-connectivity halving**: every `m`-edge-connected finite simple graph `G`
contains a spanning bipartite subgraph `B ≤ G` that is `((m + 1) / 2)`-edge-connected. -/
public theorem IsEdgeConnected.exists_isBipartite_subgraph_isEdgeConnected [Finite V]
    {G : SimpleGraph V} {m : ℕ} (hconn : G.IsEdgeConnected (m : ℕ∞)) :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧ B.IsEdgeConnected (((m + 1) / 2 : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨B, _, hBG, hBip, hcut⟩ := exists_bipartite_le_edgeBoundaryFinset G
  refine ⟨B, hBG, hBip, isEdgeConnected_iff_forall_card_edgeBoundaryFinset.mpr fun S hS hSc ↦ ?_⟩
  have hm := hconn.le_card_edgeBoundaryFinset hS hSc
  have h2 := hm.trans (hcut S)
  omega

end BipartiteHalving

section Examples

/-- Concrete example for `k = 1`: `⊤ : SimpleGraph (Fin 6)` satisfies
`2 * 1 * 6 = 12 ≤ 15 = #edgeFinset` and contains a `1`-vertex-connected induced subgraph. -/
public theorem exists_induce_isVertexConnected_top_fin_six :
    2 * 1 * Fintype.card (Fin 6) ≤ #(⊤ : SimpleGraph (Fin 6)).edgeFinset ∧
      ∃ U : Finset (Fin 6), U.Nonempty ∧
        ((⊤ : SimpleGraph (Fin 6)).induce (U : Set (Fin 6))).IsVertexConnected 1 := by
  refine ⟨by decide, ?_⟩
  exact exists_induce_isVertexConnected_of_two_mul_le (⊤ : SimpleGraph (Fin 6)) (by decide)
    (by decide)

/-- Concrete example for `k = 2`: `⊤ : SimpleGraph (Fin 9)` satisfies
`2 * 2 * 9 = 36 = #edgeFinset` and contains a `2`-vertex-connected induced subgraph. -/
public theorem exists_induce_isVertexConnected_top_fin_nine :
    2 * 2 * Fintype.card (Fin 9) ≤ #(⊤ : SimpleGraph (Fin 9)).edgeFinset ∧
      ∃ U : Finset (Fin 9), U.Nonempty ∧
        ((⊤ : SimpleGraph (Fin 9)).induce (U : Set (Fin 9))).IsVertexConnected 2 := by
  refine ⟨by decide, ?_⟩
  exact exists_induce_isVertexConnected_of_two_mul_le (⊤ : SimpleGraph (Fin 9)) (by decide)
    (by decide)

/-- Negative example: `cycleGraph 4` has no `3`-vertex-connected induced subgraph (every vertex
in any induced subgraph has degree at most `2`). -/
public theorem not_exists_induce_isVertexConnected_cycleGraph_four :
    ¬ ∃ U : Finset (Fin 4), U.Nonempty ∧
      ((cycleGraph 4).induce (U : Set (Fin 4))).IsVertexConnected 3 := by
  rintro ⟨U, -, hvc⟩
  have hcard : 4 ≤ U.card := by
    have hnat := hvc.add_one_le_natCard
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hnat
  have hU : U = Finset.univ :=
    Finset.eq_univ_of_card U (le_antisymm (by simpa using Finset.card_le_univ U) hcard)
  subst hU
  have hec :
      ((cycleGraph 4).induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).IsEdgeConnected 3 :=
    hvc.isEdgeConnected
  have hnt : Nontrivial ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
    ⟨⟨⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩, by decide⟩⟩
  have hdeg : ((cycleGraph 4).induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).degree
      ⟨0, Finset.mem_univ 0⟩ = 2 := by decide
  have hle := hec.le_degree (u := ⟨0, Finset.mem_univ 0⟩)
  rw [hdeg] at hle
  exact absurd hle (by decide)

/-- Negative example: `pathGraph 4` has no `2`-vertex-connected induced subgraph (every induced
subgraph on at least `3` vertices contains a degree-`≤ 1` vertex). -/
public theorem not_exists_induce_isVertexConnected_pathGraph_four :
    ¬ ∃ U : Finset (Fin 4), U.Nonempty ∧
      ((pathGraph 4).induce (U : Set (Fin 4))).IsVertexConnected 2 := by
  rintro ⟨U, -, hvc⟩
  have hcard : 3 ≤ U.card := by
    have hnat := hvc.add_one_le_natCard
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hnat
  have hec : ((pathGraph 4).induce (U : Set (Fin 4))).IsEdgeConnected 2 := hvc.isEdgeConnected
  have hnt : Nontrivial (U : Set (Fin 4)) :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (by simp only [SetLike.coe_sort_coe, Fintype.card_coe]; omega)
  have hmin := hec.le_minDegree
  norm_cast at hmin
  have hle_ind : ∀ u : (U : Set (Fin 4)),
      ((pathGraph 4).induce (U : Set (Fin 4))).degree u ≤ (pathGraph 4).degree u.val := by
    intro u
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun w hw ↦ by
        rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢
        exact hw)
      Subtype.val_injective.injOn
  have h03 : (0 : Fin 4) ∈ U ∨ (3 : Fin 4) ∈ U := by
    by_contra hneither
    rw [not_or] at hneither
    have hsub : U ⊆ ({1, 2} : Finset (Fin 4)) := by
      intro x hx
      fin_cases x <;> simp_all
    have := Finset.card_le_card hsub
    have h2 : ({1, 2} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
    omega
  rcases h03 with h0 | h3
  · have hge := hmin.trans (((pathGraph 4).induce (U : Set (Fin 4))).minDegree_le_degree ⟨0, h0⟩)
    have hle := (hle_ind ⟨0, h0⟩).trans (by decide : (pathGraph 4).degree 0 ≤ 1)
    omega
  · have hge := hmin.trans (((pathGraph 4).induce (U : Set (Fin 4))).minDegree_le_degree ⟨3, h3⟩)
    have hle := (hle_ind ⟨3, h3⟩).trans (by decide : (pathGraph 4).degree 3 ≤ 1)
    omega

end Examples

end SimpleGraph
