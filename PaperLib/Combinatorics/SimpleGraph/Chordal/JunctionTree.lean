module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Junction Trees, Clique-Overlap Defects, and the Buneman–Gavril Characterization of Chordal Graphs

This module develops maximal-clique diagnostics, junction trees (clique trees), singleton edge
separators, and the Buneman–Gavril–Blair–Peyton characterization of finite chordal graphs:

1. **Maximal cliques and diagnostic defects**: on a finite simple graph `G`, `maximalCliquesFinset`
   collects all inclusion-maximal cliques, `cliqueOverlapDefect` measures
   $\max_{C \ne C'} \max(0, |C \cap C'| - 1)$, `cliqueDegree` counts maximal cliques containing a
   vertex, and `cliqueDegreeDefect` measures $\max_v \max(0, |\{C \in \mathcal{C}(G) : v \in C\}|
   - 2)$, each with exact vanishing characterizations and isomorphism invariance.
2. **Junction trees and singleton separators**: `IsJunctionTree G T bag` packages a tree
   decomposition `(T, bag)` whose bags biject onto the inclusion-maximal cliques of `G`, and
   `HasSingletonSeparators T bag` requires every tree edge `i ~ j` to have `|bag i ∩ bag j| = 1`.
3. **Buneman–Gavril–Blair–Peyton theorem**: every graph admitting a clique-bagged tree
   decomposition (hence any junction tree) is chordal across arbitrary vertex types, and conversely
   every finite chordal graph admits a junction tree indexed canonically by `maximalCliquesFinset`.
4. **Edge separators and singleton-separator equivalence**: pairwise bag intersections are
   contained in every edge separator along the connecting tree path; on a connected graph every
   edge separator is nonempty, giving `HasSingletonSeparators T bag ↔ G.cliqueOverlapDefect = 0`.
5. **Concrete separation witnesses**: `pathGraph 3`, `diamondGraph`, and `cycleGraph 4`.

## Main declarations

- `SimpleGraph.maximalCliquesFinset`, `SimpleGraph.cliqueOverlapDefect`,
  `SimpleGraph.cliqueDegree`, `SimpleGraph.cliqueDegreeDefect`
- `SimpleGraph.IsJunctionTree`, `SimpleGraph.HasSingletonSeparators`
- `SimpleGraph.IsTreeDecomposition.isChordal_of_forall_isClique`,
  `SimpleGraph.IsJunctionTree.isChordal`,
  `SimpleGraph.IsChordal.exists_isJunctionTree_on_maximalCliques`,
  `SimpleGraph.isChordal_iff_exists_isJunctionTree_on_maximalCliques`,
  `SimpleGraph.isChordal_iff_exists_isJunctionTree`
- `SimpleGraph.IsTreeDecomposition.inter_subset_of_mem_path`,
  `SimpleGraph.IsJunctionTree.inter_nonempty_of_connected_of_adj`,
  `SimpleGraph.IsJunctionTree.subsingleton_inter_of_hasSingletonSeparators`,
  `SimpleGraph.IsJunctionTree.hasSingletonSeparators_iff_cliqueOverlapDefect_eq_zero`

## References

* Matthieu Latapy, Thi Ha Duong Phan, Christophe Crespelle, Thanh Qui Nguyen, *Termination of
  Multipartite Graph Series Arising from Complex Network Modelling*, arXiv:2103.04447 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section MaximalCliques

variable {V W : Type*}

/-! ### Maximal cliques finset and diagnostic defects -/

/-- `C` is an inclusion-maximal clique of `G` iff `C` is a clique and every vertex outside `C` is
non-adjacent to some vertex in `C`. -/
theorem maximal_isClique_iff_forall_notMem_exists_not_adj {G : SimpleGraph V} {C : Set V} :
    Maximal G.IsClique C ↔ G.IsClique C ∧ ∀ x ∉ C, ∃ y ∈ C, ¬ G.Adj x y := by
  refine ⟨fun ⟨hCl, hMax⟩ ↦ ⟨hCl, fun x hx ↦ ?_⟩, fun ⟨hCl, hExt⟩ ↦ ⟨hCl, fun T hT hCT x hxT ↦ ?_⟩⟩
  · by_contra! hall
    exact hx (hMax (isClique_insert.mpr ⟨hCl, fun y hy _ ↦ hall y hy⟩)
      (Set.subset_insert x C) (Set.mem_insert x C))
  · by_contra hxC; obtain ⟨y, hyC, hnadj⟩ := hExt x hxC
    exact hnadj (hT hxT (hCT hyC) fun h ↦ hxC (h ▸ hyC))

/-- Graph isomorphisms preserve and reflect inclusion-maximal cliques. -/
theorem Iso.maximal_isClique_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {C : Set V} : Maximal H.IsClique (e '' C) ↔ Maximal G.IsClique C := by
  have hcl {S : Set V} : H.IsClique (e '' S) ↔ G.IsClique S :=
    ⟨fun h _ ha _ hb hne ↦ e.map_adj_iff.mp (h ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩ (e.injective.ne hne)),
      fun h ↦ by
        rintro _ ⟨_, ha, rfl⟩ _ ⟨_, hb, rfl⟩ hne
        exact e.map_adj_iff.mpr (h ha hb (e.injective.ne_iff.mp hne))⟩
  refine ⟨fun ⟨hC, hM⟩ ↦ ⟨hcl.mp hC, fun T hT hCT x hx ↦
      e.injective.mem_set_image.mp (hM (hcl.mpr hT) (Set.image_mono hCT) ⟨x, hx, rfl⟩)⟩,
    fun ⟨hC, hM⟩ ↦ ⟨hcl.mpr hC, fun T hT hCT y hy ↦ ?_⟩⟩
  have hPre : G.IsClique (e.symm '' T) := by
    rintro _ ⟨_, ha, rfl⟩ _ ⟨_, hb, rfl⟩ hne
    exact e.symm.map_adj_iff.mpr (hT ha hb (e.symm.injective.ne_iff.mp hne))
  exact ⟨e.symm y, hM hPre (fun x hx ↦ ⟨e x, hCT ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩)
    ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

section FiniteDefects

variable [Fintype V] {G : SimpleGraph V}

/-- The finset of all inclusion-maximal cliques of a finite simple graph `G`. -/
noncomputable def maximalCliquesFinset (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun C : Finset V ↦ Maximal G.IsClique (C : Set V)

/-- Unfolding identity for `SimpleGraph.maximalCliquesFinset` with any decidability instance. -/
theorem maximalCliquesFinset_def (G : SimpleGraph V)
    [DecidablePred fun C : Finset V ↦ Maximal G.IsClique (C : Set V)] :
    G.maximalCliquesFinset =
      Finset.univ.filter fun C : Finset V ↦ Maximal G.IsClique (C : Set V) := by
  rw [maximalCliquesFinset]; ext C; simp

@[simp, grind =]
theorem mem_maximalCliquesFinset_iff {C : Finset V} :
    C ∈ G.maximalCliquesFinset ↔ Maximal G.IsClique (C : Set V) := by
  classical simp [maximalCliquesFinset_def]

/-- Every member of `G.maximalCliquesFinset` is an inclusion-maximal clique of `G`. -/
theorem maximal_isClique_of_mem_maximalCliquesFinset {C : Finset V}
    (hC : C ∈ G.maximalCliquesFinset) : Maximal G.IsClique (C : Set V) :=
  mem_maximalCliquesFinset_iff.mp hC

/-- Every member of `G.maximalCliquesFinset` is a clique of `G`. -/
theorem isClique_of_mem_maximalCliquesFinset {C : Finset V}
    (hC : C ∈ G.maximalCliquesFinset) : G.IsClique (C : Set V) :=
  (maximal_isClique_of_mem_maximalCliquesFinset hC).prop

/-- Every clique `S` of a finite graph `G` extends to a maximal clique in `maximalCliquesFinset`. -/
theorem exists_mem_maximalCliquesFinset_of_isClique {S : Finset V} (hS : G.IsClique (S : Set V)) :
    ∃ C ∈ G.maximalCliquesFinset, S ⊆ C := by
  classical
  obtain ⟨C, hCmem, hCmax⟩ :=
    (Finset.univ.filter fun C : Finset V ↦ S ⊆ C ∧ G.IsClique (C : Set V)).exists_max_image
      Finset.card ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hS⟩⟩
  obtain ⟨-, hSC, hCcl⟩ := Finset.mem_filter.mp hCmem
  refine ⟨C, mem_maximalCliquesFinset_iff.mpr ⟨hCcl, fun T hTcl hCT ↦ ?_⟩, hSC⟩
  let Tf : Finset V := (Set.toFinite T).toFinset
  have hTf_coe : (Tf : Set V) = T := Set.Finite.coe_toFinset _
  have hCTf : C ⊆ Tf := Finset.coe_subset.mp (hTf_coe.symm ▸ hCT)
  rw [← hTf_coe, ← Finset.eq_of_subset_of_card_le hCTf
    (hCmax Tf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSC.trans hCTf, hTf_coe.symm ▸ hTcl⟩))]

/-- The *clique-overlap defect* `G.cliqueOverlapDefect` is the maximum of `|C₁ ∩ C₂| - 1` over all
distinct pairs of inclusion-maximal cliques `C₁ ≠ C₂` of `G`. -/
noncomputable def cliqueOverlapDefect (G : SimpleGraph V) : ℕ := by
  classical
  exact (G.maximalCliquesFinset ×ˢ G.maximalCliquesFinset).sup fun p ↦
    if p.1 ≠ p.2 then (p.1 ∩ p.2).card - 1 else 0

/-- Unfolding identity for `SimpleGraph.cliqueOverlapDefect` using any `DecidableEq V`. -/
theorem cliqueOverlapDefect_def [DecidableEq V] (G : SimpleGraph V) :
    G.cliqueOverlapDefect =
      (G.maximalCliquesFinset ×ˢ G.maximalCliquesFinset).sup fun p ↦
        if p.1 ≠ p.2 then (p.1 ∩ p.2).card - 1 else 0 := by
  rw [cliqueOverlapDefect]; refine Finset.sup_congr rfl fun p _ ↦ ?_
  by_cases h : p.1 = p.2
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]; congr 2; ext x; simp

/-- `G.cliqueOverlapDefect = 0` iff every two distinct maximal cliques intersect in `≤ 1` vertex. -/
theorem cliqueOverlapDefect_eq_zero_iff [DecidableEq V] :
    G.cliqueOverlapDefect = 0 ↔
      ∀ C₁ ∈ G.maximalCliquesFinset, ∀ C₂ ∈ G.maximalCliquesFinset,
        C₁ ≠ C₂ → (C₁ ∩ C₂).card ≤ 1 := by
  rw [cliqueOverlapDefect_def, ← Nat.le_zero, Finset.sup_le_iff]
  simp only [Finset.mem_product, Prod.forall, ne_eq]
  refine ⟨fun h C₁ h₁ C₂ h₂ hne ↦ ?_, fun h C₁ C₂ ⟨h₁, h₂⟩ ↦ ?_⟩
  · have := h C₁ C₂ ⟨h₁, h₂⟩; simp only [hne, not_false_eq_true, ↓reduceIte] at this; omega
  · by_cases heq : C₁ = C₂ <;> [simp [heq]; (have := h C₁ h₁ C₂ h₂ heq; simp [heq]; omega)]

/-- `DecidableEq`-free characterization of `G.cliqueOverlapDefect = 0`. -/
theorem cliqueOverlapDefect_eq_zero_iff_subsingleton :
    G.cliqueOverlapDefect = 0 ↔
      ∀ C₁ ∈ G.maximalCliquesFinset, ∀ C₂ ∈ G.maximalCliquesFinset,
        C₁ ≠ C₂ → ((C₁ : Set V) ∩ C₂).Subsingleton := by
  classical
  rw [cliqueOverlapDefect_eq_zero_iff]
  refine forall₄_congr fun _ _ _ _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← Finset.coe_inter, Finset.card_le_one]; rfl

/-- The *clique degree* `G.cliqueDegree v` is the number of maximal cliques containing `v`. -/
noncomputable def cliqueDegree (G : SimpleGraph V) (v : V) : ℕ := by
  classical exact (G.maximalCliquesFinset.filter (v ∈ ·)).card

/-- Unfolding identity for `SimpleGraph.cliqueDegree` using any `DecidableEq V`. -/
theorem cliqueDegree_def [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.cliqueDegree v = (G.maximalCliquesFinset.filter (v ∈ ·)).card := by
  rw [cliqueDegree]; congr 1; ext C; simp

/-- Every vertex of a finite simple graph lies in at least one inclusion-maximal clique. -/
theorem cliqueDegree_pos (G : SimpleGraph V) (v : V) : 0 < G.cliqueDegree v := by
  classical
  rw [cliqueDegree_def, Finset.card_pos]
  obtain ⟨C, hC, hvC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp)
  exact ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.singleton_subset_iff.mp hvC⟩⟩

/-- The *clique-degree defect* `G.cliqueDegreeDefect` is `sup_v (G.cliqueDegree v - 2)`. -/
noncomputable def cliqueDegreeDefect (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun v : V ↦ G.cliqueDegree v - 2

lemma cliqueDegreeDefect_def (G : SimpleGraph V) :
    G.cliqueDegreeDefect = Finset.univ.sup fun v : V ↦ G.cliqueDegree v - 2 := rfl

/-- `G.cliqueDegreeDefect = 0` iff every vertex lies in at most two maximal cliques. -/
theorem cliqueDegreeDefect_eq_zero_iff :
    G.cliqueDegreeDefect = 0 ↔ ∀ v : V, G.cliqueDegree v ≤ 2 := by
  rw [cliqueDegreeDefect_def, ← Nat.le_zero, Finset.sup_le_iff]
  exact ⟨fun h v ↦ by have := h v (Finset.mem_univ v); omega, fun h v _ ↦ by have := h v; omega⟩

end FiniteDefects

section IsoDefects

variable [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Mapping `G.maximalCliquesFinset` along `e : G ≃g H` yields `H.maximalCliquesFinset`. -/
theorem Iso.maximalCliquesFinset_map (e : G ≃g H) :
    G.maximalCliquesFinset.map ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩ =
      H.maximalCliquesFinset := by
  ext D; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_maximalCliquesFinset_iff]
  refine ⟨fun ⟨C, hC, hEq⟩ ↦ hEq ▸ (Finset.coe_map .. ▸ e.maximal_isClique_image_iff.mpr hC),
    fun hD ↦ ⟨D.map e.symm.toEquiv.toEmbedding,
      Finset.coe_map .. ▸ e.symm.maximal_isClique_image_iff.mpr hD, ?_⟩⟩
  ext w; simp only [Finset.mem_map_equiv]
  change e (e.symm w) ∈ D ↔ w ∈ D
  rw [e.apply_symm_apply]

private lemma Iso.cliqueOverlapDefect_le (e : G ≃g H) :
    G.cliqueOverlapDefect ≤ H.cliqueOverlapDefect := by
  classical
  rw [cliqueOverlapDefect_def, cliqueOverlapDefect_def, ← e.maximalCliquesFinset_map]
  let f : Finset V ↪ Finset W := ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩
  rw [Finset.sup_le_iff]; rintro ⟨C₁, C₂⟩ hmem
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hmem
  refine le_trans ?_ (Finset.le_sup (b := (f C₁, f C₂))
    (Finset.mem_product.mpr ⟨Finset.mem_map_of_mem f h₁, Finset.mem_map_of_mem f h₂⟩))
  by_cases hne : C₁ = C₂
  · simp [hne]
  · simp only [hne, f.injective.ne hne, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [show f C₁ ∩ f C₂ = (C₁ ∩ C₂).map e.toEquiv.toEmbedding by ext w; simp [f], Finset.card_map]

/-- Graph isomorphisms preserve `SimpleGraph.cliqueOverlapDefect`. -/
theorem Iso.cliqueOverlapDefect_eq (e : G ≃g H) :
    G.cliqueOverlapDefect = H.cliqueOverlapDefect :=
  le_antisymm e.cliqueOverlapDefect_le e.symm.cliqueOverlapDefect_le

/-- Graph isomorphisms preserve `SimpleGraph.cliqueDegree`. -/
theorem Iso.cliqueDegree_eq (e : G ≃g H) (v : V) : H.cliqueDegree (e v) = G.cliqueDegree v := by
  classical
  rw [cliqueDegree_def, cliqueDegree_def, ← e.maximalCliquesFinset_map]
  let f : Finset V ↪ Finset W := ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩
  rw [show (G.maximalCliquesFinset.map f).filter (e v ∈ ·) =
      (G.maximalCliquesFinset.filter (v ∈ ·)).map f by
    ext D; simp only [Finset.mem_filter, Finset.mem_map]
    exact ⟨fun ⟨⟨C, hC, hEq⟩, hv⟩ ↦ ⟨C, ⟨hC, by
        have hv' : e.symm (e v) ∈ C := Finset.mem_map_equiv.mp (show e v ∈ f C from hEq ▸ hv)
        rwa [e.symm_apply_apply] at hv'⟩, hEq⟩,
      fun ⟨C, ⟨hC, hv⟩, hEq⟩ ↦ ⟨⟨C, hC, hEq⟩, hEq ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩⟩,
    Finset.card_map]

/-- Graph isomorphisms preserve `SimpleGraph.cliqueDegreeDefect`. -/
theorem Iso.cliqueDegreeDefect_eq (e : G ≃g H) :
    G.cliqueDegreeDefect = H.cliqueDegreeDefect := by
  rw [cliqueDegreeDefect_def, cliqueDegreeDefect_def]
  refine le_antisymm (Finset.sup_le fun v _ ↦ ?_) (Finset.sup_le fun w _ ↦ ?_)
  · rw [← e.cliqueDegree_eq v]
    exact Finset.le_sup (f := fun w ↦ H.cliqueDegree w - 2) (Finset.mem_univ (e v))
  · rw [← e.symm.cliqueDegree_eq w]
    exact Finset.le_sup (f := fun v ↦ G.cliqueDegree v - 2) (Finset.mem_univ (e.symm w))

end IsoDefects

end MaximalCliques

section JunctionTree

variable {V W I J : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {T : SimpleGraph I} {T' : SimpleGraph J} {bag : I → Set V}

/-! ### Junction trees and singleton separators -/

/-- `(T, bag)` is a *junction tree* (or *clique tree*) of `G` if `(T, bag)` is a tree decomposition
of `G` such that `bag` bijects onto the inclusion-maximal cliques of `G`. -/
def IsJunctionTree (G : SimpleGraph V) (T : SimpleGraph I) (bag : I → Set V) : Prop :=
  G.IsTreeDecomposition T bag ∧ Function.Injective bag ∧
    (∀ i : I, Maximal G.IsClique (bag i)) ∧
    (∀ C : Set V, Maximal G.IsClique C → ∃ i : I, bag i = C)

lemma isJunctionTree_def (G : SimpleGraph V) (T : SimpleGraph I) (bag : I → Set V) :
    G.IsJunctionTree T bag = (G.IsTreeDecomposition T bag ∧ Function.Injective bag ∧
      (∀ i : I, Maximal G.IsClique (bag i)) ∧
      (∀ C : Set V, Maximal G.IsClique C → ∃ i : I, bag i = C)) := rfl

@[simp, grind =]
lemma isJunctionTree_iff : G.IsJunctionTree T bag ↔ G.IsTreeDecomposition T bag ∧
    Function.Injective bag ∧ (∀ i : I, Maximal G.IsClique (bag i)) ∧
    (∀ C : Set V, Maximal G.IsClique C → ∃ i : I, bag i = C) := Iff.rfl

/-- Every junction tree is a tree decomposition. -/
theorem IsJunctionTree.isTreeDecomposition (h : G.IsJunctionTree T bag) :
    G.IsTreeDecomposition T bag := h.1

/-- The underlying index graph of a junction tree is a tree. -/
theorem IsJunctionTree.isTree (h : G.IsJunctionTree T bag) : T.IsTree := h.1.isTree

/-- The bag assignment of a junction tree is injective. -/
theorem IsJunctionTree.bag_injective (h : G.IsJunctionTree T bag) : Function.Injective bag := h.2.1

/-- Every bag of a junction tree is an inclusion-maximal clique of `G`. -/
theorem IsJunctionTree.bag_maximal_isClique (h : G.IsJunctionTree T bag) (i : I) :
    Maximal G.IsClique (bag i) := h.2.2.1 i

/-- Every bag of a junction tree is a clique of `G`. -/
theorem IsJunctionTree.bag_isClique (h : G.IsJunctionTree T bag) (i : I) :
    G.IsClique (bag i) := (h.bag_maximal_isClique i).prop

/-- Every inclusion-maximal clique of `G` appears as a bag of any junction tree. -/
theorem IsJunctionTree.exists_bag_eq_of_maximal_isClique (h : G.IsJunctionTree T bag) {C : Set V}
    (hC : Maximal G.IsClique C) : ∃ i : I, bag i = C := h.2.2.2 C hC

/-- Reindexing a junction tree along a tree isomorphism `e : T' ≃g T` preserves `IsJunctionTree`. -/
theorem IsJunctionTree.comap_treeIso (h : G.IsJunctionTree T bag) (e : T' ≃g T) :
    G.IsJunctionTree T' (bag ∘ e) :=
  ⟨h.isTreeDecomposition.comap_treeIso e, h.bag_injective.comp e.injective,
    fun j ↦ h.bag_maximal_isClique (e j), fun C hC ↦
      let ⟨i, hi⟩ := h.exists_bag_eq_of_maximal_isClique hC; ⟨e.symm i, by simp [hi]⟩⟩

/-- Transporting a junction tree of `G` along `e : G ≃g H` yields a junction tree of `H`. -/
theorem IsJunctionTree.map_iso (h : G.IsJunctionTree T bag) (e : G ≃g H) :
    H.IsJunctionTree T (fun i ↦ e '' bag i) := by
  refine ⟨⟨h.isTree, ?_, ?_, ?_⟩, fun _ _ hij ↦
      h.bag_injective ((Set.image_injective.mpr e.injective) hij),
    fun i ↦ e.maximal_isClique_image_iff.mpr (h.bag_maximal_isClique i), fun C hC ↦ ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := h.isTreeDecomposition.exists_mem_of_vertex (e.symm w)
    exact ⟨i, e.symm w, hi, e.apply_symm_apply w⟩
  · intro u v hadj
    obtain ⟨i, hu, hv⟩ := h.isTreeDecomposition.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    exact ⟨i, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · intro w
    have hset : {i : I | w ∈ e '' bag i} = {i : I | e.symm w ∈ bag i} := by
      ext i; exact ⟨fun ⟨_, hx, hfx⟩ ↦ by rw [← hfx]; simpa using hx,
        fun hi ↦ ⟨e.symm w, hi, e.apply_symm_apply w⟩⟩
    change (T.induce {i : I | w ∈ e '' bag i}).Preconnected
    rw [hset]; exact h.isTreeDecomposition.preconnected_fiber (e.symm w)
  · obtain ⟨i, hi⟩ := h.exists_bag_eq_of_maximal_isClique (e.symm.maximal_isClique_image_iff.mpr hC)
    exact ⟨i, by dsimp only; rw [hi]; ext w; simp⟩

/-- `(T, bag)` *has singleton separators* if every edge `i ~ j` of `T` satisfies
`∃! v, v ∈ bag i ∧ v ∈ bag j`. -/
def HasSingletonSeparators (T : SimpleGraph I) (bag : I → Set V) : Prop :=
  ∀ ⦃i j : I⦄, T.Adj i j → ∃! v : V, v ∈ bag i ∧ v ∈ bag j

lemma hasSingletonSeparators_def (T : SimpleGraph I) (bag : I → Set V) :
    HasSingletonSeparators T bag = ∀ ⦃i j : I⦄, T.Adj i j → ∃! v : V, v ∈ bag i ∧ v ∈ bag j := rfl

@[simp, grind =]
lemma hasSingletonSeparators_iff :
    HasSingletonSeparators T bag ↔ ∀ ⦃i j : I⦄, T.Adj i j → ∃! v : V, v ∈ bag i ∧ v ∈ bag j :=
  Iff.rfl

/-- `HasSingletonSeparators T bag` iff every tree edge separator equals a singleton `{v}`. -/
theorem hasSingletonSeparators_iff_exists_inter_eq_singleton :
    HasSingletonSeparators T bag ↔ ∀ ⦃i j : I⦄, T.Adj i j → ∃ v : V, bag i ∩ bag j = {v} := by
  refine ⟨fun h _ _ hadj ↦ ?_, fun h i j hadj ↦ ?_⟩
  · obtain ⟨v, hv, huniq⟩ := h hadj
    exact ⟨v, Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx.symm ▸ hv⟩⟩
  · obtain ⟨v, hv⟩ := h hadj
    have hmem : v ∈ bag i ∩ bag j := hv.symm ▸ Set.mem_singleton v
    exact ⟨v, hmem, fun x hx ↦ Set.mem_singleton_iff.mp (hv ▸ hx)⟩

/-- Under `HasSingletonSeparators T bag`, every edge separator is a subsingleton. -/
theorem HasSingletonSeparators.subsingleton_inter (h : HasSingletonSeparators T bag) {i j : I}
    (hadj : T.Adj i j) : (bag i ∩ bag j).Subsingleton := by
  obtain ⟨v, -, huniq⟩ := h hadj; exact fun x hx y hy ↦ (huniq x hx).trans (huniq y hy).symm

/-- Under `HasSingletonSeparators T bag`, every edge separator is nonempty. -/
theorem HasSingletonSeparators.nonempty_inter (h : HasSingletonSeparators T bag) {i j : I}
    (hadj : T.Adj i j) : (bag i ∩ bag j).Nonempty := let ⟨v, hv, _⟩ := h hadj; ⟨v, hv⟩

/-- Under `HasSingletonSeparators T bag`, every edge separator has `ncard = 1`. -/
theorem HasSingletonSeparators.ncard_inter_eq_one (h : HasSingletonSeparators T bag) {i j : I}
    (hadj : T.Adj i j) : (bag i ∩ bag j).ncard = 1 := by
  obtain ⟨v, hv⟩ := hasSingletonSeparators_iff_exists_inter_eq_singleton.mp h hadj
  rw [hv, Set.ncard_singleton]

/-- For finset-valued bags with singleton separators, every edge separator has `card = 1`. -/
theorem HasSingletonSeparators.card_inter_eq_one [DecidableEq V] {C : I → Finset V}
    (h : HasSingletonSeparators T fun i ↦ (C i : Set V)) {i j : I} (hadj : T.Adj i j) :
    (C i ∩ C j).card = 1 := by
  have hncard := h.ncard_inter_eq_one hadj
  rwa [← Finset.coe_inter, Set.ncard_coe_finset] at hncard

/-- Reindexing along a tree isomorphism preserves `HasSingletonSeparators`. -/
theorem HasSingletonSeparators.comap_treeIso (h : HasSingletonSeparators T bag) (e : T' ≃g T) :
    HasSingletonSeparators T' (bag ∘ e) := fun _ _ hadj ↦ h (e.map_adj_iff.mpr hadj)

/-- Pushing bags forward along an injective map preserves `HasSingletonSeparators`. -/
theorem HasSingletonSeparators.map_injective (h : HasSingletonSeparators T bag) {f : V → W}
    (hf : Function.Injective f) : HasSingletonSeparators T (fun i ↦ f '' bag i) := by
  rw [hasSingletonSeparators_iff_exists_inter_eq_singleton] at h ⊢
  intro i j hadj; obtain ⟨v, hv⟩ := h hadj
  exact ⟨f v, by rw [← Set.image_inter hf, hv, Set.image_singleton]⟩

end JunctionTree

section Characterization

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-! ### Buneman–Gavril–Blair–Peyton characterization of chordal graphs -/

/-- **Buneman–Gavril sufficiency (arbitrary vertex types)**: any simple graph `G` admitting a tree
decomposition whose bags are cliques is chordal. -/
theorem IsTreeDecomposition.isChordal_of_forall_isClique (hTD : G.IsTreeDecomposition T bag)
    (hcl : ∀ i : I, G.IsClique (bag i)) : G.IsChordal := by
  intro u c hc hlen hcl_c
  let S₃ : Set V := {x | ∃ k : ℕ, 2 ≤ k ∧ k ≤ c.length - 1 ∧ c.getVert k = x}
  have hconn₃ : (G.induce S₃).Connected := by
    have to_two : ∀ (k : ℕ) (hk2 : 2 ≤ k) (hkl : k ≤ c.length - 1),
        (G.induce S₃).Reachable ⟨c.getVert 2, 2, le_rfl, by omega, rfl⟩
          ⟨c.getVert k, k, hk2, hkl, rfl⟩ := by
      intro k hk2 hkl; obtain ⟨d, rfl⟩ : ∃ d, k = 2 + d := ⟨k - 2, by omega⟩
      induction d with
      | zero => exact .refl _
      | succ d ih =>
        exact (ih (by omega) (by omega)).trans (Adj.reachable (c.adj_getVert_succ (by omega)))
    refine (connected_iff _).mpr ⟨?_, ⟨⟨c.getVert 2, 2, le_rfl, by omega, rfl⟩⟩⟩
    rintro ⟨_, k₁, hk₁, hk₁', rfl⟩ ⟨_, k₂, hk₂, hk₂', rfl⟩
    exact (to_two k₁ hk₁ hk₁').symm.trans (to_two k₂ hk₂ hk₂')
  let F : Fin 3 → Set I := fun
    | 0 => {t : I | u ∈ bag t} | 1 => {t : I | c.getVert 1 ∈ bag t} | 2 => bagFiber bag S₃
  have hpre : ∀ a : Fin 3, (T.induce (F a)).Preconnected := fun a ↦ by
    fin_cases a; exacts [hTD.preconnected_fiber _, hTD.preconnected_fiber _,
      (hTD.connected_bagFiber hconn₃).preconnected]
  have hpen : G.Adj (c.getVert (c.length - 1)) u := by
    simpa [Walk.penultimate] using c.adj_penultimate hc.not_nil
  obtain ⟨t₀₁, ht₀₁⟩ := hTD.exists_bag_of_adj
    (show G.Adj u (c.getVert 1) by simpa using c.adj_getVert_succ (i := 0) (by omega))
  obtain ⟨t₁₂, ht₁₂⟩ := hTD.exists_bag_of_adj (c.adj_getVert_succ (i := 1) (by omega))
  obtain ⟨t₂₀, ht₂₀⟩ := hTD.exists_bag_of_adj hpen
  have hm2 : c.getVert 2 ∈ S₃ := ⟨2, le_rfl, by omega, rfl⟩
  have hmp : c.getVert (c.length - 1) ∈ S₃ := ⟨c.length - 1, by omega, le_rfl, rfl⟩
  have hinter : ∀ a b : Fin 3, (F a ∩ F b).Nonempty := fun a b ↦ by
    fin_cases a <;> fin_cases b
    exacts [⟨t₀₁, ht₀₁.1, ht₀₁.1⟩, ⟨t₀₁, ht₀₁.1, ht₀₁.2⟩, ⟨t₂₀, ht₂₀.2, _, ht₂₀.1, hmp⟩,
      ⟨t₀₁, ht₀₁.2, ht₀₁.1⟩, ⟨t₀₁, ht₀₁.2, ht₀₁.2⟩, ⟨t₁₂, ht₁₂.1, _, ht₁₂.2, hm2⟩,
      ⟨t₂₀, ⟨_, ht₂₀.1, hmp⟩, ht₂₀.2⟩, ⟨t₁₂, ⟨_, ht₁₂.2, hm2⟩, ht₁₂.1⟩,
      ⟨t₁₂, ⟨_, ht₁₂.2, hm2⟩, ⟨_, ht₁₂.2, hm2⟩⟩]
  obtain ⟨t, ht⟩ := hTD.isTree.iInter_nonempty_of_preconnected hpre hinter
  obtain ⟨_, hkt, k, hk2, hkl, rfl⟩ := Set.mem_iInter.mp ht 2
  by_cases hk_two : k = 2
  · subst hk_two; obtain ⟨hne, hnotMem⟩ := isCycle_getVert_zero_two_notMem_edges hc hlen
    exact hnotMem (hcl_c.mem_edges c.start_mem_support (c.getVert_mem_support 2)
      (hcl t (Set.mem_iInter.mp ht 0) hkt hne))
  · have hne1k : c.getVert 1 ≠ c.getVert k := fun h ↦ by
      have := hc.getVert_injOn' (by simp; omega) (by simp; omega) h; omega
    obtain ⟨r, hr, heq⟩ := c.mk_mem_edges_iff_exists.mp
      (hcl_c.mem_edges (c.getVert_mem_support 1) (c.getVert_mem_support k)
        (hcl t (Set.mem_iInter.mp ht 1) hkt hne1k))
    rcases Sym2.eq_iff.mp heq with ⟨hr1, hrk⟩ | ⟨hrk, hr1⟩
    · rw [hc.getVert_injOn' (by simp; omega) (by simp; omega) hr1] at hrk
      have := hc.getVert_injOn' (by simp; omega) (by simp; omega) hrk; omega
    · rw [hc.getVert_injOn' (by simp; omega) (by simp; omega) hrk] at hr1
      by_cases hlast : k + 1 = c.length
      · rw [hlast, c.getVert_length] at hr1
        have := hc.getVert_injOn' (by simp; omega) (by simp; omega) (c.getVert_zero.trans hr1)
        omega
      · have := hc.getVert_injOn' (by simp; omega) (by simp; omega) hr1; omega

/-- Every simple graph admitting a junction tree is chordal. -/
theorem IsJunctionTree.isChordal (h : G.IsJunctionTree T bag) : G.IsChordal :=
  h.isTreeDecomposition.isChordal_of_forall_isClique h.bag_isClique

/-- Any junction tree of a finite graph `G` reindexes onto `G.maximalCliquesFinset`. -/
theorem IsJunctionTree.exists_on_maximalCliques [Fintype V] (h : G.IsJunctionTree T bag) :
    ∃ T' : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
      G.IsJunctionTree T' (fun C ↦ (C.val : Set V)) := by
  let toMax : I → {C : Finset V // C ∈ G.maximalCliquesFinset} := fun i ↦
    ⟨(Set.toFinite (bag i)).toFinset, mem_maximalCliquesFinset_iff.mpr
      ((Set.Finite.coe_toFinset _).symm ▸ h.bag_maximal_isClique i)⟩
  have hbij : Function.Bijective toMax :=
    ⟨fun i j hij ↦ h.bag_injective <| by
        simpa [toMax] using congrArg (fun x ↦ (x.val : Set V)) hij,
      fun ⟨_, hC⟩ ↦ by
        obtain ⟨i, hi⟩ := h.exists_bag_eq_of_maximal_isClique (mem_maximalCliquesFinset_iff.mp hC)
        exact ⟨i, Subtype.ext (Finset.coe_injective ((Set.Finite.coe_toFinset _).trans hi))⟩⟩
  let e : {C : Finset V // C ∈ G.maximalCliquesFinset} ≃ I := (Equiv.ofBijective toMax hbij).symm
  have hbag_eq : bag ∘ e = fun C ↦ (C.val : Set V) := funext fun C ↦ by
    have hval : (toMax (e C)).val = C.val :=
      congrArg Subtype.val ((Equiv.ofBijective toMax hbij).apply_symm_apply C)
    exact (Set.Finite.coe_toFinset (Set.toFinite (bag (e C)))).symm.trans
      (congrArg ((↑) : Finset V → Set V) hval)
  exact ⟨T.comap e, hbag_eq ▸ h.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }⟩

private def attachLeafTree {J : Type*} (T : SimpleGraph J) (t₀ : J) : SimpleGraph (Option J) where
  Adj | some x, some y => T.Adj x y | some x, none => x = t₀ | none, some y => y = t₀
      | none, none => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp [adj_comm]⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

private lemma isTree_attachLeafTree {J : Type*} {T : SimpleGraph J} (hT : T.IsTree) (t₀ : J) :
    (attachLeafTree T t₀).IsTree := by
  classical
  refine ⟨?_, fun a c hc ↦ ?_⟩
  · have to_t₀ : ∀ a : Option J, (attachLeafTree T t₀).Reachable (some t₀) a
      | none => Adj.reachable (rfl : (attachLeafTree T t₀).Adj (some t₀) none)
      | some x => let ⟨p⟩ := hT.connected t₀ x; ⟨p.map { toFun := some, map_rel' := id }⟩
    exact (connected_iff _).mpr ⟨fun a b ↦ (to_t₀ a).symm.trans (to_t₀ b), ⟨none⟩⟩
  · by_cases hnone : none ∈ c.support
    · have hc' := hc.rotate hnone; let cr := c.rotate none hnone
      have eq_t₀ : ∀ {z : Option J}, (attachLeafTree T t₀).Adj none z → z = some t₀
        | none, hz => hz.elim | some _, hz => congrArg some hz
      exact hc'.snd_ne_penultimate
        ((eq_t₀ (cr.adj_snd hc'.not_nil)).trans (eq_t₀ (cr.adj_penultimate hc'.not_nil).symm).symm)
    · have hsub : ∀ z ∈ c.support, z ∈ ({z : Option J | z.isSome} : Set _) := fun
        | none, hz => (hnone hz).elim | some _, _ => rfl
      let f : (attachLeafTree T t₀).induce {z | z.isSome} →g T :=
        { toFun := fun z ↦ z.val.get z.property
          map_rel' := fun {z₁ z₂} h ↦ by
            rcases z₁ with ⟨_ | _, h₁⟩ <;> rcases z₂ with ⟨_ | _, h₂⟩ <;>
              cases h₁ <;> cases h₂; exact h }
      have hfinj : Function.Injective f := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq ↦ by
        cases a₁ <;> cases a₂ <;> cases h₁ <;> cases h₂; exact Subtype.ext (congrArg some heq)
      exact hT.isAcyclic ((c.induce _ hsub).map f)
        ((Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)).map hfinj)

private lemma maximal_simplicial_closedNeighborhood {W : Type*} {H : SimpleGraph W} {v : W}
    (hv : H.IsSimplicial v) :
    Maximal H.IsClique (insert v (H.neighborSet v)) ∧
      ∀ K : Set W, Maximal H.IsClique K → v ∈ K → K = insert v (H.neighborSet v) := by
  have hNcl : H.IsClique (insert v (H.neighborSet v)) :=
    isClique_insert.mpr ⟨hv, fun _ hw _ ↦ hw⟩
  have hsub {K : Set W} (hK : H.IsClique K) (hvK : v ∈ K) : K ⊆ insert v (H.neighborSet v) :=
    fun w hw ↦ (em (w = v)).elim (· ▸ Set.mem_insert _ _)
      fun hne ↦ Set.mem_insert_of_mem _ (hK hvK hw (Ne.symm hne))
  exact ⟨⟨hNcl, fun _ hT hNT ↦ hsub hT (hNT (Set.mem_insert _ _))⟩,
    fun _ hK hvK ↦ Set.Subset.antisymm (hsub hK.prop hvK) (hK.le_of_ge hNcl (hsub hK.prop hvK))⟩

private lemma maximal_induce_compl_iff {W : Type*} {H : SimpleGraph W} {v : W}
    (hv : H.IsSimplicial v) {K' : Set ({v}ᶜ : Set W)}
    (hK' : Maximal (H.induce {v}ᶜ).IsClique K') :
    Maximal H.IsClique (Subtype.val '' K') ↔ K' ≠ {u : ({v}ᶜ : Set W) | H.Adj v u.val} := by
  let N' : Set ({v}ᶜ : Set W) := {u : ({v}ᶜ : Set W) | H.Adj v u.val}
  have hN'cl : (H.induce {v}ᶜ).IsClique N' := fun _ ha _ hb hne ↦
    hv ha hb (Subtype.coe_ne_coe.mpr hne)
  refine ⟨fun hMax hEq ↦ ?_, fun hne ↦ ⟨isClique_induce_iff.mp hK'.prop, fun T hT hKT ↦ ?_⟩⟩
  · subst hEq
    rcases hMax.le_of_ge (maximal_simplicial_closedNeighborhood hv).1.prop
      (fun _ ⟨_, hu, h⟩ ↦ h ▸ Set.mem_insert_of_mem _ hu) (Set.mem_insert _ _) with ⟨u, -, huv⟩
    exact u.property (Set.mem_singleton_iff.mpr huv)
  · by_cases hvT : v ∈ T
    · have hKsubN' : K' ⊆ N' := fun u hu ↦
        hT hvT (hKT ⟨u, hu, rfl⟩) (Ne.symm (Set.mem_compl_singleton_iff.mp u.property))
      exact (hne (Set.Subset.antisymm hKsubN' (hK'.le_of_ge hN'cl hKsubN'))).elim
    · let T' : Set ({v}ᶜ : Set W) := Subtype.val ⁻¹' T
      have hT'sub : T' ⊆ K' := hK'.le_of_ge
        (fun _ ha _ hb hne' ↦ hT ha hb (Subtype.coe_ne_coe.mpr hne')) (fun u hu ↦ hKT ⟨u, hu, rfl⟩)
      exact fun x hx ↦ ⟨⟨x, fun h ↦ hvT (h ▸ hx)⟩, hT'sub hx, rfl⟩

private lemma isJunctionTree_of_simplicial_lift {W J K : Type*} {H : SimpleGraph W} {v : W}
    (hv : H.IsSimplicial v) {T' : SimpleGraph J} {bag' : J → Set ({v}ᶜ : Set W)}
    (hJT' : (H.induce {v}ᶜ).IsJunctionTree T' bag') {T : SimpleGraph K} (hT : T.IsTree)
    {bag : K → Set W} {k₀ : K} (hbag₀ : bag k₀ = insert v (H.neighborSet v))
    (hother : ∀ k ≠ k₀, ∃ i : J, bag k = Subtype.val '' bag' i ∧
      bag' i ≠ {u : ({v}ᶜ : Set W) | H.Adj v u.val})
    (hcover : ∀ i : J, bag' i ≠ {u : ({v}ᶜ : Set W) | H.Adj v u.val} →
      ∃ k ≠ k₀, bag k = Subtype.val '' bag' i)
    (hinj : ∀ ⦃k₁ k₂ : K⦄, k₁ ≠ k₀ → k₂ ≠ k₀ → bag k₁ = bag k₂ → k₁ = k₂)
    (hfib : ∀ x : W, x ≠ v → (T.induce {k : K | x ∈ bag k}).Preconnected) :
    H.IsJunctionTree T bag := by
  let N' : Set ({v}ᶜ : Set W) := {u : ({v}ᶜ : Set W) | H.Adj v u.val}
  have hNmax := maximal_simplicial_closedNeighborhood hv
  have hnot_v {k : K} (hk : k ≠ k₀) : v ∉ bag k := by
    obtain ⟨i, hi, -⟩ := hother k hk; rw [hi]; rintro ⟨u, -, huv⟩; exact u.property huv
  have lift_bag (i : J) : ∃ k : K, Subtype.val '' bag' i ⊆ bag k := by
    by_cases hEq : bag' i = N'
    · refine ⟨k₀, ?_⟩; rw [hbag₀, hEq]; rintro _ ⟨u, hu, rfl⟩; exact Set.mem_insert_of_mem _ hu
    · obtain ⟨k, -, hk⟩ := hcover i hEq; exact ⟨k, hk.symm.subset⟩
  refine ⟨⟨hT, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxv : x = v
    · exact ⟨k₀, hbag₀.symm ▸ hxv ▸ Set.mem_insert _ _⟩
    · obtain ⟨i, hi⟩ := hJT'.isTreeDecomposition.exists_mem_of_vertex ⟨x, hxv⟩
      obtain ⟨k, hk⟩ := lift_bag i; exact ⟨k, hk ⟨⟨x, hxv⟩, hi, rfl⟩⟩
  · intro x y hadj
    by_cases hxv : x = v
    · subst hxv
      exact ⟨k₀, hbag₀.symm ▸ Set.mem_insert _ _, hbag₀.symm ▸ Set.mem_insert_of_mem _ hadj⟩
    · by_cases hyv : y = v
      · subst hyv
        exact ⟨k₀, hbag₀.symm ▸ Set.mem_insert_of_mem _ hadj.symm, hbag₀.symm ▸ Set.mem_insert _ _⟩
      · obtain ⟨i, hx, hy⟩ := hJT'.isTreeDecomposition.exists_bag_of_adj
          (u := ⟨x, hxv⟩) (v := ⟨y, hyv⟩) hadj
        obtain ⟨k, hk⟩ := lift_bag i; exact ⟨k, hk ⟨⟨x, hxv⟩, hx, rfl⟩, hk ⟨⟨y, hyv⟩, hy, rfl⟩⟩
  · intro x; by_cases hxv : x = v
    · subst hxv
      have hset : {k : K | x ∈ bag k} = {k₀} := Set.ext fun k ↦ by
        by_cases hk : k = k₀ <;> simp [hk, hbag₀, hnot_v]
      rw [hset]; exact Preconnected.of_subsingleton
    · exact hfib x hxv
  · intro k₁ k₂ hEq
    by_cases h1 : k₁ = k₀ <;> by_cases h2 : k₂ = k₀
    · exact h1.trans h2.symm
    · exact (hnot_v h2 (hEq ▸ h1 ▸ hbag₀.symm ▸ Set.mem_insert _ _)).elim
    · exact (hnot_v h1 (hEq.symm ▸ h2 ▸ hbag₀.symm ▸ Set.mem_insert _ _)).elim
    · exact hinj h1 h2 hEq
  · intro k; by_cases hk : k = k₀
    · exact hk ▸ hbag₀.symm ▸ hNmax.1
    · obtain ⟨i, hi, hne⟩ := hother k hk
      exact hi.symm ▸ (maximal_induce_compl_iff hv (hJT'.bag_maximal_isClique i)).mpr hne
  · intro C hC; by_cases hvC : v ∈ C
    · exact ⟨k₀, hbag₀.trans (hNmax.2 C hC hvC).symm⟩
    · have himg : (Subtype.val : ({v}ᶜ : Set W) → W) '' (Subtype.val ⁻¹' C) = C :=
        Set.ext fun x ↦ ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hx ↦ ⟨⟨x, fun h ↦ hvC (h ▸ hx)⟩, hx, rfl⟩⟩
      have hC'max : Maximal (H.induce ({v}ᶜ : Set W)).IsClique (Subtype.val ⁻¹' C) :=
        ⟨fun _ ha _ hb hne ↦ hC.prop ha hb (Subtype.coe_ne_coe.mpr hne), fun L hL hsub u hu ↦
          hC.le_of_ge (isClique_induce_iff.mp hL) (himg ▸ Set.image_mono hsub) ⟨u, hu, rfl⟩⟩
      obtain ⟨i, hi⟩ := hJT'.exists_bag_eq_of_maximal_isClique hC'max
      obtain ⟨k, -, hk⟩ := hcover i
        (hi.symm ▸ (maximal_induce_compl_iff hv hC'max).mp (himg.symm ▸ hC))
      exact ⟨k, hk.trans (hi.symm ▸ himg)⟩

private lemma exists_isJunctionTree_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsChordal →
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set W), H.IsJunctionTree T bag := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hn hH; classical
    by_cases hEmpty : IsEmpty W
    · refine ⟨1, ⊥, fun _ ↦ ∅, ⟨IsTree.of_subsingleton, by ext x; exact hEmpty.elim x,
        fun u _ _ ↦ hEmpty.elim u, fun u ↦ hEmpty.elim u⟩, fun i j _ ↦ Subsingleton.elim i j,
        fun _ ↦ ⟨isClique_empty, fun _ _ _ x _ ↦ hEmpty.elim x⟩,
        fun C _ ↦ ⟨0, (Set.eq_empty_of_isEmpty C).symm⟩⟩
    · have : Nonempty W := not_isEmpty_iff.mp hEmpty
      obtain ⟨v, hv⟩ := hH.exists_isSimplicial
      have hcardU : Fintype.card ({v}ᶜ : Set W) < n := hn ▸
        Fintype.card_lt_of_injective_of_notMem (b := v) (Subtype.val : ({v}ᶜ : Set W) → W)
          Subtype.coe_injective (by simp)
      obtain ⟨m, T', bag', hJT'⟩ := ih _ hcardU (H.induce {v}ᶜ) rfl (hH.induce {v}ᶜ)
      let N' : Set ({v}ᶜ : Set W) := {u | H.Adj v u.val}
      have hN'cl : (H.induce {v}ᶜ).IsClique N' := fun _ ha _ hb hne ↦
        hv ha hb (Subtype.coe_ne_coe.mpr hne)
      obtain ⟨C₀, hC₀mem, hN'subC₀⟩ := (H.induce {v}ᶜ).exists_mem_maximalCliquesFinset_of_isClique
        ((Set.Finite.coe_toFinset (Set.toFinite N')).symm ▸ hN'cl)
      obtain ⟨i₀, hi₀⟩ := hJT'.exists_bag_eq_of_maximal_isClique
        (mem_maximalCliquesFinset_iff.mp hC₀mem)
      have hN'sub : N' ⊆ bag' i₀ :=
        hi₀ ▸ (Set.Finite.coe_toFinset (Set.toFinite N')) ▸ Finset.coe_subset.mpr hN'subC₀
      by_cases hCase : bag' i₀ = N'
      · let bag : Fin m → Set W := fun i ↦
          if i = i₀ then insert v (H.neighborSet v) else Subtype.val '' bag' i
        refine ⟨m, T', bag, isJunctionTree_of_simplicial_lift hv hJT' hJT'.isTree
          (by simp [bag]) (fun i hi ↦ ⟨i, by simp [bag, hi], fun h ↦ hi (hJT'.bag_injective
            (h.trans hCase.symm))⟩) (fun i hi ↦ ⟨i, fun h ↦ hi (h ▸ hCase),
            by simp [bag, show i ≠ i₀ from fun h ↦ hi (h ▸ hCase)]⟩)
          (fun i j hi hj hEq ↦ by
            simp only [bag, hi, hj, ↓reduceIte] at hEq
            exact hJT'.bag_injective ((Set.image_injective.mpr Subtype.coe_injective) hEq))
          fun x hxv ↦ ?_⟩
        have hset : {i : Fin m | x ∈ bag i} = {i | (⟨x, hxv⟩ : ({v}ᶜ : Set W)) ∈ bag' i} := by
          ext i; by_cases hi : i = i₀
          · subst hi; simp [bag, hCase, N', hxv]
          · simp only [bag, hi, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_image]
            exact ⟨fun ⟨u, hu, hux⟩ ↦ (Subtype.ext hux : u = ⟨x, hxv⟩) ▸ hu,
              fun h ↦ ⟨⟨x, hxv⟩, h, rfl⟩⟩
        rw [hset]; exact hJT'.isTreeDecomposition.preconnected_fiber ⟨x, hxv⟩
      · have hne_all (i : Fin m) : bag' i ≠ N' := fun heq ↦
          hCase (Set.Subset.antisymm (heq ▸ (hJT'.bag_maximal_isClique i).le_of_ge
            (hJT'.bag_isClique i₀) (heq.symm ▸ hN'sub)) hN'sub)
        let T : SimpleGraph (Option (Fin m)) := attachLeafTree T' i₀
        let bag : Option (Fin m) → Set W := fun
          | some i => Subtype.val '' bag' i | none => insert v (H.neighborSet v)
        have hJT_opt : H.IsJunctionTree T bag := isJunctionTree_of_simplicial_lift hv hJT'
          (isTree_attachLeafTree hJT'.isTree i₀) rfl
          (fun | none, h => (h rfl).elim | some i, _ => ⟨i, rfl, hne_all i⟩)
          (fun i _ ↦ ⟨some i, Option.some_ne_none i, rfl⟩)
          (fun | none, _, h, _, _ => (h rfl).elim | _, none, _, h, _ => (h rfl).elim
               | some i, some j, _, _, hEq => congrArg some
                   (hJT'.bag_injective ((Set.image_injective.mpr Subtype.coe_injective) hEq)))
          fun x hxv ↦ by
            have hmem (i : Fin m) : x ∈ bag (some i) ↔ (⟨x, hxv⟩ : ({v}ᶜ : Set W)) ∈ bag' i :=
              ⟨fun ⟨u, hu, hux⟩ ↦ (Subtype.ext hux : u = ⟨x, hxv⟩) ▸ hu,
                fun h ↦ ⟨⟨x, hxv⟩, h, rfl⟩⟩
            let liftReach {i₁ i₂ : Fin m} {hx₁ : x ∈ bag (some i₁)} {hx₂ : x ∈ bag (some i₂)} :
                (T.induce {o | x ∈ bag o}).Reachable ⟨some i₁, hx₁⟩ ⟨some i₂, hx₂⟩ := by
              obtain ⟨p⟩ := hJT'.isTreeDecomposition.preconnected_fiber ⟨x, hxv⟩
                ⟨i₁, (hmem i₁).mp hx₁⟩ ⟨i₂, (hmem i₂).mp hx₂⟩
              exact ⟨p.map (⟨fun z ↦ ⟨some z.val, (hmem z.val).mpr z.property⟩, id⟩ :
                T'.induce _ →g T.induce {o | x ∈ bag o})⟩
            by_cases hadj_vx : H.Adj v x
            · have hi₀_mem : x ∈ bag (some i₀) := (hmem i₀).mpr (hN'sub hadj_vx)
              have to_i₀ : ∀ o : {o | x ∈ bag o},
                  (T.induce {o | x ∈ bag o}).Reachable ⟨some i₀, hi₀_mem⟩ o := by
                rintro ⟨_ | _, _⟩
                exacts [Adj.reachable (rfl : T.Adj (some i₀) none), liftReach]
              exact fun a b ↦ (to_i₀ a).symm.trans (to_i₀ b)
            · have hnone_not : x ∉ bag none := by
                simp only [bag, Set.mem_insert_iff, mem_neighborSet, not_or]; exact ⟨hxv, hadj_vx⟩
              rintro ⟨_ | _, ho₁⟩ ⟨_ | _, ho₂⟩
              exacts [(hnone_not ho₁).elim, (hnone_not ho₁).elim, (hnone_not ho₂).elim, liftReach]
        exact ⟨m + 1, T.comap (finSuccEquiv m), bag ∘ finSuccEquiv m,
          hJT_opt.comap_treeIso { toEquiv := finSuccEquiv m, map_rel_iff' := Iff.rfl }⟩

/-- **Buneman–Gavril–Blair–Peyton Existence Theorem (canonical clique index)**: every finite
chordal graph admits a junction tree indexed by `{C : Finset V // C ∈ G.maximalCliquesFinset}`. -/
theorem IsChordal.exists_isJunctionTree_on_maximalCliques [Fintype V] (hG : G.IsChordal) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
      G.IsJunctionTree T (fun C ↦ (C.val : Set V)) := by
  obtain ⟨_, _, _, hJT⟩ := exists_isJunctionTree_aux (Fintype.card V) G rfl hG
  exact hJT.exists_on_maximalCliques

/-- Every finite chordal graph admits a junction tree indexed by `Fin n`. -/
theorem IsChordal.exists_isJunctionTree [Finite V] (hG : G.IsChordal) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Set V), G.IsJunctionTree T bag := by
  let _ : Fintype V := Fintype.ofFinite V
  exact exists_isJunctionTree_aux (Fintype.card V) G rfl hG

/-- **Buneman–Gavril–Blair–Peyton Characterization (canonical clique index)**: a finite simple
graph `G` is chordal iff it admits a junction tree indexed by its maximal cliques. -/
theorem isChordal_iff_exists_isJunctionTree_on_maximalCliques [Fintype V] :
    G.IsChordal ↔
      ∃ T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
        G.IsJunctionTree T (fun C ↦ (C.val : Set V)) :=
  ⟨IsChordal.exists_isJunctionTree_on_maximalCliques, fun ⟨_, hJT⟩ ↦ hJT.isChordal⟩

/-- **Buneman–Gavril–Blair–Peyton Characterization**: a finite simple graph `G` is chordal if and
only if it admits a finite junction tree. -/
theorem isChordal_iff_exists_isJunctionTree [Finite V] :
    G.IsChordal ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Set V), G.IsJunctionTree T bag :=
  ⟨IsChordal.exists_isJunctionTree, fun ⟨_, _, _, hJT⟩ ↦ hJT.isChordal⟩

end Characterization

section EdgeSeparators

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-! ### Edge separators and singleton-separator equivalence -/

/-- Running-intersection path property: if `w` lies on the `T`-path `p` from `i` to `j`, then
`bag i ∩ bag j ⊆ bag w`. -/
theorem IsTreeDecomposition.inter_subset_of_mem_path (hTD : G.IsTreeDecomposition T bag)
    {i j w : I} {p : T.Walk i j} (hp : p.IsPath) (hw : w ∈ p.support) :
    bag i ∩ bag j ⊆ bag w := fun v ⟨hi, hj⟩ ↦
  (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber v))
    hi hj hp hw

/-- In a junction tree, for every edge `s(a, b)` on a path from `i` to `j`,
`bag i ∩ bag j ⊆ bag a ∩ bag b`. -/
theorem IsJunctionTree.inter_subset_inter_of_mem_edges (hJT : G.IsJunctionTree T bag)
    {i j a b : I} {p : T.Walk i j} (hp : p.IsPath) (hab : s(a, b) ∈ p.edges) :
    bag i ∩ bag j ⊆ bag a ∩ bag b := fun _ hv ↦
  ⟨hJT.isTreeDecomposition.inter_subset_of_mem_path hp (Walk.fst_mem_support_of_mem_edges p hab) hv,
    hJT.isTreeDecomposition.inter_subset_of_mem_path hp (Walk.snd_mem_support_of_mem_edges p hab)
      hv⟩

/-- For distinct `i ≠ j` in a tree decomposition, some edge `a ~ b` separates `bag i ∩ bag j`. -/
theorem IsTreeDecomposition.exists_adj_inter_subset_of_ne (hTD : G.IsTreeDecomposition T bag)
    {i j : I} (hne : i ≠ j) : ∃ a b : I, T.Adj a b ∧ bag i ∩ bag j ⊆ bag a ∩ bag b := by
  obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path i j
  exact ⟨i, p.snd, p.adj_snd (Walk.not_nil_of_ne hne), fun _ hv ↦
    ⟨hv.1, hTD.inter_subset_of_mem_path hp (p.getVert_mem_support 1) hv⟩⟩

/-- In a junction tree with singleton separators, distinct maximal cliques intersect in `≤ 1`
vertex. -/
theorem IsJunctionTree.subsingleton_inter_of_hasSingletonSeparators (hJT : G.IsJunctionTree T bag)
    (hsing : HasSingletonSeparators T bag) {i j : I} (hne : i ≠ j) :
    (bag i ∩ bag j).Subsingleton := by
  obtain ⟨a, b, hadj, hsub⟩ := hJT.isTreeDecomposition.exists_adj_inter_subset_of_ne hne
  exact (hsing.subsingleton_inter hadj).anti hsub

/-- If `G` admits a junction tree with singleton separators, then `G.cliqueOverlapDefect = 0`. -/
theorem IsJunctionTree.cliqueOverlapDefect_eq_zero_of_hasSingletonSeparators [Fintype V]
    (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag) :
    G.cliqueOverlapDefect = 0 := by
  rw [cliqueOverlapDefect_eq_zero_iff_subsingleton]
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨i, hi⟩ := hJT.exists_bag_eq_of_maximal_isClique (mem_maximalCliquesFinset_iff.mp hC₁)
  obtain ⟨j, hj⟩ := hJT.exists_bag_eq_of_maximal_isClique (mem_maximalCliquesFinset_iff.mp hC₂)
  rw [← hi, ← hj]
  exact hJT.subsingleton_inter_of_hasSingletonSeparators hsing
    fun heq ↦ hne (Finset.coe_injective (hi.symm.trans (heq ▸ hj)))

private lemma exists_adj_mem_notMem_of_walk {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x y : W, H.Adj x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih => by_cases hv : v ∈ S; exacts [ih hv hb, ⟨u, v, hadj, ha, hv⟩]

private lemma eq_of_adj_sector_notMem (hT : T.IsTree) {i j x y : I}
    (hij : T.Adj i j) (hxy : T.Adj x y) (hx : x ∈ hT.sector i j) (hy : y ∉ hT.sector i j) :
    x = j ∧ y = i := by
  have hchild_ij : hT.IsChild i i j := ⟨hij, hT.isAncestor_root i j⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := i)).mp hxy with hchild | hpar
  · exact (hy (hT.isAncestor_trans hx hchild.isAncestor)).elim
  · have hxi : x ≠ i := fun heq ↦ hT.notMem_sector_of_isChild hchild_ij (heq ▸ hx)
    have hparent : hT.treeParent i x = y := hT.isAncestor_treeParent_of_isChild hpar
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxi).mp hx with rfl | hanc
    · exact ⟨rfl, hpar.unique_parent hchild_ij⟩
    · exact (hy (hparent ▸ hanc)).elim

private lemma mem_inter_of_mem_sector_of_notMem_sector (hTD : G.IsTreeDecomposition T bag)
    {i j a b : I} (hij : T.Adj i j) (ha : a ∈ hTD.isTree.sector i j)
    (hb : b ∉ hTD.isTree.sector i j) {z : V} (hza : z ∈ bag a) (hzb : z ∈ bag b) :
    z ∈ bag i ∩ bag j := by
  obtain ⟨p⟩ := hTD.preconnected_fiber z ⟨a, hza⟩ ⟨b, hzb⟩
  obtain ⟨x, y, hxy, hxS, hyS⟩ :=
    exists_adj_mem_notMem_of_walk (S := {t : {t : I | z ∈ bag t} | t.val ∈ hTD.isTree.sector i j})
      p ha hb
  obtain ⟨hxj, hyi⟩ := eq_of_adj_sector_notMem hTD.isTree hij hxy hxS hyS
  exact ⟨hyi ▸ y.property, hxj ▸ x.property⟩

/-- In a junction tree of a connected graph, every edge separator `bag i ∩ bag j` is nonempty. -/
theorem IsJunctionTree.inter_nonempty_of_connected_of_adj (hconn : G.Connected)
    (hJT : G.IsJunctionTree T bag) {i j : I} (hij : T.Adj i j) : (bag i ∩ bag j).Nonempty := by
  have bag_ne (k : I) : (bag k).Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hsub := (hJT.bag_maximal_isClique k).le_of_ge (isClique_singleton v₀)
      (hEmpty.symm ▸ Set.empty_subset {v₀})
    rw [hEmpty] at hsub; exact hsub (Set.mem_singleton v₀)
  let A : Set I := hJT.isTree.sector i j
  let U : Set V := ⋃ t ∈ A, bag t
  obtain ⟨u, hu⟩ := bag_ne j; obtain ⟨w, hw⟩ := bag_ne i
  have hiA : i ∉ A := hJT.isTree.notMem_sector_of_isChild ⟨hij, hJT.isTree.isAncestor_root i j⟩
  have huU : u ∈ U := Set.mem_biUnion (hJT.isTree.self_mem_sector i j) hu
  by_cases hwU : w ∈ U
  · obtain ⟨a, haA, hwa⟩ := Set.mem_iUnion₂.mp hwU
    exact ⟨w, mem_inter_of_mem_sector_of_notMem_sector hJT.isTreeDecomposition hij haA hiA hwa hw⟩
  · obtain ⟨q⟩ := hconn u w
    obtain ⟨x, y, hxy, hxU, hyU⟩ := exists_adj_mem_notMem_of_walk q huU hwU
    obtain ⟨t, hxt, hyt⟩ := hJT.isTreeDecomposition.exists_bag_of_adj hxy
    obtain ⟨a, haA, hxa⟩ := Set.mem_iUnion₂.mp hxU
    exact ⟨x, mem_inter_of_mem_sector_of_notMem_sector hJT.isTreeDecomposition hij haA
      (fun htA ↦ hyU (Set.mem_biUnion htA hyt)) hxa hxt⟩

/-- If `G` is connected and distinct bags of a junction tree `(T, bag)` intersect in `≤ 1` vertex,
then `(T, bag)` has singleton separators. -/
theorem IsJunctionTree.hasSingletonSeparators_of_connected_of_subsingleton_inter
    (hconn : G.Connected) (hJT : G.IsJunctionTree T bag)
    (hsub : ∀ ⦃i j : I⦄, i ≠ j → (bag i ∩ bag j).Subsingleton) :
    HasSingletonSeparators T bag := fun _ _ hij ↦
  let ⟨v, hv⟩ := hJT.inter_nonempty_of_connected_of_adj hconn hij
  ⟨v, hv, fun _ hw ↦ hsub hij.ne hw hv⟩

/-- On a connected finite graph `G` with `G.cliqueOverlapDefect = 0`, every junction tree has
singleton separators. -/
theorem IsJunctionTree.hasSingletonSeparators_of_connected_of_cliqueOverlapDefect_eq_zero
    [Fintype V] (hconn : G.Connected) (hJT : G.IsJunctionTree T bag)
    (hdef : G.cliqueOverlapDefect = 0) : HasSingletonSeparators T bag := by
  have hsub := cliqueOverlapDefect_eq_zero_iff_subsingleton.mp hdef
  refine hJT.hasSingletonSeparators_of_connected_of_subsingleton_inter hconn fun i j hij ↦ ?_
  let Ci : Finset V := (Set.toFinite (bag i)).toFinset
  let Cj : Finset V := (Set.toFinite (bag j)).toFinset
  have hCi_coe : (Ci : Set V) = bag i := Set.Finite.coe_toFinset _
  have hCj_coe : (Cj : Set V) = bag j := Set.Finite.coe_toFinset _
  rw [← hCi_coe, ← hCj_coe]
  exact hsub Ci (mem_maximalCliquesFinset_iff.mpr (hCi_coe.symm ▸ hJT.bag_maximal_isClique i))
    Cj (mem_maximalCliquesFinset_iff.mpr (hCj_coe.symm ▸ hJT.bag_maximal_isClique j))
    fun heq ↦ hij (hJT.bag_injective (hCi_coe.symm.trans (heq ▸ hCj_coe)))

/-- On a connected finite graph `G`, a junction tree `(T, bag)` has singleton separators if and only
if `G.cliqueOverlapDefect = 0`. -/
theorem IsJunctionTree.hasSingletonSeparators_iff_cliqueOverlapDefect_eq_zero [Fintype V]
    (hconn : G.Connected) (hJT : G.IsJunctionTree T bag) :
    HasSingletonSeparators T bag ↔ G.cliqueOverlapDefect = 0 :=
  ⟨hJT.cliqueOverlapDefect_eq_zero_of_hasSingletonSeparators,
    hJT.hasSingletonSeparators_of_connected_of_cliqueOverlapDefect_eq_zero hconn⟩

end EdgeSeparators

section Witnesses

/-! ### Concrete nontrivial separation witnesses -/

/-- The inclusion-maximal cliques of `pathGraph 3` are `{0, 1}` and `{1, 2}`. -/
theorem maximalCliquesFinset_pathGraph_three :
    (pathGraph 3).maximalCliquesFinset = {{0, 1}, {1, 2}} := by
  have hdec : ∀ C : Finset (Fin 3),
      ((pathGraph 3).IsClique (C : Set (Fin 3)) ∧
        ∀ x : Fin 3, x ∉ C → ∃ y ∈ C, ¬ (pathGraph 3).Adj x y) ↔
      C ∈ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
  ext C; rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj]
  exact hdec C

/-- `pathGraph 3` has clique-overlap defect `0`. -/
theorem cliqueOverlapDefect_pathGraph_three : (pathGraph 3).cliqueOverlapDefect = 0 := by
  rw [cliqueOverlapDefect_def, maximalCliquesFinset_pathGraph_three]; decide

/-- `pathGraph 3` has clique-degree defect `0`. -/
theorem cliqueDegreeDefect_pathGraph_three : (pathGraph 3).cliqueDegreeDefect = 0 := by
  rw [cliqueDegreeDefect_eq_zero_iff]; intro v
  rw [cliqueDegree_def, maximalCliquesFinset_pathGraph_three]; fin_cases v <;> decide

/-- `pathGraph 3` admits a junction tree with singleton separators (positive `[Nontrivial]`
witness for both `IsJunctionTree` and `HasSingletonSeparators`). -/
theorem exists_isJunctionTree_hasSingletonSeparators_pathGraph_three :
    ∃ (T : SimpleGraph (Fin 2)) (bag : Fin 2 → Set (Fin 3)),
      (pathGraph 3).IsJunctionTree T bag ∧ HasSingletonSeparators T bag := by
  obtain ⟨T', hJT'⟩ := ((isAcyclic_pathGraph 3).isChordal).exists_isJunctionTree_on_maximalCliques
  have hcard : Fintype.card {C : Finset (Fin 3) // C ∈ (pathGraph 3).maximalCliquesFinset} = 2 := by
    rw [Fintype.card_coe, maximalCliquesFinset_pathGraph_three]; decide
  let e : Fin 2 ≃ {C : Finset (Fin 3) // C ∈ (pathGraph 3).maximalCliquesFinset} :=
    (Fintype.equivFinOfCardEq hcard).symm
  have hJT : (pathGraph 3).IsJunctionTree (T'.comap e) (fun i ↦ ((e i).val : Set (Fin 3))) :=
    hJT'.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hconn : (pathGraph 3).Connected := (connected_iff _).mpr ⟨fun x y ↦ by
    fin_cases x <;> fin_cases y
    exacts [.refl _, h01.reachable, h01.reachable.trans h12.reachable, h01.symm.reachable, .refl _,
      h12.reachable, h12.symm.reachable.trans h01.symm.reachable, h12.symm.reachable, .refl _],
    ⟨0⟩⟩
  exact ⟨T'.comap e, fun i ↦ ((e i).val : Set (Fin 3)), hJT,
    hJT.hasSingletonSeparators_of_connected_of_cliqueOverlapDefect_eq_zero hconn
      cliqueOverlapDefect_pathGraph_three⟩

/-- The inclusion-maximal cliques of `diamondGraph` are `{0, 1, 2}` and `{1, 2, 3}`. -/
theorem maximalCliquesFinset_diamondGraph :
    diamondGraph.maximalCliquesFinset = {{0, 1, 2}, {1, 2, 3}} := by
  have hdec : ∀ C : Finset (Fin 4),
      (diamondGraph.IsClique (C : Set (Fin 4)) ∧
        ∀ x : Fin 4, x ∉ C → ∃ y ∈ C, ¬ diamondGraph.Adj x y) ↔
      C ∈ ({{0, 1, 2}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by decide
  ext C; rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj]
  exact hdec C

/-- `diamondGraph` has clique-overlap defect `1` (its two triangles intersect in `{1, 2}`). -/
theorem cliqueOverlapDefect_diamondGraph : diamondGraph.cliqueOverlapDefect = 1 := by
  rw [cliqueOverlapDefect_def, maximalCliquesFinset_diamondGraph]; decide

/-- `diamondGraph` has clique-degree defect `0`. -/
theorem cliqueDegreeDefect_diamondGraph : diamondGraph.cliqueDegreeDefect = 0 := by
  rw [cliqueDegreeDefect_eq_zero_iff]; intro v
  rw [cliqueDegree_def, maximalCliquesFinset_diamondGraph]; fin_cases v <;> decide

/-- `diamondGraph` admits a junction tree. -/
theorem exists_isJunctionTree_diamondGraph :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Set (Fin 4)),
      diamondGraph.IsJunctionTree T bag :=
  isChordal_diamondGraph.exists_isJunctionTree

/-- No junction tree of `diamondGraph` has singleton separators (negative `[Nontrivial]` witness
for `HasSingletonSeparators`). -/
theorem not_hasSingletonSeparators_of_isJunctionTree_diamondGraph {I : Type*} {T : SimpleGraph I}
    {bag : I → Set (Fin 4)} (hJT : diamondGraph.IsJunctionTree T bag) :
    ¬ HasSingletonSeparators T bag := fun hsing ↦ by
  have h0 := hJT.cliqueOverlapDefect_eq_zero_of_hasSingletonSeparators hsing
  rw [cliqueOverlapDefect_diamondGraph] at h0; omega

/-- `cycleGraph 4` admits no junction tree (negative `[Nontrivial]` witness for
`IsJunctionTree`). -/
theorem not_isJunctionTree_cycleGraph_four {I : Type*} {T : SimpleGraph I}
    {bag : I → Set (Fin 4)} : ¬ (cycleGraph 4).IsJunctionTree T bag :=
  fun hJT ↦ not_isChordal_cycleGraph_four hJT.isChordal

end Witnesses

end SimpleGraph
