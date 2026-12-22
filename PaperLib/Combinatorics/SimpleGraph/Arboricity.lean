module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.Density

import PaperLib.Combinatorics.Graph.TreePacking
import PaperLib.Combinatorics.Matroid.FinsetUnion
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Orientation.Hakimi
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Pseudoforests, the Nash–Williams Arboricity Theorem, and the KSW Conjecture

This module develops the theory of pseudoforests (`SimpleGraph.IsPseudoforest`), proves the
Nash–Williams arboricity theorem
(`SimpleGraph.exists_acyclic_edgePartition_iff_maximalOneDensity_le`) on finite simple graphs,
establishes the (under standard Lean axioms) density comparison
`SimpleGraph.maximalFourThirdsDensity_lt_max_maximalTwoDensity`, and formalizes the open
Kuperwasser–Samotij–Wigderson forest-decomposition conjecture
(`SimpleGraph.KuperwasserSamotijWigdersonConjecture`) together with its conditional implications,
unconditional base cases, and concrete non-vacuity and sharpness witnesses.

## Main declarations

1. **Pseudoforests (`SimpleGraph.IsPseudoforest`)**:
   - `SimpleGraph.IsPseudoforest`, `SimpleGraph.isPseudoforest_def`,
     `SimpleGraph.isPseudoforest_iff`, `SimpleGraph.isPseudoforest_bot`,
     `SimpleGraph.IsAcyclic.isPseudoforest`, `SimpleGraph.IsUnicyclic.isPseudoforest`,
     `SimpleGraph.IsPseudoforest.anti`, `SimpleGraph.IsPseudoforest.induce`,
     `SimpleGraph.IsPseudoforest.mono_isContained`, `SimpleGraph.Iso.isPseudoforest_iff`.
   - Componentwise, density, and orientation characterizations on finite simple graphs:
     `SimpleGraph.isPseudoforest_iff_forall_connectedComponent_ncard_edgeSet_le`,
     `SimpleGraph.isPseudoforest_iff_forall_connectedComponent_isAcyclic_or_isUnicyclic`,
     `SimpleGraph.isPseudoforest_iff_maximalDensity_le_one`,
     `SimpleGraph.isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le`,
     `SimpleGraph.isPseudoforest_iff_exists_orientation_outNeighborSet_ncard_le_one`,
     `SimpleGraph.isPseudoforest_iff_exists_orientation_outDegree_le_one`,
     `SimpleGraph.tfae_isPseudoforest`.
   - Connected multicyclic obstructions and functional-digraph sufficiency:
     `SimpleGraph.IsPseudoforest.not_isContained_of_connected_of_two_cycles`,
     `SimpleGraph.IsPseudoforest.not_isContained_of_connected_of_card_lt_ncard_edgeSet`,
     `SimpleGraph.not_isPseudoforest_of_connected_of_card_lt_ncard_edgeSet`,
     `SimpleGraph.IsPseudoforest.not_isContained_of_connected_of_not_isAcyclic_of_not_isUnicyclic`,
     `SimpleGraph.isPseudoforest_toSimpleGraphInclusive_of_subsingleton_outNeighborSet`,
     `SimpleGraph.isPseudoforest_toSimpleGraphInclusive_of_outDegree_le_one`.

2. **Nash–Williams Arboricity Theorem**:
   - `SimpleGraph.exists_acyclic_edgePartition_iff_maximalOneDensity_le`: a finite simple graph
     `G` decomposes into `k` pairwise edge-disjoint acyclic spanning subgraphs (forests) if and
     only if `G.maximalOneDensity ≤ k`.
   - `SimpleGraph.exists_two_acyclic_edgePartition_of_maximalOneDensity_le_two`: two-forest
     decomposition criterion `G.maximalOneDensity ≤ 2`.

3. **Density Comparison and the Kuperwasser–Samotij–Wigderson Conjecture**:
   - `SimpleGraph.maximalFourThirdsDensity_lt_max_maximalTwoDensity`: for `3 / 2 < m`,
     `G.maximalFourThirdsDensity < max m G.maximalTwoDensity`.
   - `SimpleGraph.KuperwasserSamotijWigdersonConjecture`,
     `SimpleGraph.kuperwasserSamotijWigdersonConjecture_def`,
     `SimpleGraph.kuperwasserSamotijWigdersonConjecture_iff`,
     `SimpleGraph.KuperwasserSamotijWigdersonConjecture.exists_acyclic_maximalTwoDensity_le`.
   - Conditional implications and unconditional acyclic base case:
     `SimpleGraph.KuperwasserSamotijWigdersonConjecture.exists_isPseudoforest_maximalTwoDensity_le`,
     `SimpleGraph.KuperwasserSamotijWigdersonConjecture.exists_acyclic_maximalFourThirdsDensity_lt`,
     `SimpleGraph.exists_acyclic_maximalTwoDensity_le_of_isAcyclic`.

4. **Concrete `[Nontrivial]` witnesses**:
   - `SimpleGraph.isPseudoforest_cycleGraph_three`,
     `SimpleGraph.isPseudoforest_toSimpleGraphInclusive_fin_three_cycle`,
     `SimpleGraph.not_isPseudoforest_top_deleteEdges_fin_four`,
     `SimpleGraph.maximalOneDensity_completeGraph_fin_four`,
     `SimpleGraph.exists_two_acyclic_edgePartition_completeGraph_fin_four`,
     `SimpleGraph.not_exists_acyclic_edgePartition_top_fin_five_two`,
     `SimpleGraph.exists_acyclic_maximalTwoDensity_le_completeGraph_fin_four`,
     `SimpleGraph.not_maximalFourThirdsDensity_lt_max_completeGraph_fin_two`.

## References

* Micha Christoph, Anders Martinsson, Raphael Steiner, Yuval Wigderson, *Resolution of the
  Kohayakawa-Kreuter conjecture*, arXiv:2402.03045 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace SimpleGraph

/-! ### 1. Pseudoforests: Definition, Closure, and Cycle Obstructions -/

section PseudoforestBasic

variable {V W : Type*}

/-- A simple graph `G` is a *pseudoforest* if every connected component of `G` contains at most
one unoriented simple cycle. -/
def IsPseudoforest (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, Subsingleton (SimpleCycle (G.induce C.supp))

/-- Definitional unfolding of `SimpleGraph.IsPseudoforest`. -/
lemma isPseudoforest_def (G : SimpleGraph V) :
    G.IsPseudoforest ↔ ∀ C : G.ConnectedComponent, Subsingleton (SimpleCycle (G.induce C.supp)) :=
  Iff.rfl

/-- Componentwise subsingleton characterization of `SimpleGraph.IsPseudoforest`. -/
@[grind =]
theorem isPseudoforest_iff {G : SimpleGraph V} :
    G.IsPseudoforest ↔ ∀ C : G.ConnectedComponent, Subsingleton (SimpleCycle (G.induce C.supp)) :=
  Iff.rfl

private lemma subsingleton_simpleCycle_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic) :
    Subsingleton (SimpleCycle G) :=
  ⟨fun γ₁ _ ↦ by
    obtain ⟨_, c, hc, _⟩ := γ₁.exists_ofWalk_eq
    exact (hG c hc).elim⟩

private lemma subsingleton_simpleCycle_of_copy {H : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy H G) (hG : Subsingleton (SimpleCycle G)) : Subsingleton (SimpleCycle H) :=
  ⟨fun γ₁ γ₂ ↦ by
    obtain ⟨u₁, c₁, hc₁, rfl⟩ := γ₁.exists_ofWalk_eq
    obtain ⟨u₂, c₂, hc₂, rfl⟩ := γ₂.exists_ofWalk_eq
    let γ₁' : SimpleCycle G := SimpleCycle.ofWalk (c₁.map f.toHom) (hc₁.map f.injective)
    let γ₂' : SimpleCycle G := SimpleCycle.ofWalk (c₂.map f.toHom) (hc₂.map f.injective)
    have heq : γ₁'.edges = γ₂'.edges := congrArg SimpleCycle.edges (Subsingleton.elim γ₁' γ₂')
    ext e
    have hmem : ∀ {u : W} {c : H.Walk u u} (hc : c.IsCycle),
        e ∈ (SimpleCycle.ofWalk c hc).edges ↔
          Sym2.map f.toHom e ∈
            (SimpleCycle.ofWalk (c.map f.toHom) (hc.map f.injective)).edges := by
      intro u c hc
      simp only [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map]
      exact ⟨fun he ↦ ⟨e, he, rfl⟩,
        fun ⟨e', he', heq'⟩ ↦ (Sym2.map.injective f.injective heq') ▸ he'⟩
    rw [hmem hc₁, hmem hc₂, heq]⟩

private def copyOfConnectedComponentOfCopy {H : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy H G) (C : H.ConnectedComponent) :
    Copy (H.induce C.supp) (G.induce (G.connectedComponentMk (f C.out)).supp) :=
  ⟨⟨fun x ↦ ⟨f x.val, by
      have hr : H.Reachable C.out x.val := C.reachable_of_mem_supp C.out_eq x.property
      exact ConnectedComponent.sound (hr.symm.map f.toHom)⟩,
    fun hadj ↦ f.toHom.map_rel hadj⟩,
    fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h))⟩

/-- Every acyclic simple graph (forest) is a pseudoforest. -/
theorem IsAcyclic.isPseudoforest {G : SimpleGraph V} (h : G.IsAcyclic) : G.IsPseudoforest :=
  fun C ↦ subsingleton_simpleCycle_of_isAcyclic (h.induce C.supp)

/-- The empty simple graph `⊥` is a pseudoforest. -/
@[simp]
theorem isPseudoforest_bot : (⊥ : SimpleGraph V).IsPseudoforest :=
  isAcyclic_bot.isPseudoforest

/-- Every unicyclic finite simple graph is a pseudoforest. -/
theorem IsUnicyclic.isPseudoforest [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsUnicyclic) : G.IsPseudoforest := by
  have hsub : Subsingleton (SimpleCycle G) := ⟨fun γ₁ γ₂ ↦ by
    obtain ⟨_, _, huniq⟩ := h.existsUnique_simpleCycle
    exact (huniq γ₁ trivial).trans (huniq γ₂ trivial).symm⟩
  intro C
  exact subsingleton_simpleCycle_of_copy (Copy.induce G C.supp) hsub

/-- Subgraph containment preserves the pseudoforest property downward: `H ⊑ G` and
`G.IsPseudoforest` imply `H.IsPseudoforest`. -/
theorem IsPseudoforest.mono_isContained {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : H ⊑ G) (hG : G.IsPseudoforest) : H.IsPseudoforest := by
  obtain ⟨f⟩ := hHG
  intro C
  exact subsingleton_simpleCycle_of_copy (copyOfConnectedComponentOfCopy f C)
    (hG (G.connectedComponentMk (f C.out)))

/-- Spanning-subgraph monotonicity: `H ≤ G` and `G.IsPseudoforest` imply `H.IsPseudoforest`. -/
theorem IsPseudoforest.anti {H G : SimpleGraph V} (hHG : H ≤ G) (hG : G.IsPseudoforest) :
    H.IsPseudoforest :=
  hG.mono_isContained (IsContained.of_le hHG)

/-- Induced subgraphs of a pseudoforest are pseudoforests. -/
theorem IsPseudoforest.induce {G : SimpleGraph V} (hG : G.IsPseudoforest) (s : Set V) :
    (G.induce s).IsPseudoforest :=
  hG.mono_isContained (Copy.induce G s).isContained

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsPseudoforest`. -/
theorem Iso.isPseudoforest_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsPseudoforest ↔ H.IsPseudoforest :=
  ⟨fun hG ↦ hG.mono_isContained e.isContained', fun hH ↦ hH.mono_isContained e.isContained⟩

private def copyOfConnected {H : SimpleGraph W} (hH : H.Connected) :
    Copy H (H.induce (H.connectedComponentMk hH.nonempty.some).supp) :=
  ⟨⟨fun x ↦ ⟨x, ConnectedComponent.sound (hH.preconnected _ _)⟩, fun hadj ↦ hadj⟩,
    fun _ _ h ↦ congrArg Subtype.val h⟩

/-- **Two-cycle obstruction**: a pseudoforest `G` cannot contain any connected graph `H` that has
two distinct unoriented simple cycles. -/
theorem IsPseudoforest.not_isContained_of_connected_of_two_cycles
    {H : SimpleGraph W} {G : SimpleGraph V} (hG : G.IsPseudoforest) (hH : H.Connected)
    {γ₁ γ₂ : SimpleCycle H} (hne : γ₁ ≠ γ₂) : ¬ (H ⊑ G) := by
  intro hcont
  have hHpf : H.IsPseudoforest := hG.mono_isContained hcont
  have hsub := subsingleton_simpleCycle_of_copy (copyOfConnected hH)
    (hHpf (H.connectedComponentMk hH.nonempty.some))
  exact hne (Subsingleton.elim γ₁ γ₂)

/-- **Edge-excess obstruction**: a pseudoforest `G` cannot contain any finite connected graph `H`
with `|V(H)| < |E(H)|`. -/
theorem IsPseudoforest.not_isContained_of_connected_of_card_lt_ncard_edgeSet [Finite W]
    {H : SimpleGraph W} {G : SimpleGraph V} (hG : G.IsPseudoforest) (hH : H.Connected)
    (hcard : Nat.card W < H.edgeSet.ncard) : ¬ (H ⊑ G) := by
  let _ : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨_, _, c₁, c₂, hc₁, hc₂, e, he₁, he₂⟩ :=
    exists_two_cycles_of_connected_of_card_lt_ncard_edgeSet hH hcard
  have hne : SimpleCycle.ofWalk c₁ hc₁ ≠ SimpleCycle.ofWalk c₂ hc₂ := by
    intro heq
    have hmem : e ∈ (SimpleCycle.ofWalk c₂ hc₂).edges := heq ▸ he₁
    exact he₂ ((SimpleCycle.mem_edges_ofWalk_iff c₂ hc₂ e).mp hmem)
  exact hG.not_isContained_of_connected_of_two_cycles hH hne

/-- Any finite connected graph with strictly more edges than vertices is not a pseudoforest. -/
theorem not_isPseudoforest_of_connected_of_card_lt_ncard_edgeSet [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : Nat.card V < G.edgeSet.ncard) :
    ¬ G.IsPseudoforest :=
  fun hpf ↦ hpf.not_isContained_of_connected_of_card_lt_ncard_edgeSet hG hcard IsContained.rfl

private lemma Connected.card_le_ncard_edgeSet_of_not_isAcyclic [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnot : ¬ G.IsAcyclic) : Nat.card V ≤ G.edgeSet.ncard := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hle : Nat.card V ≤ G.edgeSet.ncard + 1 := by
    simpa only [Nat.card_coe_set_eq, G.coe_edgeFinset] using hconn.card_vert_le_card_edgeSet_add_one
  by_contra hlt
  push Not at hlt
  have hcard : Nat.card G.edgeSet + 1 = Nat.card V := by
    rw [Nat.card_coe_set_eq]
    omega
  have hT : G.IsTree := (isTree_iff_connected_and_card (G := G)).mpr ⟨hconn, hcard⟩
  exact hnot hT.isAcyclic

/-- A pseudoforest `G` cannot contain any finite connected graph `H` that is neither acyclic nor
unicyclic. -/
theorem IsPseudoforest.not_isContained_of_connected_of_not_isAcyclic_of_not_isUnicyclic
    [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) (hH : H.Connected) (hacyc : ¬ H.IsAcyclic) (huni : ¬ H.IsUnicyclic) :
    ¬ (H ⊑ G) := by
  have hle : Fintype.card W ≤ H.edgeSet.ncard := by
    simpa [Nat.card_eq_fintype_card] using hH.card_le_ncard_edgeSet_of_not_isAcyclic hacyc
  have hne : H.edgeSet.ncard ≠ Fintype.card W := by
    intro heq
    apply huni
    rw [isUnicyclic_iff, ← Set.ncard_coe_finset, H.coe_edgeFinset]
    exact ⟨hH, heq⟩
  exact hG.not_isContained_of_connected_of_card_lt_ncard_edgeSet hH
    (by rw [Nat.card_eq_fintype_card]; omega)

end PseudoforestBasic

/-! ### 2. Four-Way Finite Equivalence and Functional-Digraph Orientation Characterization -/

section PseudoforestEquiv

variable {V : Type*}

private lemma ncard_edgeSet_induce_empty (G : SimpleGraph V) :
    (G.induce ((∅ : Finset V) : Set V)).edgeSet.ncard = 0 := by
  have hbot : (G.induce ((∅ : Finset V) : Set V)) = ⊥ := by
    ext x; exact (Finset.notMem_empty x.val (Finset.mem_coe.mp x.property)).elim
  rw [hbot, edgeSet_bot, Set.ncard_empty]

private lemma ncard_edgeSet_induce_sub_le_of_isUnicyclic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (huni : G.IsUnicyclic) (T : Finset V) (hT : T.Nonempty) :
    (G.induce (T : Set V)).edgeSet.ncard ≤ T.card := by
  classical
  obtain ⟨e₀, _, hTree⟩ := huni.exists_deleteEdge_isTree
  let G₀ := G.deleteEdges {e₀}
  have hAcyc : (G₀.induce (T : Set V)).IsAcyclic := hTree.isAcyclic.induce (T : Set V)
  have hne : Nonempty (T : Set V) := hT.coe_sort
  have hbound := hAcyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hbound
  let f : (G.induce (T : Set V)).edgeFinset → Option (G₀.induce (T : Set V)).edgeFinset :=
    fun e ↦
      if h : Sym2.map Subtype.val e.val = e₀ then none
      else some ⟨e.val, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset] at he
          rw [mem_edgeFinset, mem_edgeSet, induce_adj, deleteEdges_adj]
          exact ⟨he, fun heq ↦ h (Set.mem_singleton_iff.mp heq)⟩⟩
  have hf : Function.Injective f := fun e₁ e₂ heq ↦ by
    dsimp only [f] at heq
    by_cases h₁ : Sym2.map Subtype.val e₁.val = e₀ <;>
      by_cases h₂ : Sym2.map Subtype.val e₂.val = e₀
    · exact Subtype.ext ((Sym2.map.injective Subtype.val_injective) (h₁.trans h₂.symm))
    · simp only [h₁, h₂, ↓reduceDIte] at heq; cases heq
    · simp only [h₁, h₂, ↓reduceDIte] at heq; cases heq
    · simp only [h₁, h₂, ↓reduceDIte, Option.some.injEq, Subtype.ext_iff] at heq
      exact Subtype.ext heq
  have hcard_le : #(G.induce (T : Set V)).edgeFinset ≤ #(G₀.induce (T : Set V)).edgeFinset + 1 := by
    have hle := Fintype.card_le_of_injective f hf
    simpa only [Fintype.card_coe, Fintype.card_option] using hle
  rw [← (G.induce (T : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
  rw [← (G₀.induce (T : Set V)).coe_edgeFinset, Set.ncard_coe_finset] at hbound
  omega

private lemma isPseudoforest_of_forall_connectedComponent_isAcyclic_or_isUnicyclic [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ (C : G.ConnectedComponent) [Fintype C.supp],
      (G.induce C.supp).IsAcyclic ∨ (G.induce C.supp).IsUnicyclic) :
    G.IsPseudoforest := by
  classical
  intro C
  let _ : Fintype C.supp := Fintype.ofFinite _
  rcases h C with hacyc | huni
  · exact subsingleton_simpleCycle_of_isAcyclic hacyc
  · exact ⟨fun γ₁ γ₂ ↦ by
      obtain ⟨_, _, huniq⟩ := huni.existsUnique_simpleCycle
      exact (huniq γ₁ trivial).trans (huniq γ₂ trivial).symm⟩

private lemma forall_connectedComponent_isAcyclic_or_isUnicyclic_of_ncard_le [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ C : G.ConnectedComponent, (G.induce C.supp).edgeSet.ncard ≤ C.supp.ncard)
    (C : G.ConnectedComponent) [Fintype C.supp] :
    (G.induce C.supp).IsAcyclic ∨ (G.induce C.supp).IsUnicyclic := by
  classical
  let H := G.induce C.supp
  by_cases hacyc : H.IsAcyclic
  · exact Or.inl hacyc
  · right
    have hconn : H.Connected := C.connected_toSimpleGraph
    have hge := hconn.card_le_ncard_edgeSet_of_not_isAcyclic hacyc
    have hle := h C
    rw [Nat.card_eq_fintype_card, ← H.coe_edgeFinset, Set.ncard_coe_finset] at hge
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card] at hle
    exact (isUnicyclic_iff).mpr ⟨hconn, le_antisymm hle hge⟩

private lemma forall_finset_ncard_edgeSet_induce_le_of_isAcyclic_or_isUnicyclic [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ (C : G.ConnectedComponent) [Fintype C.supp],
      (G.induce C.supp).IsAcyclic ∨ (G.induce C.supp).IsUnicyclic)
    (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ S.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let SC : G.ConnectedComponent → Finset V :=
    fun C ↦ S.filter fun v ↦ G.connectedComponentMk v = C
  let split : (G.induce (S : Set V)).edgeFinset →
      Σ C : G.ConnectedComponent, (G.induce (SC C : Set V)).edgeFinset :=
    fun e ↦
      ⟨G.connectedComponentMk e.val.out.1.val,
        ⟨s(⟨e.val.out.1.val, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨e.val.out.1.property, rfl⟩)⟩,
          ⟨e.val.out.2.val, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨e.val.out.2.property, by
            have hadj : G.Adj e.val.out.1.val e.val.out.2.val := by
              have h' : (G.induce (S : Set V)).Adj e.val.out.1 e.val.out.2 := by
                rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
                exact mem_edgeFinset.mp e.property
              exact h'
            exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm⟩)⟩),
          by
            rw [mem_edgeFinset]
            have hadj : (G.induce (S : Set V)).Adj e.val.out.1 e.val.out.2 := by
              rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
              exact mem_edgeFinset.mp e.property
            exact hadj⟩⟩
  have hsplit_inj : Function.Injective split := fun e₁ e₂ heq ↦ by
    have hmap : Sym2.map (fun x : (S : Set V) ↦ x.val) e₁.val =
        Sym2.map (fun x : (S : Set V) ↦ x.val) e₂.val := by
      have hval : Sym2.map (fun x : (SC (split e₁).1 : Set V) ↦ x.val) (split e₁).2.val =
          Sym2.map (fun x : (SC (split e₂).1 : Set V) ↦ x.val) (split e₂).2.val :=
        congrArg (fun p : Σ C : G.ConnectedComponent,
          (G.induce (SC C : Set V)).edgeFinset ↦
          Sym2.map (fun x : (SC p.1 : Set V) ↦ x.val) p.2.val) heq
      have h1 : Sym2.map (fun x : (SC (split e₁).1 : Set V) ↦ x.val) (split e₁).2.val =
          Sym2.map (fun x : (S : Set V) ↦ x.val) e₁.val := by
        dsimp [split]
        conv_rhs => rw [← Sym2.mk_fst_out_snd_out e₁.val]
        rfl
      have h2 : Sym2.map (fun x : (SC (split e₂).1 : Set V) ↦ x.val) (split e₂).2.val =
          Sym2.map (fun x : (S : Set V) ↦ x.val) e₂.val := by
        dsimp [split]
        conv_rhs => rw [← Sym2.mk_fst_out_snd_out e₂.val]
        rfl
      rwa [← h1, ← h2]
    exact Subtype.ext ((Sym2.map.injective Subtype.val_injective) hmap)
  have hsum_edges : (G.induce (S : Set V)).edgeSet.ncard ≤
      ∑ C : G.ConnectedComponent, (G.induce (SC C : Set V)).edgeSet.ncard := by
    have hle := Fintype.card_le_of_injective split hsplit_inj
    simp only [Fintype.card_sigma, Fintype.card_coe] at hle
    rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
    refine hle.trans_eq (Finset.sum_congr rfl fun C _ ↦ ?_)
    rw [← (G.induce (SC C : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
  have hcomp_bound : ∀ C : G.ConnectedComponent,
      (G.induce (SC C : Set V)).edgeSet.ncard ≤ (SC C).card := fun C ↦ by
    by_cases hne : (SC C).Nonempty
    · have hsubC : (SC C : Set V) ⊆ C.supp := fun v hv ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      let T : Finset C.supp := Finset.univ.filter fun x : C.supp ↦ x.val ∈ SC C
      have hTcard : T.card = (SC C).card :=
        Finset.card_bij (fun x _ ↦ x.val)
          (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, hsubC hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
      have hTne : T.Nonempty := Finset.card_pos.mp (hTcard ▸ Finset.card_pos.mpr hne)
      have hiso : G.induce (SC C : Set V) ≃g (G.induce C.supp).induce (T : Set C.supp) :=
        { toFun := fun x ↦ ⟨⟨x.val, hsubC x.property⟩, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)⟩
          invFun := fun y ↦ ⟨y.val.val, (Finset.mem_filter.mp (Finset.mem_coe.mp y.property)).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have he_eq : (G.induce (SC C : Set V)).edgeSet.ncard =
          ((G.induce C.supp).induce (T : Set C.supp)).edgeSet.ncard := by
        rw [← (G.induce (SC C : Set V)).coe_edgeFinset, Set.ncard_coe_finset,
          ← ((G.induce C.supp).induce (T : Set C.supp)).coe_edgeFinset, Set.ncard_coe_finset,
          hiso.card_edgeFinset_eq]
      rw [he_eq, ← hTcard]
      rcases h C with hacyc | huni
      · have : Nonempty (T : Set C.supp) := hTne.coe_sort
        have hbd := (hacyc.induce (T : Set C.supp)).ncard_edgeSet_add_one_le_card
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hbd
        omega
      · exact ncard_edgeSet_induce_sub_le_of_isUnicyclic huni T hTne
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, ncard_edgeSet_induce_empty, Finset.card_empty]
  have hsum_verts : ∑ C : G.ConnectedComponent, (SC C).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  exact hsum_edges.trans ((Finset.sum_le_sum fun C _ ↦ hcomp_bound C).trans_eq hsum_verts)

private lemma forall_connectedComponent_ncard_edgeSet_le_of_forall_finset [Finite V]
    {G : SimpleGraph V}
    (h : ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ S.card)
    (C : G.ConnectedComponent) :
    (G.induce C.supp).edgeSet.ncard ≤ C.supp.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter (· ∈ C.supp)
  have hS : (S : Set V) = C.supp := by ext v; simp [S]
  have hcard : S.card = C.supp.ncard := by rw [← Set.ncard_coe_finset, hS]
  have hbound := h S
  rwa [hS, hcard] at hbound

/-- A finite simple graph is a pseudoforest if and only if every connected component `C` has at
most `|C|` edges. -/
theorem isPseudoforest_iff_forall_connectedComponent_ncard_edgeSet_le [Finite V]
    {G : SimpleGraph V} :
    G.IsPseudoforest ↔
      ∀ C : G.ConnectedComponent, (G.induce C.supp).edgeSet.ncard ≤ C.supp.ncard := by
  classical
  refine ⟨fun hpf C ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hlt
    have hlt' : Nat.card C.supp < (G.induce C.supp).edgeSet.ncard := by
      rwa [Nat.card_coe_set_eq]
    exact not_isPseudoforest_of_connected_of_card_lt_ncard_edgeSet
      (G := G.induce C.supp) C.connected_toSimpleGraph hlt' (hpf.induce C.supp)
  · exact isPseudoforest_of_forall_connectedComponent_isAcyclic_or_isUnicyclic
      (fun C _ ↦ forall_connectedComponent_isAcyclic_or_isUnicyclic_of_ncard_le h C)

/-- A finite simple graph is a pseudoforest if and only if every connected component is either
acyclic or unicyclic. -/
theorem isPseudoforest_iff_forall_connectedComponent_isAcyclic_or_isUnicyclic [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsPseudoforest ↔
      ∀ (C : G.ConnectedComponent) [Fintype C.supp],
        (G.induce C.supp).IsAcyclic ∨ (G.induce C.supp).IsUnicyclic :=
  ⟨fun hpf C _ ↦ forall_connectedComponent_isAcyclic_or_isUnicyclic_of_ncard_le
      (isPseudoforest_iff_forall_connectedComponent_ncard_edgeSet_le.mp hpf) C,
    isPseudoforest_of_forall_connectedComponent_isAcyclic_or_isUnicyclic⟩

/-- A finite simple graph is a pseudoforest if and only if every induced subgraph `G[S]` has at
most `|S|` edges. -/
theorem isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le [Finite V] {G : SimpleGraph V} :
    G.IsPseudoforest ↔ ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ S.card := by
  classical
  refine ⟨fun hpf S ↦ ?_, fun h ↦ ?_⟩
  · exact forall_finset_ncard_edgeSet_induce_le_of_isAcyclic_or_isUnicyclic
      (isPseudoforest_iff_forall_connectedComponent_isAcyclic_or_isUnicyclic.mp hpf) S
  · exact isPseudoforest_iff_forall_connectedComponent_ncard_edgeSet_le.mpr
      (forall_connectedComponent_ncard_edgeSet_le_of_forall_finset h)

/-- A finite simple graph is a pseudoforest if and only if its maximal subgraph density satisfies
`G.maximalDensity ≤ 1`. -/
theorem isPseudoforest_iff_maximalDensity_le_one [Finite V] {G : SimpleGraph V} :
    G.IsPseudoforest ↔ G.maximalDensity ≤ 1 := by
  rw [isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le, maximalDensity_le_iff zero_le_one]
  refine ⟨fun h S hS ↦ ?_, fun h S ↦ ?_⟩
  · have hpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    rw [div_le_one hpos]
    exact_mod_cast h S
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [ncard_edgeSet_induce_empty]
      exact Nat.zero_le _
    · have hpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
      exact_mod_cast (div_le_one hpos).mp (h S hS)

private lemma card_internalEdges_ofSimpleGraph_le (G : SimpleGraph V)
    [hE : Fintype (Graph.ofSimpleGraph G).edgeSet]
    (S' : Finset (Graph.ofSimpleGraph G).vertexSet) :
    #((Graph.ofSimpleGraph G).internalEdges S') ≤
      (G.induce ((S'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).edgeSet.ncard
    := by
  classical
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  let _ : Fintype (G.induce (S : Set V)).edgeSet := Fintype.ofFinite _
  rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
  refine (Finset.card_bij
    (fun (e : Sym2 (S : Set V)) he ↦
      (⟨Sym2.map Subtype.val e, by
        induction e with | mk u v =>
          have hadj := (G.induce (S : Set V)).mem_edgeSet.mp (mem_edgeFinset.mp he)
          exact G.mem_edgeSet.mpr hadj⟩ :
        (Graph.ofSimpleGraph G).edgeSet))
    (fun e he ↦ by
      rw [@Graph.mem_internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE]
      induction e with | mk u v =>
        have huv : G.Adj u.val v.val :=
          (G.induce (S : Set V)).mem_edgeSet.mp (mem_edgeFinset.mp he)
        obtain ⟨u', hu', hu_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u.property)
        obtain ⟨v', hv', hv_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v.property)
        have hu_val : u'.val = u.val := hu_eq
        have hv_val : v'.val = v.val := hv_eq
        exact ⟨u', hu', v', hv', by
          change s(u.val, v.val) = s(u'.val, v'.val) ∧ _
          rw [hu_val, hv_val]
          exact ⟨rfl, G.mem_edgeSet.mpr huv⟩⟩)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h))
    (fun e he ↦ by
      obtain ⟨x, hx, y, hy, hlink⟩ :=
        (@Graph.mem_internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE S' e).mp he
      rw [Graph.ofSimpleGraph_isLink] at hlink
      have hxS : x.val ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hx)
      have hyS : y.val ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hy)
      have huv : G.Adj x.val y.val := G.mem_edgeSet.mp (hlink.1 ▸ hlink.2)
      exact ⟨s(⟨x.val, hxS⟩, ⟨y.val, hyS⟩),
        mem_edgeFinset.mpr ((G.induce (S : Set V)).mem_edgeSet.mpr huv),
        Subtype.ext hlink.1.symm⟩)).ge

/-- A finite simple graph is a pseudoforest if and only if it admits an orientation with outdegree
at most `1` at every vertex. -/
theorem isPseudoforest_iff_exists_orientation_outDegree_le_one [Fintype V] {G : SimpleGraph V} :
    G.IsPseudoforest ↔ ∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, D.outDegree v ≤ 1 := by
  classical
  rw [isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le]
  constructor
  · intro hS
    have hE : Fintype (Graph.ofSimpleGraph G).edgeSet := Fintype.ofFinite _
    have hbd : ∀ S' : Finset (Graph.ofSimpleGraph G).vertexSet,
        @Finset.card _ (@Graph.internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE S') ≤
          ∑ _x ∈ S', 1 := fun S' ↦ by
      have h1 := @card_internalEdges_ofSimpleGraph_le V G hE S'
      have h2 := hS (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
      simpa using h1.trans h2
    obtain ⟨o, ho⟩ := (@Graph.exists_orientation_outdegree_le_iff V (Sym2 V)
      (Graph.ofSimpleGraph G) hE _ (fun _ ↦ 1)).mpr hbd
    refine ⟨Digraph.ofGraphOrientation o, Digraph.isOrientationOf_ofGraphOrientation o, fun v ↦ ?_⟩
    rw [Digraph.outDegree_ofGraphOrientation]
    convert ho ⟨v, Set.mem_univ v⟩
  · rintro ⟨D, hD, hout⟩ S
    have hDS := hD.induce (S : Set V)
    calc
      (G.induce (S : Set V)).edgeSet.ncard
          = #(G.induce (S : Set V)).edgeFinset := by
            rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
      _ = (D.induce (S : Set V)).arcCount := hDS.arcCount_eq_card_edgeFinset.symm
      _ = ∑ v : (S : Set V), (D.induce (S : Set V)).outDegree v :=
        (D.induce (S : Set V)).sum_outDegree_eq_arcCount.symm
      _ ≤ ∑ v : (S : Set V), D.outDegree v.val := Finset.sum_le_sum fun v _ ↦ by
        rw [Digraph.outDegree_def, Digraph.outDegree_def]
        refine (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le ?_
        exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact Digraph.induce_adj.mp hw)
          (Set.toFinite _)
      _ ≤ ∑ _v : (S : Set V), 1 := Finset.sum_le_sum fun v _ ↦ hout v.val
      _ = S.card := by simp

/-- `[Finite V]` out-neighbor-cardinality orientation characterization of
`SimpleGraph.IsPseudoforest`. -/
theorem isPseudoforest_iff_exists_orientation_outNeighborSet_ncard_le_one [Finite V]
    {G : SimpleGraph V} :
    G.IsPseudoforest ↔
      ∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, (D.outNeighborSet v).ncard ≤ 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  simpa only [Digraph.outDegree_eq_ncard] using
    (isPseudoforest_iff_exists_orientation_outDegree_le_one (G := G))

/-- **Four-way characterization of finite pseudoforests**: for a finite simple graph `G`, the
following are equivalent:
1. `G.IsPseudoforest` (at most one simple cycle per connected component);
2. every connected component of `G` is acyclic or unicyclic;
3. every connected component `C` of `G` satisfies `|E(C)| ≤ |C|`;
4. `G.maximalDensity ≤ 1`;
5. every induced subgraph `G[S]` satisfies `|E(G[S])| ≤ |S|`;
6. `G` admits an orientation with outdegree at most `1` at every vertex. -/
theorem tfae_isPseudoforest [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    [ G.IsPseudoforest,
      ∀ (C : G.ConnectedComponent) [Fintype C.supp],
        (G.induce C.supp).IsAcyclic ∨ (G.induce C.supp).IsUnicyclic,
      ∀ C : G.ConnectedComponent, (G.induce C.supp).edgeSet.ncard ≤ C.supp.ncard,
      G.maximalDensity ≤ 1,
      ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ S.card,
      ∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, D.outDegree v ≤ 1 ].TFAE := by
  tfae_have 1 ↔ 2 := isPseudoforest_iff_forall_connectedComponent_isAcyclic_or_isUnicyclic
  tfae_have 1 ↔ 3 := isPseudoforest_iff_forall_connectedComponent_ncard_edgeSet_le
  tfae_have 1 ↔ 4 := isPseudoforest_iff_maximalDensity_le_one
  tfae_have 1 ↔ 5 := isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le
  tfae_have 1 ↔ 6 := isPseudoforest_iff_exists_orientation_outDegree_le_one
  tfae_finish

private lemma ncard_edgeSet_induce_toSimpleGraphInclusive_le_of_subsingleton
    {D : Digraph V} (hD : ∀ v, (D.outNeighborSet v).Subsingleton) (S : Finset V) :
    (D.toSimpleGraphInclusive.induce (S : Set V)).edgeSet.ncard ≤ S.card := by
  classical
  let H := D.toSimpleGraphInclusive.induce (S : Set V)
  have hedge : ∀ e : H.edgeFinset,
      D.Adj e.val.out.1.val e.val.out.2.val ∨ D.Adj e.val.out.2.val e.val.out.1.val := fun e ↦ by
    have hadj : H.Adj e.val.out.1 e.val.out.2 := by
      rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
      exact mem_edgeFinset.mp e.property
    exact hadj.2
  let tail : H.edgeFinset → S := fun e ↦
    if D.Adj e.val.out.1.val e.val.out.2.val then e.val.out.1 else e.val.out.2
  let head : H.edgeFinset → S := fun e ↦
    if D.Adj e.val.out.1.val e.val.out.2.val then e.val.out.2 else e.val.out.1
  have hadj_th : ∀ e : H.edgeFinset, D.Adj (tail e).val (head e).val := fun e ↦ by
    dsimp [tail, head]
    split_ifs with h
    · exact h
    · exact (hedge e).resolve_left h
  have hsym_th : ∀ e : H.edgeFinset, s(tail e, head e) = e.val := fun e ↦ by
    dsimp [tail, head]
    split_ifs
    · exact Sym2.mk_fst_out_snd_out e.val
    · rw [Sym2.eq_swap]
      exact Sym2.mk_fst_out_snd_out e.val
  have hinj : Function.Injective tail := fun e₁ e₂ heq ↦ by
    have hhead : head e₁ = head e₂ := Subtype.ext <| hD (tail e₁).val
      (hadj_th e₁) (heq ▸ hadj_th e₂)
    exact Subtype.ext ((hsym_th e₁).symm.trans (by rw [heq, hhead]; exact hsym_th e₂))
  have hle := Fintype.card_le_of_injective tail hinj
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  simpa only [Fintype.card_coe] using hle

private def induceHomAux (G : SimpleGraph V) (s : Set V) : G.induce s →g G := ⟨Subtype.val, id⟩

private def liftWalkInduce {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (q : G.Walk a b),
      (∀ z ∈ q.support, z ∈ s) → (ha : a ∈ s) → (hb : b ∈ s) →
        (G.induce s).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | a, _, .cons (v := b) hadj q, hq, ha, hc =>
    have hb : b ∈ s := hq b (List.mem_cons_of_mem _ (Walk.start_mem_support q))
    Walk.cons (show (G.induce s).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hadj)
      (liftWalkInduce q (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) hb hc)

private lemma map_liftWalkInduce {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ s) (ha : a ∈ s) (hb : b ∈ s),
      (liftWalkInduce q hq ha hb).map (induceHomAux G s) = q := by
  intro a b q
  induction q with
  | nil => intro _ _ _; rfl
  | cons hadj r ih =>
    intro hq ha hc
    simp only [liftWalkInduce, Walk.map_cons]
    exact congrArg (Walk.cons hadj) (ih _ _ _)

private lemma isCycle_liftWalkInduce {G : SimpleGraph V} {s : Set V} {a : V}
    (q : G.Walk a a) (hq : ∀ z ∈ q.support, z ∈ s) (ha : a ∈ s) (hc : q.IsCycle) :
    (liftWalkInduce q hq ha ha).IsCycle := by
  have hmap : (liftWalkInduce q hq ha ha).map (induceHomAux G s) = q :=
    map_liftWalkInduce q hq ha ha
  exact (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp (hmap ▸ hc)

private lemma edges_liftWalkInduce {G : SimpleGraph V} {s : Set V} {a b : V}
    (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ s) (ha : a ∈ s) (hb : b ∈ s) :
    (liftWalkInduce q hq ha hb).edges.map (Sym2.map Subtype.val) = q.edges := by
  have hmap : ((liftWalkInduce q hq ha hb).map (induceHomAux G s)).edges = q.edges :=
    congrArg Walk.edges (map_liftWalkInduce q hq ha hb)
  rw [Walk.edges_map] at hmap
  exact hmap

/-- The inclusive underlying simple graph of any digraph (possibly infinite or non-oriented) whose
vertices each have at most one out-neighbor is a pseudoforest. -/
theorem isPseudoforest_toSimpleGraphInclusive_of_subsingleton_outNeighborSet
    {D : Digraph V} (hD : ∀ v, (D.outNeighborSet v).Subsingleton) :
    D.toSimpleGraphInclusive.IsPseudoforest := by
  classical
  let G := D.toSimpleGraphInclusive
  intro C
  refine ⟨fun γ₁ γ₂ ↦ ?_⟩
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := γ₁.exists_ofWalk_eq
  obtain ⟨u₂, c₂, hc₂, rfl⟩ := γ₂.exists_ofWalk_eq
  obtain ⟨p⟩ := C.connected_toSimpleGraph u₁ u₂
  let S : Finset V :=
    (c₁.support.map Subtype.val).toFinset ∪
    (c₂.support.map Subtype.val).toFinset ∪
    (p.support.map Subtype.val).toFinset
  let H : SimpleGraph (S : Set V) := G.induce (S : Set V)
  have hHpf : H.IsPseudoforest := by
    rw [isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le]
    intro T
    let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hiso : H.induce (T : Set (S : Set V)) ≃g G.induce (T' : Set V) :=
      { toFun := fun x ↦ ⟨x.val.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ x.property)⟩
        invFun := fun y ↦ ⟨⟨y.val, by
          obtain ⟨x, _, hxy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.property)
          exact hxy ▸ x.property⟩, by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.property)
          exact Finset.mem_coe.mpr (by convert hx using 1; exact Subtype.ext hxy.symm)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hcard_eq : (H.induce (T : Set (S : Set V))).edgeSet.ncard =
        (G.induce (T' : Set V)).edgeSet.ncard := by
      rw [← (H.induce (T : Set (S : Set V))).coe_edgeFinset, Set.ncard_coe_finset,
        ← (G.induce (T' : Set V)).coe_edgeFinset, Set.ncard_coe_finset, hiso.card_edgeFinset_eq]
    rw [hcard_eq]
    exact (ncard_edgeSet_induce_toSimpleGraphInclusive_le_of_subsingleton hD T').trans
      (by simp [T'])
  let inclC : H →g (G.induce C.supp) :=
    { toFun := fun x ↦ ⟨x.val, by
        have hx := Finset.mem_coe.mp x.property
        simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map] at hx
        rcases hx with (⟨y, _, hxy⟩ | ⟨y, _, hxy⟩) | ⟨y, _, hxy⟩ <;> exact hxy ▸ y.property⟩
      map_rel' := id }
  have hinclC_inj : Function.Injective inclC := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : C.supp ↦ z.val) h)
  let sS : Set C.supp := {z : C.supp | z.val ∈ S}
  let hisoS : (G.induce C.supp).induce sS ≃g H :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨inclC y, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hS1 : ∀ z ∈ c₁.support, z ∈ sS := fun z hz ↦ by
    change z.val ∈ S
    simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact Or.inl (Or.inl ⟨z, hz, rfl⟩)
  have hS2 : ∀ z ∈ c₂.support, z ∈ sS := fun z hz ↦ by
    change z.val ∈ S
    simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact Or.inl (Or.inr ⟨z, hz, rfl⟩)
  have hSp : ∀ z ∈ p.support, z ∈ sS := fun z hz ↦ by
    change z.val ∈ S
    simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact Or.inr ⟨z, hz, rfl⟩
  have hu1 : u₁ ∈ sS := hS1 u₁ (Walk.start_mem_support c₁)
  have hu2 : u₂ ∈ sS := hS2 u₂ (Walk.start_mem_support c₂)
  let c₁H : H.Walk (hisoS ⟨u₁, hu1⟩) (hisoS ⟨u₁, hu1⟩) :=
    (liftWalkInduce c₁ hS1 hu1 hu1).map hisoS.toHom
  let c₂H : H.Walk (hisoS ⟨u₂, hu2⟩) (hisoS ⟨u₂, hu2⟩) :=
    (liftWalkInduce c₂ hS2 hu2 hu2).map hisoS.toHom
  let pH : H.Walk (hisoS ⟨u₁, hu1⟩) (hisoS ⟨u₂, hu2⟩) :=
    (liftWalkInduce p hSp hu1 hu2).map hisoS.toHom
  let Dcomp := H.connectedComponentMk (hisoS ⟨u₁, hu1⟩)
  have hReach1 : ∀ z ∈ c₁H.support, z ∈ Dcomp.supp := fun z hz ↦
    ConnectedComponent.sound (Walk.reachable (c₁H.takeUntil z hz)).symm
  have hReachp : hisoS ⟨u₂, hu2⟩ ∈ Dcomp.supp :=
    ConnectedComponent.sound (Walk.reachable pH).symm
  have hReach2 : ∀ z ∈ c₂H.support, z ∈ Dcomp.supp := fun z hz ↦
    ConnectedComponent.sound ((Walk.reachable pH).trans (Walk.reachable (c₂H.takeUntil z hz))).symm
  let c₁D := liftWalkInduce c₁H hReach1 (ConnectedComponent.connectedComponentMk_mem)
    (ConnectedComponent.connectedComponentMk_mem)
  let c₂D := liftWalkInduce c₂H hReach2 hReachp hReachp
  have hc₁D : c₁D.IsCycle := isCycle_liftWalkInduce c₁H hReach1 _
    ((isCycle_liftWalkInduce c₁ hS1 hu1 hc₁).map hisoS.injective)
  have hc₂D : c₂D.IsCycle := isCycle_liftWalkInduce c₂H hReach2 _
    ((isCycle_liftWalkInduce c₂ hS2 hu2 hc₂).map hisoS.injective)
  have heqD : (SimpleCycle.ofWalk c₁D hc₁D).edges = (SimpleCycle.ofWalk c₂D hc₂D).edges :=
    congrArg SimpleCycle.edges ((hHpf Dcomp).elim _ _)
  let proj : Sym2 Dcomp.supp → Sym2 C.supp := Sym2.map (fun x ↦ inclC x.val)
  have hproj_inj : Function.Injective proj :=
    Sym2.map.injective (fun _ _ h ↦ Subtype.ext (hinclC_inj h))
  have hmap_comp : ∀ l : List (Sym2 Dcomp.supp),
      l.map proj = (l.map (Sym2.map Subtype.val)).map (Sym2.map inclC) := fun l ↦ by
    rw [List.map_map]
    refine List.map_congr_left fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y => rfl
  have hmap_iso : ∀ l : List (Sym2 sS),
      (l.map (Sym2.map hisoS.toHom)).map (Sym2.map inclC) = l.map (Sym2.map Subtype.val) :=
    fun l ↦ by
      rw [List.map_map]
      refine List.map_congr_left fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ x y =>
        have hx : inclC (hisoS.toHom x) = x.val := Subtype.ext rfl
        have hy : inclC (hisoS.toHom y) = y.val := Subtype.ext rfl
        simp only [Function.comp_apply, Sym2.map_mk, hx, hy]
  have hmap1 : c₁D.edges.map proj = c₁.edges := by
    rw [hmap_comp, edges_liftWalkInduce c₁H hReach1 _ _]
    change ((liftWalkInduce c₁ hS1 hu1 hu1).map hisoS.toHom).edges.map (Sym2.map inclC) = c₁.edges
    rw [Walk.edges_map, hmap_iso, edges_liftWalkInduce c₁ hS1 hu1 hu1]
  have hmap2 : c₂D.edges.map proj = c₂.edges := by
    rw [hmap_comp, edges_liftWalkInduce c₂H hReach2 _ _]
    change ((liftWalkInduce c₂ hS2 hu2 hu2).map hisoS.toHom).edges.map (Sym2.map inclC) = c₂.edges
    rw [Walk.edges_map, hmap_iso, edges_liftWalkInduce c₂ hS2 hu2 hu2]
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff]
  rw [← hmap1, ← hmap2, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩
    have he'' : e' ∈ (SimpleCycle.ofWalk c₂D hc₂D).edges := heqD ▸ he'
    exact ⟨e', he'', rfl⟩
  · rintro ⟨e', he', rfl⟩
    have he'' : e' ∈ (SimpleCycle.ofWalk c₁D hc₁D).edges := heqD.symm ▸ he'
    exact ⟨e', he'', rfl⟩

/-- The inclusive underlying simple graph of any finite digraph with outdegree at most `1` at every
vertex is a pseudoforest. -/
theorem isPseudoforest_toSimpleGraphInclusive_of_outDegree_le_one [Fintype V]
    {D : Digraph V} (hD : ∀ v, D.outDegree v ≤ 1) :
    D.toSimpleGraphInclusive.IsPseudoforest := by
  refine isPseudoforest_toSimpleGraphInclusive_of_subsingleton_outNeighborSet fun v ↦ ?_
  have hnc := hD v
  rw [Digraph.outDegree_eq_ncard] at hnc
  exact fun x hx y hy ↦ (Set.ncard_le_one_iff (Set.toFinite _)).mp hnc hx hy

end PseudoforestEquiv

/-! ### 3. Nash–Williams Arboricity Theorem -/

section NashWilliams

variable {V : Type*}

private lemma restrict_ofSimpleGraph_eq_ofSimpleGraph_fromEdgeSet {G : SimpleGraph V}
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict A = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet A) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink, edgeSet_fromEdgeSet_of_subset hA]
  exact ⟨fun ⟨heA, he_eq, _⟩ ↦ ⟨he_eq, heA⟩, fun ⟨he_eq, heA⟩ ↦ ⟨heA, he_eq, hA heA⟩⟩

private lemma maximalOneDensity_le_of_exists_acyclic_edgePartition [Finite V]
    {G : SimpleGraph V} {k : ℕ}
    (h : ∃ F : Fin k → SimpleGraph V,
      (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)) :
    G.maximalOneDensity ≤ (k : ℝ) := by
  classical
  obtain ⟨F, hF_acyc, _, hF_sup, _⟩ := h
  rw [maximalOneDensity_def, maximalAlphaDensity_le_iff (by norm_num) (Nat.cast_nonneg k)]
  intro S hS
  have hpos : (0 : ℝ) < (#S : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
    linarith
  rw [div_le_iff₀ hpos]
  have hsub : (G.induce (S : Set V)).edgeFinset ⊆
      Finset.univ.biUnion fun i : Fin k ↦ ((F i).induce (S : Set V)).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, induce_adj, ← hF_sup, iSup_adj] at he
      obtain ⟨i, hi⟩ := he
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_edgeFinset.mpr hi⟩
  have hle_sum : (G.induce (S : Set V)).edgeSet.ncard ≤
      ∑ i : Fin k, ((F i).induce (S : Set V)).edgeSet.ncard := by
    rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ((F i).induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
  have h_each : ∀ i : Fin k, ((F i).induce (S : Set V)).edgeSet.ncard ≤ #S - 1 := fun i ↦ by
    have : Nonempty (S : Set V) := (Finset.card_pos.mp (by omega : 0 < #S)).coe_sort
    have hbd := ((hF_acyc i).induce (S : Set V)).ncard_edgeSet_add_one_le_card
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hbd
    omega
  have hnat : (G.induce (S : Set V)).edgeSet.ncard ≤ k * (#S - 1) := by
    refine hle_sum.trans ((Finset.sum_le_sum fun i _ ↦ h_each i).trans_eq ?_)
    simp
  have hcast : ((k * (#S - 1) : ℕ) : ℝ) = (k : ℝ) * ((#S : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #S), Nat.cast_one]
  exact hcast ▸ Nat.cast_le.mpr hnat

private lemma ncard_le_mul_cycleMatroid_rk_of_maximalOneDensity_le [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hm1 : G.maximalOneDensity ≤ (k : ℝ))
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    A.ncard ≤ k * (Graph.ofSimpleGraph G).cycleMatroid.rk A := by
  classical
  let MG := Graph.ofSimpleGraph G
  have : Finite MG.vertexSet := by rw [Graph.vertexSet_ofSimpleGraph]; exact inferInstance
  have : Finite MG.edgeSet := by rw [Graph.edgeSet_ofSimpleGraph]; exact Set.toFinite _
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet A
  have hHG : H ≤ G := fun u v huv ↦ G.mem_edgeSet.mp (hA ((fromEdgeSet_adj A).mp huv).1)
  have hHE : H.edgeSet = A := edgeSet_fromEdgeSet_of_subset hA
  have hres : MG.restrict A = Graph.ofSimpleGraph H :=
    restrict_ofSimpleGraph_eq_ofSimpleGraph_fromEdgeSet hA
  have hrk : MG.cycleMatroid.rk A = Nat.card V - Nat.card H.ConnectedComponent := by
    rw [Graph.cycleMatroid_rk_eq (G := MG) A, hres, Graph.componentCount_ofSimpleGraph,
      Graph.vertexSet_ofSimpleGraph, Set.ncard_univ]
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsum_edges : A.ncard =
      ∑ C : H.ConnectedComponent, (H.induce C.supp).edgeSet.ncard := by
    rw [← hHE, ← H.sum_connectedComponent_ncard_edgeSet]
    rfl
  have hcomp_bound : ∀ C : H.ConnectedComponent,
      (H.induce C.supp).edgeSet.ncard ≤ k * (C.supp.ncard - 1) := fun C ↦ by
    let _ : Fintype V := Fintype.ofFinite V
    let S : Finset V := C.supp.toFinset
    have hS_eq : (S : Set V) = C.supp := Set.coe_toFinset C.supp
    have hScard : S.card = C.supp.ncard := by rw [← Set.ncard_coe_finset, hS_eq]
    have hSne : S.Nonempty := by
      rw [← Finset.coe_nonempty, hS_eq]
      exact C.nonempty_supp
    by_cases hS2 : 2 ≤ S.card
    · have hsub_edges : (H.induce C.supp).edgeSet.ncard ≤
          (G.induce (S : Set V)).edgeSet.ncard := by
        rw [← hS_eq]
        exact Set.ncard_le_ncard (fun e he ↦ by
          induction e using Sym2.ind with | _ x y => exact hHG he) (Set.toFinite _)
      have hdens := ((maximalOneDensity_def G ▸ maximalAlphaDensity_le_iff (by norm_num)
        (Nat.cast_nonneg k)).mp hm1) S hS2
      have hpos : (0 : ℝ) < (#S : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS2
        linarith
      rw [div_le_iff₀ hpos] at hdens
      have hnat : (G.induce (S : Set V)).edgeSet.ncard ≤ k * (S.card - 1) := by
        have hcast : ((k * (S.card - 1) : ℕ) : ℝ) = (k : ℝ) * ((#S : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
        exact_mod_cast hcast ▸ hdens
      exact hsub_edges.trans (hScard ▸ hnat)
    · have hS1 : S.card = 1 := by
        have := Finset.card_pos.mpr hSne; omega
      have hsub : Subsingleton (S : Set V) :=
        ⟨fun x y ↦ Subtype.ext (Finset.card_le_one.mp hS1.le
          x.val (Finset.mem_coe.mp x.property) y.val (Finset.mem_coe.mp y.property))⟩
      have h0 : (H.induce C.supp).edgeSet = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeSet, induce_adj, Set.mem_empty_iff_false, iff_false]
          intro hadj
          have hx : (⟨x.val, by rw [hS_eq]; exact x.property⟩ : (S : Set V)) =
              ⟨y.val, by rw [hS_eq]; exact y.property⟩ := hsub.elim _ _
          exact hadj.ne (congrArg (fun z : (S : Set V) ↦ z.val) hx)
      rw [h0, Set.ncard_empty]
      exact Nat.zero_le _
  have hsum_verts : ∑ C : H.ConnectedComponent, C.supp.ncard = Nat.card V :=
    H.sum_connectedComponent_ncard_supp
  have hsum_sub :
      ∑ C : H.ConnectedComponent, (C.supp.ncard - 1) + Nat.card H.ConnectedComponent =
        Nat.card V := by
    have h1 : ∀ C : H.ConnectedComponent, 1 ≤ C.supp.ncard := fun C ↦
      (Set.ncard_pos (Set.toFinite C.supp)).mpr C.nonempty_supp
    have hadd : ∑ C : H.ConnectedComponent, (C.supp.ncard - 1 + 1) =
        ∑ C : H.ConnectedComponent, C.supp.ncard :=
      Finset.sum_congr rfl fun C _ ↦ Nat.sub_add_cancel (h1 C)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, hsum_verts] at hadd
    exact hadd
  calc
    A.ncard = ∑ C : H.ConnectedComponent, (H.induce C.supp).edgeSet.ncard := hsum_edges
    _ ≤ ∑ C : H.ConnectedComponent, k * (C.supp.ncard - 1) :=
      Finset.sum_le_sum fun C _ ↦ hcomp_bound C
    _ = k * ∑ C : H.ConnectedComponent, (C.supp.ncard - 1) :=
      (Finset.mul_sum _ _ _).symm
    _ = k * MG.cycleMatroid.rk A := by rw [hrk]; congr 1; omega

private lemma exists_acyclic_edgePartition_of_maximalOneDensity_le [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hm1 : G.maximalOneDensity ≤ (k : ℝ)) :
    ∃ F : Fin k → SimpleGraph V,
      (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0⟩
    rw [iSup_of_empty]
    symm
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    let S : Finset V := {u, v}
    have hS2 : #S = 2 := Finset.card_pair huv.ne
    have hbd := ((maximalOneDensity_def G ▸ maximalAlphaDensity_le_iff (by norm_num)
      (le_refl (0 : ℝ))).mp (by simpa using hm1)) S (by omega)
    have hedge : 1 ≤ (G.induce (S : Set V)).edgeSet.ncard := by
      let _ : Fintype V := Fintype.ofFinite V
      rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
      exact Finset.card_pos.mpr ⟨s(⟨u, by simp [S]⟩, ⟨v, by simp [S]⟩),
        mem_edgeFinset.mpr huv⟩
    have hSr : (#S : ℝ) - 1 = 1 := by rw [hS2]; norm_num
    rw [hSr, div_one] at hbd
    have : (1 : ℝ) ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by exact_mod_cast hedge
    linarith
  · let MG := Graph.ofSimpleGraph G
    have : Finite MG.vertexSet := by rw [Graph.vertexSet_ofSimpleGraph]; exact inferInstance
    have : Finite MG.edgeSet := by rw [Graph.edgeSet_ofSimpleGraph]; exact Set.toFinite _
    let M : Fin k → Matroid (Sym2 V) := fun _ ↦ MG.cycleMatroid
    let U : Matroid (Sym2 V) := Matroid.finUnion M
    have hU_ground : U.E = G.edgeSet := by
      rw [Matroid.finUnion_ground]
      ext e
      simp only [M, Graph.cycleMatroid_ground, Set.mem_iUnion]
      exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨⟨0, hk⟩, he⟩⟩
    obtain ⟨A, hAE, hUrk⟩ := Matroid.exists_finUnion_rk_eq M G.edgeSet
    have hA_sub : A ⊆ G.edgeSet := hAE.trans Set.inter_subset_left
    have hinter_eq : G.edgeSet ∩ (⋃ i : Fin k, (M i).E) = G.edgeSet := by
      rw [← hU_ground, ← Matroid.finUnion_ground]
      exact Set.inter_self _
    rw [hinter_eq] at hUrk
    have hsum_rk : ∑ i : Fin k, (M i).rk A = k * MG.cycleMatroid.rk A := by simp [M]
    have hcard_ge : G.edgeSet.ncard ≤ U.rk G.edgeSet := by
      have hsplit : (G.edgeSet \ A).ncard + A.ncard = G.edgeSet.ncard :=
        Set.ncard_sdiff_add_ncard_of_subset hA_sub (Set.toFinite G.edgeSet)
      have hA_rk : A.ncard ≤ k * MG.cycleMatroid.rk A :=
        ncard_le_mul_cycleMatroid_rk_of_maximalOneDensity_le hm1 hA_sub
      rw [hUrk, hsum_rk]
      omega
    obtain ⟨B, hB⟩ := U.exists_isBasis' G.edgeSet
    have hB_eq : B = G.edgeSet :=
      Set.eq_of_subset_of_ncard_le hB.subset (hB.rk_eq_ncard ▸ hcard_ge) (Set.toFinite _)
    have hU_indep : U.Indep G.edgeSet := hB_eq ▸ hB.indep
    obtain ⟨Is, hIs, hdisj, hUnion⟩ := (Matroid.finUnion_indep_iff_pairwiseDisjoint M).mp hU_indep
    refine ⟨fun i ↦ SimpleGraph.fromEdgeSet (Is i), ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hIs_sub, hForest⟩ := Graph.cycleMatroid_indep_iff.mp (hIs i)
      rw [Graph.edgeSet_ofSimpleGraph] at hIs_sub
      rw [restrict_ofSimpleGraph_eq_ofSimpleGraph_fromEdgeSet hIs_sub,
        Graph.isForest_ofSimpleGraph_iff] at hForest
      exact hForest
    · intro i u v huv
      obtain ⟨hIs_sub, _⟩ := Graph.cycleMatroid_indep_iff.mp (hIs i)
      rw [Graph.edgeSet_ofSimpleGraph] at hIs_sub
      exact G.mem_edgeSet.mp (hIs_sub ((fromEdgeSet_adj (Is i)).mp huv).1)
    · apply edgeSet_injective
      rw [edgeSet_iSup, hUnion]
      refine Set.iUnion_congr fun i ↦ ?_
      obtain ⟨hIs_sub, _⟩ := Graph.cycleMatroid_indep_iff.mp (hIs i)
      rw [Graph.edgeSet_ofSimpleGraph] at hIs_sub
      exact edgeSet_fromEdgeSet_of_subset hIs_sub
    · intro i j hij
      obtain ⟨hIs_i, _⟩ := Graph.cycleMatroid_indep_iff.mp (hIs i)
      obtain ⟨hIs_j, _⟩ := Graph.cycleMatroid_indep_iff.mp (hIs j)
      rw [Graph.edgeSet_ofSimpleGraph] at hIs_i hIs_j
      rw [edgeSet_fromEdgeSet_of_subset hIs_i, edgeSet_fromEdgeSet_of_subset hIs_j]
      exact hdisj hij

/-- **Nash–Williams Arboricity Theorem**: a finite simple graph `G` admits a decomposition into `k`
pairwise edge-disjoint acyclic spanning subgraphs (forests) if and only if its maximal $1$-density
satisfies `G.maximalOneDensity ≤ k`. -/
theorem exists_acyclic_edgePartition_iff_maximalOneDensity_le [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    (∃ F : Fin k → SimpleGraph V,
      (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)) ↔
      G.maximalOneDensity ≤ (k : ℝ) :=
  ⟨maximalOneDensity_le_of_exists_acyclic_edgePartition,
    exists_acyclic_edgePartition_of_maximalOneDensity_le⟩

/-- Two-forest specialization of the Nash–Williams arboricity theorem: every finite simple graph
with `G.maximalOneDensity ≤ 2` is the edge-disjoint union of two forests. -/
theorem exists_two_acyclic_edgePartition_of_maximalOneDensity_le_two [Finite V]
    {G : SimpleGraph V} (hG : G.maximalOneDensity ≤ 2) :
    ∃ F₁ F₂ : SimpleGraph V,
      F₁.IsAcyclic ∧ F₂.IsAcyclic ∧ F₁ ≤ G ∧ F₂ ≤ G ∧
        F₁ ⊔ F₂ = G ∧ Disjoint F₁.edgeSet F₂.edgeSet := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ :=
    (exists_acyclic_edgePartition_iff_maximalOneDensity_le G 2).mpr (by simpa using hG)
  refine ⟨F 0, F 1, hAcyc 0, hAcyc 1, hLe 0, hLe 1, ?_, hDisj (by decide)⟩
  rw [← hSup]
  ext u v
  simp [iSup_adj, Fin.exists_fin_two]

end NashWilliams

/-! ### 4. Density Comparison and the Kuperwasser–Samotij–Wigderson Conjecture -/

section KuperwasserSamotijWigderson

/-- Under standard Lean axioms, comparison between maximal $(4/3)$-density and maximal
$2$-density: for any real
`m > 3 / 2` and finite simple graph `G`, `m_{4/3}(G) < max m (m₂(G))`. -/
theorem maximalFourThirdsDensity_lt_max_maximalTwoDensity {V : Type*} [Finite V]
    (G : SimpleGraph V) {m : ℝ} (hm : 3 / 2 < m) :
    G.maximalFourThirdsDensity < max m G.maximalTwoDensity := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hV : 2 ≤ Fintype.card V
  · rw [maximalFourThirdsDensity_def, maximalAlphaDensity_lt_iff (by norm_num) hV]
    intro S hS
    by_cases hle :
        ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - 4 / 3) ≤ 3 / 2
    · exact lt_of_le_of_lt hle (lt_of_lt_of_le hm (le_max_left _ _))
    · push Not at hle
      have hS2r : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
      have hden1 : (0 : ℝ) < (#S : ℝ) - 4 / 3 := by linarith
      have hmul : 3 / 2 * ((#S : ℝ) - 4 / 3) < ((G.induce (S : Set V)).edgeSet.ncard : ℝ) :=
        (lt_div_iff₀ hden1).mp hle
      have he2 : 2 ≤ (G.induce (S : Set V)).edgeSet.ncard := by
        have h1 : (1 : ℝ) < ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by linarith
        exact_mod_cast h1
      have hS3 : 3 ≤ #S := by
        classical
        have hch : (G.induce (S : Set V)).edgeSet.ncard ≤ (#S).choose 2 := by
          rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
          have h := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
          rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
        by_contra hlt
        have hS2eq : #S = 2 := by omega
        rw [hS2eq] at hch
        exact absurd (he2.trans hch) (by decide)
      have hS3r : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS3
      have hden2 : (0 : ℝ) < (#S : ℝ) - 2 := by linarith
      have hlt :
          ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - 4 / 3) <
            (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) := by
        rw [div_lt_div_iff₀ hden1 hden2]
        linarith
      exact lt_of_lt_of_le hlt
        ((G.induced_twoDensity_le_maximalTwoDensity hS3).trans (le_max_right _ _))
  · rw [maximalFourThirdsDensity_def,
      maximalAlphaDensity_eq_zero_of_card_lt_two G (4 / 3) (by omega)]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- **Kuperwasser–Samotij–Wigderson Conjecture**: the forest-decomposition conjecture asserting
that for every real `m > 0`, every finite simple graph `G` with `G.maximalDensity ≤ m` contains
an acyclic spanning subgraph (forest) `F ≤ G` such that `(G \ F).maximalTwoDensity ≤ m`.

Formulated canonically on `(V : Type) [Fintype V]`; see
`SimpleGraph.kuperwasserSamotijWigdersonConjecture_iff` for the universe-polymorphic equivalence
over arbitrary finite vertex types. -/
def KuperwasserSamotijWigdersonConjecture : Prop :=
  ∀ (m : ℝ), 0 < m → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.maximalDensity ≤ m → ∃ F ≤ G, F.IsAcyclic ∧ (G \ F).maximalTwoDensity ≤ m

/-- Definitional unfolding of `SimpleGraph.KuperwasserSamotijWigdersonConjecture`. -/
lemma kuperwasserSamotijWigdersonConjecture_def :
    KuperwasserSamotijWigdersonConjecture =
      ∀ (m : ℝ), 0 < m → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.maximalDensity ≤ m → ∃ F ≤ G, F.IsAcyclic ∧ (G \ F).maximalTwoDensity ≤ m :=
  rfl

private lemma exists_acyclic_maximalTwoDensity_le_of_iso {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) {m : ℝ}
    (h : ∃ F ≤ H, F.IsAcyclic ∧ (H \ F).maximalTwoDensity ≤ m) :
    ∃ F ≤ G, F.IsAcyclic ∧ (G \ F).maximalTwoDensity ≤ m := by
  obtain ⟨F, hFH, hFacyc, hFm2⟩ := h
  let F' : SimpleGraph V := F.comap e.symm
  have hF'G : F' ≤ G := fun u v huv ↦ e.symm.map_rel_iff.mp (hFH huv)
  have hF'iso : F' ≃g F := ⟨e.symm.toEquiv, Iff.rfl⟩
  have hdiffIso : (G \ F') ≃g (H \ F) :=
    ⟨e.symm.toEquiv, by
      intro u v
      simp only [sdiff_adj, F', comap_adj, RelIso.coe_fn_toEquiv, RelIso.map_rel_iff]⟩
  exact ⟨F', hF'G, hF'iso.isAcyclic_iff.mpr hFacyc, hdiffIso.maximalTwoDensity_eq.trans_le hFm2⟩

/-- Universe-polymorphic characterization of `SimpleGraph.KuperwasserSamotijWigdersonConjecture`
over arbitrary finite vertex types. -/
theorem kuperwasserSamotijWigdersonConjecture_iff.{u} :
    KuperwasserSamotijWigdersonConjecture ↔
      ∀ (m : ℝ), 0 < m → ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.maximalDensity ≤ m → ∃ F ≤ G, F.IsAcyclic ∧ (G \ F).maximalTwoDensity ≤ m := by
  refine ⟨fun h m hm V _ G hG ↦ ?_, fun h m hm V _ G hG ↦ ?_⟩
  · let _ : Fintype V := Fintype.ofFinite V
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := ⟨e.symm, Iff.rfl⟩
    exact exists_acyclic_maximalTwoDensity_le_of_iso iso
      (h m hm (Fin (Fintype.card V)) (G.comap e.symm) (iso.maximalDensity_eq.trans_le hG))
  · let iso : G.comap Equiv.ulift.{u} ≃g G := ⟨Equiv.ulift.{u}, Iff.rfl⟩
    exact exists_acyclic_maximalTwoDensity_le_of_iso iso
      (h m hm (ULift.{u} V) (G.comap Equiv.ulift.{u}) (iso.maximalDensity_eq.trans_le hG))

/-- Universe-polymorphic instantiation of `SimpleGraph.KuperwasserSamotijWigdersonConjecture` on
any finite simple graph. -/
theorem KuperwasserSamotijWigdersonConjecture.exists_acyclic_maximalTwoDensity_le
    (h : KuperwasserSamotijWigdersonConjecture) {V : Type*} [Finite V] (G : SimpleGraph V)
    {m : ℝ} (hm : 0 < m) (hG : G.maximalDensity ≤ m) :
    ∃ F ≤ G, F.IsAcyclic ∧ (G \ F).maximalTwoDensity ≤ m :=
  kuperwasserSamotijWigdersonConjecture_iff.mp h m hm V G hG

/-- Conditional pseudoforest-removal implication of
`SimpleGraph.KuperwasserSamotijWigdersonConjecture`: every finite simple graph `G` contains a
pseudoforest `F ≤ G` with `(G \ F).maximalTwoDensity ≤ G.maximalDensity`. -/
theorem KuperwasserSamotijWigdersonConjecture.exists_isPseudoforest_maximalTwoDensity_le
    (h : KuperwasserSamotijWigdersonConjecture) {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ F ≤ G, F.IsPseudoforest ∧ (G \ F).maximalTwoDensity ≤ G.maximalDensity := by
  by_cases hpos : 0 < G.maximalDensity
  · obtain ⟨F, hFG, hFacyc, hFm2⟩ := h.exists_acyclic_maximalTwoDensity_le G hpos le_rfl
    exact ⟨F, hFG, hFacyc.isPseudoforest, hFm2⟩
  · have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      classical
      let S : Finset V := {u, v}
      have hSne : S.Nonempty := ⟨u, by simp [S]⟩
      have hedge : 0 < (G.induce (S : Set V)).edgeSet.ncard := by
        refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(⟨u, by simp [S]⟩, ⟨v, by simp [S]⟩), ?_⟩
        exact huv
      have hbd := G.ncard_edgeSet_induce_div_le_maximalDensity hSne
      have hdiv : (0 : ℝ) < ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (#S : ℝ) :=
        div_pos (Nat.cast_pos.mpr hedge) (Nat.cast_pos.mpr (Finset.card_pos.mpr hSne))
      exact hpos (lt_of_lt_of_le hdiv hbd)
    subst hbot
    exact ⟨⊥, le_rfl, isPseudoforest_bot, by simp⟩

/-- Conditional $(4/3)$-density implication of
`SimpleGraph.KuperwasserSamotijWigdersonConjecture`: for `3 / 2 < m`, every finite simple graph
`G` with `G.maximalDensity ≤ m` contains a forest `F ≤ G` with
`(G \ F).maximalFourThirdsDensity < m`. -/
theorem KuperwasserSamotijWigdersonConjecture.exists_acyclic_maximalFourThirdsDensity_lt
    (h : KuperwasserSamotijWigdersonConjecture) {V : Type*} [Finite V] (G : SimpleGraph V)
    {m : ℝ} (hm : 3 / 2 < m) (hG : G.maximalDensity ≤ m) :
    ∃ F ≤ G, F.IsAcyclic ∧ (G \ F).maximalFourThirdsDensity < m := by
  obtain ⟨F, hFG, hFacyc, hFm2⟩ := h.exists_acyclic_maximalTwoDensity_le G (by linarith) hG
  refine ⟨F, hFG, hFacyc, lt_of_lt_of_le ?_ (max_le le_rfl hFm2)⟩
  exact maximalFourThirdsDensity_lt_max_maximalTwoDensity (G \ F) hm

/-- Unconditional base case under standard Lean axioms of
`SimpleGraph.KuperwasserSamotijWigdersonConjecture`:
every acyclic finite simple graph `G` satisfies the conclusion for every `0 ≤ m` via `F = G`. -/
theorem exists_acyclic_maximalTwoDensity_le_of_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {m : ℝ} (hm : 0 ≤ m) :
    ∃ F ≤ G, F.IsAcyclic ∧ (G \ F).maximalTwoDensity ≤ m :=
  ⟨G, le_rfl, hG, by simp [hm]⟩

end KuperwasserSamotijWigderson

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive pseudoforest witness on `Fin 3`: `cycleGraph 3` is a pseudoforest (unicyclic). -/
theorem isPseudoforest_cycleGraph_three : (cycleGraph 3).IsPseudoforest :=
  cycleGraph_three_isUnicyclic.isPseudoforest

/-- Positive directed-orientation witness on `Fin 3`: the directed `3`-cycle has outdegree `1`
everywhere, so its inclusive underlying simple graph is a non-acyclic pseudoforest. -/
theorem isPseudoforest_toSimpleGraphInclusive_fin_three_cycle :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
    (∀ v, D.outDegree v ≤ 1) ∧ D.toSimpleGraphInclusive.IsPseudoforest ∧
      ¬ D.toSimpleGraphInclusive.IsAcyclic := by
  intro D
  have hout : ∀ v, D.outDegree v ≤ 1 := fun v ↦ by
    rw [Digraph.outDegree_eq_ncard]
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun hx hy ↦ by
      simp only [Digraph.mem_outNeighborSet_iff, D] at hx hy
      exact hx.trans hy.symm
  refine ⟨hout, isPseudoforest_toSimpleGraphInclusive_of_outDegree_le_one hout, fun hacyc ↦ ?_⟩
  let G := D.toSimpleGraphInclusive
  have hG : G = completeGraph (Fin 3) := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp only [G, D, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, top_adj] <;> decide
  have hbd := hacyc.ncard_edgeSet_add_one_le_card
  have he3 : G.edgeSet.ncard = 3 := by
    classical
    rw [hG, ← (completeGraph (Fin 3)).coe_edgeFinset, Set.ncard_coe_finset]
    convert (by decide : #(completeGraph (Fin 3)).edgeFinset = 3)
  rw [he3, Nat.card_fin] at hbd
  omega

/-- Negative pseudoforest witness on `Fin 4`: `K_4 - e` (two triangles sharing an edge) is
connected with `4` vertices and `5` edges and is therefore not a pseudoforest. -/
theorem not_isPseudoforest_top_deleteEdges_fin_four :
    ¬ ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 3)}).IsPseudoforest := by
  let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 3)}
  have hconn : G.Connected := ⟨fun u v ↦ by
    have h1 : ∀ x : Fin 4, G.Reachable 1 x := fun x ↦ by
      fin_cases x
      · exact (show G.Adj 1 0 by decide).reachable
      · exact Reachable.refl 1
      · exact (show G.Adj 1 2 by decide).reachable
      · exact (show G.Adj 1 3 by decide).reachable
    exact (h1 u).symm.trans (h1 v)⟩
  have hedge : G.edgeSet.ncard = 5 := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    decide
  have hcard4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  exact not_isPseudoforest_of_connected_of_card_lt_ncard_edgeSet hconn
    (by dsimp only [G] at hedge; rw [hedge, hcard4]; decide)

/-- Exact maximal $1$-density of $K_4$: `(completeGraph (Fin 4)).maximalOneDensity = 2`. -/
theorem maximalOneDensity_completeGraph_fin_four :
    (completeGraph (Fin 4)).maximalOneDensity = 2 := by
  let G : SimpleGraph (Fin 4) := completeGraph (Fin 4)
  refine le_antisymm ?_ ?_
  · rw [maximalOneDensity_def, maximalAlphaDensity_le_iff (by norm_num) (by norm_num)]
    intro S hS
    have hpos : (0 : ℝ) < (#S : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
      linarith
    rw [div_le_iff₀ hpos]
    have hle4 : #S ≤ 4 := Finset.card_le_univ S
    have hedge : (G.induce (S : Set (Fin 4))).edgeSet.ncard ≤ (#S).choose 2 := by
      rw [← (G.induce (S : Set (Fin 4))).coe_edgeFinset, Set.ncard_coe_finset]
      have h := (G.induce (S : Set (Fin 4))).card_edgeFinset_le_card_choose_two
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
    have hch : (#S).choose 2 ≤ 2 * (#S - 1) := by
      have hcases : #S = 2 ∨ #S = 3 ∨ #S = 4 := by omega
      rcases hcases with h2 | h3 | h4
      · rw [h2]; decide
      · rw [h3]; decide
      · rw [h4]; decide
    have hnat : (G.induce (S : Set (Fin 4))).edgeSet.ncard ≤ 2 * (#S - 1) := hedge.trans hch
    have hcast : ((2 * (#S - 1) : ℕ) : ℝ) = 2 * ((#S : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ #S), Nat.cast_one]
    exact hcast ▸ Nat.cast_le.mpr hnat
  · have hbd := G.ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity (α := 1) (by norm_num)
      (S := Finset.univ) (by decide)
    have he6 : (G.induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).edgeSet.ncard = 6 := by
      rw [← (G.induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).coe_edgeFinset,
        Set.ncard_coe_finset]
      decide
    rw [← maximalOneDensity_def, he6] at hbd
    norm_num at hbd
    exact hbd

/-- Positive Nash–Williams witness on `Fin 4`: $K_4$ decomposes into two edge-disjoint forests. -/
theorem exists_two_acyclic_edgePartition_completeGraph_fin_four :
    ∃ F₁ F₂ : SimpleGraph (Fin 4),
      F₁.IsAcyclic ∧ F₂.IsAcyclic ∧ F₁ ≤ completeGraph (Fin 4) ∧ F₂ ≤ completeGraph (Fin 4) ∧
        F₁ ⊔ F₂ = completeGraph (Fin 4) ∧ Disjoint F₁.edgeSet F₂.edgeSet :=
  exists_two_acyclic_edgePartition_of_maximalOneDensity_le_two
    maximalOneDensity_completeGraph_fin_four.le

/-- Negative Nash–Williams witness on `Fin 5`: $K_5$ has $m_1(K_5) = 5/2 > 2$ and therefore
cannot be decomposed into two forests. -/
theorem not_exists_acyclic_edgePartition_top_fin_five_two :
    ¬ ∃ F : Fin 2 → SimpleGraph (Fin 5),
      (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ (⊤ : SimpleGraph (Fin 5))) ∧ (⨆ i, F i = ⊤) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  rw [exists_acyclic_edgePartition_iff_maximalOneDensity_le]
  have hbd := (⊤ : SimpleGraph (Fin 5)).ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity
    (α := 1) (by norm_num) (S := Finset.univ) (by decide)
  have he10 : ((⊤ : SimpleGraph (Fin 5)).induce
      ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).edgeSet.ncard = 10 := by
    rw [← ((⊤ : SimpleGraph (Fin 5)).induce
      ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).coe_edgeFinset, Set.ncard_coe_finset]
    decide
  rw [← maximalOneDensity_def, he10] at hbd
  norm_num at hbd
  intro hm
  norm_num at hm
  linarith

/-- Positive KSW witness on `Fin 4`: $K_4$ has $m(K_4) = 3/2$ and contains an acyclic spanning
subgraph `F` whose complement `K_4 \ F` is acyclic and hence has `m₂(K_4 \ F) ≤ 1 ≤ 3 / 2`. -/
theorem exists_acyclic_maximalTwoDensity_le_completeGraph_fin_four :
    ∃ F ≤ completeGraph (Fin 4), F.IsAcyclic ∧
      (completeGraph (Fin 4) \ F).maximalTwoDensity ≤ 3 / 2 := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hle₁, _, hSup, hDisj⟩ :=
    exists_two_acyclic_edgePartition_completeGraph_fin_four
  have hdiff : completeGraph (Fin 4) \ F₁ = F₂ := by
    ext u v
    simp only [sdiff_adj]
    rw [← hSup, sup_adj]
    refine ⟨fun ⟨h12, h1⟩ ↦ h12.resolve_left h1, fun h2 ↦ ⟨Or.inr h2, fun h1 ↦ ?_⟩⟩
    exact Set.disjoint_left.mp hDisj (F₁.mem_edgeSet.mpr h1) (F₂.mem_edgeSet.mpr h2)
  refine ⟨F₁, hle₁, hF₁, ?_⟩
  rw [hdiff]
  have hm2 : F₂.maximalTwoDensity ≤ 1 := maximalTwoDensity_le_one_iff_isAcyclic.mpr hF₂
  linarith

/-- Boundary-sharpness witness for `SimpleGraph.maximalFourThirdsDensity_lt_max_maximalTwoDensity`:
at `m = 3 / 2`, $K_2$ has $m_{4/3}(K_2) = 3 / 2 = \max(3 / 2, m_2(K_2))$, so strict inequality
fails. -/
theorem not_maximalFourThirdsDensity_lt_max_completeGraph_fin_two :
    ¬ (completeGraph (Fin 2)).maximalFourThirdsDensity <
        max (3 / 2) (completeGraph (Fin 2)).maximalTwoDensity := by
  have he1 : (completeGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← (completeGraph (Fin 2)).coe_edgeFinset, Set.ncard_coe_finset]
    decide
  have hm2 : (completeGraph (Fin 2)).maximalTwoDensity = 1 / 2 :=
    maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one he1
  have hbd := (completeGraph (Fin 2)).ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity
    (α := 4 / 3) (by norm_num) (S := Finset.univ) (by decide)
  have heind : ((completeGraph (Fin 2)).induce
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).edgeSet.ncard = 1 := by
    rw [← ((completeGraph (Fin 2)).induce
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).coe_edgeFinset, Set.ncard_coe_finset]
    decide
  rw [← maximalFourThirdsDensity_def, heind] at hbd
  rw [hm2]
  norm_num at hbd ⊢
  linarith

end Witnesses

end SimpleGraph
