module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Module.Submodule.Ker

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Cyclomatic Number, Binary Cycle Space, and Unicyclic Graphs

This module develops the cyclomatic number (circuit rank) $\nu(G)$ of a finite simple graph,
the $\mathbb{F}_2$-incidence boundary map `SimpleGraph.modTwoBoundary` and binary cycle space
`SimpleGraph.cycleSpace`, the dimension formula $\dim_{\mathbb{F}_2} \mathcal{C}(G) = \nu(G)$,
the edge-parity functional and odd-cycle cardinality bound, and the structural characterization
of unicyclic graphs.

## Main declarations

* `SimpleGraph.card_verts_le_card_edgeFinset_add_card_connectedComponent`,
  `SimpleGraph.cyclomaticNumber`, `SimpleGraph.cyclomaticNumber_def`,
  `SimpleGraph.cyclomaticNumber_add_card_verts`, `SimpleGraph.Iso.cyclomaticNumber_eq`,
  `SimpleGraph.Connected.cyclomaticNumber_eq`,
  `SimpleGraph.Connected.cyclomaticNumber_add_card_verts`,
  `SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic`,
  `SimpleGraph.IsTree.cyclomaticNumber_eq_zero`,
  `SimpleGraph.isUnicyclic_iff_connected_and_cyclomaticNumber_eq_one`,
  `SimpleGraph.IsUnicyclic.cyclomaticNumber_eq_one`,
  `SimpleGraph.cyclomaticNumber_deleteEdges_singleton_of_not_isBridge`:
  cyclomatic number and its invariance, acyclicity, and edge-deletion laws.
* `SimpleGraph.modTwoBoundary`, `SimpleGraph.modTwoBoundary_apply`, `SimpleGraph.cycleSpace`,
  `SimpleGraph.cycleSpace_def`, `SimpleGraph.mem_cycleSpace_iff_modTwoBoundary`,
  `SimpleGraph.mem_cycleSpace_iff`, `SimpleGraph.finrank_range_modTwoBoundary`,
  `SimpleGraph.finrank_cycleSpace`, `SimpleGraph.card_cycleSpace`:
  $\mathbb{F}_2$ incidence boundary, cycle space, rank-nullity dimension formula, and cardinality.
* `SimpleGraph.cycleSpaceParity`, `SimpleGraph.cycleSpaceParity_apply`,
  `SimpleGraph.SimpleCycle.indicator_mem_cycleSpace`, `SimpleGraph.SimpleCycle.toCycleSpace`,
  `SimpleGraph.SimpleCycle.toCycleSpace_apply`, `SimpleGraph.SimpleCycle.toCycleSpace_injective`,
  `SimpleGraph.SimpleCycle.toCycleSpace_ne_zero`,
  `SimpleGraph.SimpleCycle.cycleSpaceParity_toCycleSpace`,
  `SimpleGraph.one_le_cyclomaticNumber_of_not_isBipartite`,
  `SimpleGraph.card_odd_simpleCycles_le`, `SimpleGraph.card_simpleCycles_length_eq_le`,
  `SimpleGraph.two_mul_card_simpleCycles_length_eq_le`:
  edge-parity linear functional, cycle indicators, and odd-cycle cardinality upper bounds.
* `SimpleGraph.IsUnicyclic.deleteEdge_isTree_of_mem`,
  `SimpleGraph.IsUnicyclic.deleteEdge_isBipartite_of_mem`,
  `SimpleGraph.IsUnicyclic.exists_deleteEdge_isTree`,
  `SimpleGraph.IsUnicyclic.exists_deleteEdge_isBipartite`,
  `SimpleGraph.IsUnicyclic.card_allSimpleCycles_eq_one`,
  `SimpleGraph.IsUnicyclic.existsUnique_simpleCycle`,
  `SimpleGraph.IsUnicyclic.odd_length_of_not_isBipartite`,
  `SimpleGraph.isUnicyclic_iff_connected_and_card_allSimpleCycles_eq_one`:
  structural characterization of unicyclic graphs via edge deletion and cycle uniqueness.
* Concrete witnesses: `SimpleGraph.cyclomaticNumber_completeGraph_fin_three`,
  `SimpleGraph.isUnicyclic_completeGraph_fin_three`,
  `SimpleGraph.card_allSimpleCycles_completeGraph_fin_three`,
  `SimpleGraph.card_cycleSpace_completeGraph_fin_three`,
  `SimpleGraph.cyclomaticNumber_completeGraph_fin_four`,
  `SimpleGraph.card_cycleSpace_completeGraph_fin_four`,
  `SimpleGraph.not_isUnicyclic_completeGraph_fin_four`,
  `SimpleGraph.cyclomaticNumber_pathGraph_three`,
  `SimpleGraph.card_cycleSpace_pathGraph_three`.

## References

* Lei Zhang, Yaoping Hou, *Nodal domain theorem of signed hypergraphs*, arXiv:2207.02664 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Cyclomatic Number (Circuit Rank) -/

section CyclomaticNumber

variable {V W : Type*}

/-- Spanning-forest edge lower bound on a finite simple graph:
`|V| ≤ |E(G)| + ω(G)`, where `ω(G) = Nat.card G.ConnectedComponent`. -/
theorem card_verts_le_card_edgeFinset_add_card_connectedComponent (G : SimpleGraph V) [Fintype V]
    [Fintype G.edgeSet] :
    Fintype.card V ≤ G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hcomp : ∀ c : G.ConnectedComponent,
      c.supp.ncard ≤ c.toSimpleGraph.edgeSet.ncard + 1 := fun c ↦ by
    have hle := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rwa [← c.ncard_supp, Nat.card_coe_set_eq] at hle
  have hsum : ∑ c : G.ConnectedComponent, c.supp.ncard ≤
      ∑ c : G.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 1) :=
    Finset.sum_le_sum fun c _ ↦ hcomp c
  rw [G.sum_connectedComponent_ncard_supp, Finset.sum_add_distrib,
    G.sum_connectedComponent_ncard_edgeSet, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, ← G.coe_edgeFinset, Set.ncard_coe_finset] at hsum
  simpa [Nat.card_eq_fintype_card] using hsum

/-- The *cyclomatic number* (circuit rank / first Betti number) of a finite simple graph `G`,
defined as `|E(G)| + ω(G) - |V|`. -/
noncomputable def cyclomaticNumber (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] : ℕ :=
  G.edgeFinset.card + Nat.card G.ConnectedComponent - Fintype.card V

/-- Definitional unfolding of `SimpleGraph.cyclomaticNumber`. -/
theorem cyclomaticNumber_def (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] :
    G.cyclomaticNumber = G.edgeFinset.card + Nat.card G.ConnectedComponent - Fintype.card V := rfl

/-- Fundamental cyclomatic identity: `ν(G) + |V| = |E(G)| + ω(G)`. -/
theorem cyclomaticNumber_add_card_verts (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] :
    G.cyclomaticNumber + Fintype.card V = G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  have hle := card_verts_le_card_edgeFinset_add_card_connectedComponent G
  rw [cyclomaticNumber_def]
  omega

/-- Graph isomorphisms preserve the cyclomatic number. -/
theorem Iso.cyclomaticNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (e : G ≃g H) :
    G.cyclomaticNumber = H.cyclomaticNumber := by
  rw [cyclomaticNumber_def, cyclomaticNumber_def, e.card_edgeFinset_eq,
    Nat.card_congr e.connectedComponentEquiv, Fintype.card_congr e.toEquiv]

/-- For a connected finite graph `G`, `ν(G) = |E(G)| + 1 - |V|`. -/
theorem Connected.cyclomaticNumber_eq {G : SimpleGraph V} [Fintype V] [Fintype G.edgeSet]
    (hG : G.Connected) :
    G.cyclomaticNumber = G.edgeFinset.card + 1 - Fintype.card V := by
  rw [cyclomaticNumber_def, card_connectedComponent_eq_one_iff.mpr hG]

/-- For a connected finite graph `G`, `ν(G) + |V| = |E(G)| + 1`. -/
theorem Connected.cyclomaticNumber_add_card_verts {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] (hG : G.Connected) :
    G.cyclomaticNumber + Fintype.card V = G.edgeFinset.card + 1 := by
  rw [SimpleGraph.cyclomaticNumber_add_card_verts, card_connectedComponent_eq_one_iff.mpr hG]

/-- The empty simple graph on any finite vertex type has cyclomatic number `0`. -/
@[simp]
theorem cyclomaticNumber_bot [Fintype V] : (⊥ : SimpleGraph V).cyclomaticNumber = 0 := by
  classical
  have hbot : (⊥ : SimpleGraph V).ConnectedComponent ≃ V :=
    ⟨fun c ↦ Quot.liftOn c id (fun _ _ h ↦ by
      rcases h with ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj not_false),
      (⊥ : SimpleGraph V).connectedComponentMk,
      fun c ↦ c.ind fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [cyclomaticNumber_def, edgeFinset_bot, Finset.card_empty, zero_add]
  have hc : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Fintype.card V := by
    rw [Nat.card_congr hbot, Nat.card_eq_fintype_card]
  rw [hc, Nat.sub_self]

private lemma card_edgeFinset_deleteEdges_singleton {G : SimpleGraph V} [Fintype G.edgeSet]
    {e : Sym2 V} (he : e ∈ G.edgeSet) [Fintype (G.deleteEdges {e}).edgeSet] :
    (G.deleteEdges {e}).edgeFinset.card + 1 = G.edgeFinset.card := by
  classical
  have hsub : ({e} : Finset (Sym2 V)) ⊆ G.edgeFinset :=
    Finset.singleton_subset_iff.mpr (mem_edgeFinset.mpr he)
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_singleton] at hcard
  have hset : (G.deleteEdges {e}).edgeFinset = G.edgeFinset \ {e} := by
    ext x
    simp [edgeSet_deleteEdges]
  rw [hset]
  exact hcard

private lemma reachable_deleteEdges_singleton_iff {G : SimpleGraph V} {e : Sym2 V}
    (hnb : ¬G.IsBridge e) (u v : V) :
    (G.deleteEdges {e}).Reachable u v ↔ G.Reachable u v :=
  ⟨fun h ↦ h.mono (deleteEdges_le {e}), fun h ↦ h.reachable_deleteEdges_of_not_isBridge hnb⟩

private def connectedComponentEquivDeleteEdges {G : SimpleGraph V} {e : Sym2 V}
    (hnb : ¬G.IsBridge e) :
    G.ConnectedComponent ≃ (G.deleteEdges {e}).ConnectedComponent where
  toFun c := Quot.liftOn c (G.deleteEdges {e}).connectedComponentMk fun _ _ h ↦
    ConnectedComponent.sound ((reachable_deleteEdges_singleton_iff hnb _ _).mpr h)
  invFun c := Quot.liftOn c G.connectedComponentMk fun _ _ h ↦
    ConnectedComponent.sound ((reachable_deleteEdges_singleton_iff hnb _ _).mp h)
  left_inv c := c.ind fun _ ↦ rfl
  right_inv c := c.ind fun _ ↦ rfl

/-- Deleting a non-bridge edge `e ∈ G.edgeSet` decreases `cyclomaticNumber` by `1`. -/
theorem cyclomaticNumber_deleteEdges_singleton_of_not_isBridge {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] {e : Sym2 V} (he : e ∈ G.edgeSet) (hnb : ¬G.IsBridge e)
    [Fintype (G.deleteEdges {e}).edgeSet] :
    (G.deleteEdges {e}).cyclomaticNumber + 1 = G.cyclomaticNumber := by
  classical
  have hcomp : Nat.card (G.deleteEdges {e}).ConnectedComponent = Nat.card G.ConnectedComponent :=
    (Nat.card_congr (connectedComponentEquivDeleteEdges hnb)).symm
  have hedge := card_edgeFinset_deleteEdges_singleton he
  have h1 := (G.deleteEdges {e}).cyclomaticNumber_add_card_verts
  have h2 := G.cyclomaticNumber_add_card_verts
  rw [hcomp] at h1
  omega

/-- A finite simple graph has cyclomatic number `0` if and only if it is acyclic. -/
theorem cyclomaticNumber_eq_zero_iff_isAcyclic {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] : G.cyclomaticNumber = 0 ↔ G.IsAcyclic := by
  constructor
  · intro h0 v c hc
    classical
    have henil : c.edges ≠ [] := by simp [hc.not_nil]
    obtain ⟨e, hemem⟩ := List.exists_mem_of_ne_nil c.edges henil
    have heG : e ∈ G.edgeSet := c.edges_subset_edgeSet hemem
    have hnb : ¬G.IsBridge e := fun hbr ↦ hbr.notMem_edges_of_isCycle hc hemem
    have := cyclomaticNumber_deleteEdges_singleton_of_not_isBridge heG hnb
    omega
  · intro hAcyc
    have h := hAcyc.ncard_edgeSet_add_card_connectedComponent
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := V)] at h
    rw [cyclomaticNumber_def, h, Nat.sub_self]

/-- Every finite tree has cyclomatic number `0`. -/
theorem IsTree.cyclomaticNumber_eq_zero {G : SimpleGraph V} [Fintype V] [Fintype G.edgeSet]
    (hT : G.IsTree) : G.cyclomaticNumber = 0 :=
  cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hT.isAcyclic

/-- A finite simple graph is unicyclic if and only if it is connected and has cyclomatic
number `1`. -/
theorem isUnicyclic_iff_connected_and_cyclomaticNumber_eq_one {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] :
    G.IsUnicyclic ↔ G.Connected ∧ G.cyclomaticNumber = 1 := by
  rw [isUnicyclic_iff]
  constructor
  · rintro ⟨hConn, hE⟩
    refine ⟨hConn, ?_⟩
    have hadd := hConn.cyclomaticNumber_add_card_verts
    omega
  · rintro ⟨hConn, h1⟩
    refine ⟨hConn, ?_⟩
    have hadd := hConn.cyclomaticNumber_add_card_verts
    omega

/-- Every unicyclic graph has cyclomatic number `1`. -/
theorem IsUnicyclic.cyclomaticNumber_eq_one {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : G.cyclomaticNumber = 1 :=
  (isUnicyclic_iff_connected_and_cyclomaticNumber_eq_one.mp hG).2

end CyclomaticNumber

/-! ### 2. Binary (`ZMod 2`) Incidence Boundary and Cycle Space -/

section CycleSpaceDefs

variable {V : Type*} [DecidableEq V]

/-- The binary ($\mathbb{F}_2$) incidence boundary map $\partial : \mathbb{F}_2^E \to
\mathbb{F}_2^V$ sending an edge vector $f$ to $v \mapsto \sum_{e \ni v} f(e)$. -/
def modTwoBoundary (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.edgeFinset → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun f v := ∑ e : G.edgeFinset, if v ∈ e.val then f e else 0
  map_add' f g := by
    ext v
    simp only [Pi.add_apply, apply_ite₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  map_smul' c f := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp

theorem modTwoBoundary_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : G.edgeFinset → ZMod 2) :
    G.modTwoBoundary f = fun v ↦ ∑ e : G.edgeFinset, if v ∈ e.val then f e else 0 := rfl

@[simp, grind =]
theorem modTwoBoundary_apply (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : G.edgeFinset → ZMod 2) (v : V) :
    G.modTwoBoundary f v = ∑ e : G.edgeFinset, if v ∈ e.val then f e else 0 := rfl

/-- The binary cycle space $\mathcal{C}(G) := \ker \partial \le \mathbb{F}_2^{E(G)}$ of a finite
simple graph `G`. -/
def cycleSpace (G : SimpleGraph V) [Fintype G.edgeSet] :
    Submodule (ZMod 2) (G.edgeFinset → ZMod 2) :=
  LinearMap.ker G.modTwoBoundary

theorem cycleSpace_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.cycleSpace = LinearMap.ker G.modTwoBoundary := rfl

@[simp]
theorem mem_cycleSpace_iff_modTwoBoundary {G : SimpleGraph V} [Fintype G.edgeSet]
    (f : G.edgeFinset → ZMod 2) :
    f ∈ G.cycleSpace ↔ G.modTwoBoundary f = 0 :=
  LinearMap.mem_ker

private lemma zmodTwo_natCast_eq_zero_iff_even (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An edge vector $f \in \mathbb{F}_2^{E(G)}$ belongs to `G.cycleSpace` if and only if every
vertex $v \in V$ is incident to an even number of edges in the support $\{e : f(e) = 1\}$. -/
theorem mem_cycleSpace_iff {G : SimpleGraph V} [Fintype G.edgeSet] (f : G.edgeFinset → ZMod 2) :
    f ∈ G.cycleSpace ↔
      ∀ v : V, Even (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.val ∧ f e = 1).card := by
  rw [mem_cycleSpace_iff_modTwoBoundary, funext_iff]
  refine forall_congr' fun v ↦ ?_
  have hsum : G.modTwoBoundary f v =
      ((Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.val ∧ f e = 1).card : ZMod 2) := by
    rw [modTwoBoundary_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases zmodTwo_eq_zero_or_one (f e) with h0 | h1
    · simp [h0]
    · by_cases hv : v ∈ e.val <;> simp [hv, h1]
  rw [hsum, Pi.zero_apply, zmodTwo_natCast_eq_zero_iff_even]

private lemma modTwoBoundary_single_edge {G : SimpleGraph V} [Fintype G.edgeSet]
    {a b : V} (hab : G.Adj a b) :
    G.modTwoBoundary (Pi.single ⟨s(a, b), mem_edgeFinset.mpr hab⟩ 1) =
      Pi.single a (1 : ZMod 2) + Pi.single b 1 := by
  ext v
  simp only [modTwoBoundary_apply, Pi.add_apply, Pi.single_apply]
  have hsum : (∑ e : G.edgeFinset,
      if v ∈ e.val then
        (if e = ⟨s(a, b), mem_edgeFinset.mpr hab⟩ then (1 : ZMod 2) else 0) else 0) =
      if v ∈ s(a, b) then 1 else 0 := by
    rw [Finset.sum_eq_single ⟨s(a, b), mem_edgeFinset.mpr hab⟩]
    · simp
    · intro e _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum]
  simp only [Sym2.mem_iff]
  by_cases hva : v = a <;> by_cases hvb : v = b
  · exfalso; exact hab.ne (hva.symm.trans hvb)
  · simp [hva, hab.ne]
  · simp [hvb, hab.ne.symm]
  · simp [hva, hvb]

private def walkModTwoChain {G : SimpleGraph V} [Fintype G.edgeSet] :
    ∀ {a b : V}, G.Walk a b → (G.edgeFinset → ZMod 2)
  | _, _, .nil => 0
  | _, _, .cons hadj q => Pi.single ⟨s(_, _), mem_edgeFinset.mpr hadj⟩ 1 + walkModTwoChain q

private lemma modTwoBoundary_walkModTwoChain {G : SimpleGraph V} [Fintype G.edgeSet]
    {a b : V} (p : G.Walk a b) :
    G.modTwoBoundary (walkModTwoChain p) = Pi.single a (1 : ZMod 2) + Pi.single b 1 := by
  induction p with
  | nil =>
    ext v
    simp only [walkModTwoChain, map_zero, Pi.zero_apply, Pi.add_apply, Pi.single_apply]
    split_ifs
    · exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
    · simp
  | @cons x y z h q ih =>
    rw [walkModTwoChain, map_add, modTwoBoundary_single_edge h, ih]
    ext v
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hvy : v = y
    · subst hvy
      simp only [↓reduceIte]
      rw [add_assoc (if v = x then (1 : ZMod 2) else 0) 1 _,
        ← add_assoc (1 : ZMod 2) 1 _, CharTwo.add_self_eq_zero, zero_add]
    · simp [hvy]

end CycleSpaceDefs

section ComponentSumHelpers

variable {V : Type*} [Fintype V]

private noncomputable def componentSum (G : SimpleGraph V) :
    (V → ZMod 2) →ₗ[ZMod 2] (G.ConnectedComponent → ZMod 2) := by
  classical
  exact
    { toFun := fun g C ↦ ∑ v : V, if G.connectedComponentMk v = C then g v else 0
      map_add' := fun f g ↦ by
        ext C
        simp only [Pi.add_apply, apply_ite₂, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      map_smul' := fun c f ↦ by
        ext C
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp }

private lemma componentSum_apply (G : SimpleGraph V) (g : V → ZMod 2)
    (C : G.ConnectedComponent) :
    componentSum G g C = by
      classical exact ∑ v : V, if G.connectedComponentMk v = C then g v else 0 := by
  classical
  rfl

private lemma componentSum_surjective (G : SimpleGraph V) :
    Function.Surjective (componentSum G) := by
  classical
  intro h
  choose r hr using fun C : G.ConnectedComponent ↦ C.exists_rep
  refine ⟨∑ C : G.ConnectedComponent, Pi.single (r C) (h C), ?_⟩
  ext D
  rw [map_sum, Finset.sum_apply]
  have hterm : ∀ C : G.ConnectedComponent,
      componentSum G (Pi.single (r C) (h C)) D = if C = D then h C else 0 := fun C ↦ by
    have hmk : G.connectedComponentMk (r C) = C := hr C
    rw [componentSum_apply]
    simp_rw [Pi.single_apply]
    rw [Finset.sum_eq_single (r C)]
    · by_cases hCD : C = D
      · subst hCD; simp [hmk]
      · have hne : G.connectedComponentMk (r C) ≠ D := fun heq ↦ hCD (hmk.symm.trans heq)
        simp [hne, hCD]
    · intro v _ hv; simp [hv]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp [hterm]

end ComponentSumHelpers

section CycleSpaceRank

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decidable membership in `G.cycleSpace` when `V` and `G.edgeSet` are finite. -/
instance instDecidablePredMemCycleSpace (G : SimpleGraph V) [Fintype G.edgeSet] :
    DecidablePred (· ∈ G.cycleSpace) :=
  fun f ↦ decidable_of_iff (G.modTwoBoundary f = 0) (mem_cycleSpace_iff_modTwoBoundary f).symm

/-- Finiteness instance for `G.cycleSpace` when `V` and `G.edgeSet` are finite. -/
instance instFintypeCycleSpace (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype G.cycleSpace :=
  Subtype.fintype (· ∈ G.cycleSpace)

private lemma range_modTwoBoundary_eq_ker_componentSum (G : SimpleGraph V) [Fintype G.edgeSet] :
    LinearMap.range G.modTwoBoundary = LinearMap.ker (componentSum G) := by
  classical
  apply le_antisymm
  · rintro g ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    ext C
    rw [componentSum_apply, Pi.zero_apply]
    simp_rw [modTwoBoundary_apply]
    have hsplit : ∀ v : V,
        (if G.connectedComponentMk v = C then
          ∑ e : G.edgeFinset, if v ∈ e.val then f e else 0 else 0) =
        ∑ e : G.edgeFinset,
          if G.connectedComponentMk v = C ∧ v ∈ e.val then f e else 0 := fun v ↦ by
      by_cases hv : G.connectedComponentMk v = C <;> simp [hv]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rcases e with ⟨e_val, he⟩
    have he_set : e_val ∈ G.edgeSet := mem_edgeFinset.mp he
    induction e_val using Sym2.ind with
    | _ u w =>
      have huw : G.Adj u w := he_set
      have hcomp : G.connectedComponentMk u = G.connectedComponentMk w :=
        ConnectedComponent.sound huw.reachable
      have hsub : ∀ v : V,
          (if G.connectedComponentMk v = C ∧ v ∈ s(u, w) then f ⟨s(u, w), he⟩ else 0) =
          (if v = u then if G.connectedComponentMk u = C then f ⟨s(u, w), he⟩ else 0 else 0) +
          (if v = w then if G.connectedComponentMk w = C then f ⟨s(u, w), he⟩ else 0
            else 0) := by
        intro v
        simp only [Sym2.mem_iff]
        by_cases hvu : v = u <;> by_cases hvw : v = w
        · exfalso; exact huw.ne (hvu.symm.trans hvw)
        · subst hvu; simp [hvw]
        · subst hvw; simp [hvu]
        · simp [hvu, hvw]
      simp_rw [hsub]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcomp]
      exact CharTwo.add_self_eq_zero _
  · intro g hg
    rw [LinearMap.mem_ker] at hg
    choose r hr using fun C : G.ConnectedComponent ↦ C.exists_rep
    have hreach : ∀ v : V, G.Reachable v (r (G.connectedComponentMk v)) := fun v ↦
      ConnectedComponent.exact ((hr (G.connectedComponentMk v)).symm)
    let p : ∀ v : V, G.Walk v (r (G.connectedComponentMk v)) := fun v ↦ (hreach v).some
    refine ⟨∑ v : V, g v • walkModTwoChain (p v), ?_⟩
    rw [map_sum]
    simp_rw [map_smul, modTwoBoundary_walkModTwoChain, smul_add]
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ v : V, g v • Pi.single v (1 : ZMod 2)) = g := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    have hsecond : (∑ v : V,
        g v • Pi.single (r (G.connectedComponentMk v)) (1 : ZMod 2)) = 0 := by
      ext x
      rw [Finset.sum_apply, Pi.zero_apply]
      by_cases hx : ∃ C : G.ConnectedComponent, r C = x
      · obtain ⟨C, rfl⟩ := hx
        have hsumC := congrFun hg C
        rw [componentSum_apply, Pi.zero_apply] at hsumC
        have hsingle : ∀ v : V,
            (g v • Pi.single (r (G.connectedComponentMk v)) (1 : ZMod 2)) (r C) =
            if G.connectedComponentMk v = C then g v else 0 := by
          intro v
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
          by_cases hC : G.connectedComponentMk v = C
          · simp [hC]
          · have hne : r C ≠ r (G.connectedComponentMk v) := fun heq ↦
              hC (by rw [← hr C, heq, hr (G.connectedComponentMk v)])
            simp [hC, hne]
        simp_rw [hsingle]
        exact hsumC
      · push Not at hx
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp [(hx (G.connectedComponentMk v)).symm]
    rw [hfirst, hsecond, add_zero]

/-- Rank of the binary incidence boundary map:
`dim_{𝔽₂}(im ∂) = |V| - ω(G)`. -/
theorem finrank_range_modTwoBoundary (G : SimpleGraph V) [Fintype G.edgeSet] :
    Module.finrank (ZMod 2) (LinearMap.range G.modTwoBoundary) =
      Fintype.card V - Nat.card G.ConnectedComponent := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have h1 := LinearMap.finrank_range_add_finrank_ker (componentSum G)
  have hrange : LinearMap.range (componentSum G) = ⊤ :=
    LinearMap.range_eq_top.mpr (componentSum_surjective G)
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h1
  rw [range_modTwoBoundary_eq_ker_componentSum]
  omega

/-- **Dimension of the binary cycle space**: `dim_{𝔽₂} C(G) = ν(G)`. -/
theorem finrank_cycleSpace (G : SimpleGraph V) [Fintype G.edgeSet] :
    Module.finrank (ZMod 2) G.cycleSpace = G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker G.modTwoBoundary
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_range_modTwoBoundary] at h1
  have hle_comp : Nat.card G.ConnectedComponent ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective G.connectedComponentMk Quot.exists_rep
  have hadd := G.cyclomaticNumber_add_card_verts
  rw [cycleSpace_def]
  omega

/-- **Cardinality of the binary cycle space**: `|C(G)| = 2 ^ ν(G)`. -/
theorem card_cycleSpace (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card G.cycleSpace = 2 ^ G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := G.cycleSpace)
  rwa [ZMod.card 2, finrank_cycleSpace] at h

end CycleSpaceRank

/-! ### 3. Edge-Parity Functional and Odd-Cycle Upper Bound -/

section ParityFunctional

variable {V : Type*} [DecidableEq V]

/-- The $\mathbb{F}_2$-linear edge-parity functional $\pi : \mathcal{C}(G) \to \mathbb{F}_2$
summing the edge coordinates $f \mapsto \sum_{e \in E(G)} f(e)$. -/
def cycleSpaceParity (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.cycleSpace →ₗ[ZMod 2] ZMod 2 where
  toFun f := ∑ e : G.edgeFinset, f.val e
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

theorem cycleSpaceParity_def (G : SimpleGraph V) [Fintype G.edgeSet] (f : G.cycleSpace) :
    G.cycleSpaceParity f = ∑ e : G.edgeFinset, f.val e := rfl

@[simp, grind =]
theorem cycleSpaceParity_apply (G : SimpleGraph V) [Fintype G.edgeSet] (f : G.cycleSpace) :
    G.cycleSpaceParity f = ∑ e : G.edgeFinset, f.val e := rfl

/-- The edge indicator of any unoriented simple cycle lies in `G.cycleSpace`. -/
theorem SimpleCycle.indicator_mem_cycleSpace {G : SimpleGraph V} [Fintype G.edgeSet]
    (γ : SimpleCycle G) :
    (fun e : G.edgeFinset ↦ if e.val ∈ γ.edges then (1 : ZMod 2) else 0) ∈ G.cycleSpace := by
  rw [mem_cycleSpace_iff]
  intro v
  by_cases hv : ∃ e ∈ γ.edges, v ∈ e
  · have hcard2 := γ.card_edges_incident_of_mem hv
    have hbij : (Finset.univ.filter fun e : G.edgeFinset ↦
        v ∈ e.val ∧ (if e.val ∈ γ.edges then (1 : ZMod 2) else 0) = 1).card =
        (γ.edges.filter fun e ↦ v ∈ e).card := by
      refine Finset.card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left_iff,
          zero_ne_one, imp_false, not_not] at he
        exact Finset.mem_filter.mpr ⟨he.2, he.1⟩
      · rw [Finset.mem_filter] at he
        exact ⟨⟨e, mem_edgeFinset.mpr (γ.edges_subset_edgeSet he.1)⟩,
          by simp [he.1, he.2], rfl⟩
    rw [hbij, hcard2]
    exact even_two
  · have hemp : (Finset.univ.filter fun e : G.edgeFinset ↦
        v ∈ e.val ∧ (if e.val ∈ γ.edges then (1 : ZMod 2) else 0) = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ ⟨hve, h1⟩
      exact hv ⟨e.val, by by_contra hnot; simp [hnot] at h1, hve⟩
    rw [hemp, Finset.card_empty]
    exact Even.zero

/-- Canonical binary cycle-space indicator $\mathbf{1}_\gamma \in \mathcal{C}(G)$ of an
unoriented simple cycle $\gamma$. -/
def SimpleCycle.toCycleSpace {G : SimpleGraph V} [Fintype G.edgeSet] (γ : SimpleCycle G) :
    G.cycleSpace :=
  ⟨fun e : G.edgeFinset ↦ if e.val ∈ γ.edges then 1 else 0, γ.indicator_mem_cycleSpace⟩

theorem SimpleCycle.toCycleSpace_def {G : SimpleGraph V} [Fintype G.edgeSet] (γ : SimpleCycle G) :
    (γ.toCycleSpace : G.edgeFinset → ZMod 2) = fun e ↦ if e.val ∈ γ.edges then 1 else 0 := rfl

@[simp, grind =]
theorem SimpleCycle.toCycleSpace_apply {G : SimpleGraph V} [Fintype G.edgeSet] (γ : SimpleCycle G)
    (e : G.edgeFinset) :
    (γ.toCycleSpace : G.edgeFinset → ZMod 2) e = if e.val ∈ γ.edges then 1 else 0 := rfl

/-- The cycle-space indicator map `SimpleCycle.toCycleSpace` is injective. -/
theorem SimpleCycle.toCycleSpace_injective {G : SimpleGraph V} [Fintype G.edgeSet] :
    Function.Injective (SimpleCycle.toCycleSpace (G := G)) := by
  intro γ₁ γ₂ h
  have hsub : ∀ {a b : SimpleCycle G},
      a.toCycleSpace = b.toCycleSpace → a.edges ⊆ b.edges := by
    intro a b hab e he
    have h1 := congrFun (congrArg Subtype.val hab)
      ⟨e, mem_edgeFinset.mpr (a.edges_subset_edgeSet he)⟩
    simp only [toCycleSpace_apply, he, ↓reduceIte] at h1
    by_contra hnot
    simp [hnot] at h1
  exact SimpleCycle.ext (Finset.Subset.antisymm (hsub h) (hsub h.symm))

/-- Every simple cycle indicator `γ.toCycleSpace` is nonzero in `G.cycleSpace`. -/
theorem SimpleCycle.toCycleSpace_ne_zero {G : SimpleGraph V} [Fintype G.edgeSet]
    (γ : SimpleCycle G) : γ.toCycleSpace ≠ 0 := by
  intro h0
  have hne : γ.edges.Nonempty :=
    Finset.card_pos.mp (by have := γ.three_le_length; rw [← SimpleCycle.length_def]; omega)
  obtain ⟨e, he⟩ := hne
  have h1 := congrFun (congrArg Subtype.val h0)
    ⟨e, mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)⟩
  simp [he] at h1

/-- Evaluating `G.cycleSpaceParity` on `γ.toCycleSpace` recovers `γ.length` modulo `2`. -/
theorem SimpleCycle.cycleSpaceParity_toCycleSpace {G : SimpleGraph V} [Fintype G.edgeSet]
    (γ : SimpleCycle G) :
    G.cycleSpaceParity γ.toCycleSpace = (γ.length : ZMod 2) := by
  rw [cycleSpaceParity_apply]
  simp_rw [toCycleSpace_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleCycle.length_def]
  have hcard :
      (Finset.univ.filter fun e : G.edgeFinset ↦ e.val ∈ γ.edges).card = γ.edges.card := by
    refine Finset.card_bij (fun e _ ↦ e.val) (fun _ he ↦ (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ heq ↦ Subtype.ext heq) fun e he ↦
      ⟨⟨e, mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)⟩, by simp [he], rfl⟩
  rw [hcard]

end ParityFunctional

section OddCycleHelpers

private lemma zmodTwo_natCast_eq_one_of_odd {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 :=
  CharP.natCast_eq_natCast' (ZMod 2) 2 (by rw [Nat.ModEq, Nat.odd_iff.mp hn, Nat.one_mod])

private lemma exists_odd_simpleCycle_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hnb : ¬G.IsBipartite) : ∃ γ : SimpleCycle G, Odd γ.length := by
  rw [isBipartite_iff_not_exists_odd_isCycle] at hnb
  push Not at hnb
  obtain ⟨u, c, hc, hodd⟩ := hnb
  exact ⟨SimpleCycle.ofWalk c hc, by simpa using hodd⟩

end OddCycleHelpers

section OddCycleBound

variable {V : Type*} [Fintype V]

/-- Every finite non-bipartite simple graph has cyclomatic number at least `1`. -/
theorem one_le_cyclomaticNumber_of_not_isBipartite {G : SimpleGraph V} [Fintype G.edgeSet]
    (hnb : ¬G.IsBipartite) : 1 ≤ G.cyclomaticNumber := by
  classical
  obtain ⟨γ, _⟩ := exists_odd_simpleCycle_of_not_isBipartite hnb
  have hlt : 1 < Fintype.card G.cycleSpace :=
    Fintype.one_lt_card_iff.mpr ⟨γ.toCycleSpace, 0, γ.toCycleSpace_ne_zero⟩
  rw [card_cycleSpace] at hlt
  by_contra hlt1
  have h0 : G.cyclomaticNumber = 0 := by omega
  rw [h0, pow_zero] at hlt
  omega

/-- **Odd-cycle cardinality bound**: in any finite non-bipartite simple graph `G`, the number of
unoriented odd simple cycles is at most `2 ^ (ν(G) - 1)`. -/
theorem card_odd_simpleCycles_le {G : SimpleGraph V} [Fintype G.edgeSet]
    (hnb : ¬G.IsBipartite) :
    (G.allSimpleCycles.filter fun γ ↦ Odd γ.length).card ≤ 2 ^ (G.cyclomaticNumber - 1) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨γ₀, hγ₀⟩ := exists_odd_simpleCycle_of_not_isBipartite hnb
  have hpar0 : G.cycleSpaceParity γ₀.toCycleSpace = 1 := by
    rw [γ₀.cycleSpaceParity_toCycleSpace, zmodTwo_natCast_eq_one_of_odd hγ₀]
  have hsurj : LinearMap.range G.cycleSpaceParity = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    rcases zmodTwo_eq_zero_or_one y with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨γ₀.toCycleSpace, hpar0⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker G.cycleSpaceParity
  rw [hsurj, finrank_top, Module.finrank_self, finrank_cycleSpace] at hrank
  have hker_card : Fintype.card (LinearMap.ker G.cycleSpaceParity) =
      2 ^ (G.cyclomaticNumber - 1) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker G.cycleSpaceParity)
    have hdim : Module.finrank (ZMod 2) (LinearMap.ker G.cycleSpaceParity) =
        G.cyclomaticNumber - 1 := by omega
    rwa [ZMod.card 2, hdim] at hc
  have hself : ∀ x : G.cycleSpace, x + x = 0 := fun x ↦ by
    ext e
    exact CharTwo.add_self_eq_zero _
  let oddSub := {f : G.cycleSpace // G.cycleSpaceParity f = 1}
  let shiftEquiv : oddSub ≃ LinearMap.ker G.cycleSpaceParity :=
    { toFun := fun f ↦ ⟨f.val + γ₀.toCycleSpace, by
        rw [LinearMap.mem_ker, map_add, f.property, hpar0]
        exact CharTwo.add_self_eq_zero 1⟩
      invFun := fun f ↦ ⟨f.val + γ₀.toCycleSpace, by
        rw [map_add, LinearMap.mem_ker.mp f.property, zero_add, hpar0]⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        change (f.val + γ₀.toCycleSpace) + γ₀.toCycleSpace = f.val
        rw [add_assoc, hself, add_zero]
      right_inv := fun f ↦ by
        apply Subtype.ext
        change (f.val + γ₀.toCycleSpace) + γ₀.toCycleSpace = f.val
        rw [add_assoc, hself, add_zero] }
  have hsub_card : Fintype.card oddSub = 2 ^ (G.cyclomaticNumber - 1) := by
    rw [Fintype.card_congr shiftEquiv, hker_card]
  rw [← hsub_card]
  refine Finset.card_le_card_of_injOn
    (fun γ ↦ if h : G.cycleSpaceParity γ.toCycleSpace = 1
      then ⟨γ.toCycleSpace, h⟩ else ⟨γ₀.toCycleSpace, hpar0⟩) ?_ ?_
  · intro γ _
    exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro γ₁ h₁ γ₂ h₂ heq
    have hodd₁ : Odd γ₁.length := (Finset.mem_filter.mp h₁).2
    have hodd₂ : Odd γ₂.length := (Finset.mem_filter.mp h₂).2
    have hp₁ : G.cycleSpaceParity γ₁.toCycleSpace = 1 := by
      rw [γ₁.cycleSpaceParity_toCycleSpace, zmodTwo_natCast_eq_one_of_odd hodd₁]
    have hp₂ : G.cycleSpaceParity γ₂.toCycleSpace = 1 := by
      rw [γ₂.cycleSpaceParity_toCycleSpace, zmodTwo_natCast_eq_one_of_odd hodd₂]
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    exact SimpleCycle.toCycleSpace_injective (congrArg Subtype.val heq)

/-- In a finite non-bipartite simple graph `G`, for any odd integer `g`, the number of unoriented
simple cycles of length `g` is at most `2 ^ (ν(G) - 1)`. -/
theorem card_simpleCycles_length_eq_le {G : SimpleGraph V} [Fintype G.edgeSet]
    (hnb : ¬G.IsBipartite) {g : ℕ} (hg : Odd g) :
    (G.allSimpleCycles.filter fun γ ↦ γ.length = g).card ≤ 2 ^ (G.cyclomaticNumber - 1) := by
  have hsub : (G.allSimpleCycles.filter fun γ ↦ γ.length = g) ⊆
      (G.allSimpleCycles.filter fun γ ↦ Odd γ.length) := by
    intro γ hγ
    rw [Finset.mem_filter] at hγ ⊢
    exact ⟨hγ.1, hγ.2 ▸ hg⟩
  exact (Finset.card_le_card hsub).trans (card_odd_simpleCycles_le hnb)

/-- Doubled form of `card_simpleCycles_length_eq_le`:
`2 * #{γ ∈ allSimpleCycles G | γ.length = g} ≤ 2 ^ ν(G)` for odd `g`. -/
theorem two_mul_card_simpleCycles_length_eq_le {G : SimpleGraph V} [Fintype G.edgeSet]
    (hnb : ¬G.IsBipartite) {g : ℕ} (hg : Odd g) :
    2 * (G.allSimpleCycles.filter fun γ ↦ γ.length = g).card ≤ 2 ^ G.cyclomaticNumber := by
  have h1 := one_le_cyclomaticNumber_of_not_isBipartite hnb
  have hle := card_simpleCycles_length_eq_le hnb hg
  calc 2 * (G.allSimpleCycles.filter fun γ ↦ γ.length = g).card
      ≤ 2 * 2 ^ (G.cyclomaticNumber - 1) := Nat.mul_le_mul_left 2 hle
    _ = 2 ^ G.cyclomaticNumber := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel h1]

end OddCycleBound

/-! ### 4. Unicyclic Graph Structural Theorems -/

section UnicyclicStructure

variable {V : Type*} [Fintype V]

/-- Deleting any edge `e ∈ γ.edges` of a simple cycle `γ` in a unicyclic graph leaves a tree. -/
theorem IsUnicyclic.deleteEdge_isTree_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {γ : SimpleCycle G} {e : Sym2 V} (he : e ∈ γ.edges) :
    (G.deleteEdges {e}).IsTree := by
  classical
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.mem_edges_ofWalk_iff] at he
  have hnb : ¬G.IsBridge e := fun hbr ↦ hbr.notMem_edges_of_isCycle hc he
  have hConn : (G.deleteEdges {e}).Connected :=
    hG.1.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hedge := card_edgeFinset_deleteEdges_singleton (c.edges_subset_edgeSet he)
  rw [isTree_iff_connected_and_card]
  refine ⟨hConn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge, hG.2]

/-- Deleting an edge `e ∈ γ.edges` of a simple cycle `γ` in a unicyclic graph leaves a
bipartite graph. -/
theorem IsUnicyclic.deleteEdge_isBipartite_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {γ : SimpleCycle G} {e : Sym2 V} (he : e ∈ γ.edges) :
    (G.deleteEdges {e}).IsBipartite :=
  (hG.deleteEdge_isTree_of_mem he).isBipartite

/-- Every unicyclic graph has an edge whose deletion leaves a tree. -/
theorem IsUnicyclic.exists_deleteEdge_isTree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsTree := by
  have hCyc := hG.not_isAcyclic
  rw [not_isAcyclic_iff_exists_isCycle] at hCyc
  obtain ⟨u, c, hc⟩ := hCyc
  let γ := SimpleCycle.ofWalk c hc
  have hne : γ.edges.Nonempty :=
    Finset.card_pos.mp (by have := γ.three_le_length; rw [← SimpleCycle.length_def]; omega)
  obtain ⟨e, he⟩ := hne
  exact ⟨e, γ.edges_subset_edgeSet he, hG.deleteEdge_isTree_of_mem he⟩

/-- Every unicyclic graph has an edge whose deletion leaves a bipartite graph. -/
theorem IsUnicyclic.exists_deleteEdge_isBipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsBipartite := by
  obtain ⟨e, he, hT⟩ := hG.exists_deleteEdge_isTree
  exact ⟨e, he, hT.isBipartite⟩

/-- Every unicyclic graph has exactly one unoriented simple cycle. -/
theorem IsUnicyclic.card_allSimpleCycles_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : G.allSimpleCycles.card = 1 := by
  classical
  have hge : 1 ≤ G.allSimpleCycles.card := by
    have hCyc := hG.not_isAcyclic
    rw [not_isAcyclic_iff_exists_isCycle] at hCyc
    obtain ⟨u, c, hc⟩ := hCyc
    exact Finset.card_pos.mpr ⟨SimpleCycle.ofWalk c hc, mem_allSimpleCycles G _⟩
  have hle : G.allSimpleCycles.card ≤ 1 := by
    have hcs : Fintype.card G.cycleSpace = 2 := by
      rw [card_cycleSpace, hG.cyclomaticNumber_eq_one, pow_one]
    have hcard_erase : (Finset.univ.erase (0 : G.cycleSpace)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcs]
    rw [← hcard_erase]
    exact Finset.card_le_card_of_injOn SimpleCycle.toCycleSpace
      (fun γ _ ↦ Finset.mem_coe.mpr
        (Finset.mem_erase.mpr ⟨γ.toCycleSpace_ne_zero, Finset.mem_univ _⟩))
      (fun _ _ _ _ h ↦ SimpleCycle.toCycleSpace_injective h)
  omega

/-- A finite simple graph is unicyclic if and only if it is connected and has exactly one
unoriented simple cycle. -/
theorem isUnicyclic_iff_connected_and_card_allSimpleCycles_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.IsUnicyclic ↔ G.Connected ∧ G.allSimpleCycles.card = 1 := by
  refine ⟨fun hG ↦ ⟨hG.1, hG.card_allSimpleCycles_eq_one⟩, ?_⟩
  rintro ⟨hConn, hcard⟩
  rw [Finset.card_eq_one] at hcard
  obtain ⟨γ, hγ⟩ := hcard
  have hne : γ.edges.Nonempty :=
    Finset.card_pos.mp (by have := γ.three_le_length; rw [← SimpleCycle.length_def]; omega)
  obtain ⟨e, he⟩ := hne
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.mem_edges_ofWalk_iff] at he
  have hnb : ¬G.IsBridge e := fun hbr ↦ hbr.notMem_edges_of_isCycle hc he
  have hConnDel : (G.deleteEdges {e}).Connected :=
    hConn.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hAcycDel : (G.deleteEdges {e}).IsAcyclic := by
    intro v c' hc'
    let γ' : SimpleCycle G := SimpleCycle.ofWalk (c'.map (Hom.ofLE (deleteEdges_le {e})))
      (hc'.map Function.injective_id)
    have hmem : γ' ∈ G.allSimpleCycles := mem_allSimpleCycles G γ'
    rw [hγ, Finset.mem_singleton] at hmem
    have he' : e ∈ γ'.edges := hmem ▸ (SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he
    simp only [γ', SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, Hom.coe_ofLE,
      Sym2.map_id, List.map_id_fun, id_eq] at he'
    have heset := c'.edges_subset_edgeSet he'
    rw [edgeSet_deleteEdges] at heset
    exact heset.2 rfl
  have hTree : (G.deleteEdges {e}).IsTree := ⟨hConnDel, hAcycDel⟩
  classical
  have hedge := card_edgeFinset_deleteEdges_singleton (c.edges_subset_edgeSet he)
  have hcardT := hTree.card_edgeFinset
  rw [isUnicyclic_iff]
  exact ⟨hConn, by omega⟩

/-- Every unicyclic graph admits a unique unoriented simple cycle. -/
theorem IsUnicyclic.existsUnique_simpleCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : ∃! _γ : SimpleCycle G, True := by
  have hcard := hG.card_allSimpleCycles_eq_one
  rw [Finset.card_eq_one] at hcard
  obtain ⟨γ, hγ⟩ := hcard
  refine ⟨γ, trivial, fun γ' _ ↦ ?_⟩
  have hmem : γ' ∈ G.allSimpleCycles := mem_allSimpleCycles G γ'
  rwa [hγ, Finset.mem_singleton] at hmem

/-- Every simple cycle in a non-bipartite unicyclic graph has odd length. -/
theorem IsUnicyclic.odd_length_of_not_isBipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hnb : ¬G.IsBipartite) (γ : SimpleCycle G) : Odd γ.length := by
  classical
  obtain ⟨γ₀, hγ₀⟩ := exists_odd_simpleCycle_of_not_isBipartite hnb
  obtain ⟨_, _, huniq⟩ := hG.existsUnique_simpleCycle
  have heq : γ = γ₀ := (huniq γ trivial).trans (huniq γ₀ trivial).symm
  exact heq ▸ hγ₀

end UnicyclicStructure

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `completeGraph (Fin 3)` (the triangle `K₃`) has cyclomatic number `1`. -/
theorem cyclomaticNumber_completeGraph_fin_three :
    (completeGraph (Fin 3)).cyclomaticNumber = 1 := by
  rw [(connected_top : (completeGraph (Fin 3)).Connected).cyclomaticNumber_eq,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- `completeGraph (Fin 3)` is unicyclic. -/
theorem isUnicyclic_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsUnicyclic :=
  isUnicyclic_iff_connected_and_cyclomaticNumber_eq_one.mpr
    ⟨connected_top, cyclomaticNumber_completeGraph_fin_three⟩

/-- `completeGraph (Fin 3)` has exactly one unoriented simple cycle. -/
theorem card_allSimpleCycles_completeGraph_fin_three :
    (completeGraph (Fin 3)).allSimpleCycles.card = 1 :=
  isUnicyclic_completeGraph_fin_three.card_allSimpleCycles_eq_one

/-- The binary cycle space of `completeGraph (Fin 3)` has cardinality `2`. -/
theorem card_cycleSpace_completeGraph_fin_three :
    Fintype.card (completeGraph (Fin 3)).cycleSpace = 2 := by
  rw [card_cycleSpace, cyclomaticNumber_completeGraph_fin_three, pow_one]

/-- `completeGraph (Fin 4)` (the complete graph `K₄`) has cyclomatic number `3`. -/
theorem cyclomaticNumber_completeGraph_fin_four :
    (completeGraph (Fin 4)).cyclomaticNumber = 3 := by
  rw [(connected_top : (completeGraph (Fin 4)).Connected).cyclomaticNumber_eq,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- The binary cycle space of `completeGraph (Fin 4)` has cardinality `8`. -/
theorem card_cycleSpace_completeGraph_fin_four :
    Fintype.card (completeGraph (Fin 4)).cycleSpace = 8 := by
  rw [card_cycleSpace, cyclomaticNumber_completeGraph_fin_four]
  norm_num

/-- `completeGraph (Fin 4)` is not unicyclic. -/
theorem not_isUnicyclic_completeGraph_fin_four :
    ¬(completeGraph (Fin 4)).IsUnicyclic := by
  intro h
  have h1 := h.cyclomaticNumber_eq_one
  rw [cyclomaticNumber_completeGraph_fin_four] at h1
  omega

/-- `pathGraph 3` (a nontrivial finite tree) has cyclomatic number `0`. -/
theorem cyclomaticNumber_pathGraph_three :
    (pathGraph 3).cyclomaticNumber = 0 :=
  (isTree_pathGraph_add_one 2).cyclomaticNumber_eq_zero

/-- The binary cycle space of `pathGraph 3` has cardinality `1`. -/
theorem card_cycleSpace_pathGraph_three :
    Fintype.card (pathGraph 3).cycleSpace = 1 := by
  rw [card_cycleSpace, cyclomaticNumber_pathGraph_three, pow_zero]

end Witnesses

end SimpleGraph
