module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Line Graphs of Trees, the Harary–Chartrand Characterization, and Whitney's Theorem

This module develops the structural theory of line graphs of finite trees, their canonical junction
trees, the Harary–Chartrand characterization of connected line graphs of trees, and Whitney's
isomorphism theorem for trees:

1. **Incident-edge cliques (`incidentEdgeSet`, `incidentEdgeSetFinset`)**: for each vertex `v` of a
   simple graph `G`, `G.incidentEdgeSet v : Set G.edgeSet` (and `G.incidentEdgeSetFinset v`)
   collects all edges incident to `v`, forming a clique of size `G.degree v` in `G.lineGraph`. In a
   finite
   tree `T` with `2 ≤ Fintype.card T.edgeSet`, every clique of `T.lineGraph` lies in some
   `T.incidentEdgeSet v`, and the inclusion-maximal cliques of `T.lineGraph` biject onto the
   non-leaf vertices `{v : V | 2 ≤ T.degree v}` via `v ↦ T.incidentEdgeSet v`.
2. **Canonical junction tree and four structural properties**: removing all leaves of a finite tree
   `T` with `2 ≤ Fintype.card T.edgeSet` leaves a tree `T.induce {v | 2 ≤ T.degree v}` that serves
   as a junction tree of `T.lineGraph` with singleton separators. Consequently, for every finite
   tree `T`, `T.lineGraph` is chordal with `cliqueOverlapDefect = 0`, `cliqueDegree e ≤ 2`, and
   `cliqueDegreeDefect = 0`.
3. **Edge, separator, clique-size, and treewidth identities**: for a finite tree `T` with
   `2 ≤ Fintype.card T.edgeSet`, every edge of `T.lineGraph` lies in a unique maximal clique,
   `∑ C ∈ T.lineGraph.maximalCliquesFinset, C.card + 1 = Fintype.card T.edgeSet +
   T.lineGraph.maximalCliquesFinset.card`, `T.lineGraph.cliqueNum = T.maxDegree`, and
   `T.lineGraph.treewidth = T.maxDegree - 1`.
4. **Harary–Chartrand characterization (`reconstructTree`, `exists_tree_iso_lineGraph_iff`)**: any
   finite connected graph `G` satisfying `G.IsChordal`, `G.cliqueOverlapDefect = 0`, and
   `G.cliqueDegreeDefect = 0` is isomorphic to `(reconstructTree G).lineGraph` for an explicit
   reconstructed tree `reconstructTree G` on maximal cliques plus pendant leaves for clique-degree
   `1` vertices.
5. **Whitney's theorem for trees (`exists_iso_of_lineGraph_iso_of_isTree`)**: for any two finite
   trees `T₁, T₂`, every line-graph isomorphism `φ : T₁.lineGraph ≃g T₂.lineGraph` lifts to a tree
   isomorphism `ψ : T₁ ≃g T₂` with `ψ.lineGraph = φ`.
6. **Concrete nontrivial witnesses**: `pathGraph 4` (`(pathGraph 4).lineGraph ≃g pathGraph 3`,
   `treewidth = 1`) and the `3`-leaf star tree on `Fin 4` (line graph `⊤`, `cliqueNum = 3`,
   `treewidth = 2`).

## Main declarations

- `SimpleGraph.incidentEdgeSet`, `SimpleGraph.incidentEdgeSetFinset`,
  `SimpleGraph.card_incidentEdgeSetFinset_eq_degree`, `SimpleGraph.isClique_incidentEdgeSet`
- `SimpleGraph.Connected.lineGraph_connected`, `SimpleGraph.IsTree.isClique_lineGraph_subset`,
  `SimpleGraph.IsTree.maximal_isClique_lineGraph_iff`,
  `SimpleGraph.IsTree.maximalCliquesFinset_lineGraph`
- `SimpleGraph.IsTree.induce_two_le_degree`, `SimpleGraph.IsTree.isJunctionTree_lineGraph`,
  `SimpleGraph.hasSingletonSeparators_lineGraph`, `SimpleGraph.IsTree.isChordal_lineGraph`,
  `SimpleGraph.IsTree.cliqueOverlapDefect_lineGraph_eq_zero`,
  `SimpleGraph.IsTree.cliqueDegree_lineGraph_le_two`,
  `SimpleGraph.IsTree.cliqueDegreeDefect_lineGraph_eq_zero`
- `SimpleGraph.IsTree.existsUnique_mem_maximalCliques_of_adj_lineGraph`,
  `SimpleGraph.IsTree.sum_card_maximalCliques_lineGraph_add_one`,
  `SimpleGraph.IsTree.sum_card_maximalCliques_lineGraph`,
  `SimpleGraph.IsTree.cliqueNum_lineGraph`, `SimpleGraph.IsTree.treewidth_lineGraph`
- `SimpleGraph.ReconstructVertex`, `SimpleGraph.cliqueIntersectionGraph`,
  `SimpleGraph.reconstructTree`, `SimpleGraph.isTree_reconstructTree`,
  `SimpleGraph.isoLineGraphReconstructTree`, `SimpleGraph.exists_tree_iso_lineGraph_iff`
- `SimpleGraph.IsTree.isoReconstructTreeLineGraph`,
  `SimpleGraph.exists_iso_of_lineGraph_iso_of_isTree`

## References

* Eugene F. Dumitrescu, Allison L. Fisher, Timothy D. Goodrich, Travis S. Humble, Blair D.
  Sullivan, et al., *Benchmarking treewidth as a practical component of tensor-network--based
  quantum simulation*, arXiv:1807.04599 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section IncidentEdgeCliques

variable {V : Type*} {G : SimpleGraph V}

/-! ### Incident-edge cliques in the line graph -/

/-- The set of edges of `G` (as vertices of `G.lineGraph`) incident to a vertex `v`. -/
def incidentEdgeSet (G : SimpleGraph V) (v : V) : Set G.edgeSet :=
  {e : G.edgeSet | v ∈ (e.val : Sym2 V)}

theorem incidentEdgeSet_def (G : SimpleGraph V) (v : V) :
    G.incidentEdgeSet v = {e : G.edgeSet | v ∈ (e.val : Sym2 V)} := rfl

@[simp, grind =]
theorem mem_incidentEdgeSet_iff {v : V} {e : G.edgeSet} :
    e ∈ G.incidentEdgeSet v ↔ v ∈ (e.val : Sym2 V) := Iff.rfl

/-- All edges incident to a common vertex `v` form a clique in `G.lineGraph`. -/
theorem isClique_incidentEdgeSet (G : SimpleGraph V) (v : V) :
    G.lineGraph.IsClique (G.incidentEdgeSet v) :=
  fun _ he₁ _ he₂ hne ↦ lineGraph_adj_iff_exists.mpr ⟨hne, v, he₁, he₂⟩

/-- Distinct vertices `u ≠ v` share at most one incident edge in `G`. -/
theorem subsingleton_inter_incidentEdgeSet (G : SimpleGraph V) {u v : V} (hne : u ≠ v) :
    (G.incidentEdgeSet u ∩ G.incidentEdgeSet v).Subsingleton := by
  rintro ⟨e₁, h₁⟩ ⟨hu₁, hv₁⟩ ⟨e₂, h₂⟩ ⟨hu₂, hv₂⟩
  exact Subtype.ext (((Sym2.mem_and_mem_iff hne).mp ⟨hu₁, hv₁⟩).trans
    ((Sym2.mem_and_mem_iff hne).mp ⟨hu₂, hv₂⟩).symm)

/-- For distinct `u ≠ v`, `u` and `v` share an incident edge iff `G.Adj u v`. -/
theorem inter_incidentEdgeSet_nonempty_iff (G : SimpleGraph V) {u v : V} (hne : u ≠ v) :
    (G.incidentEdgeSet u ∩ G.incidentEdgeSet v).Nonempty ↔ G.Adj u v := by
  refine ⟨fun ⟨⟨e, he⟩, hu, hv⟩ ↦ ?_, fun hadj ↦ ⟨⟨s(u, v), hadj⟩, by simp, by simp⟩⟩
  rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩]; exact he

/-- For adjacent `u ~ v`, the intersection of their incident-edge sets is `{⟨s(u, v), _⟩}`. -/
theorem inter_incidentEdgeSet_eq_singleton (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    G.incidentEdgeSet u ∩ G.incidentEdgeSet v = {⟨s(u, v), hadj⟩} := by
  ext ⟨e, he⟩
  simp only [Set.mem_inter_iff, mem_incidentEdgeSet_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  exact Sym2.mem_and_mem_iff hadj.ne

/-- The finset of edges of `G` (as vertices of `G.lineGraph`) incident to a vertex `v`. -/
noncomputable def incidentEdgeSetFinset [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset G.edgeSet := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  exact @Finset.filter _ (fun e : G.edgeSet ↦ v ∈ (e.val : Sym2 V)) _ (@Finset.univ G.edgeSet this)

theorem incidentEdgeSetFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (v : V) :
    G.incidentEdgeSetFinset v = Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e.val : Sym2 V) := by
  ext e
  simp only [incidentEdgeSetFinset, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_incidentEdgeSetFinset_iff [Fintype V] {v : V} {e : G.edgeSet} :
    e ∈ G.incidentEdgeSetFinset v ↔ v ∈ (e.val : Sym2 V) := by
  classical simp [incidentEdgeSetFinset]

@[simp]
theorem coe_incidentEdgeSetFinset [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.incidentEdgeSetFinset v : Set G.edgeSet) = G.incidentEdgeSet v := by
  ext e; simp

/-- The cardinality of `G.incidentEdgeSetFinset v` equals `G.degree v`. -/
theorem card_incidentEdgeSetFinset_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (G.incidentEdgeSetFinset v).card = G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree v]
  refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (mem_incidentEdgeSetFinset_iff.mp he))
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun w hw ↦ ?_)
  · have hmem : v ∈ e.val := mem_incidentEdgeSetFinset_iff.mp he
    have hspec : s(v, Sym2.Mem.other hmem) = e.val := Sym2.other_spec hmem
    exact (mem_neighborFinset ..).mpr (by rw [← mem_edgeSet, hspec]; exact e.property)
  · have h1 := Sym2.other_spec (mem_incidentEdgeSetFinset_iff.mp he₁)
    have h2 := Sym2.other_spec (mem_incidentEdgeSetFinset_iff.mp he₂)
    exact Subtype.ext (h1.symm.trans (h ▸ h2))
  · have hadj : G.Adj v w := (mem_neighborFinset ..).mp hw
    refine ⟨⟨s(v, w), hadj⟩, mem_incidentEdgeSetFinset_iff.mpr (Sym2.mem_mk_left v w), ?_⟩
    have hspec : s(v, Sym2.Mem.other (Sym2.mem_mk_left v w)) = s(v, w) := Sym2.other_spec _
    exact (Sym2.congr_right.mp hspec)

/-- The line graph of a connected graph with at least one edge is connected. -/
theorem Connected.lineGraph_connected (hG : G.Connected) [Nonempty G.edgeSet] :
    G.lineGraph.Connected := by
  refine (connected_iff _).mpr ⟨fun e₁ e₂ ↦ ?_, inferInstance⟩
  rcases e₁ with ⟨⟨u, v⟩, huv⟩; rcases e₂ with ⟨⟨x, y⟩, hxy⟩
  have reach_of_mem : ∀ {a b : V} (p : G.Walk a b) (f₁ f₂ : G.edgeSet),
      a ∈ f₁.val → b ∈ f₂.val → G.lineGraph.Reachable f₁ f₂ := by
    intro a b p
    induction p with
    | nil =>
      intro f₁ f₂ h₁ h₂
      by_cases hEq : f₁ = f₂
      · exact hEq ▸ .refl _
      · exact Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨hEq, _, h₁, h₂⟩)
    | @cons a c b hac q ih =>
      intro f₁ f₂ ha hb
      let eac : G.edgeSet := ⟨s(a, c), hac⟩
      have h1 : G.lineGraph.Reachable f₁ eac := by
        by_cases hEq : f₁ = eac
        · exact hEq ▸ .refl _
        · exact Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨hEq, a, ha, by simp [eac]⟩)
      exact h1.trans (ih eac f₂ (by simp [eac]) hb)
  obtain ⟨p⟩ := hG u x
  exact reach_of_mem p ⟨s(u, v), huv⟩ ⟨s(x, y), hxy⟩ (Sym2.mem_mk_left u v) (Sym2.mem_mk_left x y)

end IncidentEdgeCliques

section TreeLineGraphStructure

variable {V : Type*} {T : SimpleGraph V}

/-! ### Maximal cliques and canonical junction tree of `T.lineGraph` -/

/-- A tree is triangle-free: every clique of `T.lineGraph` lies in `T.incidentEdgeSet v` for some
vertex `v : V`. -/
theorem IsTree.isClique_lineGraph_subset (hT : T.IsTree) {C : Set T.edgeSet}
    (hC : T.lineGraph.IsClique C) : ∃ v : V, C ⊆ T.incidentEdgeSet v := by
  by_cases hEmpty : C = ∅
  · obtain ⟨v₀⟩ := hT.connected.nonempty; exact ⟨v₀, by simp [hEmpty]⟩
  · obtain ⟨⟨e₁, he₁_mem⟩, he₁⟩ := Set.ne_empty_iff_nonempty.mp hEmpty
    rcases e₁ with ⟨u, v⟩
    have hadj_uv : T.Adj u v := he₁_mem
    by_cases hSubU : C ⊆ T.incidentEdgeSet u
    · exact ⟨u, hSubU⟩
    · by_cases hSubV : C ⊆ T.incidentEdgeSet v
      · exact ⟨v, hSubV⟩
      · exfalso
        rw [Set.not_subset] at hSubU hSubV
        obtain ⟨e₂, he₂, hu₂⟩ := hSubU
        obtain ⟨e₃, he₃, hv₃⟩ := hSubV
        have hne12 : (⟨s(u, v), he₁_mem⟩ : T.edgeSet) ≠ e₂ :=
          fun h ↦ hu₂ (h ▸ Sym2.mem_mk_left u v)
        have hne13 : (⟨s(u, v), he₁_mem⟩ : T.edgeSet) ≠ e₃ :=
          fun h ↦ hv₃ (h ▸ Sym2.mem_mk_right u v)
        obtain ⟨-, a, ha1, ha2⟩ := lineGraph_adj_iff_exists.mp (hC he₁ he₂ hne12)
        obtain ⟨-, b, hb1, hb3⟩ := lineGraph_adj_iff_exists.mp (hC he₁ he₃ hne13)
        have hav : a = v := by
          rcases Sym2.mem_iff.mp ha1 with rfl | rfl; exacts [(hu₂ ha2).elim, rfl]
        have hbu : b = u := by
          rcases Sym2.mem_iff.mp hb1 with rfl | rfl; exacts [rfl, (hv₃ hb3).elim]
        have hv2 : v ∈ e₂.val := hav ▸ ha2
        have hu3 : u ∈ e₃.val := hbu ▸ hb3
        have hne23 : e₂ ≠ e₃ := fun h ↦ hv₃ (h ▸ hv2)
        obtain ⟨-, w, hw2, hw3⟩ := lineGraph_adj_iff_exists.mp (hC he₂ he₃ hne23)
        have hwu : w ≠ u := fun h ↦ hu₂ (h ▸ hw2)
        have hwv : w ≠ v := fun h ↦ hv₃ (h ▸ hw3)
        have hadj_vw : T.Adj v w := by
          rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff hwv.symm).mp ⟨hv2, hw2⟩]; exact e₂.property
        have hadj_wu : T.Adj w u := by
          rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff hwu).mp ⟨hw3, hu3⟩]; exact e₃.property
        let c : T.Walk u u := .cons hadj_uv (.cons hadj_vw (.cons hadj_wu .nil))
        have hcyc : c.IsCycle := by
          rw [Walk.isCycle_def]
          refine ⟨⟨?_⟩, by simp [c], by simp [c, hadj_uv.ne.symm, hwu, hwv.symm]⟩
          simp [c, hadj_uv.ne, hwu, hwu.symm, hwv.symm, hadj_uv.ne.symm]
        exact hT.isAcyclic c hcyc

/-- Every finite tree with `2 ≤ Fintype.card T.edgeSet` has `3 ≤ Fintype.card V`. -/
theorem IsTree.three_le_card_of_two_le_card_edgeSet [Fintype V] [Fintype T.edgeSet]
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) : 3 ≤ Fintype.card V := by
  have hcard := hT.card_edgeFinset
  rw [edgeFinset_card] at hcard; omega

/-- If `u ≠ v` and `2 ≤ T.degree u`, then `T.incidentEdgeSet u` is not contained in
`T.incidentEdgeSet v`. -/
theorem not_subset_incidentEdgeSet [Fintype V] [DecidableRel T.Adj]
    {u v : V} (hne : u ≠ v) (hu : 2 ≤ T.degree u) :
    ¬ T.incidentEdgeSet u ⊆ T.incidentEdgeSet v := by
  intro hsub
  have hle : (T.incidentEdgeSetFinset u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    exact T.subsingleton_inter_incidentEdgeSet hne
      ⟨mem_incidentEdgeSetFinset_iff.mp he₁, hsub (mem_incidentEdgeSetFinset_iff.mp he₁)⟩
      ⟨mem_incidentEdgeSetFinset_iff.mp he₂, hsub (mem_incidentEdgeSetFinset_iff.mp he₂)⟩
  rw [card_incidentEdgeSetFinset_eq_degree T u] at hle; omega

/-- `v ↦ T.incidentEdgeSet v` is injective on vertices of degree `≥ 2`. -/
theorem incidentEdgeSet_injective_on_two_le_degree [Fintype V] [DecidableRel T.Adj]
    {u v : V} (hu : 2 ≤ T.degree u) (hEq : T.incidentEdgeSet u = T.incidentEdgeSet v) :
    u = v := by
  by_contra hne; exact not_subset_incidentEdgeSet hne hu hEq.subset

/-- In a finite tree with `2 ≤ Fintype.card T.edgeSet`, every edge has at least one endpoint of
degree `≥ 2`. -/
theorem IsTree.exists_endpoint_two_le_degree [Fintype V] [Fintype T.edgeSet] [DecidableRel T.Adj]
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) (e : T.edgeSet) :
    ∃ v : V, v ∈ (e.val : Sym2 V) ∧ 2 ≤ T.degree v := by
  classical
  have hconnL : T.lineGraph.Connected := by
    have : Nonempty T.edgeSet := Fintype.card_pos_iff.mp (by omega)
    exact hT.connected.lineGraph_connected
  obtain ⟨e', hne'⟩ : ∃ e' : T.edgeSet, e' ≠ e := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card T.edgeSet)
    exact if ha : a = e then ⟨b, ha ▸ hab.symm⟩ else ⟨a, ha⟩
  obtain ⟨p⟩ := hconnL e e'
  obtain ⟨hne_es, w, hwe, hws⟩ :=
    lineGraph_adj_iff_exists.mp (p.adj_snd (Walk.not_nil_of_ne hne'.symm))
  refine ⟨w, hwe, ?_⟩
  rw [← card_incidentEdgeSetFinset_eq_degree T w]
  exact Finset.one_lt_card.mpr
    ⟨e, mem_incidentEdgeSetFinset_iff.mpr hwe, p.snd, mem_incidentEdgeSetFinset_iff.mpr hws, hne_es⟩

/-- **Maximal cliques of `T.lineGraph`**: for a finite tree `T` with at least two edges, a set `C`
of edges is an inclusion-maximal clique of `T.lineGraph` iff `C = T.incidentEdgeSet v` for some
vertex `v` of degree at least `2`. -/
theorem IsTree.maximal_isClique_lineGraph_iff [Fintype V] [Fintype T.edgeSet] [DecidableRel T.Adj]
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) {C : Set T.edgeSet} :
    Maximal T.lineGraph.IsClique C ↔ ∃ v : V, 2 ≤ T.degree v ∧ C = T.incidentEdgeSet v := by
  constructor
  · intro hMax
    obtain ⟨v, hvsub⟩ := hT.isClique_lineGraph_subset hMax.prop
    have hCeq : C = T.incidentEdgeSet v :=
      Set.Subset.antisymm hvsub (hMax.le_of_ge (T.isClique_incidentEdgeSet v) hvsub)
    have hv_deg : 2 ≤ T.degree v := by
      by_contra hlt
      by_cases h0 : T.degree v = 0
      · obtain ⟨e₀⟩ : Nonempty T.edgeSet := Fintype.card_pos_iff.mp (by omega)
        have hcard : (T.incidentEdgeSetFinset v).card = 0 := by
          rw [card_incidentEdgeSetFinset_eq_degree T v, h0]
        have hEmpty : T.incidentEdgeSetFinset v = ∅ := Finset.card_eq_zero.mp hcard
        have hCempty : C = ∅ := by
          ext e; simp only [Set.mem_empty_iff_false, iff_false]
          intro he; have he' : e ∈ T.incidentEdgeSet v := hCeq ▸ he
          exact Finset.notMem_empty e (hEmpty ▸ mem_incidentEdgeSetFinset_iff.mpr he')
        have he₀ := hMax.le_of_ge (isClique_singleton e₀) (hCempty.symm ▸ Set.empty_subset _)
          (Set.mem_singleton e₀)
        rw [hCempty] at he₀; exact he₀
      · have h1 : (T.incidentEdgeSetFinset v).card = 1 := by
          rw [card_incidentEdgeSetFinset_eq_degree T v]; omega
        obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp h1
        obtain ⟨w, hwe, hw2⟩ := hT.exists_endpoint_two_le_degree h2 e
        have hsub : C ⊆ T.incidentEdgeSet w := by
          intro x hx
          have hx' : x ∈ T.incidentEdgeSet v := hCeq ▸ hx
          have hxm : x ∈ T.incidentEdgeSetFinset v := mem_incidentEdgeSetFinset_iff.mpr hx'
          rw [he_eq, Finset.mem_singleton] at hxm
          exact hxm.symm ▸ hwe
        have hvw : v ≠ w := fun h ↦ by subst h; omega
        exact not_subset_incidentEdgeSet hvw.symm hw2
          (hCeq ▸ hMax.le_of_ge (T.isClique_incidentEdgeSet w) hsub)
    exact ⟨v, hv_deg, hCeq⟩
  · rintro ⟨v, hv2, rfl⟩
    refine ⟨T.isClique_incidentEdgeSet v, fun S hS hvS ↦ ?_⟩
    obtain ⟨w, hwS⟩ := hT.isClique_lineGraph_subset hS
    by_cases hvw : v = w
    · exact hvw ▸ hwS
    · exact (not_subset_incidentEdgeSet hvw hv2 (hvS.trans hwS)).elim

/-- Exact description of `T.lineGraph.maximalCliquesFinset` for a finite tree with `≥ 2` edges. -/
theorem IsTree.maximalCliquesFinset_lineGraph [Fintype V] [DecidableEq V] [Fintype T.edgeSet]
    [DecidableRel T.Adj] (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) :
    T.lineGraph.maximalCliquesFinset =
      (Finset.univ.filter fun v : V ↦ 2 ≤ T.degree v).image T.incidentEdgeSetFinset := by
  classical
  ext C
  simp only [mem_maximalCliquesFinset_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, hT.maximal_isClique_lineGraph_iff h2]
  exact ⟨fun ⟨v, hv2, hEq⟩ ↦ ⟨v, hv2, Finset.coe_injective (by simpa using hEq.symm)⟩,
    fun ⟨v, hv2, hEq⟩ ↦ ⟨v, hv2, by rw [← hEq]; simp⟩⟩

/-- In a finite tree with `≥ 2` edges, the number of maximal cliques of `T.lineGraph` equals the
number of vertices of degree `≥ 2`. -/
theorem IsTree.card_maximalCliquesFinset_lineGraph [Fintype V] [Fintype T.edgeSet]
    [DecidableRel T.Adj] (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) :
    T.lineGraph.maximalCliquesFinset.card =
      (Finset.univ.filter fun v : V ↦ 2 ≤ T.degree v).card := by
  classical
  rw [hT.maximalCliquesFinset_lineGraph h2, Finset.card_image_of_injOn]
  intro u hu _ _ hEq
  exact incidentEdgeSet_injective_on_two_le_degree (Finset.mem_filter.mp hu).2
    (by simpa [← coe_incidentEdgeSetFinset] using
      congrArg ((↑) : Finset T.edgeSet → Set T.edgeSet) hEq)

/-- Removing all leaves from a finite tree `T` with `≥ 2` edges leaves a tree on
`{v | 2 ≤ deg v}`. -/
theorem IsTree.induce_two_le_degree [Fintype V] [Fintype T.edgeSet] [DecidableRel T.Adj]
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) :
    (T.induce {v : V | 2 ≤ T.degree v}).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ?_⟩, hT.isAcyclic.induce _⟩
  · obtain ⟨p, hp, -⟩ := hT.existsUnique_path u v
    have hsupp : ∀ w ∈ p.support, w ∈ {w : V | 2 ≤ T.degree w} := by
      intro w hw
      by_cases hwu : w = u
      · exact hwu ▸ hu
      · by_cases hwv : w = v
        · exact hwv ▸ hv
        · obtain ⟨p₁, p₂, -, -, happ⟩ := hp.mem_support_iff_exists_append.mp hw
          have hne₁ : ¬ p₁.Nil := Walk.not_nil_of_ne (Ne.symm hwu)
          have hne₂ : ¬ p₂.Nil := Walk.not_nil_of_ne hwv
          have hadj₁ : T.Adj w p₁.penultimate := (p₁.adj_penultimate hne₁).symm
          have hadj₂ : T.Adj w p₂.snd := p₂.adj_snd hne₂
          have hne_nb : p₁.penultimate ≠ p₂.snd := by
            intro hEq
            have hmem₁ : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
            have hmem₂ : p₂.snd ∈ p₂.support.tail := by
              cases p₂ with
              | nil => exact (hne₂ .nil).elim
              | cons _ q => simp [Walk.support_cons]
            have hnodup := (happ ▸ hp).support_nodup
            rw [Walk.support_append, List.nodup_append] at hnodup
            exact hnodup.2.2 p₁.penultimate hmem₁ p₂.snd hmem₂ hEq
          change 2 ≤ T.degree w
          rw [← T.card_neighborFinset_eq_degree]
          exact Finset.one_lt_card.mpr ⟨p₁.penultimate, (mem_neighborFinset ..).mpr hadj₁,
            p₂.snd, (mem_neighborFinset ..).mpr hadj₂, hne_nb⟩
    exact ⟨p.induce _ hsupp⟩
  · obtain ⟨e₀⟩ : Nonempty T.edgeSet := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, -, hv₀⟩ := hT.exists_endpoint_two_le_degree h2 e₀
    exact ⟨⟨v₀, hv₀⟩⟩

/-- **Canonical junction tree of `T.lineGraph`**: for a finite tree `T` with `≥ 2` edges, the
internal subtree `T.induce {v | 2 ≤ T.degree v}` with bags `v ↦ T.incidentEdgeSet v.1` is a
junction tree of `T.lineGraph`. -/
theorem IsTree.isJunctionTree_lineGraph [Fintype V] [Fintype T.edgeSet] [DecidableRel T.Adj]
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) :
    T.lineGraph.IsJunctionTree (T.induce {v : V | 2 ≤ T.degree v})
      (fun v ↦ T.incidentEdgeSet v.val) := by
  refine ⟨⟨hT.induce_two_le_degree h2, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext e; simp only [Set.mem_iUnion, mem_incidentEdgeSet_iff, Set.mem_univ, iff_true]
    obtain ⟨v, hve, hv2⟩ := hT.exists_endpoint_two_le_degree h2 e
    exact ⟨⟨v, hv2⟩, hve⟩
  · intro e₁ e₂ hadj
    obtain ⟨-, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
    have hv2 : 2 ≤ T.degree v := by
      rw [← card_incidentEdgeSetFinset_eq_degree T v]
      exact Finset.one_lt_card.mpr ⟨e₁, mem_incidentEdgeSetFinset_iff.mpr hv₁,
        e₂, mem_incidentEdgeSetFinset_iff.mpr hv₂, hadj.ne⟩
    exact ⟨⟨v, hv2⟩, hv₁, hv₂⟩
  · intro e ⟨⟨u, hu⟩, heu⟩ ⟨⟨v, hv⟩, hev⟩
    by_cases huv : u = v
    · subst huv; exact .refl _
    · have hadj : T.Adj u v := by
        rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff huv).mp ⟨heu, hev⟩]; exact e.property
      exact Adj.reachable hadj
  · intro ⟨u, hu⟩ ⟨v, _⟩ hEq
    exact Subtype.ext (incidentEdgeSet_injective_on_two_le_degree hu hEq)
  · intro ⟨v, hv⟩
    exact (hT.maximal_isClique_lineGraph_iff h2).mpr ⟨v, hv, rfl⟩
  · intro C hC
    obtain ⟨v, hv, rfl⟩ := (hT.maximal_isClique_lineGraph_iff h2).mp hC
    exact ⟨⟨v, hv⟩, rfl⟩

/-- The canonical junction tree of `T.lineGraph` has singleton separators. -/
theorem hasSingletonSeparators_lineGraph [Fintype V] [DecidableRel T.Adj] :
    HasSingletonSeparators (T.induce {v : V | 2 ≤ T.degree v})
      (fun v ↦ T.incidentEdgeSet v.val) := by
  rw [hasSingletonSeparators_iff_exists_inter_eq_singleton]
  intro ⟨u, _⟩ ⟨v, _⟩ hadj
  exact ⟨⟨s(u, v), hadj⟩, T.inter_incidentEdgeSet_eq_singleton hadj⟩

/-- The line graph of any finite tree is chordal. -/
theorem IsTree.isChordal_lineGraph [Finite V] (hT : T.IsTree) : T.lineGraph.IsChordal := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite T.edgeSet
  by_cases h2 : 2 ≤ Fintype.card T.edgeSet
  · exact (hT.isJunctionTree_lineGraph h2).isChordal
  · intro u c hc hlen _
    have hcard : c.support.tail.length ≤ Fintype.card T.edgeSet := hc.support_nodup.length_le_card
    rw [List.length_tail, Walk.length_support] at hcard; omega

/-- Every finite tree `T` satisfies `T.lineGraph.cliqueOverlapDefect = 0`. -/
theorem IsTree.cliqueOverlapDefect_lineGraph_eq_zero [Finite V] [Fintype T.edgeSet]
    (hT : T.IsTree) : T.lineGraph.cliqueOverlapDefect = 0 := by
  classical
  have := Fintype.ofFinite V
  by_cases h2 : 2 ≤ Fintype.card T.edgeSet
  · exact (hT.isJunctionTree_lineGraph h2).cliqueOverlapDefect_eq_zero_of_hasSingletonSeparators
      hasSingletonSeparators_lineGraph
  · rw [cliqueOverlapDefect_eq_zero_iff]
    intro C₁ _ C₂ _ _
    exact (Finset.card_le_univ (C₁ ∩ C₂)).trans (by omega)

/-- In the line graph of any finite tree `T`, every vertex (edge of `T`) lies in at most two
maximal cliques. -/
theorem IsTree.cliqueDegree_lineGraph_le_two [Finite V] [Fintype T.edgeSet]
    (hT : T.IsTree) (e : T.edgeSet) : T.lineGraph.cliqueDegree e ≤ 2 := by
  classical
  have := Fintype.ofFinite V
  by_cases h2 : 2 ≤ Fintype.card T.edgeSet
  · rw [cliqueDegree_def]
    rcases e with ⟨⟨u, v⟩, huv⟩
    have hsub : T.lineGraph.maximalCliquesFinset.filter (⟨s(u, v), huv⟩ ∈ ·) ⊆
        ({T.incidentEdgeSetFinset u, T.incidentEdgeSetFinset v} : Finset (Finset T.edgeSet)) := by
      intro C hC
      obtain ⟨hCm, heC⟩ := Finset.mem_filter.mp hC
      obtain ⟨w, -, hCw⟩ := (hT.maximal_isClique_lineGraph_iff h2).mp
        (mem_maximalCliquesFinset_iff.mp hCm)
      have hwe : w ∈ s(u, v) := by
        have hmem : (⟨s(u, v), huv⟩ : T.edgeSet) ∈ T.incidentEdgeSet w :=
          hCw ▸ Finset.mem_coe.mpr heC
        exact hmem
      have hCeq : C = T.incidentEdgeSetFinset w := Finset.coe_injective (by simpa using hCw)
      rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> simp [hCeq]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [cliqueDegree_def]
    have hsub : T.lineGraph.maximalCliquesFinset.filter (e ∈ ·) ⊆ {Finset.univ} := by
      intro C hC
      have heC : e ∈ C := (Finset.mem_filter.mp hC).2
      have hsubsing : Subsingleton T.edgeSet := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine Finset.mem_singleton.mpr (Finset.ext fun x ↦ ?_)
      simpa [hsubsing.elim x e] using heC
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Every finite tree `T` satisfies `T.lineGraph.cliqueDegreeDefect = 0`. -/
theorem IsTree.cliqueDegreeDefect_lineGraph_eq_zero [Finite V] [Fintype T.edgeSet]
    (hT : T.IsTree) : T.lineGraph.cliqueDegreeDefect = 0 :=
  cliqueDegreeDefect_eq_zero_iff.mpr hT.cliqueDegree_lineGraph_le_two

end TreeLineGraphStructure

section QuantitativeIdentities

variable {V : Type*} {T : SimpleGraph V}

/-! ### Unique clique per edge, clique-size sum, clique number, and treewidth -/

/-- Every edge of `T.lineGraph` (for a finite tree `T`) belongs to a unique inclusion-maximal
clique. -/
theorem IsTree.existsUnique_mem_maximalCliques_of_adj_lineGraph [Finite V] [Fintype T.edgeSet]
    (hT : T.IsTree) {e₁ e₂ : T.edgeSet} (hadj : T.lineGraph.Adj e₁ e₂) :
    ∃! C : Finset T.edgeSet, C ∈ T.lineGraph.maximalCliquesFinset ∧ e₁ ∈ C ∧ e₂ ∈ C := by
  classical
  have hcl : T.lineGraph.IsClique (({e₁, e₂} : Finset T.edgeSet) : Set T.edgeSet) := by simp [hadj]
  obtain ⟨C, hCm, hsub⟩ := T.lineGraph.exists_mem_maximalCliquesFinset_of_isClique hcl
  refine ⟨C, ⟨hCm, hsub (by simp), hsub (by simp)⟩, fun C' ⟨hC'm, h1', h2'⟩ ↦ ?_⟩
  by_contra hne
  have hcard := cliqueOverlapDefect_eq_zero_iff.mp hT.cliqueOverlapDefect_lineGraph_eq_zero
    C' hC'm C hCm hne
  have h2le : 2 ≤ (C' ∩ C).card := Finset.one_lt_card.mpr
    ⟨e₁, Finset.mem_inter.mpr ⟨h1', hsub (by simp)⟩,
      e₂, Finset.mem_inter.mpr ⟨h2', hsub (by simp)⟩, hadj.ne⟩
  omega

/-- Exact incidence-count identity for `T.lineGraph`:
`∑ C ∈ T.lineGraph.maximalCliquesFinset, C.card + 1 = |E(T)| + |C(L(T))|`. -/
theorem IsTree.sum_card_maximalCliques_lineGraph_add_one [Finite V] [Fintype T.edgeSet]
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) :
    (∑ C ∈ T.lineGraph.maximalCliquesFinset, C.card) + 1 =
      Fintype.card T.edgeSet + T.lineGraph.maximalCliquesFinset.card := by
  classical
  have := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun v : V ↦ 2 ≤ T.degree v
  have hS_inj : Set.InjOn T.incidentEdgeSetFinset (S : Set V) := fun u hu _ _ hEq ↦
    incidentEdgeSet_injective_on_two_le_degree (Finset.mem_filter.mp hu).2
      (by simpa [← coe_incidentEdgeSetFinset] using
        congrArg ((↑) : Finset T.edgeSet → Set T.edgeSet) hEq)
  have hsum_deg : ∑ C ∈ T.lineGraph.maximalCliquesFinset, C.card = ∑ v ∈ S, T.degree v := by
    rw [hT.maximalCliquesFinset_lineGraph h2, Finset.sum_image hS_inj]
    exact Finset.sum_congr rfl fun v _ ↦ card_incidentEdgeSetFinset_eq_degree T v
  have hpos_deg : ∀ v : V, 1 ≤ T.degree v := fun v ↦ by
    have hV : 3 ≤ Fintype.card V := hT.three_le_card_of_two_le_card_edgeSet h2
    obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
      exact if ha : a = v then ⟨b, ha ▸ hab.symm⟩ else ⟨a, ha⟩
    obtain ⟨p⟩ := hT.connected v w
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr
      ⟨p.snd, (mem_neighborFinset ..).mpr (p.adj_snd (Walk.not_nil_of_ne hw.symm))⟩
  have hcompl_deg : ∑ v ∈ Sᶜ, T.degree v = Sᶜ.card := by
    have h1 : ∀ v ∈ Sᶜ, T.degree v = 1 := fun v hv ↦ by
      have hlt : T.degree v < 2 := by simpa [S] using hv
      have hge := hpos_deg v; omega
    rw [Finset.sum_congr rfl h1]; simp
  have htotal : ∑ v ∈ S, T.degree v + Sᶜ.card = 2 * Fintype.card T.edgeSet := by
    have h2e := T.sum_degrees_eq_twice_card_edges
    have hcard_eq : (@edgeFinset V T T.fintypeEdgeSet).card = Fintype.card T.edgeSet :=
      (@edgeFinset_card V T T.fintypeEdgeSet).trans
        (@Fintype.card_congr _ _ T.fintypeEdgeSet _ (Equiv.refl _))
    rw [← hcompl_deg, Finset.sum_add_sum_compl, h2e, hcard_eq]
  have hVcard : Fintype.card T.edgeSet + 1 = S.card + Sᶜ.card := by
    have hcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    rw [edgeFinset_card] at hcard
    rw [Finset.card_add_card_compl S, ← hcard]
  have hmax : T.lineGraph.maximalCliquesFinset.card = S.card :=
    hT.card_maximalCliquesFinset_lineGraph h2
  rw [hsum_deg, hmax]; omega

/-- Nat-subtraction form of the clique-size sum identity for `T.lineGraph`. -/
theorem IsTree.sum_card_maximalCliques_lineGraph [Finite V] [Fintype T.edgeSet]
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) :
    ∑ C ∈ T.lineGraph.maximalCliquesFinset, C.card =
      Fintype.card T.edgeSet + T.lineGraph.maximalCliquesFinset.card - 1 := by
  have h := hT.sum_card_maximalCliques_lineGraph_add_one h2; omega

/-- For any finite tree `T`, the clique number of `T.lineGraph` equals `T.maxDegree`. -/
theorem IsTree.cliqueNum_lineGraph [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) : T.lineGraph.cliqueNum = T.maxDegree := by
  classical
  have : Nonempty V := hT.connected.nonempty
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := T.lineGraph.exists_isNClique_cliqueNum
    obtain ⟨v, hv⟩ := hT.isClique_lineGraph_subset hs.isClique
    have hsub : s ⊆ T.incidentEdgeSetFinset v := fun e he ↦
      mem_incidentEdgeSetFinset_iff.mpr (hv (Finset.mem_coe.mpr he))
    calc T.lineGraph.cliqueNum = s.card := hs.card_eq.symm
      _ ≤ (T.incidentEdgeSetFinset v).card := Finset.card_le_card hsub
      _ = T.degree v := card_incidentEdgeSetFinset_eq_degree T v
      _ ≤ T.maxDegree := T.degree_le_maxDegree v
  · obtain ⟨v, hv⟩ := T.exists_maximal_degree_vertex
    rw [hv, ← card_incidentEdgeSetFinset_eq_degree T v]
    have hcl : T.lineGraph.IsClique (T.incidentEdgeSetFinset v : Set T.edgeSet) := by
      simpa using T.isClique_incidentEdgeSet v
    exact hcl.card_le_cliqueNum

/-- For any finite tree `T`, the treewidth of `T.lineGraph` equals `T.maxDegree - 1`. -/
theorem IsTree.treewidth_lineGraph [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) : T.lineGraph.treewidth = T.maxDegree - 1 := by
  rw [hT.isChordal_lineGraph.treewidth_eq_cliqueNum_sub_one, hT.cliqueNum_lineGraph]

end QuantitativeIdentities

section Reconstruction

variable {W : Type*} [Fintype W]

/-! ### Explicit tree reconstruction and the Harary–Chartrand characterization -/

/-- Vertex type of the reconstructed tree of `G`: one internal node per inclusion-maximal clique of
`G`, plus one pendant leaf for each vertex of `G` with `cliqueDegree = 1`. -/
abbrev ReconstructVertex (G : SimpleGraph W) :=
  {C : Finset W // C ∈ G.maximalCliquesFinset} ⊕ {w : W // G.cliqueDegree w = 1}

/-- The clique-intersection graph on `G.maximalCliquesFinset`, with an edge between distinct
maximal cliques iff they intersect. -/
def cliqueIntersectionGraph (G : SimpleGraph W) :
    SimpleGraph {C : Finset W // C ∈ G.maximalCliquesFinset} where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ((C₁.val : Set W) ∩ C₂.val).Nonempty
  symm := ⟨fun _ _ ⟨hne, hinter⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional equality for `cliqueIntersectionGraph`. -/
theorem cliqueIntersectionGraph_def (G : SimpleGraph W)
    (C₁ C₂ : {C : Finset W // C ∈ G.maximalCliquesFinset}) :
    (cliqueIntersectionGraph G).Adj C₁ C₂ = (C₁ ≠ C₂ ∧ ((C₁.val : Set W) ∩ C₂.val).Nonempty) := rfl

/-- Adjacency characterization of `cliqueIntersectionGraph`. -/
@[simp, grind =]
theorem cliqueIntersectionGraph_adj {G : SimpleGraph W}
    (C₁ C₂ : {C : Finset W // C ∈ G.maximalCliquesFinset}) :
    (cliqueIntersectionGraph G).Adj C₁ C₂ ↔ C₁ ≠ C₂ ∧ ((C₁.val : Set W) ∩ C₂.val).Nonempty :=
        Iff.rfl

/-- The reconstructed tree `reconstructTree G` on `ReconstructVertex G`: internal nodes are joined
by `cliqueIntersectionGraph G`, and each pendant leaf `w` (`cliqueDegree w = 1`) is joined to its
unique containing maximal clique. -/
def reconstructTree (G : SimpleGraph W) : SimpleGraph (ReconstructVertex G) where
  Adj
    | .inl C₁, .inl C₂ => (cliqueIntersectionGraph G).Adj C₁ C₂
    | .inl C, .inr w => w.val ∈ C.val
    | .inr w, .inl C => w.val ∈ C.val
    | .inr _, .inr _ => False
  symm := ⟨fun a b ↦ by
    cases a <;> cases b <;> simp only [cliqueIntersectionGraph]
    · rintro ⟨hne, h⟩; exact ⟨hne.symm, by rwa [Set.inter_comm]⟩
    · exact id
    · exact id
    · exact id⟩
  loopless := ⟨fun a ↦ by cases a <;> simp [cliqueIntersectionGraph]⟩

@[simp, grind =]
theorem reconstructTree_adj_inl_inl {G : SimpleGraph W}
    (C₁ C₂ : {C : Finset W // C ∈ G.maximalCliquesFinset}) :
    (reconstructTree G).Adj (.inl C₁) (.inl C₂) ↔
      C₁ ≠ C₂ ∧ ((C₁.val : Set W) ∩ C₂.val).Nonempty := Iff.rfl

@[simp, grind =]
theorem reconstructTree_adj_inl_inr {G : SimpleGraph W}
    (C : {C : Finset W // C ∈ G.maximalCliquesFinset}) (w : {w : W // G.cliqueDegree w = 1}) :
    (reconstructTree G).Adj (.inl C) (.inr w) ↔ w.val ∈ C.val := Iff.rfl

@[simp, grind =]
theorem reconstructTree_adj_inr_inl {G : SimpleGraph W}
    (w : {w : W // G.cliqueDegree w = 1}) (C : {C : Finset W // C ∈ G.maximalCliquesFinset}) :
    (reconstructTree G).Adj (.inr w) (.inl C) ↔ w.val ∈ C.val := Iff.rfl

@[simp]
theorem reconstructTree_adj_inr_inr {G : SimpleGraph W}
    (w₁ w₂ : {w : W // G.cliqueDegree w = 1}) :
    ¬ (reconstructTree G).Adj (.inr w₁) (.inr w₂) := not_false

/-- For a connected finite chordal graph `G` with `cliqueDegreeDefect = 0`, its clique-intersection
graph coincides with any junction tree on `maximalCliquesFinset` and is therefore a tree. -/
theorem isTree_cliqueIntersectionGraph {G : SimpleGraph W} (hconn : G.Connected)
    (hch : G.IsChordal) (hdeg : G.cliqueDegreeDefect = 0) :
    (cliqueIntersectionGraph G).IsTree := by
  classical
  obtain ⟨T_J, hJT⟩ := hch.exists_isJunctionTree_on_maximalCliques
  have hEq : cliqueIntersectionGraph G = T_J := by
    ext C₁ C₂
    constructor
    · rintro ⟨hne, w, hw₁, hw₂⟩
      obtain ⟨p, hp, -⟩ := hJT.isTree.existsUnique_path C₁ C₂
      have hlen_pos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦
        hne (Walk.eq_of_length_eq_zero h0)
      by_cases hlen1 : p.length = 1
      · have hpend : p.getVert 1 = C₂ := by rw [← hlen1, Walk.getVert_length]
        simpa [hpend] using p.adj_getVert_succ (i := 0) (by omega)
      · exfalso
        let C₃ := p.getVert 1
        have hw₃ : w ∈ (C₃.val : Set W) :=
          hJT.isTreeDecomposition.inter_subset_of_mem_path hp (p.getVert_mem_support 1) ⟨hw₁, hw₂⟩
        have hne13 : C₁ ≠ C₃ := by
          have := p.adj_getVert_succ (i := 0) (by omega); simpa [C₃] using this.ne
        have hne32 : C₃ ≠ C₂ := fun hEq' ↦ by
          have h1 : p.getVert 1 = p.getVert p.length := by simp [C₃, hEq']
          have := hp.getVert_injOn (by simp; omega) (by simp) h1; omega
        have h3le : 3 ≤ G.cliqueDegree w := by
          rw [cliqueDegree_def]
          have hsub : ({C₁.val, C₂.val, C₃.val} : Finset (Finset W)) ⊆
              G.maximalCliquesFinset.filter (w ∈ ·) := by
            intro D hD
            simp only [Finset.mem_insert, Finset.mem_singleton] at hD
            rcases hD with rfl | rfl | rfl
            exacts [Finset.mem_filter.mpr ⟨C₁.property, hw₁⟩, Finset.mem_filter.mpr ⟨C₂.property,
                hw₂⟩,
              Finset.mem_filter.mpr ⟨C₃.property, hw₃⟩]
          have hcard3 : ({C₁.val, C₂.val, C₃.val} : Finset (Finset W)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simpa using Subtype.coe_ne_coe.mpr hne32.symm
            · simp [Subtype.coe_ne_coe.mpr hne, Subtype.coe_ne_coe.mpr hne13]
          exact hcard3 ▸ Finset.card_le_card hsub
        have hle2 := cliqueDegreeDefect_eq_zero_iff.mp hdeg w; omega
    · intro hadj
      exact ⟨hadj.ne, hJT.inter_nonempty_of_connected_of_adj hconn hadj⟩
  exact hEq ▸ hJT.isTree

/-- Every vertex `w` with `G.cliqueDegree w = 1` lies in a unique maximal clique of `G`. -/
theorem existsUnique_mem_maximalCliques_of_cliqueDegree_eq_one {G : SimpleGraph W} {w : W}
    (h1 : G.cliqueDegree w = 1) :
    ∃! C : {C : Finset W // C ∈ G.maximalCliquesFinset}, w ∈ C.val := by
  classical
  rw [cliqueDegree_def] at h1
  obtain ⟨C, hEq⟩ := Finset.card_eq_one.mp h1
  obtain ⟨hCm, hwC⟩ := Finset.mem_filter.mp (hEq.symm ▸ Finset.mem_singleton_self C)
  refine ⟨⟨C, hCm⟩, hwC, fun ⟨D, hDm⟩ hwD ↦ ?_⟩
  exact Subtype.ext (Finset.mem_singleton.mp (hEq ▸ Finset.mem_filter.mpr ⟨hDm, hwD⟩))

/-- Every vertex `w` with `G.cliqueDegree w = 2` lies in two distinct maximal cliques, and no
others. -/
theorem exists_pair_mem_maximalCliques_of_cliqueDegree_eq_two {G : SimpleGraph W} {w : W}
    (h2 : G.cliqueDegree w = 2) :
    ∃ C₁ C₂ : {C : Finset W // C ∈ G.maximalCliquesFinset},
      C₁ ≠ C₂ ∧ w ∈ C₁.val ∧ w ∈ C₂.val ∧
        ∀ C : {C : Finset W // C ∈ G.maximalCliquesFinset}, w ∈ C.val → C = C₁ ∨ C = C₂ := by
  classical
  rw [cliqueDegree_def] at h2
  obtain ⟨A, B, hne, hEq⟩ := Finset.card_eq_two.mp h2
  have hAm := Finset.mem_filter.mp (hEq.symm ▸ Finset.mem_insert_self A {B})
  have hBm := Finset.mem_filter.mp
    (hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  refine ⟨⟨A, hAm.1⟩, ⟨B, hBm.1⟩, Subtype.coe_ne_coe.mp hne, hAm.2, hBm.2, fun ⟨D, hDm⟩ hwD ↦ ?_⟩
  rcases Finset.mem_insert.mp (hEq ▸ Finset.mem_filter.mpr ⟨hDm, hwD⟩) with rfl | hB
  · exact Or.inl rfl
  · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hB))

/-- `reconstructTree G` is a tree whenever `G` is finite, connected, chordal, and satisfies
`G.cliqueDegreeDefect = 0`. -/
theorem isTree_reconstructTree {G : SimpleGraph W} (hconn : G.Connected)
    (hch : G.IsChordal) (hdeg : G.cliqueDegreeDefect = 0) :
    (reconstructTree G).IsTree := by
  classical
  have hT_K : (cliqueIntersectionGraph G).IsTree := isTree_cliqueIntersectionGraph hconn hch hdeg
  let lift : cliqueIntersectionGraph G →g reconstructTree G :=
    { toFun := Sum.inl, map_rel' := id }
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ?_⟩, fun a c hc ↦ ?_⟩
  · have to_inl : ∀ x : ReconstructVertex G, ∃ C, (reconstructTree G).Reachable x (.inl C) := by
      rintro (C | w)
      · exact ⟨C, .refl _⟩
      · obtain ⟨C, hC, -⟩ := existsUnique_mem_maximalCliques_of_cliqueDegree_eq_one w.property
        exact ⟨C, Adj.reachable hC⟩
    obtain ⟨C₁, h₁⟩ := to_inl a
    obtain ⟨C₂, h₂⟩ := to_inl b
    obtain ⟨p⟩ := hT_K.connected C₁ C₂
    have h12 : (reconstructTree G).Reachable (.inl C₁) (.inl C₂) := ⟨p.map lift⟩
    exact h₁.trans (h12.trans h₂.symm)
  · obtain ⟨C₀⟩ := hT_K.connected.nonempty; exact ⟨.inl C₀⟩
  · by_cases hleaf : ∃ w : {w : W // G.cliqueDegree w = 1}, Sum.inr w ∈ c.support
    · obtain ⟨w, hw⟩ := hleaf
      have hc' := hc.rotate hw
      obtain ⟨C₀, -, huniq⟩ := existsUnique_mem_maximalCliques_of_cliqueDegree_eq_one w.property
      have eq_C₀ : ∀ {z : ReconstructVertex G}, (reconstructTree G).Adj (.inr w) z → z = .inl C₀
        | .inl C, hC => congrArg Sum.inl (huniq C hC)
        | .inr _, h => h.elim
      exact hc'.snd_ne_penultimate
        ((eq_C₀ ((c.rotate (.inr w) hw).adj_snd hc'.not_nil)).trans
          (eq_C₀ ((c.rotate (.inr w) hw).adj_penultimate hc'.not_nil).symm).symm)
    · push Not at hleaf
      have hsub : ∀ z ∈ c.support, z ∈ ({z : ReconstructVertex G | z.isLeft} : Set _) := fun
        | .inl _, _ => rfl
        | .inr w, hw => (hleaf w hw).elim
      let proj : (reconstructTree G).induce {z | z.isLeft} →g cliqueIntersectionGraph G :=
        { toFun := fun ⟨z, hz⟩ ↦ z.getLeft hz
          map_rel' := fun {z₁ z₂} h ↦ by
            rcases z₁ with ⟨_ | _, h₁⟩ <;> rcases z₂ with ⟨_ | _, h₂⟩ <;>
              cases h₁ <;> cases h₂; exact h }
      have hpinj : Function.Injective proj := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq ↦ by
        cases a₁ <;> cases a₂ <;> cases h₁ <;> cases h₂; exact Subtype.ext (congrArg Sum.inl heq)
      exact hT_K.isAcyclic ((c.induce _ hsub).map proj)
        ((Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)).map hpinj)

/-- Every vertex `w` of a graph satisfying `cliqueDegreeDefect = 0` corresponds canonically to an
edge of `reconstructTree G`. -/
noncomputable def reconstructEdge {G : SimpleGraph W}
    (hdeg : G.cliqueDegreeDefect = 0) (w : W) : (reconstructTree G).edgeSet :=
  if h1 : G.cliqueDegree w = 1 then
    let C := Classical.choose (existsUnique_mem_maximalCliques_of_cliqueDegree_eq_one h1)
    ⟨s(.inl C, .inr ⟨w, h1⟩),
      (reconstructTree_adj_inl_inr C ⟨w, h1⟩).mpr
        (Classical.choose_spec (existsUnique_mem_maximalCliques_of_cliqueDegree_eq_one h1)).1⟩
  else
    have h2 : G.cliqueDegree w = 2 := by
      have hpos := G.cliqueDegree_pos w
      have hle := cliqueDegreeDefect_eq_zero_iff.mp hdeg w; omega
    let hpair := exists_pair_mem_maximalCliques_of_cliqueDegree_eq_two h2
    let C₁ := Classical.choose hpair
    let C₂ := Classical.choose (Classical.choose_spec hpair)
    let hspec := Classical.choose_spec (Classical.choose_spec hpair)
    ⟨s(.inl C₁, .inl C₂),
      (reconstructTree_adj_inl_inl C₁ C₂).mpr ⟨hspec.1, w, hspec.2.1, hspec.2.2.1⟩⟩

/-- An internal clique node `Sum.inl C` is incident to `reconstructEdge hdeg w` iff `w ∈ C`. -/
theorem mem_reconstructEdge_inl_iff {G : SimpleGraph W}
    (hdeg : G.cliqueDegreeDefect = 0) (w : W)
    (C : {C : Finset W // C ∈ G.maximalCliquesFinset}) :
    Sum.inl C ∈ (reconstructEdge hdeg w).val ↔ w ∈ C.val := by
  unfold reconstructEdge
  split_ifs with h1
  · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false]
    have hspec := Classical.choose_spec (existsUnique_mem_maximalCliques_of_cliqueDegree_eq_one h1)
    exact ⟨fun h ↦ h ▸ hspec.1, fun hw ↦ hspec.2 C hw⟩
  · simp only [Sym2.mem_iff, Sum.inl.injEq]
    have h2 : G.cliqueDegree w = 2 := by
      have hpos := G.cliqueDegree_pos w
      have hle := cliqueDegreeDefect_eq_zero_iff.mp hdeg w; omega
    have hspec := Classical.choose_spec
      (Classical.choose_spec (exists_pair_mem_maximalCliques_of_cliqueDegree_eq_two h2))
    exact ⟨fun h ↦ h.elim (· ▸ hspec.2.1) (· ▸ hspec.2.2.1), hspec.2.2.2 C⟩

/-- A pendant leaf `Sum.inr u` is incident to `reconstructEdge hdeg w` iff `u.1 = w`. -/
theorem mem_reconstructEdge_inr_iff {G : SimpleGraph W}
    (hdeg : G.cliqueDegreeDefect = 0) (w : W) (u : {u : W // G.cliqueDegree u = 1}) :
    Sum.inr u ∈ (reconstructEdge hdeg w).val ↔ u.val = w := by
  unfold reconstructEdge
  split_ifs with h1
  · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or, Subtype.ext_iff]
  · simp only [Sym2.mem_iff, reduceCtorEq, or_self, false_iff]
    intro heq; exact h1 (heq ▸ u.property)

/-- **Harary–Chartrand Reconstruction**: if `G` is finite with `G.cliqueOverlapDefect = 0` and
`G.cliqueDegreeDefect = 0`, then `G` is isomorphic to `(reconstructTree G).lineGraph`. -/
noncomputable def isoLineGraphReconstructTree {G : SimpleGraph W}
    (hov : G.cliqueOverlapDefect = 0) (hdeg : G.cliqueDegreeDefect = 0) :
    G ≃g (reconstructTree G).lineGraph := by
  classical
  have hinj : Function.Injective (reconstructEdge hdeg) := by
    intro w₁ w₂ hEq
    by_contra hne
    by_cases h1 : G.cliqueDegree w₁ = 1
    · have hmem : Sum.inr ⟨w₁, h1⟩ ∈ (reconstructEdge hdeg w₁).val :=
        (mem_reconstructEdge_inr_iff hdeg w₁ ⟨w₁, h1⟩).mpr rfl
      rw [hEq, mem_reconstructEdge_inr_iff] at hmem
      exact hne hmem
    · have h2 : G.cliqueDegree w₁ = 2 := by
        have hpos := G.cliqueDegree_pos w₁
        have hle := cliqueDegreeDefect_eq_zero_iff.mp hdeg w₁; omega
      obtain ⟨C₁, C₂, hneC, hw₁₁, hw₁₂, -⟩ :=
        exists_pair_mem_maximalCliques_of_cliqueDegree_eq_two h2
      have hw₂₁ : w₂ ∈ C₁.val := (mem_reconstructEdge_inl_iff hdeg w₂ C₁).mp
        (hEq ▸ (mem_reconstructEdge_inl_iff hdeg w₁ C₁).mpr hw₁₁)
      have hw₂₂ : w₂ ∈ C₂.val := (mem_reconstructEdge_inl_iff hdeg w₂ C₂).mp
        (hEq ▸ (mem_reconstructEdge_inl_iff hdeg w₁ C₂).mpr hw₁₂)
      have hsub := cliqueOverlapDefect_eq_zero_iff_subsingleton.mp hov C₁.val C₁.property C₂.val
          C₂.property
        (Subtype.coe_ne_coe.mpr hneC)
      exact hne (hsub ⟨hw₁₁, hw₁₂⟩ ⟨hw₂₁, hw₂₂⟩)
  have hsurj : Function.Surjective (reconstructEdge hdeg) := by
    rintro ⟨⟨a, b⟩, he⟩
    have hadj : (reconstructTree G).Adj a b := he
    rcases a with C₁ | u <;> rcases b with C₂ | v
    · obtain ⟨hneC, w, hw₁, hw₂⟩ := hadj
      exact ⟨w, Subtype.ext ((Sym2.mem_and_mem_iff (Sum.inl_injective.ne hneC)).mp
        ⟨(mem_reconstructEdge_inl_iff hdeg w C₁).mpr hw₁,
          (mem_reconstructEdge_inl_iff hdeg w C₂).mpr hw₂⟩)⟩
    · exact ⟨v.val, Subtype.ext ((Sym2.mem_and_mem_iff (by simp)).mp
        ⟨(mem_reconstructEdge_inl_iff hdeg v.val C₁).mpr hadj,
          (mem_reconstructEdge_inr_iff hdeg v.val v).mpr rfl⟩)⟩
    · exact ⟨u.val, Subtype.ext ((Sym2.mem_and_mem_iff (by simp)).mp
        ⟨(mem_reconstructEdge_inr_iff hdeg u.val u).mpr rfl,
          (mem_reconstructEdge_inl_iff hdeg u.val C₂).mpr hadj⟩)⟩
    · exact hadj.elim
  refine { toEquiv := Equiv.ofBijective (reconstructEdge hdeg) ⟨hinj, hsurj⟩, map_rel_iff' := ?_ }
  intro w₁ w₂
  change (reconstructTree G).lineGraph.Adj (reconstructEdge hdeg w₁) (reconstructEdge hdeg w₂) ↔
    G.Adj w₁ w₂
  rw [lineGraph_adj_iff_exists, hinj.ne_iff]
  constructor
  · rintro ⟨hne, z, hz₁, hz₂⟩
    rcases z with C | u
    · exact isClique_of_mem_maximalCliquesFinset C.property
        ((mem_reconstructEdge_inl_iff hdeg w₁ C).mp hz₁)
        ((mem_reconstructEdge_inl_iff hdeg w₂ C).mp hz₂) hne
    · exact (hne (((mem_reconstructEdge_inr_iff hdeg w₁ u).mp hz₁).symm.trans
        ((mem_reconstructEdge_inr_iff hdeg w₂ u).mp hz₂))).elim
  · intro hadj
    obtain ⟨C, hCm, hsub⟩ := G.exists_mem_maximalCliquesFinset_of_isClique
      (S := {w₁, w₂}) (by simp [hadj])
    exact ⟨hadj.ne, .inl ⟨C, hCm⟩,
      (mem_reconstructEdge_inl_iff hdeg w₁ ⟨C, hCm⟩).mpr (hsub (by simp)),
      (mem_reconstructEdge_inl_iff hdeg w₂ ⟨C, hCm⟩).mpr (hsub (by simp))⟩

/-- `isoLineGraphReconstructTree` sends each vertex `w` to `reconstructEdge hdeg w`. -/
theorem isoLineGraphReconstructTree_apply {G : SimpleGraph W}
    (hov : G.cliqueOverlapDefect = 0) (hdeg : G.cliqueDegreeDefect = 0) (w : W) :
    isoLineGraphReconstructTree hov hdeg w = reconstructEdge hdeg w := rfl

end Reconstruction

/-- **Harary–Chartrand Characterization**: a finite connected graph `G` on `W : Type u` is
isomorphic to the line graph of a finite tree iff `G` is chordal with `cliqueOverlapDefect = 0`
and `cliqueDegreeDefect = 0`. -/
theorem exists_tree_iso_lineGraph_iff.{u} {W : Type u} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) :
    (∃ (V : Type u) (_ : Fintype V) (T : SimpleGraph V), T.IsTree ∧ Nonempty (G ≃g T.lineGraph)) ↔
      G.IsChordal ∧ G.cliqueOverlapDefect = 0 ∧ G.cliqueDegreeDefect = 0 := by
  classical
  constructor
  · rintro ⟨V, _, T, hT, ⟨φ⟩⟩
    exact ⟨φ.isChordal_iff.mpr hT.isChordal_lineGraph,
      φ.cliqueOverlapDefect_eq.trans hT.cliqueOverlapDefect_lineGraph_eq_zero,
      φ.cliqueDegreeDefect_eq.trans hT.cliqueDegreeDefect_lineGraph_eq_zero⟩
  · rintro ⟨hch, hov, hdeg⟩
    exact ⟨ReconstructVertex G, inferInstance, reconstructTree G,
      isTree_reconstructTree hconn hch hdeg, ⟨isoLineGraphReconstructTree hov hdeg⟩⟩

section Whitney

/-! ### Whitney's isomorphism theorem for trees -/

/-- An edge incident to a leaf (`T.degree v = 1`) in a finite tree with `≥ 2` edges lies in a
unique maximal clique of `T.lineGraph` (`cliqueDegree = 1`). -/
theorem IsTree.cliqueDegree_lineGraph_eq_one_of_degree_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [Fintype T.edgeSet] [DecidableRel T.Adj] (hT : T.IsTree)
    (h2 : 2 ≤ Fintype.card T.edgeSet) {v : V} {e : T.edgeSet}
    (hv1 : T.degree v = 1) (hve : v ∈ e.val) :
    T.lineGraph.cliqueDegree e = 1 := by
  classical
  obtain ⟨z, hze, hz2⟩ := hT.exists_endpoint_two_le_degree h2 e
  have hzv : z ≠ v := fun h ↦ by subst h; omega
  have hfilt : T.lineGraph.maximalCliquesFinset.filter (e ∈ ·) = {T.incidentEdgeSetFinset z} := by
    ext C
    simp only [Finset.mem_filter, mem_maximalCliquesFinset_iff, Finset.mem_singleton,
      hT.maximal_isClique_lineGraph_iff h2]
    constructor
    · rintro ⟨⟨x, hx2, hCx⟩, heC⟩
      have hxe : x ∈ e.val := by
        have : e ∈ T.incidentEdgeSet x := hCx ▸ Finset.mem_coe.mpr heC; exact this
      have hCeq : C = T.incidentEdgeSetFinset x := Finset.coe_injective (by simpa using hCx)
      have hxv : x ≠ v := fun h ↦ by subst h; omega
      have he_eq : e.val = s(v, z) := (Sym2.mem_and_mem_iff hzv.symm).mp ⟨hve, hze⟩
      rcases Sym2.mem_iff.mp (he_eq ▸ hxe) with rfl | rfl
      · exact (hxv rfl).elim
      · exact hCeq
    · rintro rfl
      exact ⟨⟨z, hz2, by simp⟩, mem_incidentEdgeSetFinset_iff.mpr hze⟩
  rw [cliqueDegree_def, hfilt, Finset.card_singleton]

/-- For any finite tree `T` with `≥ 2` edges, `T` is canonically isomorphic to
`reconstructTree T.lineGraph`. -/
noncomputable def IsTree.isoReconstructTreeLineGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) :
    T ≃g reconstructTree T.lineGraph := by
  classical
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v ↦ by
    have hV : 3 ≤ Fintype.card V := hT.three_le_card_of_two_le_card_edgeSet h2
    obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
      exact if ha : a = v then ⟨b, ha ▸ hab.symm⟩ else ⟨a, ha⟩
    obtain ⟨p⟩ := hT.connected v w
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr
      ⟨p.snd, (mem_neighborFinset ..).mpr (p.adj_snd (Walk.not_nil_of_ne hw.symm))⟩
  have leaf_edge : ∀ (v : V), T.degree v = 1 →
      ∃! e : T.edgeSet, v ∈ (e.val : Sym2 V) := fun v hv1 ↦ by
    have hcard1 : (T.incidentEdgeSetFinset v).card = 1 := by
      rw [card_incidentEdgeSetFinset_eq_degree T v, hv1]
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨e, mem_incidentEdgeSetFinset_iff.mp (he_eq.symm ▸ Finset.mem_singleton_self e),
      fun e' he' ↦ Finset.mem_singleton.mp (he_eq ▸ mem_incidentEdgeSetFinset_iff.mpr he')⟩
  let toFun : V → ReconstructVertex T.lineGraph := fun v ↦
    if hv2 : 2 ≤ T.degree v then
      .inl ⟨T.incidentEdgeSetFinset v, mem_maximalCliquesFinset_iff.mpr
        ((hT.maximal_isClique_lineGraph_iff h2).mpr ⟨v, hv2, by simp⟩)⟩
    else
      have hv1 : T.degree v = 1 := by have := hdeg_pos v; omega
      let e := Classical.choose (leaf_edge v hv1)
      have hve : v ∈ e.val := (Classical.choose_spec (leaf_edge v hv1)).1
      .inr ⟨e, hT.cliqueDegree_lineGraph_eq_one_of_degree_eq_one h2 hv1 hve⟩
  have htoFun_inl : ∀ (v : V) (hv2 : 2 ≤ T.degree v),
      toFun v = .inl ⟨T.incidentEdgeSetFinset v, mem_maximalCliquesFinset_iff.mpr
        ((hT.maximal_isClique_lineGraph_iff h2).mpr ⟨v, hv2, by simp⟩)⟩ := by
    intro v hv2; simp [toFun, hv2]
  have htoFun_inr : ∀ (v : V) (hv1 : T.degree v = 1) (e : T.edgeSet) (hve : v ∈ e.val),
      toFun v = .inr ⟨e, hT.cliqueDegree_lineGraph_eq_one_of_degree_eq_one h2 hv1 hve⟩ := by
    intro v hv1 e hve
    have hnot2 : ¬ 2 ≤ T.degree v := by omega
    simp only [toFun, hnot2, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq]
    exact ((Classical.choose_spec (leaf_edge v hv1)).2 e hve).symm
  have hinj : Function.Injective toFun := by
    intro u v hEq
    by_cases hu : 2 ≤ T.degree u <;> by_cases hv : 2 ≤ T.degree v
    · rw [htoFun_inl u hu, htoFun_inl v hv] at hEq
      have hfin : T.incidentEdgeSetFinset u = T.incidentEdgeSetFinset v :=
        congrArg Subtype.val (Sum.inl.inj hEq)
      exact incidentEdgeSet_injective_on_two_le_degree hu
        (by simpa [← coe_incidentEdgeSetFinset] using
          congrArg ((↑) : Finset T.edgeSet → Set T.edgeSet) hfin)
    · rw [htoFun_inl u hu] at hEq
      have hv1 : T.degree v = 1 := by have := hdeg_pos v; omega
      obtain ⟨e, hve, -⟩ := leaf_edge v hv1
      rw [htoFun_inr v hv1 e hve] at hEq; exact (Sum.inl_ne_inr hEq).elim
    · rw [htoFun_inl v hv] at hEq
      have hu1 : T.degree u = 1 := by have := hdeg_pos u; omega
      obtain ⟨e, hue, -⟩ := leaf_edge u hu1
      rw [htoFun_inr u hu1 e hue] at hEq; exact (Sum.inl_ne_inr hEq.symm).elim
    · have hu1 : T.degree u = 1 := by have := hdeg_pos u; omega
      have hv1 : T.degree v = 1 := by have := hdeg_pos v; omega
      obtain ⟨eu, hue, -⟩ := leaf_edge u hu1
      obtain ⟨ev, hve, -⟩ := leaf_edge v hv1
      rw [htoFun_inr u hu1 eu hue, htoFun_inr v hv1 ev hve] at hEq
      have heeq : eu = ev := congrArg Subtype.val (Sum.inr.inj hEq)
      subst heeq
      obtain ⟨z, hze, hz2⟩ := hT.exists_endpoint_two_le_degree h2 eu
      by_contra huv
      have he_eq : eu.val = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hue, hve⟩
      rcases Sym2.mem_iff.mp (he_eq ▸ hze) with rfl | rfl <;> omega
  have hsurj : Function.Surjective toFun := by
    rintro (⟨C, hCm⟩ | ⟨⟨⟨u, v⟩, huv⟩, he1⟩)
    · obtain ⟨v, hv2, hCv⟩ := (hT.maximal_isClique_lineGraph_iff h2).mp
        (mem_maximalCliquesFinset_iff.mp hCm)
      refine ⟨v, ?_⟩
      rw [htoFun_inl v hv2]
      exact congrArg Sum.inl (Subtype.ext (Finset.coe_injective (by simpa using hCv.symm)))
    · have hne_uv : u ≠ v := (huv : T.Adj u v).ne
      by_cases hu : 2 ≤ T.degree u
      · by_cases hv : 2 ≤ T.degree v
        · exfalso
          have h2le : 2 ≤ T.lineGraph.cliqueDegree ⟨s(u, v), huv⟩ := by
            rw [cliqueDegree_def]
            have hneC : T.incidentEdgeSetFinset u ≠ T.incidentEdgeSetFinset v := fun h ↦
              hne_uv (incidentEdgeSet_injective_on_two_le_degree hu
                (by simpa [← coe_incidentEdgeSetFinset] using
                  congrArg ((↑) : Finset T.edgeSet → Set T.edgeSet) h))
            exact Finset.one_lt_card.mpr
              ⟨T.incidentEdgeSetFinset u, Finset.mem_filter.mpr
                ⟨mem_maximalCliquesFinset_iff.mpr
                  ((hT.maximal_isClique_lineGraph_iff h2).mpr ⟨u, hu, by simp⟩),
                  mem_incidentEdgeSetFinset_iff.mpr (Sym2.mem_mk_left u v)⟩,
                T.incidentEdgeSetFinset v, Finset.mem_filter.mpr
                ⟨mem_maximalCliquesFinset_iff.mpr
                  ((hT.maximal_isClique_lineGraph_iff h2).mpr ⟨v, hv, by simp⟩),
                  mem_incidentEdgeSetFinset_iff.mpr (Sym2.mem_mk_right u v)⟩, hneC⟩
          have h1e : T.lineGraph.cliqueDegree ⟨s(u, v), huv⟩ = 1 := he1
          omega
        · have hv1 : T.degree v = 1 := by have := hdeg_pos v; omega
          exact ⟨v, htoFun_inr v hv1 ⟨s(u, v), huv⟩ (Sym2.mem_mk_right u v)⟩
      · have hu1 : T.degree u = 1 := by have := hdeg_pos u; omega
        exact ⟨u, htoFun_inr u hu1 ⟨s(u, v), huv⟩ (Sym2.mem_mk_left u v)⟩
  refine { toEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩, map_rel_iff' := ?_ }
  intro u v
  change (reconstructTree T.lineGraph).Adj (toFun u) (toFun v) ↔ T.Adj u v
  by_cases hu : 2 ≤ T.degree u <;> by_cases hv : 2 ≤ T.degree v
  · rw [htoFun_inl u hu, htoFun_inl v hv, reconstructTree_adj_inl_inl]
    simp only [ne_eq, Subtype.mk.injEq, coe_incidentEdgeSetFinset]
    constructor
    · rintro ⟨hneC, e, heu, hev⟩
      have huv : u ≠ v := fun h ↦ by subst h; exact hneC rfl
      exact (T.inter_incidentEdgeSet_nonempty_iff huv).mp ⟨e, heu, hev⟩
    · intro hadj
      refine ⟨fun hEq ↦ hadj.ne (incidentEdgeSet_injective_on_two_le_degree hu
        (by simpa [← coe_incidentEdgeSetFinset] using
          congrArg ((↑) : Finset T.edgeSet → Set T.edgeSet) hEq)),
        (T.inter_incidentEdgeSet_nonempty_iff hadj.ne).mpr hadj⟩
  · have hv1 : T.degree v = 1 := by have := hdeg_pos v; omega
    obtain ⟨ev, hve, huniq⟩ := leaf_edge v hv1
    rw [htoFun_inl u hu, htoFun_inr v hv1 ev hve, reconstructTree_adj_inl_inr,
      mem_incidentEdgeSetFinset_iff]
    constructor
    · intro hue
      have huv : u ≠ v := fun h ↦ by subst h; omega
      rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff huv).mp ⟨hue, hve⟩]; exact ev.property
    · intro hadj
      have heq : (⟨s(u, v), hadj⟩ : T.edgeSet) = ev := huniq ⟨s(u, v), hadj⟩ (by simp)
      change u ∈ ev.val
      rw [← heq]; exact Sym2.mem_mk_left u v
  · have hu1 : T.degree u = 1 := by have := hdeg_pos u; omega
    obtain ⟨eu, hue, huniq⟩ := leaf_edge u hu1
    rw [htoFun_inr u hu1 eu hue, htoFun_inl v hv, reconstructTree_adj_inr_inl,
      mem_incidentEdgeSetFinset_iff]
    constructor
    · intro hve
      have huv : u ≠ v := fun h ↦ by subst h; omega
      rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff huv).mp ⟨hue, hve⟩]; exact eu.property
    · intro hadj
      have heq : (⟨s(u, v), hadj⟩ : T.edgeSet) = eu := huniq ⟨s(u, v), hadj⟩ (by simp)
      change v ∈ eu.val
      rw [← heq]; exact Sym2.mem_mk_right u v
  · have hu1 : T.degree u = 1 := by have := hdeg_pos u; omega
    have hv1 : T.degree v = 1 := by have := hdeg_pos v; omega
    obtain ⟨eu, hue, -⟩ := leaf_edge u hu1
    obtain ⟨ev, hve, -⟩ := leaf_edge v hv1
    rw [htoFun_inr u hu1 eu hue, htoFun_inr v hv1 ev hve]
    simp only [reconstructTree_adj_inr_inr, false_iff]
    intro hadj
    obtain ⟨w, hwe, hw2⟩ := hT.exists_endpoint_two_le_degree h2 ⟨s(u, v), hadj⟩
    rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> omega

/-- The line-graph isomorphism induced by `hT.isoReconstructTreeLineGraph h2` agrees with
`isoLineGraphReconstructTree`. -/
theorem IsTree.isoReconstructTreeLineGraph_lineGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (h2 : 2 ≤ Fintype.card T.edgeSet) :
    (hT.isoReconstructTreeLineGraph h2).lineGraph =
      isoLineGraphReconstructTree hT.cliqueOverlapDefect_lineGraph_eq_zero
        hT.cliqueDegreeDefect_lineGraph_eq_zero := by
  classical
  refine RelIso.ext fun e ↦ Subtype.ext ?_
  set ψ := hT.isoReconstructTreeLineGraph h2
  set θ := isoLineGraphReconstructTree hT.cliqueOverlapDefect_lineGraph_eq_zero
    hT.cliqueDegreeDefect_lineGraph_eq_zero
  rcases e with ⟨⟨u, v⟩, hadj⟩
  have hmem_ψ : ∀ w : V, w ∈ s(u, v) → ψ w ∈ (ψ.lineGraph ⟨s(u, v), hadj⟩).val := fun w hw ↦ by
    change ψ w ∈ s(u, v).map ψ; exact Sym2.mem_map.mpr ⟨w, hw, rfl⟩
  have hmem_θ : ∀ w : V, w ∈ s(u, v) → ψ w ∈ (θ ⟨s(u, v), hadj⟩).val := fun w hw ↦ by
    change ψ w ∈ (reconstructEdge hT.cliqueDegreeDefect_lineGraph_eq_zero ⟨s(u, v), hadj⟩).val
    by_cases hw2 : 2 ≤ T.degree w
    · have hψw : ψ w = .inl ⟨T.incidentEdgeSetFinset w, mem_maximalCliquesFinset_iff.mpr
          ((hT.maximal_isClique_lineGraph_iff h2).mpr ⟨w, hw2, by simp⟩)⟩ := by
        simp [ψ, IsTree.isoReconstructTreeLineGraph, hw2]
      rw [hψw, mem_reconstructEdge_inl_iff]
      exact mem_incidentEdgeSetFinset_iff.mpr hw
    · have hw1 : T.degree w = 1 := by
        have hpos : 1 ≤ T.degree w := by
          rw [← card_incidentEdgeSetFinset_eq_degree T w]
          exact Finset.card_pos.mpr ⟨⟨s(u, v), hadj⟩, mem_incidentEdgeSetFinset_iff.mpr hw⟩
        omega
      have hcard1 : (T.incidentEdgeSetFinset w).card = 1 := by
        rw [card_incidentEdgeSetFinset_eq_degree T w, hw1]
      have huniq : ∀ e' : T.edgeSet, w ∈ e'.val → e' = ⟨s(u, v), hadj⟩ := fun e' he' ↦
        Finset.card_le_one.mp hcard1.le e' (mem_incidentEdgeSetFinset_iff.mpr he')
          ⟨s(u, v), hadj⟩ (mem_incidentEdgeSetFinset_iff.mpr hw)
      have hnot2 : ¬ 2 ≤ T.degree w := by omega
      have hψw : ∃ h1, ψ w = .inr ⟨⟨s(u, v), hadj⟩, h1⟩ := by
        simp only [ψ, IsTree.isoReconstructTreeLineGraph, hnot2, ↓reduceDIte,
          RelIso.coe_fn_mk, Equiv.ofBijective_apply]
        set e₀ : T.edgeSet := Classical.choose
          (show ∃! e : T.edgeSet, w ∈ e.val from ⟨⟨s(u, v), hadj⟩, hw, fun e' he' ↦ huniq e' he'⟩)
        have he₀ : e₀ = ⟨s(u, v), hadj⟩ := huniq e₀ (Classical.choose_spec
          (show ∃! e : T.edgeSet, w ∈ e.val from ⟨⟨s(u, v), hadj⟩, hw, fun e' he' ↦ huniq e'
              he'⟩)).1
        exact ⟨hT.cliqueDegree_lineGraph_eq_one_of_degree_eq_one h2 hw1 hw,
          congrArg Sum.inr (Subtype.ext he₀)⟩
      obtain ⟨h1, hψw⟩ := hψw
      rw [hψw, mem_reconstructEdge_inr_iff]
  have hne : ψ u ≠ ψ v := ψ.injective.ne (hadj : T.Adj u v).ne
  have h1 : (ψ.lineGraph ⟨s(u, v), hadj⟩).val = s(ψ u, ψ v) :=
    (Sym2.mem_and_mem_iff hne).mp
      ⟨hmem_ψ u (Sym2.mem_mk_left u v), hmem_ψ v (Sym2.mem_mk_right u v)⟩
  have h2' : (θ ⟨s(u, v), hadj⟩).val = s(ψ u, ψ v) :=
    (Sym2.mem_and_mem_iff hne).mp
      ⟨hmem_θ u (Sym2.mem_mk_left u v), hmem_θ v (Sym2.mem_mk_right u v)⟩
  exact h1.trans h2'.symm

/-- Any graph isomorphism `φ : G ≃g H` induces an isomorphism `reconstructTree G ≃g
reconstructTree H`. -/
noncomputable def Iso.reconstructTree {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} (φ : G ≃g H) :
    reconstructTree G ≃g reconstructTree H := by
  classical
  let mapClique : {C : Finset W₁ // C ∈ G.maximalCliquesFinset} ≃
      {C : Finset W₂ // C ∈ H.maximalCliquesFinset} :=
    { toFun := fun C ↦ ⟨C.val.map φ.toEquiv.toEmbedding, by
        rw [← φ.maximalCliquesFinset_map]; exact Finset.mem_map_of_mem _ C.property⟩
      invFun := fun D ↦ ⟨D.val.map φ.symm.toEquiv.toEmbedding, by
        rw [← φ.symm.maximalCliquesFinset_map]; exact Finset.mem_map_of_mem _ D.property⟩
      left_inv := fun C ↦ Subtype.ext (by
        ext x; simp only [Finset.mem_map_equiv]; exact (by simp : φ.symm (φ x) ∈ C.val ↔ x ∈ C.val))
      right_inv := fun D ↦ Subtype.ext (by
        ext y; simp only [Finset.mem_map_equiv]; exact (by simp : φ (φ.symm y) ∈ D.val ↔
            y ∈ D.val)) }
  let mapLeaf : {w : W₁ // G.cliqueDegree w = 1} ≃ {w : W₂ // H.cliqueDegree w = 1} :=
    { toFun := fun w ↦ ⟨φ w.val, (φ.cliqueDegree_eq w.val).trans w.property⟩
      invFun := fun u ↦ ⟨φ.symm u.val, (φ.symm.cliqueDegree_eq u.val).trans u.property⟩
      left_inv := fun w ↦ Subtype.ext (φ.symm_apply_apply w.val)
      right_inv := fun u ↦ Subtype.ext (φ.apply_symm_apply u.val) }
  refine { toEquiv := Equiv.sumCongr mapClique mapLeaf, map_rel_iff' := ?_ }
  intro a b
  rcases a with C₁ | w₁ <;> rcases b with C₂ | w₂
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, reconstructTree_adj_inl_inl, mapClique,
      Equiv.coe_fn_mk, ne_eq, Subtype.mk.injEq, Finset.coe_map, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv]
    refine and_congr ?_ ?_
    · exact ⟨fun h hEq ↦ h (by rw [hEq]), fun h hEq ↦ h (Subtype.ext (Finset.map_injective _ hEq))⟩
    · rw [← Set.image_inter φ.injective, Set.image_nonempty]
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, reconstructTree_adj_inl_inr,
      mapClique, mapLeaf, Equiv.coe_fn_mk, Finset.mem_map_equiv]
    change φ.symm (φ w₂.val) ∈ C₁.val ↔ w₂.val ∈ C₁.val
    rw [φ.symm_apply_apply]
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, reconstructTree_adj_inr_inl,
      mapClique, mapLeaf, Equiv.coe_fn_mk, Finset.mem_map_equiv]
    change φ.symm (φ w₁.val) ∈ C₂.val ↔ w₁.val ∈ C₂.val
    rw [φ.symm_apply_apply]
  · simp

private lemma iso_reconstructTree_naturality {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} (φ : G ≃g H)
    (hovG : G.cliqueOverlapDefect = 0) (hdegG : G.cliqueDegreeDefect = 0)
    (hovH : H.cliqueOverlapDefect = 0) (hdegH : H.cliqueDegreeDefect = 0) :
    (isoLineGraphReconstructTree hovG hdegG).trans φ.reconstructTree.lineGraph =
      φ.trans (isoLineGraphReconstructTree hovH hdegH) := by
  classical
  refine RelIso.ext fun w ↦ Subtype.ext ?_
  change (φ.reconstructTree.lineGraph (reconstructEdge hdegG w)).val =
      (reconstructEdge hdegH (φ w)).val
  have hmem_l : ∀ z : ReconstructVertex G,
      z ∈ (reconstructEdge hdegG w).val →
          φ.reconstructTree z ∈ (reconstructEdge hdegH (φ w)).val := by
    rintro (C | u) hz
    · have hwC : w ∈ C.val := (mem_reconstructEdge_inl_iff hdegG w C).mp hz
      change Sum.inl ⟨C.val.map φ.toEquiv.toEmbedding, _⟩ ∈ (reconstructEdge hdegH (φ w)).val
      rw [mem_reconstructEdge_inl_iff]
      exact Finset.mem_map.mpr ⟨w, hwC, rfl⟩
    · have huw : u.val = w := (mem_reconstructEdge_inr_iff hdegG w u).mp hz
      change Sum.inr ⟨φ u.val, _⟩ ∈ (reconstructEdge hdegH (φ w)).val
      rw [mem_reconstructEdge_inr_iff]
      exact congrArg φ huw
  rcases hEdge : reconstructEdge hdegG w with ⟨⟨a, b⟩, he⟩
  have hadj_ab : (reconstructTree G).Adj a b := he
  have hne : a ≠ b := hadj_ab.ne
  have hlhs : (φ.reconstructTree.lineGraph ⟨s(a, b), he⟩).val =
      s(φ.reconstructTree a, φ.reconstructTree b) := rfl
  have hrhs : (reconstructEdge hdegH (φ w)).val = s(φ.reconstructTree a, φ.reconstructTree b) :=
    (Sym2.mem_and_mem_iff (φ.reconstructTree.injective.ne hne)).mp
      ⟨hmem_l a (hEdge.symm ▸ Sym2.mem_mk_left a b),
        hmem_l b (hEdge.symm ▸ Sym2.mem_mk_right a b)⟩
  exact hlhs.trans hrhs.symm

private lemma adj_iff_ne_of_isTree_of_card_two {U : Type*} [Fintype U] {T : SimpleGraph U}
    (hT : T.IsTree) (hcard2 : Fintype.card U = 2) (u v : U) : T.Adj u v ↔ u ≠ v := by
  classical
  refine ⟨Adj.ne, fun hne ↦ ?_⟩
  obtain ⟨p⟩ := hT.connected u v
  have hadj : T.Adj u p.snd := p.adj_snd (Walk.not_nil_of_ne hne)
  have hEq : p.snd = v := by
    have huniv : Finset.univ = ({u, v} : Finset U) :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hne, Finset.card_univ, hcard2])).symm
    have hmem : p.snd ∈ ({u, v} : Finset U) := huniv ▸ Finset.mem_univ p.snd
    rcases Finset.mem_insert.mp hmem with h | h
    · exact (hadj.ne.symm h).elim
    · exact Finset.mem_singleton.mp h
  exact hEq ▸ hadj

/-- **Whitney's Isomorphism Theorem for Trees**: if `T₁` and `T₂` are finite trees and
`φ : T₁.lineGraph ≃g T₂.lineGraph`, then `φ` lifts to a tree isomorphism `ψ : T₁ ≃g T₂` with
`ψ.lineGraph = φ`. -/
theorem exists_iso_of_lineGraph_iso_of_isTree {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (φ : T₁.lineGraph ≃g T₂.lineGraph) :
    ∃ ψ : T₁ ≃g T₂, ψ.lineGraph = φ := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  have := Fintype.ofFinite T₁.edgeSet
  have := Fintype.ofFinite T₂.edgeSet
  have hcardE : Fintype.card T₁.edgeSet = Fintype.card T₂.edgeSet := Fintype.card_congr φ.toEquiv
  by_cases h2 : 2 ≤ Fintype.card T₁.edgeSet
  · have h2' : 2 ≤ Fintype.card T₂.edgeSet := hcardE ▸ h2
    let ψ₁ := hT₁.isoReconstructTreeLineGraph h2
    let ψ₂ := hT₂.isoReconstructTreeLineGraph h2'
    let ψ : T₁ ≃g T₂ := (ψ₁.trans φ.reconstructTree).trans ψ₂.symm
    refine ⟨ψ, RelIso.ext fun e ↦ ?_⟩
    have hstep : ψ.lineGraph e = ψ₂.lineGraph.symm (φ.reconstructTree.lineGraph (ψ₁.lineGraph e)) :=
      Subtype.ext (by
        change e.val.map (ψ₂.symm ∘ φ.reconstructTree ∘ ψ₁) =
          ((e.val.map ψ₁).map φ.reconstructTree).map ψ₂.symm
        simp [Sym2.map_map, Function.comp_def])
    rw [hstep, hT₁.isoReconstructTreeLineGraph_lineGraph h2,
      hT₂.isoReconstructTreeLineGraph_lineGraph h2']
    have hnat := iso_reconstructTree_naturality φ
      hT₁.cliqueOverlapDefect_lineGraph_eq_zero hT₁.cliqueDegreeDefect_lineGraph_eq_zero
      hT₂.cliqueOverlapDefect_lineGraph_eq_zero hT₂.cliqueDegreeDefect_lineGraph_eq_zero
    have heval := congrArg (fun f ↦ f e) hnat
    simpa using congrArg (isoLineGraphReconstructTree hT₂.cliqueOverlapDefect_lineGraph_eq_zero
      hT₂.cliqueDegreeDefect_lineGraph_eq_zero).symm heval
  · have hV₁ : Fintype.card V₁ = Fintype.card T₁.edgeSet + 1 := by
      have hc := @IsTree.card_edgeFinset V₁ T₁ _ _ hT₁; rw [edgeFinset_card] at hc; exact hc.symm
    have hV₂ : Fintype.card V₂ = Fintype.card T₂.edgeSet + 1 := by
      have hc := @IsTree.card_edgeFinset V₂ T₂ _ _ hT₂; rw [edgeFinset_card] at hc; exact hc.symm
    let eV : V₁ ≃ V₂ := Fintype.equivOfCardEq (by omega)
    by_cases h0 : Fintype.card T₁.edgeSet = 0
    · have : Subsingleton V₁ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have : Subsingleton V₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨{ toEquiv := eV, map_rel_iff' := fun {a b} ↦ ?_ }, RelIso.ext fun x ↦ ?_⟩
      · have hab : a = b := Subsingleton.elim a b; subst hab; simp
      · exact (Fintype.card_eq_zero_iff.mp h0).elim x
    · have h1 : Fintype.card T₁.edgeSet = 1 := by omega
      have h1' : Fintype.card T₂.edgeSet = 1 := hcardE ▸ h1
      have hT₁_top := adj_iff_ne_of_isTree_of_card_two hT₁ (by omega)
      have hT₂_top := adj_iff_ne_of_isTree_of_card_two hT₂ (by omega)
      refine ⟨{ toEquiv := eV, map_rel_iff' := fun {a b} ↦ ?_ }, RelIso.ext fun _ ↦ ?_⟩
      · rw [hT₂_top, hT₁_top]; exact eV.injective.ne_iff
      · have : Subsingleton T₂.edgeSet := Fintype.card_le_one_iff_subsingleton.mp h1'.le
        exact Subsingleton.elim _ _

end Whitney

section Witnesses

/-! ### Concrete nontrivial witnesses -/

/-- The line graph of `pathGraph 4` is isomorphic to `pathGraph 3`. -/
noncomputable def lineGraphPathGraphFourIso :
    (pathGraph 4).lineGraph ≃g pathGraph 3 := by
  have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  let f : Fin 3 → (pathGraph 4).edgeSet := fun
    | 0 => ⟨s(0, 1), h01⟩ | 1 => ⟨s(1, 2), h12⟩ | 2 => ⟨s(2, 3), h23⟩
  have hinj : Function.Injective f := fun a b h ↦ by
    have hval := congrArg Subtype.val h
    fin_cases a <;> fin_cases b <;> simp [f] at hval ⊢
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨u, v⟩, he⟩
    fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at he
    exacts [⟨0, rfl⟩, ⟨0, Subtype.ext Sym2.eq_swap⟩, ⟨1, rfl⟩,
      ⟨1, Subtype.ext Sym2.eq_swap⟩, ⟨2, rfl⟩, ⟨2, Subtype.ext Sym2.eq_swap⟩]
  let iso : pathGraph 3 ≃g (pathGraph 4).lineGraph :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      map_rel_iff' := fun {a b} ↦ by
        change (pathGraph 4).lineGraph.Adj (f a) (f b) ↔ (pathGraph 3).Adj a b
        rw [lineGraph_adj_iff_exists, hinj.ne_iff]
        fin_cases a <;> fin_cases b <;> simp [f, pathGraph_adj] }
  exact iso.symm

/-- `(pathGraph 4).lineGraph` is chordal with zero overlap and degree defects and
`treewidth = 1`. -/
theorem lineGraph_pathGraph_four_witness :
    (pathGraph 4).lineGraph.IsChordal ∧
      (pathGraph 4).lineGraph.cliqueOverlapDefect = 0 ∧
      (pathGraph 4).lineGraph.cliqueDegreeDefect = 0 ∧
      (pathGraph 4).lineGraph.treewidth = 1 := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  have hmax : (pathGraph 4).maxDegree = 2 := by decide
  refine ⟨hT.isChordal_lineGraph, hT.cliqueOverlapDefect_lineGraph_eq_zero,
    hT.cliqueDegreeDefect_lineGraph_eq_zero, ?_⟩
  rw [hT.treewidth_lineGraph, hmax]

/-- The line graph of `starGraph (0 : Fin 4)` is the complete graph `⊤` on `Fin 3`. -/
noncomputable def lineGraphStarGraphFourIso :
    (starGraph (0 : Fin 4)).lineGraph ≃g (⊤ : SimpleGraph (Fin 3)) := by
  have h01 : (starGraph (0 : Fin 4)).Adj 0 1 := starGraph_center_adj (by decide)
  have h02 : (starGraph (0 : Fin 4)).Adj 0 2 := starGraph_center_adj (by decide)
  have h03 : (starGraph (0 : Fin 4)).Adj 0 3 := starGraph_center_adj (by decide)
  let f : Fin 3 → (starGraph (0 : Fin 4)).edgeSet := fun
    | 0 => ⟨s(0, 1), h01⟩ | 1 => ⟨s(0, 2), h02⟩ | 2 => ⟨s(0, 3), h03⟩
  have hinj : Function.Injective f := fun a b h ↦ by
    have hval := congrArg Subtype.val h
    fin_cases a <;> fin_cases b <;> simp [f] at hval ⊢
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨u, v⟩, he⟩
    fin_cases u <;> fin_cases v <;> simp [starGraph_adj] at he
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, Subtype.ext Sym2.eq_swap⟩,
      ⟨1, Subtype.ext Sym2.eq_swap⟩, ⟨2, Subtype.ext Sym2.eq_swap⟩]
  let iso : (⊤ : SimpleGraph (Fin 3)) ≃g (starGraph (0 : Fin 4)).lineGraph :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      map_rel_iff' := fun {a b} ↦ by
        change (starGraph (0 : Fin 4)).lineGraph.Adj (f a) (f b) ↔
          (⊤ : SimpleGraph (Fin 3)).Adj a b
        rw [lineGraph_adj_iff_exists, hinj.ne_iff]
        fin_cases a <;> fin_cases b <;> simp [f] }
  exact iso.symm

/-- `(starGraph (0 : Fin 4)).lineGraph` has `cliqueNum = 3` and `treewidth = 2`. -/
theorem lineGraph_starGraph_four_witness :
    (starGraph (0 : Fin 4)).lineGraph.cliqueNum = 3 ∧
      (starGraph (0 : Fin 4)).lineGraph.treewidth = 2 := by
  have hT := isTree_starGraph (0 : Fin 4)
  have hmax : (starGraph (0 : Fin 4)).maxDegree = 3 := by decide
  rw [hT.cliqueNum_lineGraph, hT.treewidth_lineGraph, hmax]
  exact ⟨rfl, rfl⟩

end Witnesses

end SimpleGraph
