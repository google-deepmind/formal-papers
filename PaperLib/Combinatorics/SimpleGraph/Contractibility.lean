module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import Mathlib.Tactic.FinCases

/-!
# Graph Contractibility, Surjective Contraction Maps, and Witness Structures

This module develops surjective contraction maps, indexed witness structures, the graph
contractibility relation, stepwise edge-contraction decompositions, structural invariants, finite
decidability, and cycle classification on `SimpleGraph` under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.IsContractionMap`: surjective vertex maps `ψ : V → W` whose fibers induce
  connected subgraphs of `G` and whose pushforward satisfies `G.map ψ = H`.
* `PaperLib.SimpleGraph.IsWitnessStructure`: indexed families `𝒲 : W → Set V` partitioning `V` into
  connected witness sets that preserve and reflect pattern adjacency on distinct vertices.
* `PaperLib.SimpleGraph.IsWitnessStructure.contractionMap`: canonical contraction map reconstructed
  from a witness structure.
* `PaperLib.SimpleGraph.IsContractibleTo`: existence of a surjective contraction map from `G` to
  `H`.
* `PaperLib.SimpleGraph.IsStepContractible`: inductive stepwise single-edge contractibility up to
  graph isomorphism within a universe.

## Main results

* `PaperLib.SimpleGraph.isContractionMap_iff_forall_ne`,
  `PaperLib.SimpleGraph.isContractionMap_iff_map_eq`,
  `PaperLib.SimpleGraph.IsContractionMap.isoOfInjective`,
  `PaperLib.SimpleGraph.IsContractionMap.quotientKerIso`: characterizations, isomorphism upgrade,
  and quotient realization of contraction maps.
* `PaperLib.SimpleGraph.isWitnessStructure_iff_isMinorModel`,
  `PaperLib.SimpleGraph.IsWitnessStructure.exists_adj_mem_of_nontrivial`,
  `PaperLib.SimpleGraph.exists_adj_of_connected_of_partition`,
  `PaperLib.SimpleGraph.IsWitnessStructure.exists_adj_of_dominating_subset_biUnion`,
  `PaperLib.SimpleGraph.IsWitnessStructure.reroute_degree_two`,
  `PaperLib.SimpleGraph.isWitnessStructure_preimage_iff`: combinatorial witness-structure lemmas,
  degree-two rerouting, and equivalence with contraction maps.
* `PaperLib.SimpleGraph.isContractibleTo_iff_exists_isWitnessStructure`,
  `PaperLib.SimpleGraph.isContractibleTo_iff_exists_isConnectedSetoid_quotientIso`,
  `PaperLib.SimpleGraph.isContractibleTo_iff_isStepContractible`: equivalence of surjective
  contractibility, witness structures, connected-setoid quotients, and finite stepwise edge
  contractions.
* `PaperLib.SimpleGraph.IsContractibleTo.isMinor`,
  `PaperLib.SimpleGraph.IsContractibleTo.connected_iff`,
  `PaperLib.SimpleGraph.IsContractibleTo.ncard_edgeSet_add_natCard_le`,
  `PaperLib.SimpleGraph.IsContractibleTo.nonempty_iso_of_isContractibleTo`: minor containment,
  connectedness invariance, cardinality and cyclomatic inequalities, and finite antisymmetry.
* `PaperLib.SimpleGraph.isContractibleTo_cycleGraph_iff`,
  `PaperLib.SimpleGraph.not_isContractibleTo_cycleGraph_pathGraph_of_three_le`,
  `PaperLib.SimpleGraph.not_isContractibleTo_pathGraph_cycleGraph_of_three_le`: complete cycle
  contractibility classification and strict separation from the graph minor relation.

## References

* A. E. Brouwer and H. J. Veldman, *Contractibility and NP-completeness*, J. Graph Theory **11**
  (1987), no. 1, 71–79, doi:10.1002/jgt.3190110111.
* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015, doi:10.1007/978-3-319-21275-3.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer, 2017,
  ISBN 978-3-662-53621-6.
* R. Krithika, Roohani Sharma, Prafullkumar Tale, *The Complexity of Contracting Bipartite
  Graphs into Small Cycles*, arXiv:2206.07358 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-! ### 1. Surjective Contraction Maps -/

section ContractionMap

variable {V W U : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}

/-- A map `ψ : V → W` is a *contraction map* from `G` onto `H` if `ψ` is surjective, every fiber
`ψ ⁻¹' {h}` induces a connected subgraph of `G`, and `H.Adj h h'` holds iff `h ≠ h'` and some edge
of `G` joins `ψ ⁻¹' {h}` to `ψ ⁻¹' {h'}`. -/
@[expose] def IsContractionMap (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) (ψ : V → W) :
    Prop :=
  Function.Surjective ψ ∧ (∀ h : W, (G.induce (ψ ⁻¹' {h})).Connected) ∧
    ∀ h h' : W, H.Adj h h' ↔ h ≠ h' ∧ ∃ x ∈ ψ ⁻¹' {h}, ∃ y ∈ ψ ⁻¹' {h'}, G.Adj x y

/-- Characterization of `PaperLib.SimpleGraph.IsContractionMap` by surjectivity, connected fibers,
and edge-exact adjacency pushforward. -/
theorem isContractionMap_iff (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) (ψ : V → W) :
    IsContractionMap G H ψ ↔ Function.Surjective ψ ∧
      (∀ h : W, (G.induce (ψ ⁻¹' {h})).Connected) ∧
      ∀ h h' : W, H.Adj h h' ↔ h ≠ h' ∧ ∃ x ∈ ψ ⁻¹' {h}, ∃ y ∈ ψ ⁻¹' {h'}, G.Adj x y :=
  Iff.rfl

/-- Every contraction map is surjective. -/
theorem IsContractionMap.surjective {ψ : V → W} (hψ : IsContractionMap G H ψ) :
    Function.Surjective ψ := hψ.1

/-- Every fiber `ψ ⁻¹' {h}` of a contraction map induces a connected subgraph of `G`. -/
theorem IsContractionMap.connected_preimage {ψ : V → W} (hψ : IsContractionMap G H ψ) (h : W) :
    (G.induce (ψ ⁻¹' {h})).Connected := hψ.2.1 h

/-- Every fiber `ψ ⁻¹' {h}` of a contraction map is nonempty. -/
theorem IsContractionMap.nonempty_preimage {ψ : V → W} (hψ : IsContractionMap G H ψ) (h : W) :
    (ψ ⁻¹' {h}).Nonempty :=
  let ⟨x, hx⟩ := (hψ.connected_preimage h).nonempty
  ⟨x, hx⟩

/-- Full adjacency characterization along a contraction map `ψ`. -/
theorem IsContractionMap.adj_iff {ψ : V → W} (hψ : IsContractionMap G H ψ) {h h' : W} :
    H.Adj h h' ↔ h ≠ h' ∧ ∃ x ∈ ψ ⁻¹' {h}, ∃ y ∈ ψ ⁻¹' {h'}, G.Adj x y := hψ.2.2 h h'

/-- Adjacency characterization for distinct target vertices `h ≠ h'` along a contraction map `ψ`. -/
theorem IsContractionMap.adj_iff_of_ne {ψ : V → W} (hψ : IsContractionMap G H ψ) {h h' : W}
    (hne : h ≠ h') : H.Adj h h' ↔ ∃ x ∈ ψ ⁻¹' {h}, ∃ y ∈ ψ ⁻¹' {h'}, G.Adj x y := by
  rw [hψ.adj_iff, and_iff_right hne]

/-- An edge of `G` between vertices in distinct fibers projects to an edge of `H`. -/
theorem IsContractionMap.adj_of_adj {ψ : V → W} (hψ : IsContractionMap G H ψ) {x y : V}
    (hxy : G.Adj x y) (hne : ψ x ≠ ψ y) : H.Adj (ψ x) (ψ y) :=
  (hψ.adj_iff_of_ne hne).mpr ⟨x, rfl, y, rfl, hxy⟩

/-- Every edge of `G` either lies inside a single fiber of `ψ` or projects to an edge of `H`. -/
theorem IsContractionMap.eq_or_adj_of_adj {ψ : V → W} (hψ : IsContractionMap G H ψ) {x y : V}
    (hxy : G.Adj x y) : ψ x = ψ y ∨ H.Adj (ψ x) (ψ y) := by
  classical
  exact if h : ψ x = ψ y then Or.inl h else Or.inr (hψ.adj_of_adj hxy h)

/-- A contraction map `ψ` from `G` to `H` pushes `G` forward to `H` (`G.map ψ = H`). -/
theorem IsContractionMap.map_eq {ψ : V → W} (hψ : IsContractionMap G H ψ) : G.map ψ = H := by
  ext h h'
  rw [map_adj', hψ.adj_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨x, hx, y, hy, hxy⟩,
     fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, y, hxy, hx, hy⟩⟩

/-- Distinct-pair characterization of `PaperLib.SimpleGraph.IsContractionMap`. -/
theorem isContractionMap_iff_forall_ne (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (ψ : V → W) :
    IsContractionMap G H ψ ↔ Function.Surjective ψ ∧
      (∀ h : W, (G.induce (ψ ⁻¹' {h})).Connected) ∧
      ∀ h h' : W, h ≠ h' → (H.Adj h h' ↔ ∃ x ∈ ψ ⁻¹' {h}, ∃ y ∈ ψ ⁻¹' {h'}, G.Adj x y) := by
  refine ⟨fun hψ ↦ ⟨hψ.surjective, hψ.connected_preimage, fun _ _ hne ↦ hψ.adj_iff_of_ne hne⟩, ?_⟩
  rintro ⟨hsurj, hconn, hadj⟩
  refine ⟨hsurj, hconn, fun h h' ↦ ?_⟩
  classical
  by_cases hne : h = h'
  · subst hne; simp
  · rw [hadj h h' hne, and_iff_right hne]

/-- Pushforward characterization of `PaperLib.SimpleGraph.IsContractionMap`: connected fibers plus
`G.map ψ = H`. -/
theorem isContractionMap_iff_map_eq (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (ψ : V → W) :
    IsContractionMap G H ψ ↔ (∀ h : W, (G.induce (ψ ⁻¹' {h})).Connected) ∧ G.map ψ = H := by
  refine ⟨fun hψ ↦ ⟨hψ.connected_preimage, hψ.map_eq⟩, fun ⟨hconn, hmap⟩ ↦ ?_⟩
  refine ⟨fun h ↦ let ⟨x, hx⟩ := (hconn h).nonempty; ⟨x, hx⟩, hconn, fun h h' ↦ ?_⟩
  rw [← hmap, map_adj']
  exact and_congr_right fun _ ↦
    ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨x, hx, y, hy, hxy⟩,
     fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, y, hxy, hx, hy⟩⟩

/-- The identity map is a contraction map on every simple graph. -/
theorem IsContractionMap.id (G : _root_.SimpleGraph V) : IsContractionMap G G _root_.id := by
  rw [isContractionMap_iff_map_eq]
  refine ⟨fun v ↦ ?_, map_id G⟩
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨v, rfl⟩⟩⟩
  cases (hx : x = v).trans (hy : y = v).symm
  exact .refl _

/-- Every graph isomorphism `e : G ≃g H` is a contraction map from `G` onto `H`. -/
theorem isContractionMap_of_iso (e : G ≃g H) : IsContractionMap G H e := by
  rw [isContractionMap_iff_forall_ne]
  refine ⟨e.surjective, fun h ↦ ?_, fun h h' _ ↦ ?_⟩
  · rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨e.symm h, by simp⟩⟩⟩
    have hab : a = b :=
      Subtype.ext (e.injective ((a.property : e a.val = h).trans (b.property : e b.val = h).symm))
    exact hab ▸ .refl _
  · refine ⟨fun hadj ↦ ⟨e.symm h, by simp, e.symm h', by simp, e.symm.map_adj_iff.mpr hadj⟩, ?_⟩
    rintro ⟨x, hx, y, hy, hxy⟩
    rw [← (hx : e x = h), ← (hy : e y = h')]
    exact e.map_adj_iff.mpr hxy

/-- An injective contraction map upgrades to a graph isomorphism `G ≃g H`. -/
noncomputable def IsContractionMap.isoOfInjective {ψ : V → W} (hψ : IsContractionMap G H ψ)
    (hinj : Function.Injective ψ) : G ≃g H where
  toEquiv := Equiv.ofBijective ψ ⟨hinj, hψ.surjective⟩
  map_rel_iff' := by
    intro x y
    change H.Adj (ψ x) (ψ y) ↔ G.Adj x y
    refine ⟨fun hadj ↦ ?_, fun hxy ↦ hψ.adj_of_adj hxy (hinj.ne hxy.ne)⟩
    obtain ⟨_, x', hx', y', hy', hx'y'⟩ := hψ.adj_iff.mp hadj
    rwa [hinj hx', hinj hy'] at hx'y'

/-- Forward evaluation of `PaperLib.SimpleGraph.IsContractionMap.isoOfInjective`. -/
@[simp]
theorem IsContractionMap.isoOfInjective_apply {ψ : V → W} (hψ : IsContractionMap G H ψ)
    (hinj : Function.Injective ψ) (x : V) : hψ.isoOfInjective hinj x = ψ x := by
  rfl

/-- For any `G`-connected equivalence relation `s`, `Quotient.mk s` contracts `G` onto
`G.quotientGraph s`. -/
theorem isContractionMap_quotientMk {s : Setoid V} (hs : G.IsConnectedSetoid s) :
    IsContractionMap G (G.quotientGraph s) (Quotient.mk s) := by
  rw [isContractionMap_iff_map_eq, quotientGraph_def]
  refine ⟨fun c ↦ ?_, rfl⟩
  obtain ⟨v, rfl⟩ := Quotient.exists_rep c
  have hset : Quotient.mk s ⁻¹' {Quotient.mk s v} = {x : V | s.r x v} := by
    ext x; simp [Quotient.eq]
  exact hset ▸ ((isConnectedSetoid_iff G s).mp hs v)

/-- For any edge `G.Adj u v`, `contractProj s(u, v)` contracts `G` onto `G.contractEdge s(u, v)`. -/
theorem isContractionMap_contractProj {u v : V} (hadj : G.Adj u v) :
    IsContractionMap G (G.contractEdge s(u, v)) (contractProj s(u, v)) := by
  rw [contractEdge_def, contractProj_def]
  exact isContractionMap_quotientMk hadj.isConnectedSetoid_edgeSetoid

/-- For every `e ∈ G.edgeSet`, `contractProj e` contracts `G` onto `G.contractEdge e`. -/
theorem isContractionMap_contractProj_of_mem_edgeSet {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsContractionMap G (G.contractEdge e) (contractProj e) := by
  rw [contractEdge_def, contractProj_def]
  exact isContractionMap_quotientMk (isConnectedSetoid_edgeSetoid_of_mem_edgeSet he)

/-- The kernel equivalence relation `Setoid.ker ψ` of any contraction map `ψ` is `G`-connected. -/
theorem IsContractionMap.isConnectedSetoid_ker {ψ : V → W} (hψ : IsContractionMap G H ψ) :
    G.IsConnectedSetoid (Setoid.ker ψ) :=
  (isConnectedSetoid_iff G (Setoid.ker ψ)).mpr fun v ↦ hψ.connected_preimage (ψ v)

/-- A contraction map `ψ : V → W` induces a canonical isomorphism
`G.quotientGraph (Setoid.ker ψ) ≃g H`. -/
noncomputable def IsContractionMap.quotientKerIso {ψ : V → W} (hψ : IsContractionMap G H ψ) :
    G.quotientGraph (Setoid.ker ψ) ≃g H where
  toEquiv := Equiv.ofBijective (Quotient.lift ψ fun _ _ h ↦ h)
    ⟨fun c₁ c₂ heq ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
      exact Quotient.sound heq,
     fun h ↦ let ⟨x, hx⟩ := hψ.surjective h; ⟨Quotient.mk (Setoid.ker ψ) x, hx⟩⟩
  map_rel_iff' := by
    intro c₁ c₂
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
    change H.Adj (ψ x) (ψ y) ↔
      (G.quotientGraph (Setoid.ker ψ)).Adj
        (Quotient.mk (Setoid.ker ψ) x) (Quotient.mk (Setoid.ker ψ) y)
    rw [quotientGraph_adj_iff, hψ.adj_iff]
    exact and_congr
      ⟨fun hne hq ↦ hne (Quotient.exact hq), fun hne hp ↦ hne (Quotient.sound hp)⟩
      ⟨fun ⟨x', hx', y', hy', hx'y'⟩ ↦ ⟨x', y', hx'y', Quotient.sound hx', Quotient.sound hy'⟩,
       fun ⟨x', y', hx'y', hx', hy'⟩ ↦ ⟨x', Quotient.exact hx', y', Quotient.exact hy', hx'y'⟩⟩

/-- Evaluation of `PaperLib.SimpleGraph.IsContractionMap.quotientKerIso` on a quotient class. -/
@[simp]
theorem IsContractionMap.quotientKerIso_apply_mk {ψ : V → W} (hψ : IsContractionMap G H ψ)
    (x : V) : hψ.quotientKerIso (Quotient.mk (Setoid.ker ψ) x) = ψ x := by
  rfl

end ContractionMap

/-! ### 2. Witness Structures, Connected-Set Cuts, Dominating Subsets, and Rerouting -/

section WitnessStructure

variable {V W U : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}

/-- An indexed family `𝒲 : W → Set V` is an *`H`-witness structure* of `G` if every witness set
`𝒲 h` induces a connected subgraph of `G`, the witness sets are pairwise disjoint and cover `V`,
and for `h ≠ h'`, `H.Adj h h'` iff some edge of `G` joins `𝒲 h` to `𝒲 h'`. -/
@[expose] def IsWitnessStructure (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (𝒲 : W → Set V) : Prop :=
  (∀ h, (G.induce (𝒲 h)).Connected) ∧ Pairwise (fun h h' ↦ Disjoint (𝒲 h) (𝒲 h')) ∧
    (⋃ h, 𝒲 h) = Set.univ ∧ ∀ h h', h ≠ h' → (H.Adj h h' ↔ ∃ x ∈ 𝒲 h, ∃ y ∈ 𝒲 h', G.Adj x y)

/-- Characterization of `PaperLib.SimpleGraph.IsWitnessStructure`. -/
theorem isWitnessStructure_iff (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (𝒲 : W → Set V) :
    IsWitnessStructure G H 𝒲 ↔
      (∀ h, (G.induce (𝒲 h)).Connected) ∧ Pairwise (fun h h' ↦ Disjoint (𝒲 h) (𝒲 h')) ∧
        (⋃ h, 𝒲 h) = Set.univ ∧
        ∀ h h', h ≠ h' → (H.Adj h h' ↔ ∃ x ∈ 𝒲 h, ∃ y ∈ 𝒲 h', G.Adj x y) :=
  Iff.rfl

/-- Every witness set in an `H`-witness structure induces a connected subgraph of `G`. -/
theorem IsWitnessStructure.connected {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) (h : W) :
    (G.induce (𝒲 h)).Connected := h𝒲.1 h

/-- Every witness set in an `H`-witness structure is nonempty. -/
theorem IsWitnessStructure.nonempty {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) (h : W) :
    (𝒲 h).Nonempty :=
  let ⟨x, hx⟩ := (h𝒲.connected h).nonempty
  ⟨x, hx⟩

/-- Distinct indices in `W` have disjoint witness sets. -/
theorem IsWitnessStructure.disjoint {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) {h h' : W}
    (hne : h ≠ h') : Disjoint (𝒲 h) (𝒲 h') := h𝒲.2.1 hne

/-- A vertex of `G` belongs to at most one witness set in `𝒲`. -/
theorem IsWitnessStructure.eq_of_mem {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) {h h' : W}
    {x : V} (hx : x ∈ 𝒲 h) (hx' : x ∈ 𝒲 h') : h = h' := by
  by_contra hne
  exact Set.disjoint_left.mp (h𝒲.disjoint hne) hx hx'

/-- The witness sets of an `H`-witness structure cover `Set.univ`. -/
theorem IsWitnessStructure.iUnion_eq_univ {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) :
    (⋃ h, 𝒲 h) = Set.univ := h𝒲.2.2.1

/-- Every vertex of `G` belongs to some witness set of `𝒲`. -/
theorem IsWitnessStructure.exists_mem {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) (x : V) :
    ∃ h : W, x ∈ 𝒲 h := Set.mem_iUnion.mp (h𝒲.iUnion_eq_univ ▸ Set.mem_univ x)

/-- Every vertex of `G` belongs to a unique witness set of `𝒲`. -/
theorem IsWitnessStructure.existsUnique_mem {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲)
    (x : V) : ∃! h : W, x ∈ 𝒲 h :=
  let ⟨h, hx⟩ := h𝒲.exists_mem x
  ⟨h, hx, fun _ hx' ↦ h𝒲.eq_of_mem hx' hx⟩

/-- Adjacency characterization for distinct indices `h ≠ h'` in an `H`-witness structure. -/
theorem IsWitnessStructure.adj_iff {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) {h h' : W}
    (hne : h ≠ h') : H.Adj h h' ↔ ∃ x ∈ 𝒲 h, ∃ y ∈ 𝒲 h', G.Adj x y := h𝒲.2.2.2 h h' hne

/-- Unconditional adjacency characterization in an `H`-witness structure. -/
theorem IsWitnessStructure.adj_iff' {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) {h h' : W} :
    H.Adj h h' ↔ h ≠ h' ∧ ∃ x ∈ 𝒲 h, ∃ y ∈ 𝒲 h', G.Adj x y := by
  classical
  by_cases hne : h = h'
  · subst hne; simp
  · rw [h𝒲.adj_iff hne, and_iff_right hne]

/-- Every edge `H.Adj h h'` is witnessed by an edge of `G` between `𝒲 h` and `𝒲 h'`. -/
theorem IsWitnessStructure.exists_adj {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) {h h' : W}
    (hadj : H.Adj h h') : ∃ x ∈ 𝒲 h, ∃ y ∈ 𝒲 h', G.Adj x y := (h𝒲.adj_iff hadj.ne).mp hadj

/-- Endpoints of any edge `G.Adj x y` lie in the same or adjacent witness sets. -/
theorem IsWitnessStructure.eq_or_adj_of_adj {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲)
    {h h' : W} {x y : V} (hx : x ∈ 𝒲 h) (hy : y ∈ 𝒲 h') (hxy : G.Adj x y) :
    h = h' ∨ H.Adj h h' := by
  classical
  exact if hne : h = h' then Or.inl hne else Or.inr ((h𝒲.adj_iff hne).mpr ⟨x, hx, y, hy, hxy⟩)

/-- Distinct non-adjacent witness sets have no edges of `G` between them. -/
theorem IsWitnessStructure.not_adj_of_not_adj {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲)
    {h h' : W} (hne : h ≠ h') (hnadj : ¬ H.Adj h h') {x y : V} (hx : x ∈ 𝒲 h) (hy : y ∈ 𝒲 h') :
    ¬ G.Adj x y :=
  fun hxy ↦ hnadj ((h𝒲.adj_iff hne).mpr ⟨x, hx, y, hy, hxy⟩)

/-- Every `H`-witness structure of `G` is a connected branch-set minor model of `H` in `G`. -/
theorem IsWitnessStructure.isMinorModel {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) :
    IsMinorModel H G 𝒲 :=
  (isMinorModel_iff H G 𝒲).mpr
    ⟨h𝒲.nonempty, h𝒲.connected, h𝒲.2.1, fun _ _ hadj ↦ h𝒲.exists_adj hadj⟩

/-- Characterization of witness structures as spanning edge-exact minor models. -/
theorem isWitnessStructure_iff_isMinorModel (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (𝒲 : W → Set V) :
    IsWitnessStructure G H 𝒲 ↔ IsMinorModel H G 𝒲 ∧ minorModelSupp 𝒲 = Set.univ ∧
      ∀ ⦃h h' : W⦄, h ≠ h' → ∀ x ∈ 𝒲 h, ∀ y ∈ 𝒲 h', G.Adj x y → H.Adj h h' := by
  rw [minorModelSupp_def]
  refine ⟨fun h𝒲 ↦ ⟨h𝒲.isMinorModel, h𝒲.iUnion_eq_univ,
    fun h h' hne x hx y hy hxy ↦ (h𝒲.adj_iff hne).mpr ⟨x, hx, y, hy, hxy⟩⟩, ?_⟩
  rintro ⟨hB, huniv, hrefl⟩
  refine ⟨hB.connected, fun _ _ hne ↦ hB.disjoint hne, huniv, fun h h' hne ↦
    ⟨fun hadj ↦ hB.exists_adj hadj, fun ⟨x, hx, y, hy, hxy⟩ ↦ hrefl hne x hx y hy hxy⟩⟩

/-- In any nontrivial connected vertex set `S`, every `x ∈ S` has a neighbor in `S`. -/
theorem exists_adj_mem_of_connected_of_nontrivial {S : Set V} (hS : (G.induce S).Connected) {x : V}
    (hx : x ∈ S) (hnt : S.Nontrivial) : ∃ z ∈ S, G.Adj x z := by
  obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
  obtain ⟨⟨z, hz⟩, hadj⟩ := (hS.preconnected ⟨x, hx⟩ ⟨y, hy⟩).nonempty_neighborSet_left
    fun h ↦ hyx (congrArg Subtype.val h).symm
  exact ⟨z, hz, hadj⟩

/-- Big witness set neighbor property: if `𝒲 h` has more than one vertex, every `x ∈ 𝒲 h` has at
least one neighbor in `𝒲 h`. -/
theorem IsWitnessStructure.exists_adj_mem_of_nontrivial {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) {h : W} {x : V} (hx : x ∈ 𝒲 h) (hnt : (𝒲 h).Nontrivial) :
    ∃ z ∈ 𝒲 h, G.Adj x z :=
  exists_adj_mem_of_connected_of_nontrivial (h𝒲.connected h) hx hnt

/-- If `x ∈ 𝒲 h` has no neighbors inside `𝒲 h`, then `𝒲 h = {x}`. -/
theorem IsWitnessStructure.eq_singleton_of_forall_adj_not_mem {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) {h : W} {x : V} (hx : x ∈ 𝒲 h)
    (hisol : ∀ z ∈ 𝒲 h, ¬ G.Adj x z) : 𝒲 h = {x} := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy.symm ▸ hx⟩
  by_contra hyx
  obtain ⟨z, hz, hxz⟩ := h𝒲.exists_adj_mem_of_nontrivial hx ⟨x, hx, y, hy, Ne.symm hyx⟩
  exact hisol z hz hxz

/-- Any witness set `𝒲 h` containing no internal edges of `G` is a singleton. -/
theorem IsWitnessStructure.exists_eq_singleton_of_forall_not_adj {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) {h : W} (hind : ∀ x ∈ 𝒲 h, ∀ y ∈ 𝒲 h, ¬ G.Adj x y) :
    ∃ x : V, 𝒲 h = {x} :=
  let ⟨x, hx⟩ := h𝒲.nonempty h
  ⟨x, h𝒲.eq_singleton_of_forall_adj_not_mem hx (hind x hx)⟩

/-- Partition-cut lemma for preconnected induced subgraphs: if `C ⊆ X ∪ Y` induces a preconnected
subgraph of `G` and `C ∩ X`, `C ∩ Y` are disjoint and nonempty, some edge joins them. -/
theorem exists_adj_of_preconnected_of_subset_union {C X Y : Set V} (hC : (G.induce C).Preconnected)
    (hsub : C ⊆ X ∪ Y) (hdisj : Disjoint (C ∩ X) (C ∩ Y))
    (hX : (C ∩ X).Nonempty) (hY : (C ∩ Y).Nonempty) :
    ∃ x ∈ C ∩ X, ∃ y ∈ C ∩ Y, G.Adj x y := by
  rcases hX with ⟨x₀, hx₀C, hx₀X⟩
  rcases hY with ⟨y₀, hy₀C, hy₀Y⟩
  obtain ⟨p⟩ := hC ⟨x₀, hx₀C⟩ ⟨y₀, hy₀C⟩
  have hwalk : ∀ {a b : C}, (G.induce C).Walk a b → a.val ∈ X → b.val ∈ Y →
      ∃ x ∈ C ∩ X, ∃ y ∈ C ∩ Y, G.Adj x y := by
    intro a b q
    induction q with
    | @nil u =>
      exact fun huX huY ↦
        False.elim (Set.disjoint_left.mp hdisj ⟨u.property, huX⟩ ⟨u.property, huY⟩)
    | @cons u v _ huv _ ih =>
      intro huX hwY
      classical
      exact if hvY : v.val ∈ Y then ⟨u.val, ⟨u.property, huX⟩, v.val, ⟨v.property, hvY⟩, huv⟩
        else ih ((hsub v.property).resolve_right hvY) hwY
  exact hwalk p hx₀X hy₀Y

/-- Partition-cut lemma for connected sets: any partition of a connected vertex set `X ∪ Y` into
two nonempty disjoint parts `X` and `Y` has an edge of `G` between `X` and `Y`. -/
theorem exists_adj_of_connected_of_partition {X Y : Set V} (hXY : (G.induce (X ∪ Y)).Connected)
    (hdisj : Disjoint X Y) (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
  obtain ⟨x, ⟨_, hx⟩, y, ⟨_, hy⟩, hxy⟩ :=
    exists_adj_of_preconnected_of_subset_union hXY.preconnected subset_rfl
      (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
      (let ⟨x, hx⟩ := hX; ⟨x, Or.inl hx, hx⟩) (let ⟨y, hy⟩ := hY; ⟨y, Or.inr hy, hy⟩)
  exact ⟨x, hx, y, hy, hxy⟩

/-- Connected-subset witness-cut lemma across disjoint witness-index sets `I` and `J`. -/
theorem IsWitnessStructure.exists_adj_of_preconnected_subset_biUnion {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) {C : Set V} {I J : Set W} (hC : (G.induce C).Preconnected)
    (hsub : C ⊆ ⋃ k ∈ I ∪ J, 𝒲 k) (hdisj : Disjoint I J)
    (hI : (C ∩ ⋃ i ∈ I, 𝒲 i).Nonempty) (hJ : (C ∩ ⋃ j ∈ J, 𝒲 j).Nonempty) :
    ∃ i ∈ I, ∃ j ∈ J, H.Adj i j := by
  have hsub' : C ⊆ (⋃ i ∈ I, 𝒲 i) ∪ (⋃ j ∈ J, 𝒲 j) := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hsub hx) with ⟨k, hk | hk, hxk⟩
    · exact Or.inl (Set.mem_biUnion hk hxk)
    · exact Or.inr (Set.mem_biUnion hk hxk)
  have hdisjW : Disjoint (⋃ i ∈ I, 𝒲 i) (⋃ j ∈ J, 𝒲 j) := by
    rw [Set.disjoint_left]
    intro x hxI hxJ
    rcases Set.mem_iUnion₂.mp hxI with ⟨i, hi, hxi⟩
    rcases Set.mem_iUnion₂.mp hxJ with ⟨j, hj, hxj⟩
    exact Set.disjoint_left.mp hdisj hi (h𝒲.eq_of_mem hxi hxj ▸ hj)
  obtain ⟨x, ⟨_, hxI⟩, y, ⟨_, hyJ⟩, hxy⟩ :=
    exists_adj_of_preconnected_of_subset_union hC hsub'
      (hdisjW.mono Set.inter_subset_right Set.inter_subset_right) hI hJ
  rcases Set.mem_iUnion₂.mp hxI with ⟨i, hi, hxi⟩
  rcases Set.mem_iUnion₂.mp hyJ with ⟨j, hj, hyj⟩
  have hne : i ≠ j := fun heq ↦ Set.disjoint_left.mp hdisj hi (heq ▸ hj)
  exact ⟨i, hi, j, hj, (h𝒲.adj_iff hne).mpr ⟨x, hxi, y, hyj, hxy⟩⟩

/-- Dominating-subset forced-adjacency lemma: if `S ⊆ ⋃ i ∈ I, 𝒲 i` dominates `G`, then every
`h' ∉ I` is adjacent in `H` to some `i ∈ I`. -/
theorem IsWitnessStructure.exists_adj_of_dominating_subset_biUnion {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) {S : Set V} {I : Set W} (hS : S ⊆ ⋃ i ∈ I, 𝒲 i)
    (hdom : ∀ v : V, v ∉ S → ∃ s ∈ S, G.Adj v s) {h' : W} (hh' : h' ∉ I) :
    ∃ i ∈ I, H.Adj i h' := by
  obtain ⟨y, hy⟩ := h𝒲.nonempty h'
  have hy_not_S : y ∉ S := fun hyS ↦ by
    rcases Set.mem_iUnion₂.mp (hS hyS) with ⟨i, hi, hyi⟩
    exact hh' (h𝒲.eq_of_mem hy hyi ▸ hi)
  obtain ⟨x, hxS, hyx⟩ := hdom y hy_not_S
  rcases Set.mem_iUnion₂.mp (hS hxS) with ⟨i, hi, hxi⟩
  have hne : i ≠ h' := fun heq ↦ hh' (heq ▸ hi)
  exact ⟨i, hi, (h𝒲.adj_iff hne).mpr ⟨x, hxi, y, hy, hyx.symm⟩⟩

/-- Single-witness-set dominance helper: if `S ⊆ 𝒲 h` dominates `G`, then `H.Adj h h'` for all
`h' ≠ h`. -/
theorem IsWitnessStructure.adj_of_dominating_subset {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) {S : Set V} {h : W} (hS : S ⊆ 𝒲 h)
    (hdom : ∀ v : V, v ∉ S → ∃ s ∈ S, G.Adj v s) {h' : W} (hne : h' ≠ h) : H.Adj h h' := by
  have hS' : S ⊆ ⋃ i ∈ ({h} : Set W), 𝒲 i := by simpa using hS
  obtain ⟨i, hi, hadj⟩ := h𝒲.exists_adj_of_dominating_subset_biUnion hS' hdom
    (Set.mem_singleton_iff.not.mpr hne)
  rwa [Set.mem_singleton_iff.mp hi] at hadj

/-- Removing a pendant vertex `d` whose unique neighbor in a connected set `S` is `u ∈ S \ {d}`
leaves `S \ {d}` connected. -/
private lemma connected_diff_singleton_of_unique_adj {S : Set V} (hS : (G.induce S).Connected)
    {d u : V} (hu : u ∈ S) (hdu : u ≠ d) (huniq : ∀ z ∈ S, G.Adj d z → z = u) :
    (G.induce (S \ {d})).Connected := by
  rw [connected_iff]
  refine ⟨fun ⟨a, haS, had⟩ ⟨b, hbS, hbd⟩ ↦ ?_, ⟨⟨u, hu, hdu⟩⟩⟩
  obtain ⟨p⟩ := hS.preconnected ⟨a, haS⟩ ⟨b, hbS⟩
  have hwalk : ∀ (n : ℕ) {x y : S} (q : (G.induce S).Walk x y), q.length ≤ n →
      ∀ (hx : x.val ≠ d) (hy : y.val ≠ d),
        (G.induce (S \ {d})).Reachable ⟨x.val, x.property, hx⟩ ⟨y.val, y.property, hy⟩ := by
    intro n
    induction n with
    | zero =>
      intro x y q hlen hx hy
      cases q with
      | nil => exact .refl _
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro x y q hlen hx hy
      cases q with
      | nil => exact .refl _
      | @cons x z y hxz q' =>
        classical
        by_cases hzd : z.val = d
        · cases q' with
          | nil => exact (hy hzd).elim
          | @cons _ w y hzw q'' =>
            have hxu : x.val = u := huniq x.val x.property (hzd ▸ hxz.symm)
            have hwu : w.val = u := huniq w.val w.property (hzd ▸ hzw)
            have hxw : x = w := Subtype.ext (hxu.trans hwu.symm)
            have hlen'' : q''.length ≤ n := by
              simp only [Walk.length_cons] at hlen; omega
            have hwne : w.val ≠ d := hwu ▸ hdu
            simpa [hxw] using ih q'' hlen'' hwne hy
        · have hadj' :
              (G.induce (S \ {d})).Adj ⟨x.val, x.property, hx⟩ ⟨z.val, z.property, hzd⟩ := hxz
          have hlen' : q'.length ≤ n := by
            simp only [Walk.length_cons] at hlen; omega
          exact hadj'.reachable.trans (ih q' hlen' hzd hy)
  exact hwalk p.length p le_rfl had hbd

/-- Degree-two witness-set rerouting: if `d ∈ 𝒲 h₁` has neighborhood `{a, b}` with `a ∈ 𝒲 h₀` and
`b ∈ 𝒲 h₁` for distinct `h₀ ≠ h₁`, then moving `d` from `𝒲 h₁` into `𝒲 h₀` yields another
`H`-witness structure of `G`. -/
theorem IsWitnessStructure.reroute_degree_two [DecidableEq W] {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) {h₀ h₁ : W} {d a b : V} (hne : h₀ ≠ h₁)
    (hd : d ∈ 𝒲 h₁) (ha : a ∈ 𝒲 h₀) (hb : b ∈ 𝒲 h₁) (hda : G.Adj d a) (hdb : G.Adj d b)
    (hnb : ∀ z : V, G.Adj d z → z = a ∨ z = b) :
    IsWitnessStructure G H
      (fun h ↦ if h = h₀ then insert d (𝒲 h₀) else if h = h₁ then 𝒲 h₁ \ {d} else 𝒲 h) := by
  let 𝒲' : W → Set V :=
    fun h ↦ if h = h₀ then insert d (𝒲 h₀) else if h = h₁ then 𝒲 h₁ \ {d} else 𝒲 h
  change IsWitnessStructure G H 𝒲'
  have hbd : b ≠ d := hdb.ne.symm
  have hd_not_h₀ : d ∉ 𝒲 h₀ := fun hd₀ ↦ hne (h𝒲.eq_of_mem hd₀ hd)
  have h₀_eq : 𝒲' h₀ = insert d (𝒲 h₀) := by simp [𝒲']
  have h₁_eq : 𝒲' h₁ = 𝒲 h₁ \ {d} := by simp [𝒲', hne.symm]
  have hother : ∀ {h : W}, h ≠ h₀ → h ≠ h₁ → 𝒲' h = 𝒲 h := fun hh₀ hh₁ ↦ by simp [𝒲', hh₀, hh₁]
  refine ⟨fun h ↦ ?_, fun i j hij ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · by_cases hh₀ : h = h₀
    · rw [hh₀, h₀_eq, connected_iff]
      refine ⟨fun u v ↦ ?_, ⟨⟨a, Or.inr ha⟩⟩⟩
      have hto_a : ∀ w : ↥(insert d (𝒲 h₀)),
          (G.induce (insert d (𝒲 h₀))).Reachable w ⟨a, Or.inr ha⟩ := by
        rintro ⟨w, rfl | hw⟩
        · exact Adj.reachable hda
        · let emb : G.induce (𝒲 h₀) →g G.induce (insert d (𝒲 h₀)) :=
            { toFun := fun z ↦ ⟨z.val, Or.inr z.property⟩, map_rel' := id }
          exact ((h𝒲.connected h₀).preconnected ⟨w, hw⟩ ⟨a, ha⟩).map emb
      exact (hto_a u).trans (hto_a v).symm
    · by_cases hh₁ : h = h₁
      · rw [hh₁, h₁_eq]
        refine connected_diff_singleton_of_unique_adj (h𝒲.connected h₁) hb hbd fun z hz hdz ↦ ?_
        exact (hnb z hdz).resolve_left fun hza ↦ hne (h𝒲.eq_of_mem (hza ▸ ha) hz)
      · rw [hother hh₀ hh₁]; exact h𝒲.connected h
  · dsimp only
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hmem : ∀ k, x ∈ 𝒲' k → (k = h₀ ∧ x = d) ∨ (x ∈ 𝒲 k ∧ ¬(k = h₁ ∧ x = d)) := by
      intro k hxk
      by_cases hk₀ : k = h₀
      · subst hk₀; rw [h₀_eq] at hxk
        rcases hxk with rfl | hx₀
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hx₀, fun ⟨heq, _⟩ ↦ hne heq⟩
      · by_cases hk₁ : k = h₁
        · subst hk₁; rw [h₁_eq] at hxk
          exact Or.inr ⟨hxk.1, fun ⟨_, hxd⟩ ↦ hxk.2 hxd⟩
        · rw [hother hk₀ hk₁] at hxk
          exact Or.inr ⟨hxk, fun ⟨heq, _⟩ ↦ hk₁ heq⟩
    rcases hmem i hxi with ⟨rfl, rfl⟩ | ⟨hiW, hni⟩ <;>
      rcases hmem j hxj with ⟨rfl, hxd⟩ | ⟨hjW, hnj⟩
    · exact hij rfl
    · exact hnj ⟨h𝒲.eq_of_mem hjW hd, rfl⟩
    · exact hni ⟨h𝒲.eq_of_mem (hxd ▸ hiW) hd, hxd⟩
    · exact hij (h𝒲.eq_of_mem hiW hjW)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    classical
    by_cases hxd : x = d
    · exact ⟨h₀, h₀_eq ▸ Or.inl hxd⟩
    · obtain ⟨k, hxk⟩ := h𝒲.exists_mem x
      refine ⟨k, ?_⟩
      by_cases hk₀ : k = h₀
      · rw [hk₀, h₀_eq]; exact Or.inr (hk₀ ▸ hxk)
      · by_cases hk₁ : k = h₁
        · rw [hk₁, h₁_eq]; exact ⟨hk₁ ▸ hxk, hxd⟩
        · rwa [hother hk₀ hk₁]
  · have hpair : ∀ {p q : W}, p ≠ q → p = h₀ → q = h₁ →
        (H.Adj p q ↔ ∃ x ∈ 𝒲' p, ∃ y ∈ 𝒲' q, G.Adj x y) := by
      rintro _ _ _ rfl rfl
      rw [h₀_eq, h₁_eq]
      exact ⟨fun _ ↦ ⟨d, Or.inl rfl, b, ⟨hb, hbd⟩, hdb⟩,
        fun _ ↦ (h𝒲.adj_iff hne).mpr ⟨a, ha, d, hd, hda.symm⟩⟩
    have hnot_out : ∀ {k : W}, k ≠ h₀ → k ≠ h₁ → ∀ y ∈ 𝒲 k, ¬ G.Adj d y := by
      intro k hk₀ hk₁ y hy hdy
      rcases hnb y hdy with rfl | rfl
      · exact hk₀ (h𝒲.eq_of_mem hy ha)
      · exact hk₁ (h𝒲.eq_of_mem hy hb)
    by_cases hi₀ : i = h₀
    · by_cases hj₁ : j = h₁
      · exact hpair hij hi₀ hj₁
      · have hj₀ : j ≠ h₀ := hi₀ ▸ hij.symm
        rw [hi₀, h₀_eq, hother hj₀ hj₁, h𝒲.adj_iff hj₀.symm]
        exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, Or.inr hx, y, hy, hxy⟩,
          fun ⟨x, hx, y, hy, hxy⟩ ↦ hx.elim
            (fun hxd ↦ (hnot_out hj₀ hj₁ y hy (hxd ▸ hxy)).elim)
            (fun hx₀ ↦ ⟨x, hx₀, y, hy, hxy⟩)⟩
    · by_cases hj₀ : j = h₀
      · by_cases hi₁ : i = h₁
        · rw [H.adj_comm, hpair hij.symm hj₀ hi₁]
          exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, hxy.symm⟩,
            fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, hxy.symm⟩⟩
        · rw [hj₀, h₀_eq, hother hi₀ hi₁, h𝒲.adj_iff hi₀]
          exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y, Or.inr hy, hxy⟩,
            fun ⟨x, hx, y, hy, hxy⟩ ↦ hy.elim
              (fun hyd ↦ (hnot_out hi₀ hi₁ x hx (hyd ▸ hxy.symm)).elim)
              (fun hy₀ ↦ ⟨x, hx, y, hy₀, hxy⟩)⟩
      · by_cases hi₁ : i = h₁
        · have hj₁ : j ≠ h₁ := hi₁ ▸ hij.symm
          rw [hi₁, h₁_eq, hother hj₀ hj₁, h𝒲.adj_iff hj₁.symm]
          refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, ⟨hx, fun hxd ↦ ?_⟩, y, hy, hxy⟩,
            fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx.1, y, hy, hxy⟩⟩
          exact hnot_out hj₀ hj₁ y hy (hxd ▸ hxy)
        · by_cases hj₁ : j = h₁
          · rw [hj₁, h₁_eq, hother hi₀ hi₁, h𝒲.adj_iff hi₁]
            refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y, ⟨hy, fun hyd ↦ ?_⟩, hxy⟩,
              fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y, hy.1, hxy⟩⟩
            exact hnot_out hi₀ hi₁ x hx (hyd ▸ hxy.symm)
          · rw [hother hi₀ hi₁, hother hj₀ hj₁]
            exact h𝒲.adj_iff hij

/-- Exact witness-excess identity on finite graphs: for any `H`-witness structure `𝒲` of `G`,
`(∑ h : W, ((𝒲 h).ncard - 1)) + Fintype.card W = Nat.card V`. -/
theorem IsWitnessStructure.sum_ncard_sub_one_add_card [Finite V] [Fintype W] {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) :
    (∑ h : W, ((𝒲 h).ncard - 1)) + Fintype.card W = Nat.card V := by
  classical
  cases nonempty_fintype V
  have huniv : Finset.univ.biUnion (fun h : W ↦ (𝒲 h).toFinset) = Finset.univ := by
    ext x; simp [h𝒲.exists_mem x]
  have hdisj : (↑(Finset.univ : Finset W) : Set W).PairwiseDisjoint
      (fun h ↦ (𝒲 h).toFinset) :=
    fun _ _ _ _ hne ↦ Set.disjoint_toFinset.mpr (h𝒲.disjoint hne)
  have hpart : ∑ h : W, (𝒲 h).ncard = Fintype.card V := by
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_biUnion hdisj, Finset.card_univ] at hcard
    simpa [Set.ncard_eq_toFinset_card'] using hcard
  have hpos : ∀ h : W, 1 ≤ (𝒲 h).ncard := fun h ↦
    (Set.ncard_pos (Set.toFinite (𝒲 h))).mpr (h𝒲.nonempty h)
  rw [Nat.card_eq_fintype_card, ← hpart]
  calc (∑ h : W, ((𝒲 h).ncard - 1)) + Fintype.card W
      = (∑ h : W, ((𝒲 h).ncard - 1)) + ∑ _h : W, 1 := by simp
    _ = ∑ h : W, (((𝒲 h).ncard - 1) + 1) := Finset.sum_add_distrib.symm
    _ = ∑ h : W, (𝒲 h).ncard := Finset.sum_congr rfl fun h _ ↦ Nat.sub_add_cancel (hpos h)

/-- `h ↦ ψ ⁻¹' {h}` is an `H`-witness structure of `G` iff `ψ` contracts `G` onto `H`. -/
theorem isWitnessStructure_preimage_iff (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (ψ : V → W) :
    IsWitnessStructure G H (fun h ↦ ψ ⁻¹' {h}) ↔ IsContractionMap G H ψ := by
  rw [isWitnessStructure_iff, isContractionMap_iff_forall_ne]
  refine ⟨fun ⟨hconn, _, _, hadj⟩ ↦
    ⟨fun h ↦ let ⟨x, hx⟩ := (hconn h).nonempty; ⟨x, hx⟩, hconn, hadj⟩,
    fun ⟨_, hconn, hadj⟩ ↦ ⟨hconn, fun h h' hne ↦ ?_, ?_, hadj⟩⟩
  · dsimp only
    rw [Set.disjoint_left]
    exact fun _ hx hx' ↦ hne ((hx : ψ _ = h).symm.trans hx')
  · ext x; simp

/-- Every contraction map `ψ` induces the `H`-witness structure `h ↦ ψ ⁻¹' {h}` on `G`. -/
theorem IsContractionMap.isWitnessStructure_preimage {ψ : V → W} (hψ : IsContractionMap G H ψ) :
    IsWitnessStructure G H (fun h ↦ ψ ⁻¹' {h}) :=
  (isWitnessStructure_preimage_iff G H ψ).mpr hψ

/-- Canonical surjective contraction map `V → W` reconstructed from an `H`-witness structure `𝒲`. -/
noncomputable def IsWitnessStructure.contractionMap {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) (x : V) : W :=
  (h𝒲.exists_mem x).choose

/-- Every vertex `x : V` belongs to `𝒲 (h𝒲.contractionMap x)`. -/
theorem IsWitnessStructure.mem_contractionMap {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲)
    (x : V) : x ∈ 𝒲 (h𝒲.contractionMap x) :=
  (h𝒲.exists_mem x).choose_spec

/-- Uniqueness characterization of `PaperLib.SimpleGraph.IsWitnessStructure.contractionMap`. -/
@[simp]
theorem IsWitnessStructure.contractionMap_eq_iff {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲)
    {x : V} {h : W} : h𝒲.contractionMap x = h ↔ x ∈ 𝒲 h :=
  ⟨fun heq ↦ heq ▸ h𝒲.mem_contractionMap x, fun hx ↦ h𝒲.eq_of_mem (h𝒲.mem_contractionMap x) hx⟩

/-- Fiber identity for `PaperLib.SimpleGraph.IsWitnessStructure.contractionMap`. -/
@[simp]
theorem IsWitnessStructure.preimage_contractionMap {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) (h : W) : h𝒲.contractionMap ⁻¹' {h} = 𝒲 h := by
  ext x; simp

/-- The map `h𝒲.contractionMap` reconstructed from any `H`-witness structure `𝒲` is a contraction
map from `G` onto `H`. -/
theorem IsWitnessStructure.isContractionMap {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) :
    IsContractionMap G H h𝒲.contractionMap := by
  rw [← isWitnessStructure_preimage_iff]; simpa using h𝒲

/-- Composition of contraction maps. -/
theorem IsContractionMap.comp {F : _root_.SimpleGraph U} {ψ : V → W} {φ : W → U}
    (hψ : IsContractionMap G H ψ) (hφ : IsContractionMap H F φ) :
    IsContractionMap G F (φ ∘ ψ) := by
  rw [isContractionMap_iff_forall_ne]
  refine ⟨hφ.surjective.comp hψ.surjective, fun u ↦ ?_, fun u₁ u₂ hne ↦ ?_⟩
  · have hpre : (φ ∘ ψ) ⁻¹' {u} = ⋃ h ∈ φ ⁻¹' {u}, ψ ⁻¹' {h} := by
      ext x
      exact ⟨fun hx ↦ Set.mem_biUnion hx rfl,
        fun hx ↦ let ⟨_, hh, hψx⟩ := Set.mem_iUnion₂.mp hx; (congrArg φ hψx).trans hh⟩
    rw [hpre]
    exact hψ.isWitnessStructure_preimage.isMinorModel.connected_biUnion (hφ.connected_preimage u)
  · rw [hφ.adj_iff_of_ne hne]
    refine ⟨fun ⟨h₁, hh₁, h₂, hh₂, hadjH⟩ ↦ ?_, fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := (hψ.adj_iff_of_ne hadjH.ne).mp hadjH
      exact ⟨x, (congrArg φ hx).trans hh₁, y, (congrArg φ hy).trans hh₂, hxy⟩
    · have hne_ψ : ψ x ≠ ψ y := fun heq ↦
        hne ((hx : φ (ψ x) = u₁).symm.trans ((congrArg φ heq).trans hy))
      exact ⟨ψ x, hx, ψ y, hy, hψ.adj_of_adj hxy hne_ψ⟩

/-- Composition of witness structures: `u ↦ ⋃ h ∈ 𝒰 u, 𝒲 h`. -/
theorem IsWitnessStructure.comp {F : _root_.SimpleGraph U} {𝒲 : W → Set V} {𝒰 : U → Set W}
    (h𝒲 : IsWitnessStructure G H 𝒲) (h𝒰 : IsWitnessStructure H F 𝒰) :
    IsWitnessStructure G F (fun u ↦ ⋃ h ∈ 𝒰 u, 𝒲 h) := by
  have hcomp := (h𝒲.isContractionMap.comp h𝒰.isContractionMap).isWitnessStructure_preimage
  have heq : (fun u ↦ (h𝒰.contractionMap ∘ h𝒲.contractionMap) ⁻¹' {u}) =
      fun u ↦ ⋃ h ∈ 𝒰 u, 𝒲 h := by
    funext u; ext x
    change h𝒰.contractionMap (h𝒲.contractionMap x) = u ↔ x ∈ ⋃ h ∈ 𝒰 u, 𝒲 h
    rw [h𝒰.contractionMap_eq_iff, Set.mem_iUnion₂]
    exact ⟨fun hx ↦ ⟨h𝒲.contractionMap x, hx, h𝒲.mem_contractionMap x⟩,
      fun ⟨h, hh, hx⟩ ↦ (h𝒲.contractionMap_eq_iff.mpr hx).symm ▸ hh⟩
  exact heq ▸ hcomp

/-- Transporting an `H`-witness structure along a target isomorphism `e : H ≃g F`. -/
theorem IsWitnessStructure.of_iso_right {F : _root_.SimpleGraph U} {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) (e : H ≃g F) :
    IsWitnessStructure G F (fun u ↦ 𝒲 (e.symm u)) := by
  have hcomp := (h𝒲.isContractionMap.comp (isContractionMap_of_iso e)).isWitnessStructure_preimage
  have heq : (fun u ↦ (e ∘ h𝒲.contractionMap) ⁻¹' {u}) = fun u ↦ 𝒲 (e.symm u) := by
    funext u; ext x
    change e (h𝒲.contractionMap x) = u ↔ x ∈ 𝒲 (e.symm u)
    rw [← h𝒲.contractionMap_eq_iff]
    exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
  exact heq ▸ hcomp

end WitnessStructure

/-! ### 3. Graph Contractibility, Quotient Characterization, and Preorder Structure -/

section ContractibleTo

variable {V W U : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}

/-- A simple graph `G` is *contractible to* `H` if there exists a surjective contraction map
`ψ : V → W` from `G` onto `H`. -/
@[expose] def IsContractibleTo (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) : Prop :=
  ∃ ψ : V → W, IsContractionMap G H ψ

/-- Contraction-map characterization of `PaperLib.SimpleGraph.IsContractibleTo`. -/
theorem isContractibleTo_iff (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    IsContractibleTo G H ↔ ∃ ψ : V → W, IsContractionMap G H ψ :=
  Iff.rfl

/-- Witness-structure characterization of graph contractibility. -/
theorem isContractibleTo_iff_exists_isWitnessStructure :
    IsContractibleTo G H ↔ ∃ 𝒲 : W → Set V, IsWitnessStructure G H 𝒲 :=
  ⟨fun ⟨_, hψ⟩ ↦ ⟨_, hψ.isWitnessStructure_preimage⟩, fun ⟨_, h𝒲⟩ ↦ ⟨_, h𝒲.isContractionMap⟩⟩

/-- Connected-setoid quotient characterization of graph contractibility up to isomorphism. -/
theorem isContractibleTo_iff_exists_isConnectedSetoid_quotientIso :
    IsContractibleTo G H ↔
      ∃ s : Setoid V, G.IsConnectedSetoid s ∧ Nonempty (G.quotientGraph s ≃g H) :=
  ⟨fun ⟨ψ, hψ⟩ ↦ ⟨Setoid.ker ψ, hψ.isConnectedSetoid_ker, ⟨hψ.quotientKerIso⟩⟩,
   fun ⟨_, hs, ⟨e⟩⟩ ↦ ⟨_, (isContractionMap_quotientMk hs).comp (isContractionMap_of_iso e)⟩⟩

/-- Reflexivity of graph contractibility. -/
@[refl]
theorem IsContractibleTo.refl (G : _root_.SimpleGraph V) : IsContractibleTo G G :=
  ⟨_root_.id, IsContractionMap.id G⟩

/-- Every graph isomorphism `G ≃g H` exhibits `G` as contractible to `H`. -/
theorem isContractibleTo_of_iso (e : G ≃g H) : IsContractibleTo G H :=
  ⟨e, isContractionMap_of_iso e⟩

/-- Transitivity of graph contractibility via composition of contraction maps. -/
@[trans]
theorem IsContractibleTo.trans {F : _root_.SimpleGraph U} (hGH : IsContractibleTo G H)
    (hHF : IsContractibleTo H F) : IsContractibleTo G F :=
  let ⟨ψ, hψ⟩ := hGH
  let ⟨φ, hφ⟩ := hHF
  ⟨φ ∘ ψ, hψ.comp hφ⟩

/-- Left transport of graph contractibility along `G' ≃g G`. -/
theorem IsContractibleTo.of_iso_left {G' : _root_.SimpleGraph U} (e : G' ≃g G)
    (h : IsContractibleTo G H) : IsContractibleTo G' H :=
  (isContractibleTo_of_iso e).trans h

/-- Right transport of graph contractibility along `H ≃g H'`. -/
theorem IsContractibleTo.of_iso_right {H' : _root_.SimpleGraph U} (h : IsContractibleTo G H)
    (e : H ≃g H') : IsContractibleTo G H' :=
  h.trans (isContractibleTo_of_iso e)

/-- Left isomorphism invariance of `PaperLib.SimpleGraph.IsContractibleTo`. -/
theorem isContractibleTo_congr_left {G₂ : _root_.SimpleGraph U} (e : G ≃g G₂) :
    IsContractibleTo G H ↔ IsContractibleTo G₂ H :=
  ⟨fun h ↦ h.of_iso_left e.symm, fun h ↦ h.of_iso_left e⟩

/-- Right isomorphism invariance of `PaperLib.SimpleGraph.IsContractibleTo`. -/
theorem isContractibleTo_congr_right {H₂ : _root_.SimpleGraph U} (e : H ≃g H₂) :
    IsContractibleTo G H ↔ IsContractibleTo G H₂ :=
  ⟨fun h ↦ h.of_iso_right e, fun h ↦ h.of_iso_right e.symm⟩

/-- Simultaneous bilateral isomorphism invariance of `PaperLib.SimpleGraph.IsContractibleTo`. -/
theorem isContractibleTo_congr {V₂ W₂ : Type*} {G₂ : _root_.SimpleGraph V₂}
    {H₂ : _root_.SimpleGraph W₂} (eG : G ≃g G₂) (eH : H ≃g H₂) :
    IsContractibleTo G H ↔ IsContractibleTo G₂ H₂ :=
  (isContractibleTo_congr_left eG).trans (isContractibleTo_congr_right eH)

/-- Every quotient of `G` by a `G`-connected equivalence relation is a contraction of `G`. -/
theorem isContractibleTo_quotientGraph {s : Setoid V} (hs : G.IsConnectedSetoid s) :
    IsContractibleTo G (G.quotientGraph s) :=
  ⟨Quotient.mk s, isContractionMap_quotientMk hs⟩

/-- For every edge `G.Adj u v`, `G` is contractible to `G.contractEdge s(u, v)`. -/
theorem isContractibleTo_contractEdge {u v : V} (hadj : G.Adj u v) :
    IsContractibleTo G (G.contractEdge s(u, v)) :=
  ⟨contractProj s(u, v), isContractionMap_contractProj hadj⟩

/-- For every edge `e ∈ G.edgeSet`, `G` is contractible to `G.contractEdge e`. -/
theorem isContractibleTo_contractEdge_of_mem_edgeSet {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsContractibleTo G (G.contractEdge e) :=
  ⟨contractProj e, isContractionMap_contractProj_of_mem_edgeSet he⟩

end ContractibleTo

/-! ### 4. Stepwise Edge Contractions on Finite Graphs -/

section StepContractible

private lemma mem_witness_of_contractProj_eq {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) {h₀ h : W}
    {u v x x' : V} (hu : u ∈ 𝒲 h₀) (hv : v ∈ 𝒲 h₀) (hx' : x' ∈ 𝒲 h)
    (heq : contractProj s(u, v) x = contractProj s(u, v) x') : x ∈ 𝒲 h := by
  rcases contractProj_eq_iff.mp heq with rfl | hpair
  · exact hx'
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h𝒲.eq_of_mem hv hx' ▸ hu
    · exact h𝒲.eq_of_mem hu hx' ▸ hv

/-- Contracting a pair `s(u, v)` whose endpoints lie in the same witness set `𝒲 h₀` pushes `𝒲`
forward along `contractProj s(u, v)` to an `H`-witness structure of `G.contractEdge s(u, v)`. -/
theorem IsWitnessStructure.image_contractProj {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) {h₀ : W}
    {u v : V} (hu : u ∈ 𝒲 h₀) (hv : v ∈ 𝒲 h₀) :
    IsWitnessStructure (G.contractEdge s(u, v)) H (fun h ↦ contractProj s(u, v) '' 𝒲 h) := by
  let π := contractProj s(u, v)
  refine ⟨fun h ↦ ?_, fun h₁ h₂ hne ↦ ?_, ?_, fun h₁ h₂ hne ↦ ?_⟩
  · rw [connected_iff]
    obtain ⟨z₀, hz₀⟩ := h𝒲.nonempty h
    refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ?_, ⟨⟨π z₀, ⟨z₀, hz₀, rfl⟩⟩⟩⟩
    rcases hc₁ with ⟨x, hx, rfl⟩
    rcases hc₂ with ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := (h𝒲.connected h).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have hreach : ∀ {a b : 𝒲 h}, (G.induce (𝒲 h)).Walk a b →
        ((G.contractEdge s(u, v)).induce (π '' 𝒲 h)).Reachable
          ⟨π a.val, ⟨a.val, a.property, rfl⟩⟩ ⟨π b.val, ⟨b.val, b.property, rfl⟩⟩ := by
      intro a b q
      induction q with
      | nil => exact .refl _
      | @cons a₁ a₂ _ ha _ ih =>
        classical
        by_cases heq : π a₁.val = π a₂.val
        · exact (Subtype.ext heq :
            (⟨π a₁.val, ⟨a₁.val, a₁.property, rfl⟩⟩ : ↥(π '' 𝒲 h)) =
              ⟨π a₂.val, ⟨a₂.val, a₂.property, rfl⟩⟩) ▸ ih
        · have hadj_ind :
              ((G.contractEdge s(u, v)).induce (π '' 𝒲 h)).Adj
                ⟨π a₁.val, ⟨a₁.val, a₁.property, rfl⟩⟩
                ⟨π a₂.val, ⟨a₂.val, a₂.property, rfl⟩⟩ :=
            contractEdge_adj_iff.mpr ⟨heq, a₁.val, a₂.val, ha, rfl, rfl⟩
          exact hadj_ind.reachable.trans ih
    exact hreach p
  · dsimp only
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    exact hne (h𝒲.eq_of_mem hx₁ (mem_witness_of_contractProj_eq h𝒲 hu hv hx₂ heq.symm))
  · ext c
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨h, hx⟩ := h𝒲.exists_mem x
    exact ⟨h, x, hx, rfl⟩
  · refine ⟨fun hadj ↦ ?_, fun ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, hadj⟩ ↦ ?_⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := h𝒲.exists_adj hadj
      exact ⟨π x, ⟨x, hx, rfl⟩, π y, ⟨y, hy, rfl⟩, contractEdge_adj_iff.mpr
        ⟨fun heq ↦ hne (h𝒲.eq_of_mem hx (mem_witness_of_contractProj_eq h𝒲 hu hv hy heq)),
         x, y, hxy, rfl, rfl⟩⟩
    · obtain ⟨_, x, y, hxy, hx, hy⟩ := contractEdge_adj_iff.mp hadj
      exact (h𝒲.adj_iff hne).mpr ⟨x, mem_witness_of_contractProj_eq h𝒲 hu hv hx₁ hx,
        y, mem_witness_of_contractProj_eq h𝒲 hu hv hx₂ hy, hxy⟩

/-- Stepwise graph contractibility: the smallest reflexive and transitive relation across simple
graphs in `Type u` containing all graph isomorphisms and all proper single-edge contractions. -/
inductive IsStepContractible :
    ∀ {V : Type u} {W : Type u}, _root_.SimpleGraph V → _root_.SimpleGraph W → Prop
  /-- Every graph isomorphism yields a stepwise contraction. -/
  | of_iso {V W : Type u} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) :
      IsStepContractible G H
  /-- Contracting any single edge yields a stepwise contraction. -/
  | contract {V : Type u} {G : _root_.SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
      IsStepContractible G (G.contractEdge e)
  /-- Reflexivity of stepwise contractibility. -/
  | refl {V : Type u} (G : _root_.SimpleGraph V) : IsStepContractible G G
  /-- Transitivity of stepwise contractibility. -/
  | trans {V W U : Type u} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
      {F : _root_.SimpleGraph U} :
      IsStepContractible G H → IsStepContractible H F → IsStepContractible G F

/-- Every stepwise contraction implies surjective contractibility. -/
theorem IsStepContractible.isContractibleTo {V W : Type u} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (h : IsStepContractible G H) : IsContractibleTo G H := by
  induction h with
  | of_iso e => exact isContractibleTo_of_iso e
  | contract he => exact isContractibleTo_contractEdge_of_mem_edgeSet he
  | refl G => exact IsContractibleTo.refl G
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every stepwise contraction from `G` to `H` exhibits `H` as a stepwise minor of `G`. -/
theorem IsStepContractible.isStepMinor {V W : Type u} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (h : IsStepContractible G H) : IsStepMinor H G := by
  induction h with
  | of_iso e => exact .of_copy e.symm.toCopy
  | contract he => exact .contract he
  | refl G => exact .refl G
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

private lemma isStepContractible_of_witness_excess_eq {W : Type u} [Fintype W]
    {H : _root_.SimpleGraph W} :
    ∀ (k : ℕ) {V : Type u} [Finite V] {G : _root_.SimpleGraph V} {𝒲 : W → Set V},
      IsWitnessStructure G H 𝒲 → ∑ h : W, ((𝒲 h).ncard - 1) = k → IsStepContractible G H
  | 0, _, _, _, 𝒲, h𝒲, h0 => by
      have hinj : Function.Injective h𝒲.contractionMap := by
        intro x y hxy
        let h := h𝒲.contractionMap y
        have hy : y ∈ 𝒲 h := h𝒲.mem_contractionMap y
        have hx : x ∈ 𝒲 h := h𝒲.contractionMap_eq_iff.mp hxy
        have hle : (𝒲 h).ncard - 1 = 0 := Finset.sum_eq_zero_iff.mp h0 h (Finset.mem_univ h)
        have hpos : 0 < (𝒲 h).ncard := (Set.ncard_pos (Set.toFinite (𝒲 h))).mpr (h𝒲.nonempty h)
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (by omega : (𝒲 h).ncard = 1)
        exact (Set.mem_singleton_iff.mp (ha ▸ hx)).trans (Set.mem_singleton_iff.mp (ha ▸ hy)).symm
      exact IsStepContractible.of_iso (h𝒲.isContractionMap.isoOfInjective hinj)
  | k + 1, _, _, G, 𝒲, h𝒲, hk => by
      have hex : ∃ h₀ : W, 0 < (𝒲 h₀).ncard - 1 := by
        by_contra! hall
        have hzero : ∑ h : W, ((𝒲 h).ncard - 1) = 0 :=
          Finset.sum_eq_zero fun h _ ↦ Nat.eq_zero_of_le_zero (hall h)
        omega
      rcases hex with ⟨h₀, hh₀⟩
      obtain ⟨u, hu, y, hy, huy⟩ := (Set.one_lt_ncard (Set.toFinite (𝒲 h₀))).mp (by omega)
      obtain ⟨v, hv, hadj⟩ := h𝒲.exists_adj_mem_of_nontrivial hu ⟨u, hu, y, hy, huy⟩
      have h𝒲' := h𝒲.image_contractProj hu hv
      have hk' : ∑ h : W, (((contractProj s(u, v) '' 𝒲 h).ncard - 1)) = k := by
        have h₁ := h𝒲.sum_ncard_sub_one_add_card
        have h₂ := h𝒲'.sum_ncard_sub_one_add_card
        have h₃ := hadj.natCard_quotient_edgeSetoid_add_one
        omega
      exact (IsStepContractible.contract (G.mem_edgeSet.mpr hadj)).trans
        (isStepContractible_of_witness_excess_eq k h𝒲' hk')

/-- On finite simple graphs in the same universe, surjective contractibility is equivalent to
stepwise single-edge contractibility. -/
theorem isContractibleTo_iff_isStepContractible {V W : Type u} [Finite V] [Finite W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} :
    IsContractibleTo G H ↔ IsStepContractible G H := by
  refine ⟨fun h ↦ ?_, IsStepContractible.isContractibleTo⟩
  cases nonempty_fintype W
  obtain ⟨𝒲, h𝒲⟩ := isContractibleTo_iff_exists_isWitnessStructure.mp h
  exact isStepContractible_of_witness_excess_eq (∑ h : W, ((𝒲 h).ncard - 1)) h𝒲 rfl

end StepContractible

/-! ### 5. Invariants, Obstructions, Antisymmetry, and Decidability -/

section InvariantsAndDecidability

variable {V W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}

/-- If `G` is contractible to `H`, then `H` is a minor of `G`. -/
theorem IsContractibleTo.isMinor (h : IsContractibleTo G H) : IsMinor H G := by
  obtain ⟨𝒲, h𝒲⟩ := isContractibleTo_iff_exists_isWitnessStructure.mp h
  exact (isMinor_iff H G).mpr ⟨𝒲, h𝒲.isMinorModel⟩

/-- Graph contractibility preserves and reflects nonemptiness of the vertex type. -/
theorem IsContractibleTo.nonempty_iff (h : IsContractibleTo G H) : Nonempty V ↔ Nonempty W :=
  let ⟨ψ, hψ⟩ := h
  ⟨fun ⟨x⟩ ↦ ⟨ψ x⟩, fun ⟨w⟩ ↦ let ⟨x, _⟩ := hψ.surjective w; ⟨x⟩⟩

/-- Graph contractibility preserves and reflects connectedness without finiteness assumptions. -/
theorem IsContractibleTo.connected_iff (h : IsContractibleTo G H) : G.Connected ↔ H.Connected := by
  obtain ⟨ψ, hψ⟩ := h
  rw [G.connected_iff, H.connected_iff]
  constructor
  · rintro ⟨hpreG, ⟨x₀⟩⟩
    refine ⟨fun h₁ h₂ ↦ ?_, ⟨ψ x₀⟩⟩
    obtain ⟨x₁, rfl⟩ := hψ.surjective h₁
    obtain ⟨x₂, rfl⟩ := hψ.surjective h₂
    obtain ⟨p⟩ := hpreG x₁ x₂
    have hwalk : ∀ {a b : V}, G.Walk a b → H.Reachable (ψ a) (ψ b) := by
      intro a b q
      induction q with
      | nil => exact .refl _
      | @cons a₁ a₂ _ hab _ ih =>
        exact (hψ.eq_or_adj_of_adj hab).elim (fun heq ↦ heq ▸ ih)
          fun hadj ↦ hadj.reachable.trans ih
    exact hwalk p
  · rintro ⟨hpreH, ⟨h₀⟩⟩
    obtain ⟨x₀, _⟩ := hψ.surjective h₀
    refine ⟨fun x y ↦ ?_, ⟨x₀⟩⟩
    obtain ⟨p⟩ := hpreH (ψ x) (ψ y)
    have hwalk : ∀ {w₁ w₂ : W}, H.Walk w₁ w₂ →
        ∀ {a b : V}, ψ a = w₁ → ψ b = w₂ → G.Reachable a b := by
      intro w₁ w₂ q
      induction q with
      | @nil w =>
        exact fun ha hb ↦ ((hψ.connected_preimage w).preconnected ⟨_, ha⟩ ⟨_, hb⟩).map
          (Embedding.induce (ψ ⁻¹' {w})).toHom
      | @cons w₁ w₂ _ hadj _ ih =>
        intro a b ha hb
        obtain ⟨x', hx', y', hy', hx'y'⟩ := (hψ.adj_iff_of_ne hadj.ne).mp hadj
        have h₁ : G.Reachable a x' :=
          ((hψ.connected_preimage w₁).preconnected ⟨a, ha⟩ ⟨x', hx'⟩).map
            (Embedding.induce (ψ ⁻¹' {w₁})).toHom
        exact (h₁.trans hx'y'.reachable).trans (ih hy' hb)
    exact hwalk p rfl rfl

/-- Any graph to which an edgeless graph `G = ⊥` is contractible is also edgeless (`H = ⊥`). -/
theorem IsContractibleTo.eq_bot_of_eq_bot (h : IsContractibleTo G H) (hG : G = ⊥) : H = ⊥ :=
  h.isMinor.eq_bot_of_eq_bot hG

/-- `Fintype.card` monotonicity: if `G` is contractible to `H`, then `|W| ≤ |V|`. -/
theorem IsContractibleTo.card_le [Fintype V] [Fintype W] (h : IsContractibleTo G H) :
    Fintype.card W ≤ Fintype.card V :=
  let ⟨ψ, hψ⟩ := h
  Fintype.card_le_of_surjective ψ hψ.surjective

/-- `Nat.card` monotonicity on a finite source vertex type: `Nat.card W ≤ Nat.card V`. -/
theorem IsContractibleTo.natCard_le [Finite V] (h : IsContractibleTo G H) :
    Nat.card W ≤ Nat.card V :=
  let ⟨ψ, hψ⟩ := h
  Nat.card_le_card_of_surjective ψ hψ.surjective

/-- Edge-count monotonicity under graph contractibility on a finite source graph. -/
theorem IsContractibleTo.ncard_edgeSet_le [Finite V] (h : IsContractibleTo G H) :
    H.edgeSet.ncard ≤ G.edgeSet.ncard := by
  rcases id h with ⟨ψ, hψ⟩
  have : Finite W := Finite.of_surjective ψ hψ.surjective
  exact h.isMinor.ncard_edgeSet_le

/-- Cyclomatic inequality under graph contractibility on a finite source graph:
`H.edgeSet.ncard + Nat.card V ≤ G.edgeSet.ncard + Nat.card W`. -/
theorem IsContractibleTo.ncard_edgeSet_add_natCard_le [Finite V] (h : IsContractibleTo G H) :
    H.edgeSet.ncard + Nat.card V ≤ G.edgeSet.ncard + Nat.card W := by
  obtain ⟨ψ, hψ⟩ := h
  have : Finite W := Finite.of_surjective ψ hψ.surjective
  cases nonempty_fintype W
  have h𝒲 := hψ.isWitnessStructure_preimage
  have hbound := h𝒲.isMinorModel.ncard_edgeSet_add_sum_branch_excess_le
  have hexcess := h𝒲.sum_ncard_sub_one_add_card
  rw [Nat.card_eq_fintype_card (α := W)]
  omega

/-- Equal-cardinality rigidity (`Fintype.card`): if `G` contracts to `H` and `|V| = |W|`, then
`Nonempty (G ≃g H)`. -/
theorem IsContractibleTo.nonempty_iso_of_card_eq [Fintype V] [Fintype W]
    (h : IsContractibleTo G H) (hcard : Fintype.card V = Fintype.card W) : Nonempty (G ≃g H) := by
  obtain ⟨ψ, hψ⟩ := h
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ.surjective, hcard⟩
  exact ⟨hψ.isoOfInjective hbij.injective⟩

/-- Equal-cardinality rigidity (`Nat.card`) on finite vertex types. -/
theorem IsContractibleTo.nonempty_iso_of_natCard_eq [Finite V] [Finite W]
    (h : IsContractibleTo G H) (hcard : Nat.card V = Nat.card W) : Nonempty (G ≃g H) := by
  cases nonempty_fintype V
  cases nonempty_fintype W
  exact h.nonempty_iso_of_card_eq (by simpa [Nat.card_eq_fintype_card] using hcard)

/-- Finite antisymmetry of graph contractibility up to isomorphism. -/
theorem IsContractibleTo.nonempty_iso_of_isContractibleTo [Finite V] [Finite W]
    (hGH : IsContractibleTo G H) (hHG : IsContractibleTo H G) : Nonempty (G ≃g H) :=
  hGH.nonempty_iso_of_natCard_eq (Nat.le_antisymm hHG.natCard_le hGH.natCard_le)

/-- Constructive decidability of `PaperLib.SimpleGraph.IsContractionMap G H ψ` on finite graphs. -/
instance instDecidableIsContractionMap [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ψ : V → W) : Decidable (IsContractionMap G H ψ) := by
  have hconn_iff : ∀ h : W, (G.induce (ψ ⁻¹' {h})).Connected ↔
      (G.comap (Subtype.val : {x : V // ψ x = h} → V)).Connected := fun h ↦
    Iso.connected_iff { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }
  refine decidable_of_iff
    ((∀ h : W, ∃ x : V, ψ x = h) ∧
      (∀ h : W, (G.comap (Subtype.val : {x : V // ψ x = h} → V)).Connected) ∧
      ∀ h h' : W, h ≠ h' → (H.Adj h h' ↔ ∃ x : V, ψ x = h ∧ ∃ y : V, ψ y = h' ∧ G.Adj x y)) ?_
  rw [isContractionMap_iff_forall_ne]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun h ↦ (hconn_iff h).symm) ?_)
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Iff.rfl

/-- Constructive decidability of `PaperLib.SimpleGraph.IsContractibleTo G H` on finite graphs. -/
instance instDecidableIsContractibleTo [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Decidable (IsContractibleTo G H) :=
  decidable_of_iff (∃ ψ : V → W, IsContractionMap G H ψ) (isContractibleTo_iff G H).symm

end InvariantsAndDecidability

/-! ### 6. Cycle Classification and Strict Separation from Graph Minors -/

section CycleAndSeparation

private lemma cycleGraph_adj_val_iff {k : ℕ} {a b : Fin (k + 3)} :
    (cycleGraph (k + 3)).Adj a b ↔
      a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = k + 2) ∨
      b.val = a.val + 1 ∨ (b.val = 0 ∧ a.val = k + 2) := by
  have hstep : ∀ u v : Fin (k + 3),
      u - v = 1 ↔ u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = k + 2) := by
    intro u v
    rw [sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add]
    have hone : (1 : Fin (k + 3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k + 3)
    rw [hone]
    by_cases hv : v.val + 1 < k + 3
    · rw [Nat.mod_eq_of_lt hv]; omega
    · have hv_eq : v.val + 1 = k + 3 := by omega
      rw [hv_eq, Nat.mod_self]; omega
  rw [cycleGraph_adj, hstep a b, hstep b a, or_assoc]

/-- Every cycle graph `cycleGraph (n + 1)` with `1 ≤ n` contracts to `cycleGraph n`. -/
theorem isContractibleTo_cycleGraph_succ {n : ℕ} (hn : 1 ≤ n) :
    IsContractibleTo (cycleGraph (n + 1)) (cycleGraph n) := by
  match n, hn with
  | 1, _ =>
    let ψ : Fin 2 → Fin 1 := fun _ ↦ 0
    refine ⟨ψ, (isContractionMap_iff_forall_ne _ _ ψ).mpr ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
      fun _ ↦ ?_, fun j₁ j₂ hne ↦ False.elim (hne (Subsingleton.elim j₁ j₂))⟩⟩
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩
    classical
    exact if hab : a = b then hab ▸ .refl _ else
      Adj.reachable (by rw [cycleGraph_two_eq_top]; exact Subtype.coe_ne_coe.mpr hab)
  | 2, _ =>
    let ψ : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
    refine ⟨ψ, (isContractionMap_iff_forall_ne _ _ ψ).mpr ⟨?_, ?_, ?_⟩⟩
    · intro j; fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    · intro j; rw [connected_iff]; refine ⟨fun a b ↦ ?_, ?_⟩
      · classical
        exact if hab : a = b then hab ▸ .refl _ else
          Adj.reachable (by rw [cycleGraph_three_eq_top]; exact Subtype.coe_ne_coe.mpr hab)
      · fin_cases j <;> [exact ⟨⟨0, rfl⟩⟩; exact ⟨⟨1, rfl⟩⟩]
    · intro j₁ j₂ hne
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hne
      · exact ⟨fun _ ↦ ⟨0, rfl, 1, rfl, by decide⟩, fun _ ↦ by decide⟩
      · exact ⟨fun _ ↦ ⟨1, rfl, 0, rfl, by decide⟩, fun _ ↦ by decide⟩
      · exact absurd rfl hne
  | k + 3, _ =>
    let ψ : Fin (k + 4) → Fin (k + 3) := fun i ↦ ⟨min i.val (k + 2), by omega⟩
    refine ⟨ψ, (isContractionMap_iff_forall_ne _ _ ψ).mpr
      ⟨fun j ↦ ⟨⟨j.val, by omega⟩, Fin.ext (by dsimp only [ψ]; omega)⟩,
       fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩⟩
    · rw [connected_iff]
      refine ⟨fun a b ↦ ?_, ⟨⟨⟨j.val, by omega⟩, Fin.ext (by dsimp only [ψ]; omega)⟩⟩⟩
      have ha_val : min a.val.val (k + 2) = j.val := congrArg Fin.val a.property
      have hb_val : min b.val.val (k + 2) = j.val := congrArg Fin.val b.property
      by_cases hj : j.val < k + 2
      · exact (Subtype.ext (Fin.ext (by omega)) : a = b) ▸ .refl _
      · let u₀ : ↥(ψ ⁻¹' {j}) := ⟨⟨k + 2, by omega⟩, Fin.ext (by dsimp only [ψ]; omega)⟩
        let u₁ : ↥(ψ ⁻¹' {j}) := ⟨⟨k + 3, by omega⟩, Fin.ext (by dsimp only [ψ]; omega)⟩
        have hu_adj : ((cycleGraph (k + 4)).induce (ψ ⁻¹' {j})).Adj u₀ u₁ := by
          change (cycleGraph (k + 4)).Adj ⟨k + 2, by omega⟩ ⟨k + 3, by omega⟩
          rw [cycleGraph_adj_val_iff]; dsimp only; omega
        have ha_u : a = u₀ ∨ a = u₁ :=
          (by omega : a.val.val = k + 2 ∨ a.val.val = k + 3).imp
            (fun h0 ↦ Subtype.ext (Fin.ext h0)) (fun h1 ↦ Subtype.ext (Fin.ext h1))
        have hb_u : b = u₀ ∨ b = u₁ :=
          (by omega : b.val.val = k + 2 ∨ b.val.val = k + 3).imp
            (fun h0 ↦ Subtype.ext (Fin.ext h0)) (fun h1 ↦ Subtype.ext (Fin.ext h1))
        rcases ha_u with ha | ha <;> rcases hb_u with hb | hb <;> rw [ha, hb]
        · exact hu_adj.reachable
        · exact hu_adj.symm.reachable
    · have hne_val : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
      rw [cycleGraph_adj_val_iff]
      constructor
      · rintro (h1 | ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩)
        · refine ⟨⟨j₁.val, by omega⟩, Fin.ext (by dsimp only [ψ]; omega),
            ⟨j₂.val, by omega⟩, Fin.ext (by dsimp only [ψ]; omega), ?_⟩
          rw [cycleGraph_adj_val_iff]; dsimp only; omega
        · refine ⟨⟨0, by omega⟩, Fin.ext (by dsimp only [ψ]; omega),
            ⟨k + 3, by omega⟩, Fin.ext (by dsimp only [ψ]; omega), ?_⟩
          rw [cycleGraph_adj_val_iff]; dsimp only; omega
        · refine ⟨⟨j₁.val, by omega⟩, Fin.ext (by dsimp only [ψ]; omega),
            ⟨j₂.val, by omega⟩, Fin.ext (by dsimp only [ψ]; omega), ?_⟩
          rw [cycleGraph_adj_val_iff]; dsimp only; omega
        · refine ⟨⟨k + 3, by omega⟩, Fin.ext (by dsimp only [ψ]; omega),
            ⟨0, by omega⟩, Fin.ext (by dsimp only [ψ]; omega), ?_⟩
          rw [cycleGraph_adj_val_iff]; dsimp only; omega
      · rintro ⟨x, hx, y, hy, hxy⟩
        have hx_val : min x.val (k + 2) = j₁.val := congrArg Fin.val hx
        have hy_val : min y.val (k + 2) = j₂.val := congrArg Fin.val hy
        rw [cycleGraph_adj_val_iff] at hxy; omega

/-- Complete classification: `cycleGraph m` is contractible to `cycleGraph n` iff `m = n = 0` or
`1 ≤ n ≤ m`. -/
theorem isContractibleTo_cycleGraph_iff {m n : ℕ} :
    IsContractibleTo (cycleGraph m) (cycleGraph n) ↔ (m = 0 ∧ n = 0) ∨ (1 ≤ n ∧ n ≤ m) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle : n ≤ m := by simpa using h.card_le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim (not_nonempty_iff.mpr inferInstance (h.nonempty_iff.mp ⟨⟨0, hm⟩⟩))
    · exact Or.inr ⟨hn, hle⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hn, hle⟩)
    · exact IsContractibleTo.refl _
    · have hstep : ∀ d : ℕ, IsContractibleTo (cycleGraph (n + d)) (cycleGraph n) := fun d ↦ by
        induction d with
        | zero => exact IsContractibleTo.refl _
        | succ d ih => exact (isContractibleTo_cycleGraph_succ (by omega : 1 ≤ n + d)).trans ih
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      exact hd ▸ hstep d

/-- For every `n : ℕ`, `pathGraph n` is a spanning subgraph and minor of `cycleGraph n`. -/
theorem isMinor_pathGraph_cycleGraph (n : ℕ) : IsMinor (pathGraph n) (cycleGraph n) := by
  refine IsMinor.of_le fun u v hadj ↦ ?_
  match n with
  | 0 => exact u.elim0
  | 1 => exact False.elim (hadj.ne (Subsingleton.elim u v))
  | 2 => rw [cycleGraph_two_eq_top]; exact hadj.ne
  | k + 3 => rw [cycleGraph_adj_val_iff]; rcases pathGraph_adj.mp hadj with h | h <;> omega

/-- For every `n ≥ 3`, `cycleGraph n` is not contractible to `pathGraph n`. -/
theorem not_isContractibleTo_cycleGraph_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsContractibleTo (cycleGraph n) (pathGraph n) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, add_comm 3 k]
  intro h
  obtain ⟨e⟩ := h.nonempty_iso_of_card_eq rfl
  let v₀ : Fin (k + 3) := ⟨0, by omega⟩
  have hdeg := e.symm.degree_eq v₀
  have hcyc : (cycleGraph (k + 3)).degree (e.symm v₀) = 2 :=
    cycleGraph_degree_three_le (n := k) (v := e.symm v₀)
  have hpath : (pathGraph (k + 3)).neighborFinset v₀ = {⟨1, by omega⟩} := by
    ext w
    simp only [mem_neighborFinset, pathGraph_adj, Fin.ext_iff, Finset.mem_singleton, v₀]
    omega
  have hdeg_path : (pathGraph (k + 3)).degree v₀ = 1 := by
    rw [_root_.SimpleGraph.degree, hpath, Finset.card_singleton]
  omega

/-- No path graph `pathGraph n` of any order `n` is contractible to `cycleGraph k` for `k ≥ 3`. -/
theorem not_isContractibleTo_pathGraph_cycleGraph_of_three_le {n k : ℕ} (hk : 3 ≤ k) :
    ¬ IsContractibleTo (pathGraph n) (cycleGraph k) := by
  intro h
  have h3k : IsContractibleTo (cycleGraph k) (cycleGraph 3) :=
    isContractibleTo_cycleGraph_iff.mpr (Or.inr ⟨by omega, hk⟩)
  have hK3_iso : completeGraph (Fin 3) ≃g cycleGraph 3 :=
    { toEquiv := Equiv.refl (Fin 3), map_rel_iff' := by simp [cycleGraph_three_eq_top] }
  have hminor_path : IsMinor (completeGraph (Fin 3)) (pathGraph n) :=
    hK3_iso.isMinor_congr_left.mpr (h.trans h3k).isMinor
  have hminor_hasse : IsMinor (pathGraph n) (hasse ℤ) :=
    IsMinor.of_injective_of_adj (f := fun i : Fin n ↦ (i.val : ℤ))
      (fun _ _ hij ↦ Fin.ext (Int.ofNat.inj hij)) fun _ _ hadj ↦ by
        rcases pathGraph_adj.mp hadj with h1 | h1 <;>
          [exact adj_hasse_int_iff.mpr (Or.inl (by omega));
           exact adj_hasse_int_iff.mpr (Or.inr (by omega))]
  exact not_isMinor_completeGraph_fin3_hasse_int (hminor_path.trans hminor_hasse)

private theorem isMinor_and_not_isContractibleTo_cycleGraph_four_pathGraph_four :
    IsMinor (pathGraph 4) (cycleGraph 4) ∧ ¬ IsContractibleTo (cycleGraph 4) (pathGraph 4) :=
  ⟨isMinor_pathGraph_cycleGraph 4,
   not_isContractibleTo_cycleGraph_pathGraph_of_three_le (by omega)⟩

end CycleAndSeparation

end PaperLib.SimpleGraph
