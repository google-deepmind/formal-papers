module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Tree-Independence Number, Induced Matching Treewidth, and Half-Balanced Bag Separators

This module develops the structural theory of tree decompositions whose bags have bounded
independence number or bounded bag-touching induced matching number on canonical `SimpleGraph`
carriers across arbitrary and finite vertex types, following Yolov (SODA 2018), Dallard, Milanič,
and Štorgel (J. Combin. Theory Ser. B 2024), Lima et al. (ESA 2024), Abrishami et al. (SIAM J.
Discrete Math. 2025), and Cygan et al. (*Parameterized Algorithms*, Springer 2015, Lemma 7.19):

1. **Tree-independence number (`SimpleGraph.treeIndepNum`)**: tree decompositions of independence
   number at most `k`, induced-embedding and isomorphism functoriality, comparison bounds
   `treeIndepNum ≤ indepNum` and `treeIndepNum ≤ treewidth + 1`, the exact chordal characterization
   `treeIndepNum ≤ 1 ↔ IsChordal`, values on empty, edgeless, and complete graphs, and the exact
   biclique formula `(completeBipartiteGraph (Fin t) (Fin t)).treeIndepNum = t`.
2. **Induced matching treewidth (`SimpleGraph.inducedMatchingTreewidth`)**: bag-touching induced
   matchings, bag and decomposition invariants, induced-embedding monotonicity, comparison bound
   `inducedMatchingTreewidth ≤ treeIndepNum`, exact biclique value `≤ 1` (and `= 1` when both
   parts are nonempty, arbitrarily separating `inducedMatchingTreewidth` from `treeIndepNum`), and
   the `t K₂`-free upper bound `inducedMatchingTreewidth < t`.
3. **Half-balanced separators in tree decompositions (`SimpleGraph.IsHalfBalancedSeparator`)**:
   pigeonhole proof via tree branch components and `IsTree.card_edgeFinset` that every finite tree
   decomposition contains a bag whose deletion leaves no connected component exceeding `|V| / 2`.
4. **Induced biclique number (`SimpleGraph.inducedBicliqueNum`) and canonical open conjectures**:
   induced `K_{t,t}` threshold characterization, equivalence of the polynomial `K_{t,t}`-free and
   `inducedBicliqueNum` conjectures for bounded induced matching treewidth, finite chromatic-number
   colorability bridges, and the polynomial `χ`-boundedness conjecture.

## Main declarations

* `SimpleGraph.IsTreeDecompositionOfIndepLe`, `SimpleGraph.treeDecompIndepNum`,
  `SimpleGraph.HasTreeIndepNumLe`, `SimpleGraph.treeIndepNum`,
  `SimpleGraph.treeIndepNum_le_indepNum`, `SimpleGraph.treeIndepNum_le_treewidth_add_one`,
  `SimpleGraph.IsChordal.treeIndepNum_le_one`, `SimpleGraph.treeIndepNum_le_one_iff_isChordal`,
  `SimpleGraph.treeIndepNum_completeBipartiteGraph`.
* `SimpleGraph.IsBagTouchingInducedMatching`, `SimpleGraph.bagInducedMatchingNum`,
  `SimpleGraph.treeDecompInducedMatchingNum`, `SimpleGraph.IsTreeDecompositionOfInducedMatchingLe`,
  `SimpleGraph.HasInducedMatchingTreewidthLe`, `SimpleGraph.inducedMatchingTreewidth`,
  `SimpleGraph.inducedMatchingTreewidth_le_treeIndepNum`,
  `SimpleGraph.inducedMatchingTreewidth_completeBipartiteGraph_le_one`,
  `SimpleGraph.inducedMatchingTreewidth_completeBipartiteGraph`,
  `SimpleGraph.isInducedSubgraphFree_disjointUnion_top_fin_two_iff`,
  `SimpleGraph.inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matching`.
* `SimpleGraph.IsHalfBalancedSeparator`,
  `SimpleGraph.IsTreeDecomposition.exists_bag_isHalfBalancedSeparator`.
* `SimpleGraph.inducedBicliqueNum`, `SimpleGraph.inducedBicliqueNum_lt_iff_isInducedSubgraphFree`,
  `SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture`,
  `SimpleGraph.InducedMatchingTreewidthBicliqueNumPolyConjecture`,
  `SimpleGraph.inducedMatchingTreewidthPolyBicliqueConjecture_iff_bicliqueNumPoly`,
  `SimpleGraph.InducedMatchingTreewidthPolyChiBoundedConjecture`.

## References

* Noga Alon, Martin Milanič, Paweł Rzążewski, *Induced matching treewidth and tree-independence
  number, revisited*, arXiv:2511.03864 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Tree-Independence Number -/

section TreeIndependenceNumber

variable {V W I J : Type*}

private lemma IsTreeDecomposition.comap_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    {T : SimpleGraph I} {X : I → Set W} (hTD : H.IsTreeDecomposition T X) (f : G ↪g H) :
    G.IsTreeDecomposition T (fun t ↦ f ⁻¹' X t) := by
  refine ⟨hTD.isTree, ?_, fun _ _ hadj ↦ hTD.exists_bag_of_adj (f.map_adj_iff.mpr hadj),
    fun v ↦ hTD.preconnected_fiber (f v)⟩
  ext v; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
  exact hTD.exists_mem_of_vertex (f v)

/-- A tree decomposition `(T, X)` of `G` has *independence number at most `k`* if every finite
independent set of `G` contained in a single bag `X t` has cardinality at most `k`. -/
def IsTreeDecompositionOfIndepLe (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (k : ℕ) : Prop :=
  G.IsTreeDecomposition T X ∧
    ∀ (t : I) (S : Finset V), (S : Set V) ⊆ X t → G.IsIndepSet (S : Set V) → #S ≤ k

/-- Definitional expansion of `SimpleGraph.IsTreeDecompositionOfIndepLe`. -/
lemma isTreeDecompositionOfIndepLe_def (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (k : ℕ) : G.IsTreeDecompositionOfIndepLe T X k = (G.IsTreeDecomposition T X ∧
      ∀ (t : I) (S : Finset V), (S : Set V) ⊆ X t → G.IsIndepSet (S : Set V) → #S ≤ k) := by rfl

/-- Characterization of `SimpleGraph.IsTreeDecompositionOfIndepLe`. -/
@[simp, grind =]
lemma isTreeDecompositionOfIndepLe_iff {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {k : ℕ} : G.IsTreeDecompositionOfIndepLe T X k ↔ G.IsTreeDecomposition T X ∧
      ∀ (t : I) (S : Finset V), (S : Set V) ⊆ X t → G.IsIndepSet (S : Set V) → #S ≤ k := Iff.rfl

/-- On `[Finite V]`, `(T, X)` has independence number at most `k` iff `(T, X)` is a tree
decomposition of `G` and `(G.induce (X t)).indepNum ≤ k` for all `t : I`. -/
theorem isTreeDecompositionOfIndepLe_iff_indepNum [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {k : ℕ} :
    G.IsTreeDecompositionOfIndepLe T X k ↔
      G.IsTreeDecomposition T X ∧ ∀ t : I, (G.induce (X t)).indepNum ≤ k := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun h t ↦ ?_, fun h t S hsub hind ↦ ?_⟩
  · obtain ⟨S₀, hS₀⟩ := (G.induce (X t)).exists_isNIndepSet_indepNum
    let S : Finset V := S₀.map (Function.Embedding.subtype _)
    have hSsub : (S : Set V) ⊆ X t := fun _ hu ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hu; exact x.property
    have hSind : G.IsIndepSet (S : Set V) := fun _ hu _ hv hne hadj ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hS₀.isIndepSet hx hy (Subtype.coe_ne_coe.mp hne) hadj
    simpa [S, hS₀.card_eq] using h t S hSsub hSind
  · let S₀ : Finset (X t) := S.subtype (· ∈ X t)
    have hcard : #S₀ = #S := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun v hv ↦ hsub hv]
    have hind₀ : (G.induce (X t)).IsIndepSet (S₀ : Set (X t)) := fun x hx y hy hne hadj ↦
      hind (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy) (Subtype.coe_ne_coe.mpr hne) hadj
    exact hcard ▸ hind₀.card_le_indepNum.trans (h t)

/-- The *independence number* of a finite bag family `X : I → Set V` in a finite graph `G`. -/
@[nolint unusedArguments]
noncomputable def treeDecompIndepNum [Finite V] [Finite I] (G : SimpleGraph V)
    (X : I → Set V) : ℕ := ⨆ t : I, (G.induce (X t)).indepNum

/-- Definitional expansion of `SimpleGraph.treeDecompIndepNum`. -/
@[nolint unusedArguments]
lemma treeDecompIndepNum_def [Finite V] [Finite I] (G : SimpleGraph V) (X : I → Set V) :
    G.treeDecompIndepNum X = ⨆ t : I, (G.induce (X t)).indepNum := by rfl

/-- Upper-bound characterization of `SimpleGraph.treeDecompIndepNum`. -/
theorem treeDecompIndepNum_le_iff [Finite V] [Finite I] {G : SimpleGraph V} {X : I → Set V}
    {k : ℕ} : G.treeDecompIndepNum X ≤ k ↔ ∀ t : I, (G.induce (X t)).indepNum ≤ k := by
  rw [treeDecompIndepNum_def]
  rcases isEmpty_or_nonempty I with _ | _
  · simp
  · exact ciSup_le_iff (Set.finite_range _).bddAbove

/-- Strict upper-bound characterization of `SimpleGraph.treeDecompIndepNum` on `[Nonempty I]`. -/
theorem treeDecompIndepNum_lt_iff [Finite V] [Finite I] [Nonempty I] {G : SimpleGraph V}
    {X : I → Set V} {k : ℕ} :
    G.treeDecompIndepNum X < k ↔ ∀ t : I, (G.induce (X t)).indepNum < k := by
  rcases k with _ | m
  · obtain ⟨t₀⟩ := ‹Nonempty I›
    exact ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun h ↦ (Nat.not_lt_zero _ (h t₀)).elim⟩
  · simp only [Nat.lt_succ_iff, treeDecompIndepNum_le_iff]

/-- On finite types, `G.IsTreeDecompositionOfIndepLe T X k` iff `G.treeDecompIndepNum X ≤ k`. -/
theorem IsTreeDecomposition.isTreeDecompositionOfIndepLe_iff_treeDecompIndepNum_le [Finite V]
    [Finite I] {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {k : ℕ} :
    G.IsTreeDecompositionOfIndepLe T X k ↔ G.treeDecompIndepNum X ≤ k := by
  rw [isTreeDecompositionOfIndepLe_iff_indepNum, treeDecompIndepNum_le_iff, and_iff_right hTD]

/-- `G` *has tree-independence number at most `k`* if it admits a finite-tree decomposition of
independence number at most `k`. -/
def HasTreeIndepNumLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V), G.IsTreeDecompositionOfIndepLe T X k

/-- Definitional expansion of `SimpleGraph.HasTreeIndepNumLe`. -/
lemma hasTreeIndepNumLe_def (G : SimpleGraph V) (k : ℕ) : G.HasTreeIndepNumLe k =
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecompositionOfIndepLe T X k := by rfl

/-- Characterization of `SimpleGraph.HasTreeIndepNumLe`. -/
@[simp, grind =]
lemma hasTreeIndepNumLe_iff {G : SimpleGraph V} {k : ℕ} : G.HasTreeIndepNumLe k ↔
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecompositionOfIndepLe T X k := Iff.rfl

/-- Any tree decomposition of independence number at most `k` on `[Finite I]` witnesses
`G.HasTreeIndepNumLe k`. -/
theorem HasTreeIndepNumLe.of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} (h : G.IsTreeDecompositionOfIndepLe T X k) :
    G.HasTreeIndepNumLe k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨Fintype.card I, T.comap e, X ∘ e,
    h.1.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }, fun t ↦ h.2 (e t)⟩

/-- Parameter monotonicity of `SimpleGraph.HasTreeIndepNumLe`. -/
theorem HasTreeIndepNumLe.mono {G : SimpleGraph V} {k m : ℕ} (h : G.HasTreeIndepNumLe k)
    (hkm : k ≤ m) : G.HasTreeIndepNumLe m :=
  let ⟨n, T, X, hTD, hbags⟩ := h
  ⟨n, T, X, hTD, fun t S hsub hind ↦ (hbags t S hsub hind).trans hkm⟩

/-- Induced embeddings pull back bounded tree-independence decompositions via preimage bags. -/
theorem Embedding.hasTreeIndepNumLe {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {k : ℕ}
    (h : H.HasTreeIndepNumLe k) : G.HasTreeIndepNumLe k := by
  rcases h with ⟨n, T, X, hTD, hbags⟩
  refine ⟨n, T, fun t ↦ f ⁻¹' X t, hTD.comap_embedding f, fun t S hsub hind ↦ ?_⟩
  let S' : Finset W := S.map f.toEmbedding
  have hS'sub : (S' : Set W) ⊆ X t := fun _ hv ↦ by
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hv; exact hsub hvS
  have hS'ind : H.IsIndepSet (S' : Set W) := fun _ hu _ hv hne hadj ↦ by
    obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hv
    exact hind huS hvS (fun h ↦ hne (congrArg f h)) (f.map_adj_iff.mp hadj)
  simpa [S'] using hbags t S' hS'sub hS'ind

/-- Graph isomorphism invariance of `SimpleGraph.HasTreeIndepNumLe`. -/
theorem Iso.hasTreeIndepNumLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasTreeIndepNumLe k ↔ H.HasTreeIndepNumLe k :=
  ⟨e.symm.toEmbedding.hasTreeIndepNumLe, e.toEmbedding.hasTreeIndepNumLe⟩

/-- Every finite simple graph `G` has tree-independence number at most `G.indepNum`. -/
theorem hasTreeIndepNumLe_indepNum [Finite V] (G : SimpleGraph V) :
    G.HasTreeIndepNumLe G.indepNum :=
  ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial, fun _ _ _ hind ↦ hind.card_le_indepNum⟩

/-- The *tree-independence number* `G.treeIndepNum` of a finite simple graph `G`. -/
@[nolint unusedArguments]
noncomputable def treeIndepNum [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasTreeIndepNumLe k}

/-- Definitional expansion of `SimpleGraph.treeIndepNum`. -/
@[nolint unusedArguments]
lemma treeIndepNum_def [Finite V] (G : SimpleGraph V) :
    G.treeIndepNum = sInf {k : ℕ | G.HasTreeIndepNumLe k} := by rfl

/-- Every finite simple graph `G` achieves `G.HasTreeIndepNumLe G.treeIndepNum`. -/
theorem hasTreeIndepNumLe_treeIndepNum [Finite V] (G : SimpleGraph V) :
    G.HasTreeIndepNumLe G.treeIndepNum :=
  Nat.sInf_mem (s := {k : ℕ | G.HasTreeIndepNumLe k}) ⟨G.indepNum, G.hasTreeIndepNumLe_indepNum⟩

/-- On `[Finite V]`, `G.treeIndepNum ≤ k` if and only if `G.HasTreeIndepNumLe k`. -/
@[simp, grind =]
theorem treeIndepNum_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.treeIndepNum ≤ k ↔ G.HasTreeIndepNumLe k :=
  ⟨G.hasTreeIndepNumLe_treeIndepNum.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- Induced-subgraph monotonicity of `SimpleGraph.treeIndepNum`. -/
theorem Embedding.treeIndepNum_le [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : G.treeIndepNum ≤ H.treeIndepNum :=
  treeIndepNum_le_iff.mpr (f.hasTreeIndepNumLe H.hasTreeIndepNumLe_treeIndepNum)

/-- Graph isomorphism invariance of `SimpleGraph.treeIndepNum`. -/
theorem Iso.treeIndepNum_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.treeIndepNum = H.treeIndepNum :=
  le_antisymm e.toEmbedding.treeIndepNum_le e.symm.toEmbedding.treeIndepNum_le

/-- For every finite simple graph `G`, `G.treeIndepNum ≤ G.indepNum`. -/
theorem treeIndepNum_le_indepNum [Finite V] (G : SimpleGraph V) : G.treeIndepNum ≤ G.indepNum :=
  treeIndepNum_le_iff.mpr G.hasTreeIndepNumLe_indepNum

/-- For every finite simple graph `G`, `G.treeIndepNum ≤ G.treewidth + 1`. -/
theorem treeIndepNum_le_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    G.treeIndepNum ≤ G.treewidth + 1 := by
  rcases G.hasTreewidthLe_treewidth with ⟨n, T, X, hTD, hbags⟩
  refine treeIndepNum_le_iff.mpr ⟨n, T, X, hTD, fun t S hsub _ ↦ ?_⟩
  have hle : ((S : Set V)).ncard ≤ (X t).ncard := Set.ncard_le_ncard hsub (hbags t).1
  rw [Set.ncard_coe_finset] at hle; exact hle.trans (hbags t).2

/-- Every finite chordal graph has tree-independence number at most `1`. -/
theorem IsChordal.treeIndepNum_le_one [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    G.treeIndepNum ≤ 1 := by
  obtain ⟨n, T, bag, hJT⟩ := hG.exists_isJunctionTree
  refine treeIndepNum_le_iff.mpr ⟨n, T, bag, hJT.isTreeDecomposition, fun t S hsub hind ↦ ?_⟩
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  by_contra hne
  exact hind hu hv hne (hJT.bag_isClique t (hsub hu) (hsub hv) hne)

/-- Dallard–Milanič–Štorgel chordal characterization: `G.treeIndepNum ≤ 1 ↔ G.IsChordal`. -/
theorem treeIndepNum_le_one_iff_isChordal [Finite V] {G : SimpleGraph V} :
    G.treeIndepNum ≤ 1 ↔ G.IsChordal := by
  refine ⟨fun h ↦ ?_, IsChordal.treeIndepNum_le_one⟩
  classical
  rcases treeIndepNum_le_iff.mp h with ⟨n, T, X, hTD, hbags⟩
  refine hTD.isChordal_of_forall_isClique fun t u hu v hv hne ↦ ?_
  by_contra hnadj
  have hsub : (({u, v} : Finset V) : Set V) ⊆ X t := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · exact (Finset.mem_singleton.mp hx) ▸ hv
  have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := fun a ha b hb hab ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hnadj
    · exact fun hadj ↦ hnadj hadj.symm
    · exact (hab rfl).elim
  have hcard := hbags t {u, v} hsub hind
  rw [Finset.card_pair hne] at hcard; omega

/-- Every graph on an empty vertex type has tree-independence number `0`. -/
@[simp]
theorem treeIndepNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.treeIndepNum = 0 :=
  le_antisymm ((G.treeIndepNum_le_indepNum).trans (by simp)) (Nat.zero_le _)

/-- Every graph on a nonempty finite vertex type has tree-independence number at least `1`. -/
theorem treeIndepNum_pos [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.treeIndepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rcases G.hasTreeIndepNumLe_treeIndepNum with ⟨n, T, X, hTD, hbags⟩
  obtain ⟨t, hvt⟩ := hTD.exists_mem_of_vertex v
  have hsub : (({v} : Finset V) : Set V) ⊆ X t := by simp [hvt]
  have hind : G.IsIndepSet (({v} : Finset V) : Set V) := fun _ ha _ hb hne _ ↦
    hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
  simpa using hbags t {v} hsub hind

/-- Every nonempty finite edgeless graph has tree-independence number `1`. -/
@[simp]
theorem treeIndepNum_bot [Finite V] [Nonempty V] : (⊥ : SimpleGraph V).treeIndepNum = 1 :=
  le_antisymm isChordal_bot.treeIndepNum_le_one (treeIndepNum_pos _)

/-- Every nonempty finite complete graph has tree-independence number `1`. -/
@[simp]
theorem treeIndepNum_top [Finite V] [Nonempty V] : (⊤ : SimpleGraph V).treeIndepNum = 1 :=
  le_antisymm isChordal_top.treeIndepNum_le_one (treeIndepNum_pos _)

private lemma mem_support_of_bridgeReachSet {T : SimpleGraph I} (hT : T.IsTree) {a b u v : I}
    (hab : T.Adj a b) (hu : u ∈ T.bridgeReachSet a b) (hv : v ∈ T.bridgeReachSet b a)
    (p : T.Walk u v) : a ∈ p.support ∧ b ∈ p.support := by
  have hbr : T.IsBridge s(a, b) := hT.isBridge_of_adj hab
  have hedge : s(a, b) ∈ p.edges := by
    by_contra hnot
    have hreach : (T.deleteEdges {s(a, b)}).Reachable u v :=
      reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hnot⟩
    have hv' : v ∈ T.bridgeReachSet a b :=
      mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hu).trans hreach)
    exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hv' hv
  exact ⟨p.fst_mem_support_of_mem_edges hedge, p.snd_mem_support_of_mem_edges hedge⟩

private lemma exists_adj_step_out_of_disjoint {T : SimpleGraph I} {A : Set I} {x y : I}
    (p : T.Walk x y) (hp : p.IsPath) (hx : x ∈ A) (hy : y ∉ A) :
    ∃ a b : I, a ∈ A ∧ b ∉ A ∧ T.Adj a b ∧ y ∈ T.bridgeReachSet b a := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons u w _ hadj q ih =>
    by_cases hw : w ∈ A
    · exact ih hp.of_cons hw hy
    · refine ⟨u, w, hx, hw, hadj, mem_bridgeReachSet.mpr ?_⟩
      refine reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hmem ↦ ?_⟩
      exact (Walk.cons_isPath_iff hadj q).mp hp |>.2 (q.snd_mem_support_of_mem_edges hmem)

/-- The balanced complete bipartite graph `K_{t, t}` has exact tree-independence number `t`. -/
@[simp]
theorem treeIndepNum_completeBipartiteGraph (t : ℕ) :
    (completeBipartiteGraph (Fin t) (Fin t)).treeIndepNum = t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · have : IsEmpty (Fin 0 ⊕ Fin 0) := inferInstance
    exact treeIndepNum_of_isEmpty _
  · classical
    let G := completeBipartiteGraph (Fin t) (Fin t)
    apply le_antisymm
    · let T := pathGraph t
      have hT : T.IsTree := isTree_pathGraph.mpr ht0
      let X : Fin t → Set (Fin t ⊕ Fin t) := fun i ↦ Set.range Sum.inl ∪ {Sum.inr i}
      have hTD : G.IsTreeDecomposition T X := by
        refine ⟨hT, ?_, ?_, ?_⟩
        · ext x
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Set.mem_union, Set.mem_range,
            Set.mem_singleton_iff]
          rcases x with a | b
          · exact ⟨⟨0, Nat.pos_of_ne_zero ht0⟩, Or.inl ⟨a, rfl⟩⟩
          · exact ⟨b, Or.inr rfl⟩
        · rintro (a | a) (b | b) hadj
          · dsimp only [G] at hadj; simp at hadj
          · exact ⟨b, Or.inl ⟨a, rfl⟩, Or.inr rfl⟩
          · exact ⟨a, Or.inr rfl, Or.inl ⟨b, rfl⟩⟩
          · dsimp only [G] at hadj; simp at hadj
        · rintro (a | b)
          · have hset : {i : Fin t | (Sum.inl a : Fin t ⊕ Fin t) ∈ X i} = Set.univ := by
              ext i; simp [X]
            rw [hset, hT.preconnected_induce_iff_forall_isPath_subset]
            exact fun _ _ _ _ _ _ _ _ ↦ trivial
          · have hset : {i : Fin t | (Sum.inr b : Fin t ⊕ Fin t) ∈ X i} = {b} := by
              ext i; simp [X, eq_comm]
            rw [hset]; exact Preconnected.of_subsingleton
      refine treeIndepNum_le_iff.mpr ⟨t, T, X, hTD, fun i S hsub hind ↦ ?_⟩
      by_cases hinr : Sum.inr i ∈ S
      · have hsub_sing : S ⊆ {Sum.inr i} := fun x hx ↦ by
          rcases hsub hx with ⟨a, rfl⟩ | hxi
          · exact (hind hx hinr (by simp) (by simp)).elim
          · exact Finset.mem_singleton.mpr hxi
        exact (Finset.card_le_card hsub_sing).trans (by rw [Finset.card_singleton]; omega)
      · have hsub_inl : S ⊆ Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := fun x hx ↦ by
          rcases hsub hx with ⟨a, rfl⟩ | hxi
          · exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
          · exact (hinr (hxi ▸ hx)).elim
        exact (Finset.card_le_card hsub_inl).trans (by simp)
    · rcases G.hasTreeIndepNumLe_treeIndepNum with ⟨n, T, X, hTD, hbags⟩
      let FL : Fin t → Set (Fin n) := fun a ↦ {x | Sum.inl a ∈ X x}
      let FR : Fin t → Set (Fin n) := fun b ↦ {x | Sum.inr b ∈ X x}
      have hL_path (a : Fin t) :=
        (hTD.isTree.preconnected_induce_iff_forall_isPath_subset).mp
          (hTD.preconnected_fiber (Sum.inl a))
      have hR_path (b : Fin t) :=
        (hTD.isTree.preconnected_induce_iff_forall_isPath_subset).mp
          (hTD.preconnected_fiber (Sum.inr b))
      by_cases hpair : ∀ a₁ a₂ : Fin t, (FL a₁ ∩ FL a₂).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hTD.isTree.iInter_nonempty_of_preconnected
          (fun a ↦ hTD.preconnected_fiber (Sum.inl a)) hpair
        let S : Finset (Fin t ⊕ Fin t) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
        have hSsub : (S : Set (Fin t ⊕ Fin t)) ⊆ X x₀ := fun _ hu ↦ by
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu; exact Set.mem_iInter.mp hx₀ a
        have hSind : G.IsIndepSet (S : Set (Fin t ⊕ Fin t)) := fun _ hu _ hv _ hadj ↦ by
          obtain ⟨a₁, -, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨a₂, -, rfl⟩ := Finset.mem_map.mp hv
          dsimp only [G] at hadj; simp at hadj
        simpa [S] using hbags x₀ S hSsub hSind
      · simp only [not_forall, Set.not_nonempty_iff_eq_empty] at hpair
        obtain ⟨a₁, a₂, hdisj_eq⟩ := hpair
        have hdisj : Disjoint (FL a₁) (FL a₂) := Set.disjoint_iff_inter_eq_empty.mpr hdisj_eq
        obtain ⟨x₁, hx₁⟩ := hTD.exists_mem_of_vertex (Sum.inl a₁)
        obtain ⟨x₂, hx₂⟩ := hTD.exists_mem_of_vertex (Sum.inl a₂)
        obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path x₁ x₂
        obtain ⟨u, w, hu, hw_not, hadj, hx₂_br⟩ :=
          exists_adj_step_out_of_disjoint p hp hx₁ (Set.disjoint_right.mp hdisj hx₂)
        have hbr : T.IsBridge s(u, w) := hTD.isTree.isBridge_of_adj hadj
        have hFL₁_sub : FL a₁ ⊆ T.bridgeReachSet u w := fun z hz ↦ by
          by_contra hz_not
          have hz_sw : z ∈ T.bridgeReachSet w u :=
            (hTD.isTree.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr z).mpr hz_not
          obtain ⟨q, hq, -⟩ := hTD.isTree.existsUnique_path u z
          have hw_mem := (mem_support_of_bridgeReachSet hTD.isTree hadj
            (T.self_mem_bridgeReachSet u w) hz_sw q).2
          exact hw_not (hL_path a₁ hu hz hq hw_mem)
        have hFL₂_sub : FL a₂ ⊆ T.bridgeReachSet w u := fun z hz ↦ by
          by_contra hz_not
          have hbr' : T.IsBridge s(w, u) := by rwa [Sym2.eq_swap]
          have hz_sw : z ∈ T.bridgeReachSet u w :=
            (hTD.isTree.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr' z).mpr hz_not
          obtain ⟨q, hq, -⟩ := hTD.isTree.existsUnique_path z x₂
          have hu_mem := (mem_support_of_bridgeReachSet hTD.isTree hadj hz_sw hx₂_br q).1
          exact Set.disjoint_left.mp hdisj hu (hL_path a₂ hz hx₂ hq hu_mem)
        let S : Finset (Fin t ⊕ Fin t) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
        have hSsub : (S : Set (Fin t ⊕ Fin t)) ⊆ X u := fun _ hv ↦ by
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv
          obtain ⟨z₁, hz₁L, hz₁R⟩ :=
            hTD.exists_bag_of_adj (show G.Adj (Sum.inl a₁) (Sum.inr b) from by dsimp only [G]; simp)
          obtain ⟨z₂, hz₂L, hz₂R⟩ :=
            hTD.exists_bag_of_adj (show G.Adj (Sum.inl a₂) (Sum.inr b) from by dsimp only [G]; simp)
          obtain ⟨q, hq, -⟩ := hTD.isTree.existsUnique_path z₁ z₂
          have hu_mem :=
            (mem_support_of_bridgeReachSet hTD.isTree hadj (hFL₁_sub hz₁L) (hFL₂_sub hz₂L) q).1
          exact hR_path b hz₁R hz₂R hq hu_mem
        have hSind : G.IsIndepSet (S : Set (Fin t ⊕ Fin t)) := fun _ hu' _ hv' _ hadj' ↦ by
          obtain ⟨b₁, -, rfl⟩ := Finset.mem_map.mp hu'
          obtain ⟨b₂, -, rfl⟩ := Finset.mem_map.mp hv'
          dsimp only [G] at hadj'; simp at hadj'
        simpa [S] using hbags u S hSsub hSind

end TreeIndependenceNumber

/-! ### 2. Induced Matching Treewidth -/

section InducedMatchingTreewidth

variable {V W I J : Type*}

/-- An edge set `M : Set (Sym2 V)` is a *`B`-touching induced matching* of `G` if `M` is an induced
matching of `G` and every edge `e ∈ M` meets `B`. -/
def IsBagTouchingInducedMatching (G : SimpleGraph V) (B : Set V) (M : Set (Sym2 V)) : Prop :=
  G.IsInducedMatching M ∧ ∀ e ∈ M, ((e : Set V) ∩ B).Nonempty

/-- Definitional expansion of `SimpleGraph.IsBagTouchingInducedMatching`. -/
lemma isBagTouchingInducedMatching_def (G : SimpleGraph V) (B : Set V) (M : Set (Sym2 V)) :
    G.IsBagTouchingInducedMatching B M =
      (G.IsInducedMatching M ∧ ∀ e ∈ M, ((e : Set V) ∩ B).Nonempty) := by rfl

/-- Characterization of `SimpleGraph.IsBagTouchingInducedMatching`. -/
@[simp, grind =]
lemma isBagTouchingInducedMatching_iff {G : SimpleGraph V} {B : Set V} {M : Set (Sym2 V)} :
    G.IsBagTouchingInducedMatching B M ↔
      G.IsInducedMatching M ∧ ∀ e ∈ M, ((e : Set V) ∩ B).Nonempty := Iff.rfl

/-- The empty edge set is a `B`-touching induced matching for every subset `B`. -/
theorem isBagTouchingInducedMatching_empty (G : SimpleGraph V) (B : Set V) :
    G.IsBagTouchingInducedMatching B ∅ := by simp

private lemma exists_finset_indepSet_of_isBagTouchingInducedMatching {G : SimpleGraph V}
    {B : Set V} {M : Finset (Sym2 V)} (hM : G.IsBagTouchingInducedMatching B (M : Set (Sym2 V))) :
    ∃ S : Finset V, #S = #M ∧ (S : Set V) ⊆ B ∧ G.IsIndepSet (S : Set V) := by
  classical
  choose φ hφ_edge hφ_bag using fun e : {e // e ∈ M} ↦ hM.2 e.val e.property
  have hφ_inj : Function.Injective φ := fun e₁ e₂ heq ↦ by
    by_contra hne
    exact hM.1.not_mem_of_ne e₁.property e₂.property (Subtype.coe_ne_coe.mpr hne) (hφ_edge e₁)
      (heq ▸ hφ_edge e₂)
  let S : Finset V := Finset.univ.map ⟨φ, hφ_inj⟩
  refine ⟨S, by simp [S], fun _ hv ↦ ?_, fun _ hu _ hv hne hadj ↦ ?_⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp hv; exact hφ_bag e
  · obtain ⟨e₁, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨e₂, -, rfl⟩ := Finset.mem_map.mp hv
    exact hM.1.not_adj e₁.property e₂.property (fun h ↦ hne (congrArg φ (Subtype.ext h)))
      (hφ_edge e₁) (hφ_edge e₂) hadj

private lemma card_le_indepNum_induce_of_isBagTouchingInducedMatching [Finite V]
    {G : SimpleGraph V} {B : Set V} {M : Finset (Sym2 V)}
    (hM : G.IsBagTouchingInducedMatching B (M : Set (Sym2 V))) :
    #M ≤ (G.induce B).indepNum := by
  classical
  obtain ⟨S, hcard, hsub, hind⟩ := exists_finset_indepSet_of_isBagTouchingInducedMatching hM
  let S₀ : Finset B := S.subtype (· ∈ B)
  have hcard₀ : #S₀ = #M := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun v hv ↦ hsub hv, hcard]
  have hind₀ : (G.induce B).IsIndepSet (S₀ : Set B) := fun x hx y hy hne hadj ↦
    hind (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy) (Subtype.coe_ne_coe.mpr hne) hadj
  exact hcard₀ ▸ hind₀.card_le_indepNum

/-- Maximum cardinality of a `B`-touching induced matching in a finite graph `G`. -/
@[nolint unusedArguments]
noncomputable def bagInducedMatchingNum [Finite V] (G : SimpleGraph V) (B : Set V) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (Sym2 V), #M = k ∧ G.IsBagTouchingInducedMatching B (M : Set (Sym2 V))}

/-- Definitional expansion of `SimpleGraph.bagInducedMatchingNum`. -/
@[nolint unusedArguments]
lemma bagInducedMatchingNum_def [Finite V] (G : SimpleGraph V) (B : Set V) :
    G.bagInducedMatchingNum B = sSup {k : ℕ |
      ∃ M : Finset (Sym2 V), #M = k ∧ G.IsBagTouchingInducedMatching B (M : Set (Sym2 V))} := by rfl

private lemma bddAbove_bagInducedMatchingSet [Finite V] (G : SimpleGraph V) (B : Set V) :
    BddAbove {k : ℕ |
      ∃ M : Finset (Sym2 V), #M = k ∧ G.IsBagTouchingInducedMatching B (M : Set (Sym2 V))} :=
  ⟨(G.induce B).indepNum, fun _ ⟨_, hcard, hM⟩ ↦
    hcard ▸ card_le_indepNum_induce_of_isBagTouchingInducedMatching hM⟩

private lemma nonempty_bagInducedMatchingSet (G : SimpleGraph V) (B : Set V) :
    {k : ℕ |
      ∃ M : Finset (Sym2 V), #M = k ∧
        G.IsBagTouchingInducedMatching B (M : Set (Sym2 V))}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, by simp⟩

/-- Every finite `B`-touching induced matching `M` satisfies `#M ≤ G.bagInducedMatchingNum B`. -/
theorem card_le_bagInducedMatchingNum [Finite V] {G : SimpleGraph V} {B : Set V}
    {M : Finset (Sym2 V)} (hM : G.IsBagTouchingInducedMatching B (M : Set (Sym2 V))) :
    #M ≤ G.bagInducedMatchingNum B :=
  le_csSup (bddAbove_bagInducedMatchingSet G B) ⟨M, rfl, hM⟩

/-- Upper-bound characterization of `SimpleGraph.bagInducedMatchingNum`. -/
theorem bagInducedMatchingNum_le_iff [Finite V] {G : SimpleGraph V} {B : Set V} {k : ℕ} :
    G.bagInducedMatchingNum B ≤ k ↔
      ∀ M : Finset (Sym2 V), G.IsBagTouchingInducedMatching B (M : Set (Sym2 V)) → #M ≤ k := by
  rw [bagInducedMatchingNum_def, csSup_le_iff (bddAbove_bagInducedMatchingSet G B)
    (nonempty_bagInducedMatchingSet G B)]
  exact ⟨fun h M hM ↦ h #M ⟨M, rfl, hM⟩, fun h _ ⟨M, hcard, hM⟩ ↦ hcard ▸ h M hM⟩

/-- Choosing one `B`-endpoint per edge gives `G.bagInducedMatchingNum B ≤ (G.induce B).indepNum`. -/
theorem bagInducedMatchingNum_le_indepNum_induce [Finite V] (G : SimpleGraph V) (B : Set V) :
    G.bagInducedMatchingNum B ≤ (G.induce B).indepNum :=
  bagInducedMatchingNum_le_iff.mpr fun _ ↦ card_le_indepNum_induce_of_isBagTouchingInducedMatching

/-- Maximum bag-touching induced matching size across a finite bag family `X : I → Set V`. -/
@[nolint unusedArguments]
noncomputable def treeDecompInducedMatchingNum [Finite V] [Finite I] (G : SimpleGraph V)
    (X : I → Set V) : ℕ := ⨆ t : I, G.bagInducedMatchingNum (X t)

/-- Definitional expansion of `SimpleGraph.treeDecompInducedMatchingNum`. -/
@[nolint unusedArguments]
lemma treeDecompInducedMatchingNum_def [Finite V] [Finite I] (G : SimpleGraph V) (X : I → Set V) :
    G.treeDecompInducedMatchingNum X = ⨆ t : I, G.bagInducedMatchingNum (X t) := by rfl

/-- Upper-bound characterization of `SimpleGraph.treeDecompInducedMatchingNum`. -/
theorem treeDecompInducedMatchingNum_le_iff [Finite V] [Finite I] {G : SimpleGraph V}
    {X : I → Set V} {k : ℕ} :
    G.treeDecompInducedMatchingNum X ≤ k ↔ ∀ t : I, G.bagInducedMatchingNum (X t) ≤ k := by
  rw [treeDecompInducedMatchingNum_def]
  rcases isEmpty_or_nonempty I with _ | _
  · simp
  · exact ciSup_le_iff (Set.finite_range _).bddAbove

/-- Strict upper-bound characterization of `SimpleGraph.treeDecompInducedMatchingNum`. -/
theorem treeDecompInducedMatchingNum_lt_iff [Finite V] [Finite I] [Nonempty I] {G : SimpleGraph V}
    {X : I → Set V} {k : ℕ} :
    G.treeDecompInducedMatchingNum X < k ↔ ∀ t : I, G.bagInducedMatchingNum (X t) < k := by
  rcases k with _ | m
  · obtain ⟨t₀⟩ := ‹Nonempty I›
    exact ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun h ↦ (Nat.not_lt_zero _ (h t₀)).elim⟩
  · simp only [Nat.lt_succ_iff, treeDecompInducedMatchingNum_le_iff]

/-- A tree decomposition `(T, X)` of `G` has *induced-matching width at most `k`* if every finite
`(X t)`-touching induced matching of `G` has cardinality at most `k`. -/
def IsTreeDecompositionOfInducedMatchingLe (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (k : ℕ) : Prop :=
  G.IsTreeDecomposition T X ∧
    ∀ (t : I) (M : Finset (Sym2 V)),
      G.IsBagTouchingInducedMatching (X t) (M : Set (Sym2 V)) → #M ≤ k

/-- Definitional expansion of `SimpleGraph.IsTreeDecompositionOfInducedMatchingLe`. -/
lemma isTreeDecompositionOfInducedMatchingLe_def (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (k : ℕ) : G.IsTreeDecompositionOfInducedMatchingLe T X k =
      (G.IsTreeDecomposition T X ∧ ∀ (t : I) (M : Finset (Sym2 V)),
        G.IsBagTouchingInducedMatching (X t) (M : Set (Sym2 V)) → #M ≤ k) := by rfl

/-- Characterization of `SimpleGraph.IsTreeDecompositionOfInducedMatchingLe`. -/
@[simp, grind =]
lemma isTreeDecompositionOfInducedMatchingLe_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} : G.IsTreeDecompositionOfInducedMatchingLe T X k ↔
      G.IsTreeDecomposition T X ∧ ∀ (t : I) (M : Finset (Sym2 V)),
        G.IsBagTouchingInducedMatching (X t) (M : Set (Sym2 V)) → #M ≤ k := Iff.rfl

/-- On finite types, `G.IsTreeDecompositionOfInducedMatchingLe T X k` holds if and only if
`G.treeDecompInducedMatchingNum X ≤ k`. -/
theorem
    IsTreeDecomposition.isTreeDecompositionOfInducedMatchingLe_iff_treeDecompInducedMatchingNum_le
    [Finite V] [Finite I] {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {k : ℕ} :
    G.IsTreeDecompositionOfInducedMatchingLe T X k ↔ G.treeDecompInducedMatchingNum X ≤ k := by
  simp only [isTreeDecompositionOfInducedMatchingLe_iff, treeDecompInducedMatchingNum_le_iff,
    bagInducedMatchingNum_le_iff, hTD, true_and]

/-- `G` *has induced matching treewidth at most `k`* if it admits a finite-tree decomposition of
induced-matching width at most `k`. -/
def HasInducedMatchingTreewidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
    G.IsTreeDecompositionOfInducedMatchingLe T X k

/-- Definitional expansion of `SimpleGraph.HasInducedMatchingTreewidthLe`. -/
lemma hasInducedMatchingTreewidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasInducedMatchingTreewidthLe k = ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecompositionOfInducedMatchingLe T X k := by rfl

/-- Characterization of `SimpleGraph.HasInducedMatchingTreewidthLe`. -/
@[simp, grind =]
lemma hasInducedMatchingTreewidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasInducedMatchingTreewidthLe k ↔ ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecompositionOfInducedMatchingLe T X k := Iff.rfl

/-- Any tree decomposition of induced-matching width at most `k` on `[Finite I]` witnesses
`G.HasInducedMatchingTreewidthLe k`. -/
theorem HasInducedMatchingTreewidthLe.of_finite [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {k : ℕ}
    (h : G.IsTreeDecompositionOfInducedMatchingLe T X k) :
    G.HasInducedMatchingTreewidthLe k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨Fintype.card I, T.comap e, X ∘ e,
    h.1.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }, fun t ↦ h.2 (e t)⟩

/-- Parameter monotonicity of `SimpleGraph.HasInducedMatchingTreewidthLe`. -/
theorem HasInducedMatchingTreewidthLe.mono {G : SimpleGraph V} {k m : ℕ}
    (h : G.HasInducedMatchingTreewidthLe k) (hkm : k ≤ m) :
    G.HasInducedMatchingTreewidthLe m :=
  let ⟨n, T, X, hTD, hbags⟩ := h
  ⟨n, T, X, hTD, fun t M hM ↦ (hbags t M hM).trans hkm⟩

/-- Induced embeddings pull back bounded induced-matching-treewidth decompositions. -/
theorem Embedding.hasInducedMatchingTreewidthLe {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {k : ℕ} (h : H.HasInducedMatchingTreewidthLe k) :
    G.HasInducedMatchingTreewidthLe k := by
  rcases h with ⟨n, T, X, hTD, hbags⟩
  refine ⟨n, T, fun t ↦ f ⁻¹' X t, hTD.comap_embedding f, fun t M hM ↦ ?_⟩
  let M' : Finset (Sym2 W) := M.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩
  have hM'coe : (M' : Set (Sym2 W)) = Sym2.map f '' (M : Set (Sym2 V)) := by ext; simp [M']
  have hM'touch : H.IsBagTouchingInducedMatching (X t) (M' : Set (Sym2 W)) := by
    rw [isBagTouchingInducedMatching_iff, hM'coe]
    refine ⟨hM.1.of_embedding f, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨v, hve, hvX⟩ := hM.2 e he
    exact ⟨f v, Sym2.mem_map.mpr ⟨v, hve, rfl⟩, hvX⟩
  simpa [M'] using hbags t M' hM'touch

/-- Graph isomorphism invariance of `SimpleGraph.HasInducedMatchingTreewidthLe`. -/
theorem Iso.hasInducedMatchingTreewidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} :
    G.HasInducedMatchingTreewidthLe k ↔ H.HasInducedMatchingTreewidthLe k :=
  ⟨e.symm.toEmbedding.hasInducedMatchingTreewidthLe, e.toEmbedding.hasInducedMatchingTreewidthLe⟩

/-- Every tree decomposition of independence number at most `k` also has induced-matching width at
most `k`. -/
theorem HasTreeIndepNumLe.hasInducedMatchingTreewidthLe {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTreeIndepNumLe k) : G.HasInducedMatchingTreewidthLe k := by
  rcases h with ⟨n, T, X, hTD, hbags⟩
  refine ⟨n, T, X, hTD, fun t M hM ↦ ?_⟩
  obtain ⟨S, hcard, hsub, hind⟩ := exists_finset_indepSet_of_isBagTouchingInducedMatching hM
  exact hcard ▸ hbags t S hsub hind

/-- The *induced matching treewidth* `G.inducedMatchingTreewidth` of a finite simple graph `G`. -/
@[nolint unusedArguments]
noncomputable def inducedMatchingTreewidth [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasInducedMatchingTreewidthLe k}

/-- Definitional expansion of `SimpleGraph.inducedMatchingTreewidth`. -/
@[nolint unusedArguments]
lemma inducedMatchingTreewidth_def [Finite V] (G : SimpleGraph V) :
    G.inducedMatchingTreewidth = sInf {k : ℕ | G.HasInducedMatchingTreewidthLe k} := by rfl

/-- Every finite simple graph `G` achieves `G.HasInducedMatchingTreewidthLe` at its optimum. -/
theorem hasInducedMatchingTreewidthLe_inducedMatchingTreewidth [Finite V] (G : SimpleGraph V) :
    G.HasInducedMatchingTreewidthLe G.inducedMatchingTreewidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasInducedMatchingTreewidthLe k})
    ⟨G.indepNum, G.hasTreeIndepNumLe_indepNum.hasInducedMatchingTreewidthLe⟩

/-- On `[Finite V]`, `G.inducedMatchingTreewidth ≤ k` iff `G.HasInducedMatchingTreewidthLe k`. -/
@[simp, grind =]
theorem inducedMatchingTreewidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.inducedMatchingTreewidth ≤ k ↔ G.HasInducedMatchingTreewidthLe k :=
  ⟨G.hasInducedMatchingTreewidthLe_inducedMatchingTreewidth.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- Induced-subgraph monotonicity of `SimpleGraph.inducedMatchingTreewidth`. -/
theorem Embedding.inducedMatchingTreewidth_le [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) : G.inducedMatchingTreewidth ≤ H.inducedMatchingTreewidth :=
  inducedMatchingTreewidth_le_iff.mpr
    (f.hasInducedMatchingTreewidthLe H.hasInducedMatchingTreewidthLe_inducedMatchingTreewidth)

/-- Graph isomorphism invariance of `SimpleGraph.inducedMatchingTreewidth`. -/
theorem Iso.inducedMatchingTreewidth_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.inducedMatchingTreewidth = H.inducedMatchingTreewidth :=
  le_antisymm e.toEmbedding.inducedMatchingTreewidth_le
    e.symm.toEmbedding.inducedMatchingTreewidth_le

/-- For every finite simple graph `G`, `G.inducedMatchingTreewidth ≤ G.treeIndepNum`. -/
theorem inducedMatchingTreewidth_le_treeIndepNum [Finite V] (G : SimpleGraph V) :
    G.inducedMatchingTreewidth ≤ G.treeIndepNum :=
  inducedMatchingTreewidth_le_iff.mpr G.hasTreeIndepNumLe_treeIndepNum.hasInducedMatchingTreewidthLe

/-- Any finite graph with at least one edge has induced matching treewidth at least `1`. -/
theorem one_le_inducedMatchingTreewidth_of_adj [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : 1 ≤ G.inducedMatchingTreewidth := by
  rcases G.hasInducedMatchingTreewidthLe_inducedMatchingTreewidth with ⟨n, T, X, hTD, hbags⟩
  obtain ⟨t, hut⟩ := hTD.exists_mem_of_vertex u
  have htouch : G.IsBagTouchingInducedMatching (X t) ({s(u, v)} : Finset (Sym2 V)) := by
    rw [Finset.coe_singleton, isBagTouchingInducedMatching_iff]
    refine ⟨isInducedMatching_singleton_iff.mpr hadj, fun e he ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp he]; exact ⟨u, Sym2.mem_mk_left u v, hut⟩
  simpa using hbags t {s(u, v)} htouch

/-- A finite simple graph has induced matching treewidth `0` if and only if it is edgeless. -/
theorem inducedMatchingTreewidth_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.inducedMatchingTreewidth = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · ext u v; simp only [bot_adj, iff_false]; intro hadj
    have := one_le_inducedMatchingTreewidth_of_adj hadj; omega
  · rintro rfl
    rw [← Nat.le_zero, inducedMatchingTreewidth_le_iff]
    refine ⟨1, ⊥, fun _ ↦ Set.univ, isTreeDecomposition_trivial _, fun _ M hM ↦ ?_⟩
    have hempty : M = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
      have hedge := hM.1.subset_edgeSet he; simp at hedge
    simp [hempty]

/-- Every finite complete bipartite graph has induced matching treewidth at most `1`. -/
theorem inducedMatchingTreewidth_completeBipartiteGraph_le_one [Finite V] [Finite W] :
    (completeBipartiteGraph V W).inducedMatchingTreewidth ≤ 1 := by
  refine inducedMatchingTreewidth_le_iff.mpr
    ⟨1, ⊥, fun _ ↦ Set.univ, isTreeDecomposition_trivial _, fun _ M hM ↦ ?_⟩
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  by_contra hne
  have he₁' : e₁ ∈ (completeBipartiteGraph V W).edgeSet := hM.1.subset_edgeSet he₁
  have he₂' : e₂ ∈ (completeBipartiteGraph V W).edgeSet := hM.1.subset_edgeSet he₂
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      change (completeBipartiteGraph V W).Adj x₁ y₁ at he₁'
      change (completeBipartiteGraph V W).Adj x₂ y₂ at he₂'
      rcases x₁ with v₁ | w₁ <;> rcases y₁ with v₁' | w₁' <;> simp at he₁'
      · rcases x₂ with v₂ | w₂ <;> rcases y₂ with v₂' | w₂' <;> simp at he₂'
        · exact hM.1.not_adj he₁ he₂ hne (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (by simp)
        · exact hM.1.not_adj he₁ he₂ hne (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (by simp)
      · rcases x₂ with v₂ | w₂ <;> rcases y₂ with v₂' | w₂' <;> simp at he₂'
        · exact hM.1.not_adj he₁ he₂ hne (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) (by simp)
        · exact hM.1.not_adj he₁ he₂ hne (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) (by simp)

/-- Every complete bipartite graph with nonempty finite parts has induced matching treewidth `1`. -/
@[simp]
theorem inducedMatchingTreewidth_completeBipartiteGraph [Finite V] [Finite W] [Nonempty V]
    [Nonempty W] : (completeBipartiteGraph V W).inducedMatchingTreewidth = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›; obtain ⟨w⟩ := ‹Nonempty W›
  exact le_antisymm inducedMatchingTreewidth_completeBipartiteGraph_le_one
    (one_le_inducedMatchingTreewidth_of_adj (u := Sum.inl v) (v := Sum.inr w) (by simp))

/-- A graph `G` is induced-`(t K₂)`-free iff `G` has no induced matching of cardinality `t`. -/
theorem isInducedSubgraphFree_disjointUnion_top_fin_two_iff {G : SimpleGraph V} {t : ℕ} :
    G.IsInducedSubgraphFree (disjointUnion fun _ : Fin t ↦ (⊤ : SimpleGraph (Fin 2))) ↔
      ¬ ∃ M : Finset (Sym2 V), #M = t ∧ G.IsInducedMatching (M : Set (Sym2 V)) := by
  rw [isInducedSubgraphFree_def, IsIndContained]
  refine not_congr ⟨fun ⟨f⟩ ↦ ?_, fun ⟨M, hcard, hM⟩ ↦ ?_⟩
  · let edgeOf : Fin t → Sym2 V := fun i ↦ s(f ⟨i, 0⟩, f ⟨i, 1⟩)
    have h_inj : Function.Injective edgeOf := fun i j heq ↦ by
      have hmem : f ⟨i, 0⟩ ∈ s(f ⟨j, 0⟩, f ⟨j, 1⟩) := by
        change s(f ⟨i, 0⟩, f ⟨i, 1⟩) = s(f ⟨j, 0⟩, f ⟨j, 1⟩) at heq
        rw [← heq]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hmem with h0 | h1
      · exact congrArg Sigma.fst (f.injective h0)
      · exact congrArg Sigma.fst (f.injective h1)
    let M : Finset (Sym2 V) := Finset.univ.map ⟨edgeOf, h_inj⟩
    refine ⟨M, by simp [M], fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
    · rcases Finset.mem_map.mp he with ⟨i, -, rfl⟩
      exact f.map_adj_iff.mpr ((disjointUnion_adj_mk_mk _ i 0 1).mpr (by decide))
    · rcases Finset.mem_map.mp he₁ with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨j, -, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg edgeOf h)
      obtain ⟨a, rfl⟩ : ∃ a : Fin 2, f ⟨i, a⟩ = u := by
        rcases Sym2.mem_iff.mp hu with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      obtain ⟨b, rfl⟩ : ∃ b : Fin 2, f ⟨j, b⟩ = v := by
        rcases Sym2.mem_iff.mp hv with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      refine ⟨f.injective.ne fun h ↦ hij (congrArg Sigma.fst h), fun hadj ↦ ?_⟩
      exact not_disjointUnion_adj_of_ne _ hij (f.map_adj_iff.mp hadj)
  · classical
    let eqv : Fin t ≃ {e // e ∈ M} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    have hex (i : Fin t) : ∃ p : V × V, (eqv i).val = s(p.1, p.2) ∧ G.Adj p.1 p.2 := by
      obtain ⟨e, he⟩ := eqv i
      have hedge : e ∈ G.edgeSet := hM.1 e he
      induction e using Sym2.ind with | _ u v => exact ⟨(u, v), rfl, hedge⟩
    choose p hp_eq hp_adj using hex
    let g : (Σ _ : Fin t, Fin 2) → V := fun ⟨i, a⟩ ↦ if a = 0 then (p i).1 else (p i).2
    have hg_mem (i : Fin t) (a : Fin 2) : g ⟨i, a⟩ ∈ (eqv i).val := by
      rw [hp_eq i]; fin_cases a <;> simp [g]
    have hg_inj : Function.Injective g := by
      rintro ⟨i, a⟩ ⟨j, b⟩ heq
      by_cases hij : i = j
      · subst hij
        fin_cases a <;> fin_cases b
        · rfl
        · exact ((hp_adj i).ne (by simpa [g] using heq)).elim
        · exact ((hp_adj i).ne (by simpa [g] using heq.symm)).elim
        · rfl
      · exfalso
        have hne_e : (eqv i).val ≠ (eqv j).val := Subtype.coe_ne_coe.mpr (eqv.injective.ne hij)
        exact hM.not_mem_of_ne (eqv i).property (eqv j).property hne_e (hg_mem i a)
            (heq ▸ hg_mem j b)
    refine ⟨{ toFun := g, inj' := hg_inj, map_rel_iff' := ?_ }⟩
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij; rw [disjointUnion_adj_mk_mk]
      fin_cases a <;> fin_cases b
      · simp [g]
      · simp [g, hp_adj i]
      · simp [g, (hp_adj i).symm]
      · simp [g]
    · have hne_sig : (⟨i, a⟩ : Σ _ : Fin t, Fin 2).1 ≠ (⟨j, b⟩ : Σ _ : Fin t, Fin 2).1 := hij
      have hne_e : (eqv i).val ≠ (eqv j).val := Subtype.coe_ne_coe.mpr (eqv.injective.ne hij)
      exact iff_of_false (hM.not_adj (eqv i).property (eqv j).property hne_e (hg_mem i a)
          (hg_mem j b))
        (not_disjointUnion_adj_of_ne _ hne_sig)

/-- Every finite `(t K₂)`-free graph (`1 ≤ t`) has induced matching treewidth `< t`. -/
theorem inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matching [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (disjointUnion fun _ : Fin t ↦ (⊤ : SimpleGraph (Fin 2)))) :
    G.inducedMatchingTreewidth < t := by
  have hno := isInducedSubgraphFree_disjointUnion_top_fin_two_iff.mp hfree
  have hle : G.inducedMatchingTreewidth ≤ t - 1 := by
    refine inducedMatchingTreewidth_le_iff.mpr
      ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial, fun _ M hM ↦ ?_⟩
    by_contra hlt
    obtain ⟨M', hsub, hcard⟩ := Finset.exists_subset_card_eq (show t ≤ #M by omega)
    exact hno ⟨M', hcard, hM.1.mono_subset (Finset.coe_subset.mpr hsub)⟩
  omega

end InducedMatchingTreewidth

/-! ### 3. Half-Balanced Separators in Tree Decompositions -/

section HalfBalancedSeparators

variable {V I : Type*}

/-- A vertex subset `S ⊆ V` is a *half-balanced separator* of a finite simple graph `G` if every
connected component `C` of `G - S` (`G.induce Sᶜ`) satisfies `2 * C.supp.ncard ≤ Nat.card V`. -/
@[nolint unusedArguments]
def IsHalfBalancedSeparator [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ C : (G.induce Sᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Nat.card V

/-- Definitional expansion of `SimpleGraph.IsHalfBalancedSeparator`. -/
@[nolint unusedArguments]
lemma isHalfBalancedSeparator_def [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.IsHalfBalancedSeparator S =
      ∀ C : (G.induce Sᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Nat.card V := by rfl

/-- Characterization of `SimpleGraph.IsHalfBalancedSeparator`. -/
@[nolint unusedArguments, simp, grind =]
lemma isHalfBalancedSeparator_iff [Finite V] {G : SimpleGraph V} {S : Set V} :
    G.IsHalfBalancedSeparator S ↔
      ∀ C : (G.induce Sᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Nat.card V := Iff.rfl

/-- The full vertex set `Set.univ` is trivially a half-balanced separator. -/
theorem isHalfBalancedSeparator_univ [Finite V] (G : SimpleGraph V) :
    G.IsHalfBalancedSeparator Set.univ := fun C ↦ by
  obtain ⟨⟨_, hx⟩, -⟩ := C.nonempty_supp; exact (hx trivial).elim

private lemma connected_induce_image_supp {G : SimpleGraph V} {S : Set V}
    (C : (G.induce Sᶜ).ConnectedComponent) :
    (G.induce (Subtype.val '' C.supp)).Connected := by
  classical
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  refine (connected_iff _).mpr ⟨?_, ⟨⟨x₀.val, x₀, hx₀, rfl⟩⟩⟩
  rintro ⟨_, x₁, hx₁, rfl⟩ ⟨_, x₂, hx₂, rfl⟩
  have hreach : (G.induce Sᶜ).Reachable x₁ x₂ := by
    rw [ConnectedComponent.mem_supp_iff] at hx₁ hx₂
    exact ConnectedComponent.eq.mp (hx₁.trans hx₂.symm)
  obtain ⟨p⟩ := hreach
  have hp_mem : ∀ z ∈ p.support, z.val ∈ Subtype.val '' C.supp := fun z hz ↦ by
    refine ⟨z, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ← hx₁, ConnectedComponent.eq]
    exact (p.takeUntil z hz).reachable.symm
  exact ⟨(p.map (Embedding.induce Sᶜ).toHom).induce (Subtype.val '' C.supp) fun v hv ↦ by
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨z, hz, rfl⟩ := hv; exact hp_mem z hz⟩

/-- **Half-Balanced Bag Separator Theorem** (Cygan et al., *Parameterized Algorithms*, Lemma 7.19):
in every finite tree decomposition `(T, X)` of a finite simple graph `G`, at least one bag `X t` is
a half-balanced separator of `G`. -/
theorem IsTreeDecomposition.exists_bag_isHalfBalancedSeparator [Finite V] [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) :
    ∃ t : I, G.IsHalfBalancedSeparator (X t) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype I := Fintype.ofFinite I
  by_contra hnot
  simp only [not_exists, isHalfBalancedSeparator_iff, not_forall, not_le] at hnot
  choose C hC using hnot
  let U : I → Set V := fun t ↦ Subtype.val '' (C t).supp
  have hU_card (t : I) : Nat.card V < 2 * (U t).ncard := by
    simpa [U, Set.ncard_image_of_injective _ Subtype.coe_injective] using hC t
  have hbranch (t : I) : ∃ y : T.neighborSet t, bagFiber X (U t) ⊆ T.bridgeReachSet y.val t := by
    have hF_conn : (T.induce (bagFiber X (U t))).Connected :=
      hTD.connected_bagFiber (connected_induce_image_supp (C t))
    have hsub : bagFiber X (U t) ⊆ ({t}ᶜ : Set I) := by
      rintro s ⟨v, hvX, ⟨x, -, rfl⟩⟩ rfl; exact x.property hvX
    obtain ⟨⟨s₀, hs₀⟩⟩ := hF_conn.nonempty
    let K := (T.induce ({t}ᶜ : Set I)).connectedComponentMk ⟨s₀, hsub hs₀⟩
    let eqv := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hTD.isTree t
    refine ⟨eqv.symm K, ?_⟩
    rw [← hTD.isTree.image_val_supp_neighborSetEquivConnectedComponentCompl t (eqv.symm K),
      eqv.apply_symm_apply]
    intro s hs
    refine ⟨⟨s, hsub hs⟩, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    obtain ⟨p⟩ := hF_conn ⟨s, hs⟩ ⟨s₀, hs₀⟩
    let ι : T.induce (bagFiber X (U t)) →g T.induce ({t}ᶜ : Set I) :=
      ⟨fun z ↦ ⟨z.val, hsub z.property⟩, fun h ↦ h⟩
    exact ⟨p.map ι⟩
  choose y hy using hbranch
  let f : I → T.edgeFinset := fun t ↦ ⟨s(t, (y t).val), mem_edgeFinset.mpr (y t).property⟩
  have hlt : Fintype.card T.edgeFinset < Fintype.card I := by
    have hcard := hTD.isTree.card_edgeFinset; rw [Fintype.card_coe]; omega
  obtain ⟨t₁, t₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  rcases Sym2.eq_iff.mp (congrArg Subtype.val hfeq) with ⟨rfl, -⟩ | ⟨ht₁_eq, hyt₁_eq⟩
  · exact hne rfl
  · have hbr : T.IsBridge s(t₁, t₂) := hTD.isTree.isBridge_of_adj (hyt₁_eq ▸ (y t₁).property)
    have hdisj_U : Disjoint (U t₁) (U t₂) := Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      obtain ⟨s, hvs⟩ := hTD.exists_mem_of_vertex v
      exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet
        (ht₁_eq.symm ▸ hy t₂ ⟨v, hvs, hv₂⟩) (hyt₁_eq ▸ hy t₁ ⟨v, hvs, hv₁⟩)
    have hsum : (U t₁).ncard + (U t₂).ncard ≤ Nat.card V := by
      rw [← Set.ncard_union_eq hdisj_U (Set.toFinite _) (Set.toFinite _), ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have := hU_card t₁; have := hU_card t₂; omega

end HalfBalancedSeparators

/-! ### 4. Induced Biclique Number and Canonical Open Conjectures -/

section InducedBicliqueAndConjectures

universe u
variable {V W : Type*}

private def completeBipartiteGraphZeroEmb (G : SimpleGraph V) :
    completeBipartiteGraph (Fin 0) (Fin 0) ↪g G where
  toFun := isEmptyElim
  inj' x := isEmptyElim x
  map_rel_iff' {a} := isEmptyElim a

private def completeBipartiteGraphCastLEEmb {s t : ℕ} (hst : s ≤ t) :
    completeBipartiteGraph (Fin s) (Fin s) ↪g completeBipartiteGraph (Fin t) (Fin t) where
  toFun := Sum.map (Fin.castLE hst) (Fin.castLE hst)
  inj' := Sum.map_injective.mpr ⟨Fin.castLE_injective hst, Fin.castLE_injective hst⟩
  map_rel_iff' {x y} := by rcases x with a | a <;> rcases y with b | b <;> simp

private lemma bddAbove_inducedBicliqueSet [Finite V] (G : SimpleGraph V) :
    BddAbove {t : ℕ | completeBipartiteGraph (Fin t) (Fin t) ⊴ G} := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun t ⟨f⟩ ↦ ?_⟩
  have hcard := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_sum, Fintype.card_fin] at hcard; omega

/-- Maximum `t : ℕ` for which `completeBipartiteGraph (Fin t) (Fin t)` embeds into `G` as an
induced subgraph. -/
@[nolint unusedArguments]
noncomputable def inducedBicliqueNum [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | completeBipartiteGraph (Fin t) (Fin t) ⊴ G}

/-- Definitional expansion of `SimpleGraph.inducedBicliqueNum`. -/
@[nolint unusedArguments]
lemma inducedBicliqueNum_def [Finite V] (G : SimpleGraph V) :
    G.inducedBicliqueNum = sSup {t : ℕ | completeBipartiteGraph (Fin t) (Fin t) ⊴ G} := by rfl

/-- If `K_{t, t}` is an induced subgraph of a finite graph `G`, then `t ≤ G.inducedBicliqueNum`. -/
theorem le_inducedBicliqueNum [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : completeBipartiteGraph (Fin t) (Fin t) ⊴ G) : t ≤ G.inducedBicliqueNum :=
  le_csSup (bddAbove_inducedBicliqueSet G) h

/-- For `1 ≤ t`, `G.inducedBicliqueNum < t` if and only if `G` is induced-`K_{t, t}`-free. -/
theorem inducedBicliqueNum_lt_iff_isInducedSubgraphFree [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) : G.inducedBicliqueNum < t ↔
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) := by
  rw [isInducedSubgraphFree_def]
  refine ⟨fun hlt hemb ↦ (le_inducedBicliqueNum hemb).not_gt hlt, fun hfree ↦ ?_⟩
  have hle : G.inducedBicliqueNum ≤ t - 1 := by
    rw [inducedBicliqueNum_def]
    refine csSup_le ⟨0, ⟨completeBipartiteGraphZeroEmb G⟩⟩ fun s hs ↦ ?_
    by_contra hgt
    exact hfree ((completeBipartiteGraphCastLEEmb (show t ≤ s by omega)).isIndContained.trans hs)
  omega

/-- Induced-subgraph monotonicity of `SimpleGraph.inducedBicliqueNum`. -/
theorem Embedding.inducedBicliqueNum_le [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) : G.inducedBicliqueNum ≤ H.inducedBicliqueNum := by
  rw [inducedBicliqueNum_def]
  exact csSup_le ⟨0, ⟨completeBipartiteGraphZeroEmb G⟩⟩ fun _ ht ↦
    le_inducedBicliqueNum (ht.trans f.isIndContained)

/-- Graph isomorphism invariance of `SimpleGraph.inducedBicliqueNum`. -/
theorem Iso.inducedBicliqueNum_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.inducedBicliqueNum = H.inducedBicliqueNum :=
  le_antisymm e.toEmbedding.inducedBicliqueNum_le e.symm.toEmbedding.inducedBicliqueNum_le

/-- **Polynomial Biclique-Free Tree-Independence Conjecture** (Lima et al., ESA 2024; Abrishami et
al., SIAM J. Discrete Math. 2025): for every integer `μ ≥ 1`, there exists `p : Polynomial ℝ` such
that every finite induced-`K_{t, t}`-free (`t ≥ 1`) graph `G` with
`G.inducedMatchingTreewidth ≤ μ` satisfies `(G.treeIndepNum : ℝ) ≤ p.eval (t : ℝ)`. -/
def InducedMatchingTreewidthPolyBicliqueConjecture : Prop :=
  ∀ μ : ℕ, 1 ≤ μ → ∃ p : Polynomial ℝ,
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (t : ℕ), 1 ≤ t →
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
      G.inducedMatchingTreewidth ≤ μ → (G.treeIndepNum : ℝ) ≤ p.eval (t : ℝ)

/-- Definitional expansion of `SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture`. -/
lemma inducedMatchingTreewidthPolyBicliqueConjecture_def :
    InducedMatchingTreewidthPolyBicliqueConjecture.{u} =
      (∀ μ : ℕ, 1 ≤ μ → ∃ p : Polynomial ℝ,
        ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (t : ℕ), 1 ≤ t →
          G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
          G.inducedMatchingTreewidth ≤ μ → (G.treeIndepNum : ℝ) ≤ p.eval (t : ℝ)) := by rfl

/-- Characterization of `SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture`. -/
@[simp, grind =]
lemma inducedMatchingTreewidthPolyBicliqueConjecture_iff :
    InducedMatchingTreewidthPolyBicliqueConjecture.{u} ↔
      ∀ μ : ℕ, 1 ≤ μ → ∃ p : Polynomial ℝ,
        ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (t : ℕ), 1 ≤ t →
          G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
          G.inducedMatchingTreewidth ≤ μ → (G.treeIndepNum : ℝ) ≤ p.eval (t : ℝ) := Iff.rfl

/-- **Polynomial Induced-Biclique-Number Tree-Independence Conjecture**: for every integer `μ ≥ 1`,
there exists `p : Polynomial ℝ` such that every finite graph `G` with
`G.inducedMatchingTreewidth ≤ μ` satisfies `(G.treeIndepNum : ℝ) ≤ p.eval (G.inducedBicliqueNum :
ℝ)`. -/
def InducedMatchingTreewidthBicliqueNumPolyConjecture : Prop :=
  ∀ μ : ℕ, 1 ≤ μ → ∃ p : Polynomial ℝ,
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.inducedMatchingTreewidth ≤ μ → (G.treeIndepNum : ℝ) ≤ p.eval (G.inducedBicliqueNum : ℝ)

/-- Definitional expansion of `SimpleGraph.InducedMatchingTreewidthBicliqueNumPolyConjecture`. -/
lemma inducedMatchingTreewidthBicliqueNumPolyConjecture_def :
    InducedMatchingTreewidthBicliqueNumPolyConjecture.{u} =
      (∀ μ : ℕ, 1 ≤ μ → ∃ p : Polynomial ℝ,
        ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
          G.inducedMatchingTreewidth ≤ μ →
          (G.treeIndepNum : ℝ) ≤ p.eval (G.inducedBicliqueNum : ℝ)) := by rfl

/-- Characterization of `SimpleGraph.InducedMatchingTreewidthBicliqueNumPolyConjecture`. -/
@[simp, grind =]
lemma inducedMatchingTreewidthBicliqueNumPolyConjecture_iff :
    InducedMatchingTreewidthBicliqueNumPolyConjecture.{u} ↔
      ∀ μ : ℕ, 1 ≤ μ → ∃ p : Polynomial ℝ,
        ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
          G.inducedMatchingTreewidth ≤ μ →
          (G.treeIndepNum : ℝ) ≤ p.eval (G.inducedBicliqueNum : ℝ) := Iff.rfl

private lemma exists_monotone_nonneg_majorant_poly (q : Polynomial ℝ) :
    ∃ r : Polynomial ℝ, ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → q.eval x ≤ r.eval y := by
  have eval_sum (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (z : ℝ) :
      (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.C |q.coeff i| * Polynomial.X ^ i,
    fun x y hx hxy ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, eval_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact (mul_le_mul_of_nonneg_right (le_abs_self (q.coeff i)) (pow_nonneg hx i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (abs_nonneg _))

/-- Equivalence of the `K_{t, t}`-free and `inducedBicliqueNum` polynomial tree-independence
conjectures via polynomial shift `p(X + 1)` and nonnegative-coefficient majorization. -/
theorem inducedMatchingTreewidthPolyBicliqueConjecture_iff_bicliqueNumPoly :
    InducedMatchingTreewidthPolyBicliqueConjecture.{u} ↔
      InducedMatchingTreewidthBicliqueNumPolyConjecture.{u} := by
  refine ⟨fun hConj μ hμ ↦ ?_, fun hConj μ hμ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hConj μ hμ
    refine ⟨p.comp (Polynomial.X + 1), fun {V} _ G htw ↦ ?_⟩
    have hfree :=
      (inducedBicliqueNum_lt_iff_isInducedSubgraphFree (Nat.le_add_left 1 _)).mp
        (Nat.lt_succ_self G.inducedBicliqueNum)
    simpa [Polynomial.eval_comp, Nat.cast_add] using
      hp G (G.inducedBicliqueNum + 1) (Nat.le_add_left 1 _) hfree htw
  · obtain ⟨q, hq⟩ := hConj μ hμ
    obtain ⟨r, hr⟩ := exists_monotone_nonneg_majorant_poly q
    refine ⟨r, fun {V} _ G t ht hfree htw ↦ ?_⟩
    have hlt := (inducedBicliqueNum_lt_iff_isInducedSubgraphFree ht).mpr hfree
    exact (hq G htw).trans (hr (Nat.cast_nonneg _) (by exact_mod_cast hlt.le))

/-- On a finite vertex type, `G.chromaticNumber` is finite (`≠ ⊤`). -/
theorem chromaticNumber_ne_top_of_finite [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ := by
  let _ : Fintype V := Fintype.ofFinite V
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩

/-- On a finite vertex type, `G.chromaticNumber.toNat ≤ k` if and only if `G.Colorable k`. -/
theorem chromaticNumber_toNat_le_iff_colorable [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.chromaticNumber.toNat ≤ k ↔ G.Colorable k := by
  have htop := chromaticNumber_ne_top_of_finite G
  rw [← chromaticNumber_le_iff_colorable]
  conv_rhs => rw [← ENat.natCast_toNat htop]
  exact Nat.cast_le.symm

/-- **Polynomial `χ`-Boundedness Conjecture for Bounded Induced Matching Treewidth** (Lima et al.,
ESA 2024): for every integer `μ ≥ 1`, there exists `p : Polynomial ℝ` such that every finite graph
`G` with `G.inducedMatchingTreewidth ≤ μ` and `G.cliqueNum ≤ ω` satisfies
`(G.chromaticNumber.toNat : ℝ) ≤ p.eval (ω : ℝ)`. -/
def InducedMatchingTreewidthPolyChiBoundedConjecture : Prop :=
  ∀ μ : ℕ, 1 ≤ μ → ∃ p : Polynomial ℝ,
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (ω : ℕ),
      G.inducedMatchingTreewidth ≤ μ → G.cliqueNum ≤ ω →
      (G.chromaticNumber.toNat : ℝ) ≤ p.eval (ω : ℝ)

/-- Definitional expansion of `SimpleGraph.InducedMatchingTreewidthPolyChiBoundedConjecture`. -/
lemma inducedMatchingTreewidthPolyChiBoundedConjecture_def :
    InducedMatchingTreewidthPolyChiBoundedConjecture.{u} =
      (∀ μ : ℕ, 1 ≤ μ → ∃ p : Polynomial ℝ,
        ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (ω : ℕ),
          G.inducedMatchingTreewidth ≤ μ → G.cliqueNum ≤ ω →
          (G.chromaticNumber.toNat : ℝ) ≤ p.eval (ω : ℝ)) := by rfl

/-- Characterization of `SimpleGraph.InducedMatchingTreewidthPolyChiBoundedConjecture`. -/
@[simp, grind =]
lemma inducedMatchingTreewidthPolyChiBoundedConjecture_iff :
    InducedMatchingTreewidthPolyChiBoundedConjecture.{u} ↔
      ∀ μ : ℕ, 1 ≤ μ → ∃ p : Polynomial ℝ,
        ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (ω : ℕ),
          G.inducedMatchingTreewidth ≤ μ → G.cliqueNum ≤ ω →
          (G.chromaticNumber.toNat : ℝ) ≤ p.eval (ω : ℝ) := Iff.rfl

/-- `Colorable` elimination of `SimpleGraph.InducedMatchingTreewidthPolyChiBoundedConjecture`. -/
theorem InducedMatchingTreewidthPolyChiBoundedConjecture.exists_poly_colorable
    (hConj : InducedMatchingTreewidthPolyChiBoundedConjecture.{u}) {μ : ℕ} (hμ : 1 ≤ μ) :
    ∃ p : Polynomial ℝ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (ω : ℕ),
      G.inducedMatchingTreewidth ≤ μ → G.cliqueNum ≤ ω → G.Colorable ⌊p.eval (ω : ℝ)⌋₊ := by
  obtain ⟨p, hp⟩ := hConj μ hμ
  exact ⟨p, fun {V} _ G ω htw hω ↦
    chromaticNumber_toNat_le_iff_colorable.mp (Nat.le_floor (hp G ω htw hω))⟩

end InducedBicliqueAndConjectures

end SimpleGraph
