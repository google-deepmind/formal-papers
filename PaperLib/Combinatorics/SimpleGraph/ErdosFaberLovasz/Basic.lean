module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.EdgeColoring.Vizing
import Mathlib.Tactic.FinCases

/-!
# Foundations of the Erdős–Faber–Lovász Conjecture

This module develops the graph-theoretic foundations of the Erdős–Faber–Lovász (EFL) conjecture on
canonical Mathlib `SimpleGraph` carriers:

1. **Linear $n$-clique families (`SimpleGraph.IsLinearNCliqueFamily`)**: families of `n` cliques of
   size `n` covering `V`, generating all edges of `G`, and intersecting pairwise in at most one
   vertex, together with clique extraction, finiteness, chromatic-number lower bound
   $\chi(G) \ge n$, isomorphism transport, and index permutation.
2. **Clique incidence, shared, and unshared vertices (`SimpleGraph.cliqueIndices`,
   `SimpleGraph.sharedVertices`, `SimpleGraph.unsharedVertices`,
   `SimpleGraph.HasSharedMultiplicityTwo`)**: the per-clique shared-vertex bound
   $|Q_i \cap S| \le n - 1$, nonemptiness of $Q_i \cap U$, non-adjacency across distinct cliques at
   unshared vertices, the quadratic bound $|S| \le \binom{n}{2}$, and equality characterization via
   multiplicity `2` and pairwise intersection.
3. **Coloring extension from shared vertices**: extending any `n`-coloring of
   `G.induce (sharedVertices Q)` to `G`, yielding $\chi(G) = n$ if and only if
   `G.induce (sharedVertices Q)` is `n`-colorable (for `1 ≤ n`).
4. **The EFL graph class and open conjecture (`SimpleGraph.IsEFLGraph`,
   `SimpleGraph.ErdosFaberLovaszFor`, `SimpleGraph.ErdosFaberLovaszConjecture`)**: isomorphism
   invariance, universe polymorphism, base cases `n = 1, 2`, and the formal statement of the
   Erdős–Faber–Lovász conjecture.
5. **Multiplicity-2 case via Vizing's theorem**: when every shared vertex lies in exactly two
   cliques (`HasSharedMultiplicityTwo Q`) and `1 ≤ n`, constructing the line-graph homomorphism
   `G.induce (sharedVertices Q) →g (⊤ : SimpleGraph (Fin n)).lineGraph` and applying Vizing's
   theorem (`SimpleGraph.colorable_lineGraph_maxDegree_add_one`) to prove $\chi(G) = n$.
6. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` `n = 3` witnesses (a triangle of
   triangles satisfying `HasSharedMultiplicityTwo` and a `3`-triangle sunflower violating it) plus
   a negative `IsEFLGraph` witness.

## Main declarations

All declarations below are in the `SimpleGraph` namespace:

- `IsLinearNCliqueFamily`, `isLinearNCliqueFamily_iff`, `IsLinearNCliqueFamily.isClique`,
  `IsLinearNCliqueFamily.isNClique`, `IsLinearNCliqueFamily.inter_card_le_one`,
  `IsLinearNCliqueFamily.finite_vertices`, `IsLinearNCliqueFamily.le_chromaticNumber`,
  `IsLinearNCliqueFamily.map_iso`, `IsLinearNCliqueFamily.comp_equiv`.
- `cliqueIndices`, `mem_cliqueIndices`, `sharedVertices`, `sharedVertices_def`,
  `mem_sharedVertices`, `mem_sharedVertices_iff_two_le_card_cliqueIndices`, `unsharedVertices`,
  `unsharedVertices_def`, `mem_unsharedVertices`,
  `IsLinearNCliqueFamily.existsUnique_mem_of_mem_unsharedVertices`,
  `IsLinearNCliqueFamily.card_clique_inter_sharedVertices_le`,
  `IsLinearNCliqueFamily.nonempty_clique_inter_unsharedVertices`,
  `IsLinearNCliqueFamily.not_adj_of_mem_unsharedVertices_of_ne_index`,
  `IsLinearNCliqueFamily.ncard_sharedVertices_le_choose_two`, `HasSharedMultiplicityTwo`,
  `hasSharedMultiplicityTwo_def`, `hasSharedMultiplicityTwo_iff_exists_unique_pair`,
  `IsLinearNCliqueFamily.ncard_sharedVertices_eq_choose_two_iff`.
- `IsLinearNCliqueFamily.colorable_of_colorable_induce_sharedVertices`,
  `IsLinearNCliqueFamily.chromaticNumber_eq_of_colorable_induce_sharedVertices`,
  `IsLinearNCliqueFamily.chromaticNumber_eq_iff_colorable_induce_sharedVertices`.
- `IsEFLGraph`, `isEFLGraph_def`, `isEFLGraph_iff`, `Iso.isEFLGraph_iff`, `IsEFLGraph.finite`,
  `IsEFLGraph.le_chromaticNumber`, `ErdosFaberLovaszFor`, `erdosFaberLovaszFor_def`,
  `erdosFaberLovaszFor_iff_universe`, `erdosFaberLovaszFor_one`, `erdosFaberLovaszFor_two`,
  `ErdosFaberLovaszConjecture`, `erdosFaberLovaszConjecture_def`.
- `IsLinearNCliqueFamily.colorable_induce_sharedVertices_of_hasSharedMultiplicityTwo_via_vizing`,
  `IsLinearNCliqueFamily.chromaticNumber_eq_of_hasSharedMultiplicityTwo_via_vizing`.

## References

* John Baptist Gauci, Jean Paul Zerafa, *The Erd\H{o}s--Faber--Lov\'{a}sz Conjecture revisited*,
  arXiv:2103.00875 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Linear $n$-Clique Families -/

section LinearNCliqueFamily

variable {V W : Type*}

/-- A family `Q : Fin n → Finset V` is a **linear `n`-clique family** on `G : SimpleGraph V` if
the sets `Q i` cover `V`, determine the edge set of `G` (each `Q i` is a clique and every edge
lies inside some `Q i`), each `Q i` has cardinality `n`, and distinct members `Q i` and `Q j`
intersect in at most one vertex. -/
structure IsLinearNCliqueFamily (G : SimpleGraph V) {n : ℕ} (Q : Fin n → Finset V) : Prop where
  /-- Every vertex belongs to at least one clique `Q i`. -/
  cover : ∀ v : V, ∃ i : Fin n, v ∈ Q i
  /-- Two vertices are adjacent in `G` iff they are distinct and share a clique `Q i`. -/
  adj_iff : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ ∃ i : Fin n, u ∈ Q i ∧ v ∈ Q i
  /-- Every clique `Q i` has cardinality `n`. -/
  card_eq : ∀ i : Fin n, (Q i).card = n
  /-- Any two distinct cliques `Q i` and `Q j` share at most one vertex. -/
  inter_subsingleton : ∀ ⦃i j : Fin n⦄, i ≠ j → ((Q i : Set V) ∩ (Q j : Set V)).Subsingleton

/-- Equivalence unfolding `SimpleGraph.IsLinearNCliqueFamily` into its four defining conditions. -/
theorem isLinearNCliqueFamily_iff {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V} :
    G.IsLinearNCliqueFamily Q ↔
      (∀ v : V, ∃ i : Fin n, v ∈ Q i) ∧
      (∀ u v : V, G.Adj u v ↔ u ≠ v ∧ ∃ i : Fin n, u ∈ Q i ∧ v ∈ Q i) ∧
      (∀ i : Fin n, (Q i).card = n) ∧
      (∀ ⦃i j : Fin n⦄, i ≠ j → ((Q i : Set V) ∩ (Q j : Set V)).Subsingleton) :=
  ⟨fun h ↦ ⟨h.cover, h.adj_iff, h.card_eq, h.inter_subsingleton⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Each member `Q i` of a linear `n`-clique family on `G` is a clique in `G`. -/
theorem IsLinearNCliqueFamily.isClique {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (i : Fin n) : G.IsClique (Q i : Set V) :=
  fun _ hu _ hv huv ↦ (hQ.adj_iff _ _).mpr ⟨huv, i, hu, hv⟩

/-- Each member `Q i` of a linear `n`-clique family on `G` is an `n`-clique in `G`. -/
theorem IsLinearNCliqueFamily.isNClique {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (i : Fin n) : G.IsNClique n (Q i) :=
  ⟨hQ.isClique i, hQ.card_eq i⟩

/-- Distinct cliques `Q i` and `Q j` in a linear `n`-clique family intersect in at most one
vertex (finset-cardinality form). -/
theorem IsLinearNCliqueFamily.inter_card_le_one [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) {i j : Fin n} (hij : i ≠ j) :
    (Q i ∩ Q j).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_inter] at ha hb
  exact hQ.inter_subsingleton hij ha hb

/-- Every graph admitting a linear `n`-clique family has a finite vertex set. -/
theorem IsLinearNCliqueFamily.finite_vertices {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) : Finite V :=
  Set.finite_univ_iff.mp <| (Set.finite_iUnion fun i ↦ (Q i).finite_toSet).subset
    fun v _ ↦ Set.mem_iUnion.mpr (hQ.cover v)

/-- For `1 ≤ n`, any graph admitting a linear `n`-clique family has chromatic number at least `n`.
-/
theorem IsLinearNCliqueFamily.le_chromaticNumber {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ G.chromaticNumber := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hcl := (hQ.isNClique i₀).isClique.card_le_chromaticNumber
  rwa [hQ.card_eq i₀] at hcl

/-- Transport of a linear `n`-clique family along a graph isomorphism `e : G ≃g H`. -/
theorem IsLinearNCliqueFamily.map_iso {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) (e : G ≃g H) :
    H.IsLinearNCliqueFamily (fun i ↦ (Q i).map e.toEquiv.toEmbedding) := by
  refine ⟨fun w ↦ ?_, fun u v ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hQ.cover (e.symm w)
    exact ⟨i, Finset.mem_map.mpr ⟨e.symm w, hi, e.apply_symm_apply w⟩⟩
  · rw [← e.symm.map_adj_iff, hQ.adj_iff]
    simp only [ne_eq, e.symm.injective.eq_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    refine and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr ?_ ?_
    · exact ⟨fun h ↦ ⟨e.symm u, h, e.apply_symm_apply u⟩,
        fun ⟨a, ha, hau⟩ ↦ by simpa [← hau] using ha⟩
    · exact ⟨fun h ↦ ⟨e.symm v, h, e.apply_symm_apply v⟩,
        fun ⟨b, hb, hbv⟩ ↦ by simpa [← hbv] using hb⟩
  · rw [Finset.card_map, hQ.card_eq i]
  · simp only [Finset.coe_map, Equiv.coe_toEmbedding]
    rw [← Set.image_inter e.toEquiv.injective]
    exact (hQ.inter_subsingleton hij).image _

/-- Reindexing a linear `n`-clique family along a permutation `σ : Fin n ≃ Fin n`. -/
theorem IsLinearNCliqueFamily.comp_equiv {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q) (σ : Fin n ≃ Fin n) :
    G.IsLinearNCliqueFamily (Q ∘ σ) := by
  refine ⟨fun v ↦ ?_, fun u v ↦ ?_, fun i ↦ hQ.card_eq (σ i), fun i j hij ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hQ.cover v
    exact ⟨σ.symm i, by simpa using hi⟩
  · rw [hQ.adj_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨i, hi, hj⟩ ↦ ⟨σ.symm i, ?_, ?_⟩,
      fun ⟨i, hi, hj⟩ ↦ ⟨σ i, hi, hj⟩⟩ <;> simpa using ‹_›
  · exact hQ.inter_subsingleton (σ.injective.ne hij)

end LinearNCliqueFamily

/-! ### 2. Clique Incidence, Shared Vertices, and Unshared Vertices -/

section SharedAndUnshared

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}

/-- The finite set of clique indices `i : Fin n` containing vertex `v`. -/
noncomputable def cliqueIndices {n : ℕ} (Q : Fin n → Finset V) (v : V) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i ↦ v ∈ Q i)

/-- Membership in `SimpleGraph.cliqueIndices`. -/
@[simp, grind =]
theorem mem_cliqueIndices {v : V} {i : Fin n} : i ∈ cliqueIndices Q v ↔ v ∈ Q i := by
  classical simp [cliqueIndices]

/-- The set of **shared vertices** of a family `Q : Fin n → Finset V`: vertices belonging to at
least two distinct cliques of `Q`. -/
@[expose] def sharedVertices {n : ℕ} (Q : Fin n → Finset V) : Set V :=
  { v : V | ∃ i j : Fin n, i ≠ j ∧ v ∈ Q i ∧ v ∈ Q j }

/-- Definitional expansion of `SimpleGraph.sharedVertices`. -/
lemma sharedVertices_def (Q : Fin n → Finset V) :
    sharedVertices Q = { v : V | ∃ i j : Fin n, i ≠ j ∧ v ∈ Q i ∧ v ∈ Q j } :=
  rfl

/-- Membership characterization of `SimpleGraph.sharedVertices`. -/
theorem mem_sharedVertices {v : V} :
    v ∈ sharedVertices Q ↔ ∃ i j : Fin n, i ≠ j ∧ v ∈ Q i ∧ v ∈ Q j :=
  Iff.rfl

/-- A vertex is shared iff it belongs to at least two cliques in `Q`. -/
theorem mem_sharedVertices_iff_two_le_card_cliqueIndices {v : V} :
    v ∈ sharedVertices Q ↔ 2 ≤ (cliqueIndices Q v).card := by
  rw [show (2 : ℕ) ≤ (cliqueIndices Q v).card ↔ 1 < (cliqueIndices Q v).card by omega,
    Finset.one_lt_card, mem_sharedVertices]
  simp only [mem_cliqueIndices]
  exact ⟨fun ⟨i, j, hij, hi, hj⟩ ↦ ⟨i, hi, j, hj, hij⟩,
    fun ⟨i, hi, j, hj, hij⟩ ↦ ⟨i, j, hij, hi, hj⟩⟩

/-- The set of **unshared vertices** of a family `Q : Fin n → Finset V`: the complement of
`SimpleGraph.sharedVertices Q`. -/
@[expose] def unsharedVertices {n : ℕ} (Q : Fin n → Finset V) : Set V :=
  (sharedVertices Q)ᶜ

/-- Definitional expansion of `SimpleGraph.unsharedVertices`. -/
lemma unsharedVertices_def (Q : Fin n → Finset V) :
    unsharedVertices Q = (sharedVertices Q)ᶜ :=
  rfl

/-- Membership characterization of `SimpleGraph.unsharedVertices` as non-membership in two distinct
cliques. -/
theorem mem_unsharedVertices {v : V} :
    v ∈ unsharedVertices Q ↔ ∀ i j : Fin n, i ≠ j → v ∈ Q i → v ∉ Q j := by
  simp only [unsharedVertices, Set.mem_compl_iff, mem_sharedVertices, not_exists, not_and]

/-- Untransformed complement characterization of `SimpleGraph.unsharedVertices`. -/
theorem mem_unsharedVertices_iff_notMem_sharedVertices {v : V} :
    v ∈ unsharedVertices Q ↔ v ∉ sharedVertices Q :=
  Iff.rfl

/-- Every unshared vertex in a linear `n`-clique family belongs to a unique clique `Q i`. -/
theorem IsLinearNCliqueFamily.existsUnique_mem_of_mem_unsharedVertices
    (hQ : G.IsLinearNCliqueFamily Q) {v : V} (hv : v ∈ unsharedVertices Q) :
    ∃! i : Fin n, v ∈ Q i := by
  obtain ⟨i, hi⟩ := hQ.cover v
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hij
  exact (mem_unsharedVertices.mp hv) j i hij hj hi

/-- Each clique `Q i` in a linear `n`-clique family contains at most `n - 1` shared vertices. -/
theorem IsLinearNCliqueFamily.card_clique_inter_sharedVertices_le
    (hQ : G.IsLinearNCliqueFamily Q) (i : Fin n) :
    ((Q i : Set V) ∩ sharedVertices Q).ncard ≤ n - 1 := by
  classical
  let f : V → Fin n := fun v ↦
    if h : ∃ j : Fin n, j ≠ i ∧ v ∈ Q j then h.choose else i
  have hf_maps : ∀ v ∈ (Q i : Set V) ∩ sharedVertices Q, f v ∈ ({i} : Set (Fin n))ᶜ := by
    rintro v ⟨_, j₁, j₂, hjne, hv₁, hv₂⟩
    have hex : ∃ j : Fin n, j ≠ i ∧ v ∈ Q j := by
      by_cases h1 : j₁ = i
      · exact ⟨j₂, fun h2 ↦ hjne (h1.trans h2.symm), hv₂⟩
      · exact ⟨j₁, h1, hv₁⟩
    simpa [f, hex] using hex.choose_spec.1
  have hf_inj : Set.InjOn f ((Q i : Set V) ∩ sharedVertices Q) := by
    rintro u ⟨hui, huS⟩ v ⟨hvi, hvS⟩ huv
    have hexu : ∃ j : Fin n, j ≠ i ∧ u ∈ Q j := by
      obtain ⟨j₁, j₂, hjne, hu₁, hu₂⟩ := huS
      by_cases h1 : j₁ = i
      · exact ⟨j₂, fun h2 ↦ hjne (h1.trans h2.symm), hu₂⟩
      · exact ⟨j₁, h1, hu₁⟩
    have hexv : ∃ j : Fin n, j ≠ i ∧ v ∈ Q j := by
      obtain ⟨j₁, j₂, hjne, hv₁, hv₂⟩ := hvS
      by_cases h1 : j₁ = i
      · exact ⟨j₂, fun h2 ↦ hjne (h1.trans h2.symm), hv₂⟩
      · exact ⟨j₁, h1, hv₁⟩
    have hu_eq : f u = hexu.choose := by simp [f, hexu]
    have hv_eq : f v = hexv.choose := by simp [f, hexv]
    have hmem_v : v ∈ Q hexu.choose := by
      rw [← hu_eq, huv, hv_eq]
      exact hexv.choose_spec.2
    exact hQ.inter_subsingleton hexu.choose_spec.1 ⟨hexu.choose_spec.2, hui⟩ ⟨hmem_v, hvi⟩
  calc ((Q i : Set V) ∩ sharedVertices Q).ncard
      ≤ ({i} : Set (Fin n))ᶜ.ncard := Set.ncard_le_ncard_of_injOn f hf_maps hf_inj
    _ = n - 1 := by simp [Set.ncard_compl]

/-- Every clique `Q i` in a linear `n`-clique family contains at least one unshared vertex. -/
theorem IsLinearNCliqueFamily.nonempty_clique_inter_unsharedVertices
    (hQ : G.IsLinearNCliqueFamily Q) (i : Fin n) :
    ((Q i : Set V) ∩ unsharedVertices Q).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : (Q i : Set V) ⊆ sharedVertices Q := fun v hv ↦ by
    by_contra hnu
    exact Set.eq_empty_iff_forall_notMem.mp h v ⟨hv, hnu⟩
  have hle := hQ.card_clique_inter_sharedVertices_le i
  rw [Set.inter_eq_left.mpr hsub, Set.ncard_coe_finset, hQ.card_eq i] at hle
  have hpos : 0 < n := Fin.pos i
  omega

/-- An unshared vertex `u ∈ Q i` has no neighbors in `G` outside `Q i`. -/
theorem IsLinearNCliqueFamily.not_adj_of_mem_unsharedVertices_of_ne_index
    (hQ : G.IsLinearNCliqueFamily Q) {u v : V} {i : Fin n}
    (huU : u ∈ unsharedVertices Q) (hui : u ∈ Q i) (hvi : v ∉ Q i) : ¬ G.Adj u v := by
  intro hadj
  obtain ⟨_, j, huj, hvj⟩ := (hQ.adj_iff u v).mp hadj
  have hij : i = j := by
    by_contra hne
    exact (mem_unsharedVertices.mp huU) i j hne hui huj
  exact hvi (hij ▸ hvj)

private noncomputable def sharedEdge {n : ℕ} (Q : Fin n → Finset V) {v : V}
    (hv : v ∈ sharedVertices Q) : (⊤ : SimpleGraph (Fin n)).edgeSet := by
  classical
  exact ⟨s(hv.choose, hv.choose_spec.choose), hv.choose_spec.choose_spec.1⟩

private lemma mem_sharedEdge_iff_mem {n : ℕ} (Q : Fin n → Finset V) {v : V}
    (hv : v ∈ sharedVertices Q) {k : Fin n} (hk : k ∈ (sharedEdge Q hv : Sym2 (Fin n))) :
    v ∈ Q k := by
  have hk' : k = hv.choose ∨ k = hv.choose_spec.choose := by
    simpa [sharedEdge, Sym2.mem_iff] using hk
  rcases hk' with rfl | rfl
  · exact hv.choose_spec.choose_spec.2.1
  · exact hv.choose_spec.choose_spec.2.2

private lemma sharedEdge_injOn (hQ : G.IsLinearNCliqueFamily Q) :
    Set.InjOn (fun v : sharedVertices Q ↦ sharedEdge Q v.property) Set.univ := by
  intro u _ v _ huv
  have hval : (sharedEdge Q u.property : Sym2 (Fin n)) = (sharedEdge Q v.property : Sym2 (Fin n)) :=
    congrArg Subtype.val huv
  let iu := u.property.choose
  let ju := u.property.choose_spec.choose
  have hne : iu ≠ ju := u.property.choose_spec.choose_spec.1
  have hiu_v : v.val ∈ Q iu :=
    mem_sharedEdge_iff_mem Q v.property (hval ▸ by simp [sharedEdge, iu])
  have hju_v : v.val ∈ Q ju :=
    mem_sharedEdge_iff_mem Q v.property (hval ▸ by simp [sharedEdge, ju])
  exact Subtype.ext (hQ.inter_subsingleton hne
    ⟨u.property.choose_spec.choose_spec.2.1, u.property.choose_spec.choose_spec.2.2⟩ ⟨hiu_v, hju_v⟩)

private lemma ncard_edgeSet_top_fin (m : ℕ) :
    ((⊤ : SimpleGraph (Fin m)).edgeSet).ncard = m.choose 2 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- The total number of shared vertices in a linear `n`-clique family is at most `n.choose 2`. -/
theorem IsLinearNCliqueFamily.ncard_sharedVertices_le_choose_two
    (hQ : G.IsLinearNCliqueFamily Q) :
    (sharedVertices Q).ncard ≤ n.choose 2 := by
  have hfin : Finite V := hQ.finite_vertices
  have hfintype_S : Fintype (sharedVertices Q) := Fintype.ofFinite _
  have hfintype_E : Fintype ((⊤ : SimpleGraph (Fin n)).edgeSet) := Fintype.ofFinite _
  let f : sharedVertices Q → (⊤ : SimpleGraph (Fin n)).edgeSet := fun v ↦ sharedEdge Q v.property
  have hinj : Function.Injective f := fun u v h ↦
    sharedEdge_injOn hQ (Set.mem_univ u) (Set.mem_univ v) h
  rw [← Nat.card_coe_set_eq, ← ncard_edgeSet_top_fin n, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hinj

/-- Predicate asserting that every shared vertex of `Q` belongs to exactly two cliques. -/
def HasSharedMultiplicityTwo {n : ℕ} (Q : Fin n → Finset V) : Prop :=
  ∀ v ∈ sharedVertices Q, (cliqueIndices Q v).card = 2

/-- Definitional expansion of `SimpleGraph.HasSharedMultiplicityTwo`. -/
lemma hasSharedMultiplicityTwo_def (Q : Fin n → Finset V) :
    HasSharedMultiplicityTwo Q ↔ ∀ v ∈ sharedVertices Q, (cliqueIndices Q v).card = 2 :=
  Iff.rfl

/-- A family `Q` has shared multiplicity `2` iff every shared vertex lies in a unique ordered
pair `Q i`, `Q j` (`i < j`). -/
theorem hasSharedMultiplicityTwo_iff_exists_unique_pair (Q : Fin n → Finset V) :
    HasSharedMultiplicityTwo Q ↔
      ∀ v ∈ sharedVertices Q, ∃ i j : Fin n, i < j ∧ ∀ k : Fin n, v ∈ Q k ↔ k = i ∨ k = j := by
  constructor
  · intro hmult v hv
    obtain ⟨a, b, hab, hcard⟩ := Finset.card_eq_two.mp (hmult v hv)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨a, b, hlt, fun k ↦ ?_⟩
      rw [← mem_cliqueIndices, hcard, Finset.mem_insert, Finset.mem_singleton]
    · refine ⟨b, a, hgt, fun k ↦ ?_⟩
      rw [← mem_cliqueIndices, hcard, Finset.mem_insert, Finset.mem_singleton, or_comm]
  · intro h v hv
    obtain ⟨i, j, hij, hmem⟩ := h v hv
    have hcl : cliqueIndices Q v = {i, j} := by
      ext k
      simp only [mem_cliqueIndices, Finset.mem_insert, Finset.mem_singleton]
      exact hmem k
    rw [hcl, Finset.card_pair hij.ne]

private lemma mem_sharedEdge_iff_mem_of_hasSharedMultiplicityTwo {n : ℕ}
    (Q : Fin n → Finset V) (hmult : HasSharedMultiplicityTwo Q) {v : V}
    (hv : v ∈ sharedVertices Q) (k : Fin n) :
    k ∈ (sharedEdge Q hv : Sym2 (Fin n)) ↔ v ∈ Q k := by
  constructor
  · exact mem_sharedEdge_iff_mem Q hv
  · intro hvk
    have hsub : ({hv.choose, hv.choose_spec.choose} : Finset (Fin n)) ⊆ cliqueIndices Q v := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact mem_cliqueIndices.mpr hv.choose_spec.choose_spec.2.1
      · exact mem_cliqueIndices.mpr hv.choose_spec.choose_spec.2.2
    have heq : ({hv.choose, hv.choose_spec.choose} : Finset (Fin n)) = cliqueIndices Q v :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [hmult v hv, Finset.card_pair hv.choose_spec.choose_spec.1])
    have hk' : k ∈ ({hv.choose, hv.choose_spec.choose} : Finset (Fin n)) :=
      heq ▸ mem_cliqueIndices.mpr hvk
    simpa [sharedEdge, Sym2.mem_iff] using hk'

/-- The bound `(sharedVertices Q).ncard ≤ n.choose 2` is attained with equality iff `Q` has shared
multiplicity `2` and every pair of distinct cliques `Q i`, `Q j` intersects nonemptily. -/
theorem IsLinearNCliqueFamily.ncard_sharedVertices_eq_choose_two_iff
    (hQ : G.IsLinearNCliqueFamily Q) :
    (sharedVertices Q).ncard = n.choose 2 ↔
      HasSharedMultiplicityTwo Q ∧
        ∀ i j : Fin n, i ≠ j → ((Q i : Set V) ∩ (Q j : Set V)).Nonempty := by
  have hfinV : Finite V := hQ.finite_vertices
  let f : sharedVertices Q → (⊤ : SimpleGraph (Fin n)).edgeSet := fun v ↦ sharedEdge Q v.property
  have hinj : Function.Injective f := fun u v h ↦
    sharedEdge_injOn hQ (Set.mem_univ u) (Set.mem_univ v) h
  have hcard_S : Nat.card (sharedVertices Q) = (sharedVertices Q).ncard :=
    Nat.card_coe_set_eq _
  have hcard_E : Nat.card ((⊤ : SimpleGraph (Fin n)).edgeSet) = n.choose 2 := by
    rw [Nat.card_coe_set_eq, ncard_edgeSet_top_fin]
  have hfintype_S : Fintype (sharedVertices Q) := Fintype.ofFinite _
  have hfintype_E : Fintype ((⊤ : SimpleGraph (Fin n)).edgeSet) := Fintype.ofFinite _
  constructor
  · intro heq
    have hcard_eq : Fintype.card (sharedVertices Q) =
        Fintype.card ((⊤ : SimpleGraph (Fin n)).edgeSet) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_S, hcard_E, heq]
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
    refine ⟨fun v hv ↦ ?_, fun i j hij ↦ ?_⟩
    · by_contra hne
      have hge2 := mem_sharedVertices_iff_two_le_card_cliqueIndices.mp hv
      have hgt2 : 2 < (cliqueIndices Q v).card := lt_of_le_of_ne hge2 (Ne.symm hne)
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt2
      let e₁ : (⊤ : SimpleGraph (Fin n)).edgeSet := ⟨s(a, b), hab⟩
      let e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet := ⟨s(a, c), hac⟩
      have he12 : e₁ ≠ e₂ := fun he ↦ by
        have hval := congrArg Subtype.val he
        simp only [e₁, e₂, Sym2.eq_iff] at hval
        rcases hval with ⟨_, hbc'⟩ | ⟨_, hba'⟩
        · exact hbc hbc'
        · exact hab hba'.symm
      have hex : ∃ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
          e ≠ f ⟨v, hv⟩ ∧ ∀ k ∈ (e : Sym2 (Fin n)), v ∈ Q k := by
        by_cases h1 : e₁ = f ⟨v, hv⟩
        · refine ⟨e₂, fun h2 ↦ he12 (h1.trans h2.symm), fun k hk ↦ ?_⟩
          simp only [e₂, Sym2.mem_iff] at hk
          rcases hk with rfl | rfl
          · exact mem_cliqueIndices.mp ha
          · exact mem_cliqueIndices.mp hc
        · refine ⟨e₁, h1, fun k hk ↦ ?_⟩
          simp only [e₁, Sym2.mem_iff] at hk
          rcases hk with rfl | rfl
          · exact mem_cliqueIndices.mp ha
          · exact mem_cliqueIndices.mp hb
      obtain ⟨e, hne_f, hmem_e⟩ := hex
      obtain ⟨w, hw_eq⟩ := hbij.2 e
      have hw_ne : w.val ≠ v := fun heq_w ↦ hne_f (hw_eq ▸ congrArg f (Subtype.ext heq_w))
      let iw := w.property.choose
      let jw := w.property.choose_spec.choose
      have hiw_mem : iw ∈ (e : Sym2 (Fin n)) := by
        rw [← hw_eq]; simp [f, sharedEdge, iw]
      have hjw_mem : jw ∈ (e : Sym2 (Fin n)) := by
        rw [← hw_eq]; simp [f, sharedEdge, jw]
      exact hw_ne (hQ.inter_subsingleton w.property.choose_spec.choose_spec.1
        ⟨w.property.choose_spec.choose_spec.2.1, w.property.choose_spec.choose_spec.2.2⟩
        ⟨hmem_e iw hiw_mem, hmem_e jw hjw_mem⟩)
    · obtain ⟨v, hv⟩ := hbij.2 ⟨s(i, j), hij⟩
      have hval : (sharedEdge Q v.property : Sym2 (Fin n)) = s(i, j) := congrArg Subtype.val hv
      exact ⟨v.val, mem_sharedEdge_iff_mem Q v.property (hval ▸ Sym2.mem_mk_left i j),
        mem_sharedEdge_iff_mem Q v.property (hval ▸ Sym2.mem_mk_right i j)⟩
  · rintro ⟨hmult, hinter⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ i j =>
      have hij : i ≠ j := by simpa using he
      obtain ⟨v, hvi, hvj⟩ := hinter i j hij
      have hvS : v ∈ sharedVertices Q := ⟨i, j, hij, hvi, hvj⟩
      refine ⟨⟨v, hvS⟩, Subtype.ext ?_⟩
      have hi_mem := (mem_sharedEdge_iff_mem_of_hasSharedMultiplicityTwo Q hmult hvS i).mpr hvi
      have hj_mem := (mem_sharedEdge_iff_mem_of_hasSharedMultiplicityTwo Q hmult hvS j).mpr hvj
      have hpair : s(i, j) = (sharedEdge Q hvS : Sym2 (Fin n)) := by
        rcases Sym2.mem_iff.mp hi_mem with h1 | h1 <;> rcases Sym2.mem_iff.mp hj_mem with h2 | h2
        · exact False.elim (hij (h1.trans h2.symm))
        · simp [sharedEdge, h1, h2]
        · simp [sharedEdge, h1, h2, Sym2.eq_swap]
        · exact False.elim (hij (h1.trans h2.symm))
      exact hpair.symm
    have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
    rw [← hcard_S, ← hcard_E]
    exact Nat.card_congr (Equiv.ofBijective f hbij)

end SharedAndUnshared

/-! ### 3. Coloring Extension from Shared Vertices -/

section SharedExtension

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}

/-- If the subgraph induced on the shared vertices of a linear `n`-clique family `Q` is
`n`-colorable, then `G` itself is `n`-colorable. -/
theorem IsLinearNCliqueFamily.colorable_of_colorable_induce_sharedVertices
    (hQ : G.IsLinearNCliqueFamily Q) (hcol : (G.induce (sharedVertices Q)).Colorable n) :
    G.Colorable n := by
  classical
  obtain ⟨c₀⟩ := hcol
  let Si : Fin n → Finset V := fun i ↦ (Q i).filter (fun v ↦ v ∈ sharedVertices Q)
  let Ui : Fin n → Finset V := fun i ↦ (Q i).filter (fun v ↦ v ∈ unsharedVertices Q)
  let usedColors : Fin n → Finset (Fin n) :=
    fun i ↦ (Si i).attach.image fun v ↦ c₀ ⟨v.val, (Finset.mem_filter.mp v.property).2⟩
  let unusedColors : Fin n → Finset (Fin n) := fun i ↦ (usedColors i)ᶜ
  have hc₀_inj : ∀ i : Fin n,
      Function.Injective (fun v : Si i ↦ c₀ ⟨v.val, (Finset.mem_filter.mp v.property).2⟩) := by
    intro i u v huv
    by_contra hne
    have hne_val : u.val ≠ v.val := fun h ↦ hne (Subtype.ext h)
    have hadj : (G.induce (sharedVertices Q)).Adj
        ⟨u.val, (Finset.mem_filter.mp u.property).2⟩ ⟨v.val, (Finset.mem_filter.mp v.property).2⟩ :=
      hQ.isClique i (Finset.mem_filter.mp u.property).1 (Finset.mem_filter.mp v.property).1 hne_val
    exact c₀.valid hadj huv
  have hcard_used : ∀ i : Fin n, (usedColors i).card = (Si i).card := fun i ↦ by
    dsimp only [usedColors]
    rw [Finset.card_image_of_injective _ (hc₀_inj i), Finset.card_attach]
  have hcard_part : ∀ i : Fin n, (Si i).card + (Ui i).card = n := fun i ↦ by
    have h := Finset.card_filter_add_card_filter_not (s := Q i) (p := fun v ↦ v ∈ sharedVertices Q)
    simpa only [Si, Ui, unsharedVertices, Set.mem_compl_iff, hQ.card_eq i] using h
  have hcard_unused : ∀ i : Fin n, Fintype.card (Ui i) = Fintype.card (unusedColors i) := by
    intro i
    dsimp only [unusedColors]
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard_used i]
    have := hcard_part i
    omega
  let φ : ∀ i : Fin n, Ui i ≃ unusedColors i := fun i ↦ Fintype.equivOfCardEq (hcard_unused i)
  let colFun : ∀ i : Fin n, V → Fin n := fun i v ↦
    if hv : v ∈ Ui i then (φ i ⟨v, hv⟩).val else ⟨0, Fin.pos i⟩
  have hcolFun_mem : ∀ {i : Fin n} {v : V} (hv : v ∈ Ui i),
      colFun i v ∈ unusedColors i := fun {i v} hv ↦ by
    simp only [colFun, hv, ↓reduceDIte]
    exact (φ i ⟨v, hv⟩).property
  let idxOf : ∀ {v : V}, v ∈ unsharedVertices Q → Fin n :=
    fun hv ↦ (hQ.existsUnique_mem_of_mem_unsharedVertices hv).exists.choose
  have idxOf_mem : ∀ {v : V} (hv : v ∈ unsharedVertices Q), v ∈ Ui (idxOf hv) := fun hv ↦
    Finset.mem_filter.mpr ⟨(hQ.existsUnique_mem_of_mem_unsharedVertices hv).exists.choose_spec, hv⟩
  let col : V → Fin n := fun v ↦
    if hv : v ∈ sharedVertices Q then c₀ ⟨v, hv⟩ else colFun (idxOf hv) v
  have hcross : ∀ {x y : V} (hx : x ∈ sharedVertices Q) (hy : y ∉ sharedVertices Q),
      G.Adj x y → c₀ ⟨x, hx⟩ ≠ colFun (idxOf hy) y := by
    intro x y hx hy hxy h_eq
    have hyU : y ∈ unsharedVertices Q := hy
    let i := idxOf hyU
    have hyi : y ∈ Q i := (Finset.mem_filter.mp (idxOf_mem hyU)).1
    have hxi : x ∈ Q i := by
      by_contra hnot
      exact hQ.not_adj_of_mem_unsharedVertices_of_ne_index hyU hyi hnot hxy.symm
    have hx_used : c₀ ⟨x, hx⟩ ∈ usedColors i :=
      Finset.mem_image.mpr ⟨⟨x, Finset.mem_filter.mpr ⟨hxi, hx⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hy_unused : colFun i y ∈ unusedColors i := hcolFun_mem (idxOf_mem hyU)
    have hmem_unused : c₀ ⟨x, hx⟩ ∈ unusedColors i := h_eq ▸ hy_unused
    exact (Finset.mem_compl.mp hmem_unused) hx_used
  refine ⟨Coloring.mk col ?_⟩
  intro u v hadj
  by_cases hu : u ∈ sharedVertices Q <;> by_cases hv : v ∈ sharedVertices Q
  · simp only [col, hu, hv, ↓reduceDIte]
    exact c₀.valid hadj
  · simp only [col, hu, hv, ↓reduceDIte]
    exact hcross hu hv hadj
  · simp only [col, hu, hv, ↓reduceDIte]
    exact (hcross hv hu hadj.symm).symm
  · simp only [col, hu, hv, ↓reduceDIte]
    have huU : u ∈ unsharedVertices Q := hu
    have hvU : v ∈ unsharedVertices Q := hv
    have hui : u ∈ Q (idxOf huU) := (Finset.mem_filter.mp (idxOf_mem huU)).1
    have hvi : v ∈ Q (idxOf huU) := by
      by_contra hnot
      exact hQ.not_adj_of_mem_unsharedVertices_of_ne_index huU hui hnot hadj
    have hidx : idxOf huU = idxOf hvU := by
      obtain ⟨k, _, huniq⟩ := hQ.existsUnique_mem_of_mem_unsharedVertices hvU
      exact (huniq _ hvi).trans (huniq _ (Finset.mem_filter.mp (idxOf_mem hvU)).1).symm
    have hmem_u : u ∈ Ui (idxOf huU) := idxOf_mem huU
    have hmem_v : v ∈ Ui (idxOf huU) := Finset.mem_filter.mpr ⟨hvi, hvU⟩
    intro h_eq
    rw [← hidx] at h_eq
    simp only [colFun, hmem_u, hmem_v, ↓reduceDIte] at h_eq
    have hsub := (φ (idxOf huU)).injective (Subtype.ext h_eq)
    exact G.ne_of_adj hadj (congrArg Subtype.val hsub)

/-- For `1 ≤ n`, if the shared-vertex induced subgraph of a linear `n`-clique family `Q` is
`n`-colorable, then `G.chromaticNumber = n`. -/
theorem IsLinearNCliqueFamily.chromaticNumber_eq_of_colorable_induce_sharedVertices
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n)
    (hcol : (G.induce (sharedVertices Q)).Colorable n) :
    G.chromaticNumber = n :=
  le_antisymm (hQ.colorable_of_colorable_induce_sharedVertices hcol).chromaticNumber_le
    (hQ.le_chromaticNumber hn)

/-- For `1 ≤ n` and a linear `n`-clique family `Q` on `G`, `G.chromaticNumber = n` if and only if
the induced subgraph on `sharedVertices Q` is `n`-colorable. -/
theorem IsLinearNCliqueFamily.chromaticNumber_eq_iff_colorable_induce_sharedVertices
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n) :
    G.chromaticNumber = n ↔ (G.induce (sharedVertices Q)).Colorable n := by
  constructor
  · intro hχ
    have hG : G.Colorable n := chromaticNumber_le_iff_colorable.mp hχ.le
    exact hG.of_hom (Embedding.induce (sharedVertices Q)).toHom
  · exact hQ.chromaticNumber_eq_of_colorable_induce_sharedVertices hn

end SharedExtension

/-! ### 4. The $\mathbb{EFL}_n$ Graph Class and the Erdős–Faber–Lovász Conjecture -/

section EFLClassAndConjecture

variable {V W : Type*}

/-- A graph `G` belongs to the Erdős–Faber–Lovász class **$\mathbb{EFL}_n$** (`G.IsEFLGraph n`)
if it admits a linear `n`-clique family `Q : Fin n → Finset V`. -/
def IsEFLGraph (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ Q : Fin n → Finset V, G.IsLinearNCliqueFamily Q

/-- Definitional expansion of `SimpleGraph.IsEFLGraph`. -/
lemma isEFLGraph_def (G : SimpleGraph V) (n : ℕ) :
    G.IsEFLGraph n ↔ ∃ Q : Fin n → Finset V, G.IsLinearNCliqueFamily Q :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsEFLGraph`. -/
theorem isEFLGraph_iff (G : SimpleGraph V) (n : ℕ) :
    G.IsEFLGraph n ↔ ∃ Q : Fin n → Finset V, G.IsLinearNCliqueFamily Q :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsEFLGraph`. -/
theorem Iso.isEFLGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (n : ℕ) :
    G.IsEFLGraph n ↔ H.IsEFLGraph n :=
  ⟨fun ⟨_, hQ⟩ ↦ ⟨_, hQ.map_iso e⟩, fun ⟨_, hQ⟩ ↦ ⟨_, hQ.map_iso e.symm⟩⟩

/-- Every graph in `IsEFLGraph n` has a finite vertex set. -/
theorem IsEFLGraph.finite {G : SimpleGraph V} {n : ℕ} (hG : G.IsEFLGraph n) : Finite V :=
  hG.elim fun _ hQ ↦ hQ.finite_vertices

/-- For `1 ≤ n`, every graph in `IsEFLGraph n` has chromatic number at least `n`. -/
theorem IsEFLGraph.le_chromaticNumber {G : SimpleGraph V} {n : ℕ} (hG : G.IsEFLGraph n)
    (hn : 1 ≤ n) : (n : ℕ∞) ≤ G.chromaticNumber :=
  let ⟨_, hQ⟩ := hG
  hQ.le_chromaticNumber hn

/-- The **`n`-th Erdős–Faber–Lovász statement**: every graph `G` on `V : Type` admitting a linear
`n`-clique family has chromatic number equal to `n`. -/
def ErdosFaberLovaszFor (n : ℕ) : Prop :=
  ∀ ⦃V : Type⦄ (G : SimpleGraph V), G.IsEFLGraph n → G.chromaticNumber = n

/-- Definitional expansion of `SimpleGraph.ErdosFaberLovaszFor`. -/
lemma erdosFaberLovaszFor_def (n : ℕ) :
    ErdosFaberLovaszFor n ↔
      ∀ ⦃V : Type⦄ (G : SimpleGraph V), G.IsEFLGraph n → G.chromaticNumber = n :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.ErdosFaberLovaszFor`: it suffices (and is
equivalent) to quantify over graphs on `V : Type u` in any fixed universe `u`. -/
theorem erdosFaberLovaszFor_iff_universe.{u} (n : ℕ) :
    ErdosFaberLovaszFor n ↔
      ∀ ⦃V : Type u⦄ (G : SimpleGraph V), G.IsEFLGraph n → G.chromaticNumber = n := by
  constructor
  · intro h V G hG
    have hfin : Finite V := hG.finite
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    rw [← chromaticNumber_congr iso]
    exact h (G.comap e.symm) (iso.isEFLGraph_iff n |>.mpr hG)
  · intro h V G hG
    let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    rw [← chromaticNumber_congr iso]
    exact h (G.comap Equiv.ulift.{u}) (iso.isEFLGraph_iff n |>.mpr hG)

/-- The `n = 1` case of the Erdős–Faber–Lovász conjecture holds unconditionally. -/
theorem erdosFaberLovaszFor_one : ErdosFaberLovaszFor 1 := by
  intro V G ⟨Q, hQ⟩
  refine hQ.chromaticNumber_eq_of_colorable_induce_sharedVertices le_rfl ?_
  have hemp : IsEmpty (sharedVertices Q) := ⟨fun ⟨v, i, j, hij, _⟩ ↦ hij (Subsingleton.elim i j)⟩
  exact Colorable.of_isEmpty 1

/-- The `n = 2` case of the Erdős–Faber–Lovász conjecture holds unconditionally. -/
theorem erdosFaberLovaszFor_two : ErdosFaberLovaszFor 2 := by
  intro V G ⟨Q, hQ⟩
  refine hQ.chromaticNumber_eq_of_colorable_induce_sharedVertices (by decide) ?_
  have hle : (sharedVertices Q).ncard ≤ 1 := by
    simpa using hQ.ncard_sharedVertices_le_choose_two
  have hfin : Finite V := hQ.finite_vertices
  have hsub : (sharedVertices Q).Subsingleton := by
    intro u hu v hv
    by_contra hne
    have h2 : ({u, v} : Set V).ncard ≤ (sharedVertices Q).ncard :=
      Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨hu, Set.singleton_subset_iff.mpr hv⟩)
    rw [Set.ncard_pair hne] at h2
    omega
  have : Subsingleton (sharedVertices Q) := ⟨fun a b ↦ Subtype.ext (hsub a.property b.property)⟩
  exact ⟨Coloring.mk (fun _ ↦ 0) fun {u v} hadj ↦
    False.elim (G.ne_of_adj hadj (congrArg Subtype.val (Subsingleton.elim u v)))⟩

/-- **The Erdős–Faber–Lovász Conjecture**: for every integer `n ≥ 1`, every simple graph formed by
`n` cliques of size `n` whose pairwise intersections have size at most `1` has chromatic number `n`.

Formulated by Erdős, Faber, and Lovász in 1972; see P. Erdős, *On the combinatorial problems
which I would most like to see solved*, Combinatorica 1(1), 25–42, 1981. -/
def ErdosFaberLovaszConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ErdosFaberLovaszFor n

/-- Definitional expansion of `SimpleGraph.ErdosFaberLovaszConjecture`. -/
lemma erdosFaberLovaszConjecture_def :
    ErdosFaberLovaszConjecture ↔ ∀ n : ℕ, 1 ≤ n → ErdosFaberLovaszFor n :=
  Iff.rfl

end EFLClassAndConjecture

/-! ### 5. Multiplicity-2 EFL Graphs via Vizing's Theorem -/

section MultiplicityTwoVizing

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}

/-- When every shared vertex of `Q` belongs to exactly two cliques (`HasSharedMultiplicityTwo Q`),
the induced subgraph on `sharedVertices Q` is `n`-colorable by Vizing's edge-coloring theorem
applied to the complete graph `K_n`. -/
theorem IsLinearNCliqueFamily.colorable_induce_sharedVertices_of_hasSharedMultiplicityTwo_via_vizing
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n) (hmult : HasSharedMultiplicityTwo Q) :
    (G.induce (sharedVertices Q)).Colorable n := by
  have hmem_iff : ∀ v : sharedVertices Q, ∀ k : Fin n,
      k ∈ (sharedEdge Q v.property : Sym2 (Fin n)) ↔ v.val ∈ Q k :=
    fun v k ↦ mem_sharedEdge_iff_mem_of_hasSharedMultiplicityTwo Q hmult v.property k
  let φ : G.induce (sharedVertices Q) →g (⊤ : SimpleGraph (Fin n)).lineGraph :=
    { toFun := fun v ↦ sharedEdge Q v.property
      map_rel' := by
        intro u v hadj
        have hGadj : G.Adj u.val v.val := hadj
        obtain ⟨huv, k, huk, hvk⟩ := (hQ.adj_iff u.val v.val).mp hGadj
        refine lineGraph_adj_iff_exists.mpr ⟨?_, k, (hmem_iff u k).mpr huk, (hmem_iff v k).mpr hvk⟩
        intro heq
        exact huv (congrArg Subtype.val
          (sharedEdge_injOn hQ (Set.mem_univ u) (Set.mem_univ v) heq)) }
  have hvizing : (⊤ : SimpleGraph (Fin n)).lineGraph.Colorable n := by
    have h := (⊤ : SimpleGraph (Fin n)).colorable_lineGraph_maxDegree_add_one
    rwa [maxDegree_top, Fintype.card_fin, Nat.sub_add_cancel hn] at h
  exact hvizing.of_hom φ

/-- For `1 ≤ n`, every linear `n`-clique family with shared multiplicity `2` satisfies
`G.chromaticNumber = n`. -/
theorem IsLinearNCliqueFamily.chromaticNumber_eq_of_hasSharedMultiplicityTwo_via_vizing
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n) (hmult : HasSharedMultiplicityTwo Q) :
    G.chromaticNumber = n :=
  hQ.chromaticNumber_eq_of_colorable_induce_sharedVertices hn
    (hQ.colorable_induce_sharedVertices_of_hasSharedMultiplicityTwo_via_vizing hn hmult)

end MultiplicityTwoVizing

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The three `3`-cliques forming a triangle of triangles on `Fin 6`. -/
def triangleOfTrianglesCliques : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {1, 3, 5}

/-- The `6`-vertex graph formed by a triangle of three `K_3` cliques meeting pairwise in single
vertices `0, 1, 3`. -/
def triangleOfTriangles : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧
    ∃ i : Fin 3, u ∈ triangleOfTrianglesCliques i ∧ v ∈ triangleOfTrianglesCliques i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `triangleOfTrianglesCliques` is a linear `3`-clique family on `triangleOfTriangles`. -/
theorem isLinearNCliqueFamily_triangleOfTriangles :
    triangleOfTriangles.IsLinearNCliqueFamily triangleOfTrianglesCliques := by
  refine ⟨?_, fun _ _ ↦ Iff.rfl, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · intro i
    fin_cases i <;> decide
  · intro i j hij a ha b hb
    fin_cases i <;> fin_cases j <;> simp only [Set.mem_inter_iff, Finset.mem_coe] at ha hb <;>
      first | exact absurd rfl hij |
        (rcases ha with ⟨ha1, ha2⟩; rcases hb with ⟨hb1, hb2⟩;
         fin_cases a <;> fin_cases b <;> simp_all [triangleOfTrianglesCliques])

/-- Non-degenerate `n = 3` witness on `Fin 6` satisfying `IsEFLGraph 3`,
`HasSharedMultiplicityTwo`, and `chromaticNumber = 3`. -/
theorem chromaticNumber_triangleOfTriangles :
    triangleOfTriangles.IsEFLGraph 3 ∧
      HasSharedMultiplicityTwo triangleOfTrianglesCliques ∧
      triangleOfTriangles.chromaticNumber = 3 := by
  have hQ := isLinearNCliqueFamily_triangleOfTriangles
  have hmult : HasSharedMultiplicityTwo triangleOfTrianglesCliques := by
    intro v hv
    rw [mem_sharedVertices] at hv
    fin_cases v
    · have hcl : cliqueIndices triangleOfTrianglesCliques 0 = {0, 1} := by
        ext k; rw [mem_cliqueIndices]; fin_cases k <;> decide
      change (cliqueIndices triangleOfTrianglesCliques 0).card = 2
      rw [hcl]; decide
    · have hcl : cliqueIndices triangleOfTrianglesCliques 1 = {0, 2} := by
        ext k; rw [mem_cliqueIndices]; fin_cases k <;> decide
      change (cliqueIndices triangleOfTrianglesCliques 1).card = 2
      rw [hcl]; decide
    · exfalso; rcases hv with ⟨i, j, hij, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all [triangleOfTrianglesCliques]
    · have hcl : cliqueIndices triangleOfTrianglesCliques 3 = {1, 2} := by
        ext k; rw [mem_cliqueIndices]; fin_cases k <;> decide
      change (cliqueIndices triangleOfTrianglesCliques 3).card = 2
      rw [hcl]; decide
    · exfalso; rcases hv with ⟨i, j, hij, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all [triangleOfTrianglesCliques]
    · exfalso; rcases hv with ⟨i, j, hij, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all [triangleOfTrianglesCliques]
  exact ⟨⟨triangleOfTrianglesCliques, hQ⟩, hmult,
    hQ.chromaticNumber_eq_of_hasSharedMultiplicityTwo_via_vizing (by decide) hmult⟩

/-- Three `3`-cliques on `Fin 7` all sharing vertex `0` (a `3`-triangle sunflower). -/
def sunflowerThreeCliques : Fin 3 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {0, 5, 6}

/-- The `7`-vertex sunflower of three `K_3` cliques sharing vertex `0`. -/
def sunflowerThree : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ∃ i : Fin 3, u ∈ sunflowerThreeCliques i ∧ v ∈ sunflowerThreeCliques i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Non-degenerate `n = 3` EFL witness on `Fin 7` showing that `HasSharedMultiplicityTwo` can fail
(vertex `0` belongs to all `3` cliques). -/
theorem isEFLGraph_and_not_hasSharedMultiplicityTwo_sunflowerThree :
    sunflowerThree.IsEFLGraph 3 ∧ ¬ HasSharedMultiplicityTwo sunflowerThreeCliques := by
  have hQ : sunflowerThree.IsLinearNCliqueFamily sunflowerThreeCliques := by
    refine ⟨?_, fun _ _ ↦ Iff.rfl, ?_, ?_⟩
    · intro v
      fin_cases v
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨2, by decide⟩
    · intro i
      fin_cases i <;> decide
    · intro i j hij a ha b hb
      fin_cases i <;> fin_cases j <;> simp only [Set.mem_inter_iff, Finset.mem_coe] at ha hb <;>
        first | exact absurd rfl hij |
          (rcases ha with ⟨ha1, ha2⟩; rcases hb with ⟨hb1, hb2⟩;
           fin_cases a <;> fin_cases b <;> simp_all [sunflowerThreeCliques])
  refine ⟨⟨sunflowerThreeCliques, hQ⟩, fun hmult ↦ ?_⟩
  have h0 : (0 : Fin 7) ∈ sharedVertices sunflowerThreeCliques :=
    ⟨0, 1, by decide, by decide, by decide⟩
  have hcard := hmult 0 h0
  have heq : cliqueIndices sunflowerThreeCliques 0 = Finset.univ := by
    ext k; fin_cases k <;> simp [sunflowerThreeCliques]
  rw [heq, Finset.card_fin] at hcard
  omega

/-- Negative witness for `SimpleGraph.IsEFLGraph`: the edgeless graph on `Fin 2` does not admit a
linear `2`-clique family. -/
theorem not_isEFLGraph_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).IsEFLGraph 2 := by
  rintro ⟨Q, hQ⟩
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Finset.one_lt_card.mp (by rw [hQ.card_eq 0]; decide : 1 < (Q 0).card)
  have hbot : (⊥ : SimpleGraph (Fin 2)).Adj u v := (hQ.adj_iff u v).mpr ⟨huv, 0, hu, hv⟩
  simp at hbot

end Witnesses

end SimpleGraph
