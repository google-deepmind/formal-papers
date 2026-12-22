module

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import Mathlib.Combinatorics.SetFamily.Intersecting

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Intersecting `4`-Partite Hypergraphs, Gyárfás's Theorem, and `twoPartProj`

This module develops explicit-partition API (`Hypergraph.IsPartiteWith`), two-part projections
(`Hypergraph.twoPartProj`), the matching-number characterization of intersecting hypergraphs with
nonempty hyperedges, Gyárfás's theorem (`τ(H) ≤ 3`) for intersecting `4`-partite `4`-uniform
hypergraphs (equivalently `RyserConjectureFor 4` whenever `ν(H) ≤ 1`), and the truncated
projective plane `PG(2, 3)` sharpness witness achieving `ν = 1`, `τ = 3`, and `ν(B) = 3` on
every two-part projection. All results are proved under standard Lean axioms.

## Main declarations

- `Hypergraph.IsPartiteWith`, `Hypergraph.isPartite_iff_exists_isPartiteWith`,
  `Hypergraph.IsPartiteWith.perm`, `Hypergraph.IsPartiteWith.deleteVertices`,
  `Hypergraph.IsPartiteWith.spanningSub`, `Hypergraph.IsPartiteWith.partVertex`: explicit
  `r`-partition API and unique part-representative selector.
- `Hypergraph.twoPartProj`, `Hypergraph.IsPartiteWith.twoPartProj_isPartiteWith`,
  `Hypergraph.IsPartiteWith.twoPartProj_vertexCoverNum_eq_matchingNum`,
  `Hypergraph.IsPartiteWith.vertexCoverNum_le_twoPartProj_matchingNum`: two-part bipartite
  projections, König's theorem on projections, and vertex-cover domination.
- `Hypergraph.matchingNum_le_one_of_intersecting`,
  `Hypergraph.HasNonemptyEdges.intersecting_iff_matchingNum_le_one`,
  `Hypergraph.IsPartite.vertexCoverNum_le_three_of_intersecting`,
  `Hypergraph.IsPartite.vertexCoverNum_le_three_of_matchingNum_le_one`,
  `Hypergraph.ryserConjectureFor_four_of_matchingNum_le_one`: intersecting hypergraphs and
  Gyárfás's `r = 4` Ryser bound (`τ(H) ≤ 3` when `ν(H) ≤ 1`).
- `Hypergraph.truncatedProjPlaneThree`, `Hypergraph.truncatedProjPlaneThreeParts`,
  `Hypergraph.intersecting_truncatedProjPlaneThree`,
  `Hypergraph.matchingNum_truncatedProjPlaneThree`,
  `Hypergraph.vertexCoverNum_truncatedProjPlaneThree`,
  `Hypergraph.twoPartProj_matchingNum_truncatedProjPlaneThree`: truncated `PG(2, 3)` sharpness
  witness.

## References

* Patrick White, *Tuza's Ryser-conjecture claim for four-partite hypergraphs with matching
  number two*, arXiv:2609.14281 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Hypergraph

section ExplicitPartite

variable {V : Type*}

/-- A hypergraph `H` is *`r`-partite with parts `P : Fin r → Set V`* if the sets `P i` are
pairwise disjoint, their union is `V(H)`, and every hyperedge `e ∈ E(H)` meets each `P i` in a
unique vertex. -/
def IsPartiteWith (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) : Prop :=
  Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = V(H) ∧
    ∀ e ∈ E(H), ∀ i : Fin r, ∃! v ∈ e, v ∈ P i

/-- Definitional unfolding of `Hypergraph.IsPartiteWith`. -/
lemma isPartiteWith_def (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) :
    H.IsPartiteWith P ↔
      Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = V(H) ∧
        ∀ e ∈ E(H), ∀ i : Fin r, ∃! v ∈ e, v ∈ P i := by rfl

/-- `H` is `r`-partite if and only if there exists a partition `P : Fin r → Set V` satisfying
`H.IsPartiteWith P`. -/
theorem isPartite_iff_exists_isPartiteWith {H : Hypergraph V} {r : ℕ} :
    H.IsPartite r ↔ ∃ P : Fin r → Set V, H.IsPartiteWith P := by
  rw [isPartite_def]
  exact exists_congr fun P ↦ (isPartiteWith_def H P).symm

/-- Every hypergraph satisfying `H.IsPartiteWith P` is `r`-partite. -/
theorem IsPartiteWith.isPartite {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) : H.IsPartite r :=
  isPartite_iff_exists_isPartiteWith.mpr ⟨P, hP⟩

/-- The parts of an explicit `r`-partition `P` are pairwise disjoint. -/
theorem IsPartiteWith.pairwise_disjoint {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) : Pairwise (Function.onFun Disjoint P) :=
  hP.1

/-- The union of the parts of an explicit `r`-partition `P` equals `V(H)`. -/
theorem IsPartiteWith.iUnion_eq {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) : (⋃ i, P i) = V(H) :=
  hP.2.1

/-- Every hyperedge of `H` intersects each part `P i` in a unique vertex. -/
theorem IsPartiteWith.exists_unique_mem {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {e : Set V} (he : e ∈ E(H)) (i : Fin r) :
    ∃! v ∈ e, v ∈ P i :=
  hP.2.2 e he i

/-- Each part `P i` of an explicit `r`-partition is a subset of `V(H)`. -/
theorem IsPartiteWith.part_subset_vertexSet {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) (i : Fin r) : P i ⊆ V(H) :=
  hP.iUnion_eq ▸ Set.subset_iUnion P i

/-- Distinct indices `i ≠ j` yield disjoint parts `P i` and `P j`. -/
theorem IsPartiteWith.part_disjoint {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {i j : Fin r} (hij : i ≠ j) : Disjoint (P i) (P j) :=
  hP.pairwise_disjoint hij

/-- Every hypergraph with an explicit `r`-partition is `r`-uniform. -/
theorem IsPartiteWith.isUniform {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) : H.IsUniform r :=
  hP.isPartite.isUniform

/-- Every hypergraph with an explicit `r`-partition (`1 ≤ r`) has nonempty hyperedges. -/
theorem IsPartiteWith.hasNonemptyEdges {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) (hr : 1 ≤ r) : H.HasNonemptyEdges :=
  hP.isPartite.hasNonemptyEdges hr

/-- Permuting part indices preserves `IsPartiteWith`. -/
theorem IsPartiteWith.perm {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) (σ : Equiv.Perm (Fin r)) : H.IsPartiteWith (P ∘ σ) := by
  refine ⟨fun i j hij ↦ hP.part_disjoint (σ.injective.ne hij), ?_, ?_⟩
  · simpa [σ.surjective.iUnion_comp P] using hP.iUnion_eq
  · exact fun e he i ↦ hP.exists_unique_mem he (σ i)

/-- Deleting a vertex subset `S` restricts an explicit `r`-partition `P` to `fun i ↦ P i \ S`. -/
theorem IsPartiteWith.deleteVertices {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) (S : Set V) :
    (H.deleteVertices S).IsPartiteWith (fun i ↦ P i \ S) := by
  refine ⟨fun _ _ hij ↦ (hP.part_disjoint hij).mono Set.sdiff_subset Set.sdiff_subset, ?_, ?_⟩
  · rw [← Set.iUnion_sdiff, hP.iUnion_eq, deleteVertices_vertexSet]
  · intro e he i
    rw [mem_deleteVertices_edgeSet_iff] at he
    obtain ⟨v, ⟨hve, hvP⟩, hvuniq⟩ := hP.exists_unique_mem he.1 i
    exact ⟨v, ⟨hve, hvP, Set.disjoint_left.mp he.2 hve⟩,
      fun w ⟨hwe, hwP, _⟩ ↦ hvuniq w ⟨hwe, hwP⟩⟩

/-- Passing to a spanning subhypergraph preserves an explicit `r`-partition `P`. -/
theorem IsPartiteWith.spanningSub {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) (S : Set (Set V)) :
    (H.spanningSub S).IsPartiteWith P :=
  ⟨hP.pairwise_disjoint, by rw [spanningSub_vertexSet, hP.iUnion_eq],
    fun e he i ↦ hP.exists_unique_mem (mem_spanningSub_edgeSet_iff.mp he).2 i⟩

/-- The unique vertex of a hyperedge `e ∈ E(H)` belonging to part `P i`. -/
noncomputable def IsPartiteWith.partVertex {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {e : Set V} (he : e ∈ E(H)) (i : Fin r) : V :=
  (hP.exists_unique_mem he i).choose

/-- `hP.partVertex he i` belongs to the hyperedge `e`. -/
theorem IsPartiteWith.partVertex_mem_edge {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {e : Set V} (he : e ∈ E(H)) (i : Fin r) :
    hP.partVertex he i ∈ e :=
  (hP.exists_unique_mem he i).choose_spec.1.1

/-- `hP.partVertex he i` belongs to the part `P i`. -/
theorem IsPartiteWith.partVertex_mem_part {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {e : Set V} (he : e ∈ E(H)) (i : Fin r) :
    hP.partVertex he i ∈ P i :=
  (hP.exists_unique_mem he i).choose_spec.1.2

/-- Any vertex `v ∈ e ∩ P i` equals `hP.partVertex he i`. -/
theorem IsPartiteWith.partVertex_eq_of_mem {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {e : Set V} (he : e ∈ E(H)) {i : Fin r} {v : V}
    (hve : v ∈ e) (hvP : v ∈ P i) :
    hP.partVertex he i = v :=
  ((hP.exists_unique_mem he i).choose_spec.2 v ⟨hve, hvP⟩).symm

/-- Two vertices belonging to `e ∩ P i` for `e ∈ E(H)` are equal. -/
theorem IsPartiteWith.eq_of_mem_inter_part {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {e : Set V} (he : e ∈ E(H)) {i : Fin r} {u v : V}
    (hu : u ∈ e ∩ P i) (hv : v ∈ e ∩ P i) : u = v :=
  (hP.partVertex_eq_of_mem he hu.1 hu.2).symm.trans (hP.partVertex_eq_of_mem he hv.1 hv.2)

private lemma IsPartiteWith.exists_mem_part_of_mem_edge {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hP : H.IsPartiteWith P) {e : Set V} (he : e ∈ E(H))
    {v : V} (hv : v ∈ e) : ∃ i : Fin r, v ∈ P i := by
  have hvV : v ∈ ⋃ i, P i := hP.iUnion_eq ▸ H.mem_vertexSet_of_mem_edgeSet he hv
  exact Set.mem_iUnion.mp hvV

end ExplicitPartite

section TwoPartProjection

variable {V : Type*}

/-- The *two-part projection* of `H` onto `P i ∪ P j`: vertex set `P i ∪ P j` and hyperedges
`{e ∩ (P i ∪ P j) | e ∈ E(H)}`. -/
def twoPartProj (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) (i j : Fin r) : Hypergraph V where
  vertexSet := P i ∪ P j
  edgeSet := {b : Set V | ∃ e ∈ E(H), e ∩ (P i ∪ P j) = b}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨_, -, rfl⟩
    exact Set.inter_subset_right

/-- The vertex set of `H.twoPartProj P i j` equals `P i ∪ P j`. -/
@[simp]
theorem twoPartProj_vertexSet (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) (i j : Fin r) :
    V(H.twoPartProj P i j) = P i ∪ P j := by rfl

/-- The hyperedge set of `H.twoPartProj P i j` consists of intersections `e ∩ (P i ∪ P j)` for
`e ∈ E(H)`. -/
theorem twoPartProj_edgeSet (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) (i j : Fin r) :
    E(H.twoPartProj P i j) = {b : Set V | ∃ e ∈ E(H), e ∩ (P i ∪ P j) = b} := by rfl

/-- Membership characterization for `E(H.twoPartProj P i j)`. -/
@[simp, grind =]
theorem mem_twoPartProj_edgeSet_iff {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    {i j : Fin r} {b : Set V} :
    b ∈ E(H.twoPartProj P i j) ↔ ∃ e ∈ E(H), e ∩ (P i ∪ P j) = b := by rfl

/-- For distinct parts `i ≠ j`, `H.twoPartProj P i j` is `2`-partite with explicit partition
`fun k : Fin 2 ↦ if k = 0 then P i else P j`. -/
theorem IsPartiteWith.twoPartProj_isPartiteWith {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {i j : Fin r} (hij : i ≠ j) :
    (H.twoPartProj P i j).IsPartiteWith (fun k : Fin 2 ↦ if k = 0 then P i else P j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hP.part_disjoint hij
    · exact (hP.part_disjoint hij).symm
    · exact absurd rfl hab
  · ext x
    simp [Fin.exists_fin_two]
  · intro b hb k
    rw [mem_twoPartProj_edgeSet_iff] at hb
    obtain ⟨e, he, rfl⟩ := hb
    fin_cases k
    · obtain ⟨v, ⟨hve, hvPi⟩, hvuniq⟩ := hP.exists_unique_mem he i
      exact ⟨v, ⟨⟨hve, Or.inl hvPi⟩, by simpa using hvPi⟩,
        fun w ⟨⟨hwe, _⟩, hwPi⟩ ↦ hvuniq w ⟨hwe, by simpa using hwPi⟩⟩
    · obtain ⟨v, ⟨hve, hvPj⟩, hvuniq⟩ := hP.exists_unique_mem he j
      exact ⟨v, ⟨⟨hve, Or.inr hvPj⟩, by simpa using hvPj⟩,
        fun w ⟨⟨hwe, _⟩, hwPj⟩ ↦ hvuniq w ⟨hwe, by simpa using hwPj⟩⟩

/-- For distinct parts `i ≠ j`, `H.twoPartProj P i j` is `2`-partite. -/
theorem IsPartiteWith.twoPartProj_isPartite {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {i j : Fin r} (hij : i ≠ j) :
    (H.twoPartProj P i j).IsPartite 2 :=
  (hP.twoPartProj_isPartiteWith hij).isPartite

/-- When `V(H)` is finite, the vertex set of `H.twoPartProj P i j` is finite. -/
theorem IsPartiteWith.twoPartProj_vertexSet_finite {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) (hV : V(H).Finite) (i j : Fin r) :
    V(H.twoPartProj P i j).Finite := by
  rw [twoPartProj_vertexSet]
  exact hV.subset (Set.union_subset (hP.part_subset_vertexSet i) (hP.part_subset_vertexSet j))

/-- **König's theorem on two-part projections.** When `V(H)` is finite and `i ≠ j`,
`τ(H.twoPartProj P i j) = ν(H.twoPartProj P i j)`. -/
theorem IsPartiteWith.twoPartProj_vertexCoverNum_eq_matchingNum {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hP : H.IsPartiteWith P) (hV : V(H).Finite) {i j : Fin r}
    (hij : i ≠ j) :
    (H.twoPartProj P i j).vertexCoverNum = (H.twoPartProj P i j).matchingNum :=
  (hP.twoPartProj_isPartite hij).vertexCoverNum_eq_matchingNum_of_two
    (hP.twoPartProj_vertexSet_finite hV i j)

private theorem twoPartProj_isVertexCover_imp (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V)
    (i j : Fin r) {T : Set V} (hT : (H.twoPartProj P i j).IsVertexCover T) :
    H.IsVertexCover T := by
  rw [isVertexCover_iff] at hT ⊢
  intro e he
  obtain ⟨v, ⟨hve, _⟩, hvT⟩ := hT (e ∩ (P i ∪ P j)) ⟨e, he, rfl⟩
  exact ⟨v, hve, hvT⟩

/-- Any vertex cover of `H.twoPartProj P i j` covers `H`, giving
`τ(H) ≤ τ(H.twoPartProj P i j)`. -/
theorem IsPartiteWith.vertexCoverNum_le_twoPartProj_vertexCoverNum {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (_hP : H.IsPartiteWith P) (i j : Fin r) :
    H.vertexCoverNum ≤ (H.twoPartProj P i j).vertexCoverNum := by
  refine le_sInf ?_
  rintro _ ⟨T, hT, rfl⟩
  exact (twoPartProj_isVertexCover_imp H P i j hT).vertexCoverNum_le_encard

/-- When `V(H)` is finite and `i ≠ j`, `τ(H) ≤ ν(H.twoPartProj P i j)`. -/
theorem IsPartiteWith.vertexCoverNum_le_twoPartProj_matchingNum {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hP : H.IsPartiteWith P) (hV : V(H).Finite) {i j : Fin r}
    (hij : i ≠ j) :
    H.vertexCoverNum ≤ (H.twoPartProj P i j).matchingNum :=
  (hP.vertexCoverNum_le_twoPartProj_vertexCoverNum i j).trans_eq
    (hP.twoPartProj_vertexCoverNum_eq_matchingNum hV hij)

end TwoPartProjection

section IntersectingAndGyarfas

variable {V : Type*}

/-- Every intersecting hypergraph has extended matching number at most `1`. -/
theorem matchingNum_le_one_of_intersecting {H : Hypergraph V} (hinter : E(H).Intersecting) :
    H.matchingNum ≤ 1 := by
  rw [matchingNum_def]
  refine sSup_le ?_
  rintro _ ⟨M, hM, rfl⟩
  refine Set.encard_le_one_iff_subsingleton.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  by_contra hne
  obtain ⟨v, hv₁, hv₂⟩ := hinter.exists_mem_set (hM.1 he₁) (hM.1 he₂)
  exact Set.disjoint_left.mp (hM.2 he₁ he₂ hne) hv₁ hv₂

/-- A hypergraph with nonempty hyperedges is intersecting if and only if its extended matching
number is at most `1`. -/
theorem HasNonemptyEdges.intersecting_iff_matchingNum_le_one {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) : E(H).Intersecting ↔ H.matchingNum ≤ 1 := by
  refine ⟨matchingNum_le_one_of_intersecting, fun hν ↦ ?_⟩
  rw [Set.intersecting_iff_pairwise_not_disjoint]
  refine ⟨fun e₁ he₁ e₂ he₂ he₁₂ hdisj ↦ ?_, fun hbot ↦ ?_⟩
  · have hM : H.IsMatching {e₁, e₂} := by
      refine ⟨Set.insert_subset he₁ (Set.singleton_subset_iff.mpr he₂), ?_⟩
      rintro a (rfl | rfl) b (rfl | rfl) hab
      · exact absurd rfl hab
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hab
    have h2 : (2 : ℕ∞) ≤ H.matchingNum := by
      simpa [Set.encard_pair he₁₂] using hM.encard_le_matchingNum
    have h12 : (2 : ℕ∞) ≤ 1 := h2.trans hν
    exact absurd h12 (by decide)
  · have hmem : (∅ : Set V) ∈ E(H) := by
      change (⊥ : Set V) ∈ E(H)
      rw [hbot]
      exact Set.mem_singleton ⊥
    exact (hasNonemptyEdges_iff_empty_notMem.mp hne) hmem

private lemma all_eq_or_all_eq_of_forall_eq_or_eq {ι α β : Type*}
    (u : ι → α) (w : ι → β) (h : ∀ s t : ι, u s = u t ∨ w s = w t) :
    (∀ s t : ι, u s = u t) ∨ (∀ s t : ι, w s = w t) := by
  by_cases hu : ∀ s t, u s = u t
  · exact Or.inl hu
  · push Not at hu
    obtain ⟨s₀, s₁, hne⟩ := hu
    have hw01 : w s₀ = w s₁ := (h s₀ s₁).resolve_left hne
    have hconst : ∀ t : ι, w t = w s₀ := fun t ↦ by
      by_contra hwt
      have h0 : u s₀ = u t := (h s₀ t).resolve_right (fun heq ↦ hwt heq.symm)
      have h1 : u s₁ = u t := (h s₁ t).resolve_right (fun heq ↦ hwt (heq.symm.trans hw01.symm))
      exact hne (h0.trans h1.symm)
    exact Or.inr fun s t ↦ (hconst s).trans (hconst t).symm

private lemma encard_repeated_fin_four_le_two {α : Type*} (d : Fin 4 → α) :
    {y : α | ∃ s t : Fin 4, s ≠ t ∧ d s = y ∧ d t = y}.encard ≤ 2 := by
  classical
  let D : Set α := {y : α | ∃ s t : Fin 4, s ≠ t ∧ d s = y ∧ d t = y}
  have hDsub : D ⊆ Set.range d := by
    rintro y ⟨s, -, -, rfl, -⟩
    exact ⟨s, rfl⟩
  have hDfin : D.Finite := (Set.finite_range d).subset hDsub
  by_contra! hgt
  have h3le : (3 : ℕ∞) ≤ D.encard := Order.add_one_le_of_lt hgt
  obtain ⟨S, hSD, hScard⟩ := Set.exists_subset_encard_eq h3le
  have hSfin : S.Finite := hDfin.subset hSD
  let S₀ : Finset α := hSfin.toFinset
  have hS₀card : S₀.card = 3 := by
    have heq : (S₀.card : ℕ∞) = (3 : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hScard]
    exact Nat.cast_injective heq
  let F : α → Finset (Fin 4) := fun y ↦ Finset.univ.filter fun t ↦ d t = y
  have hdisj : (S₀ : Set α).PairwiseDisjoint F := fun y₁ _ y₂ _ hy₁₂ ↦ by
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact hy₁₂ (ht₁.symm.trans ht₂)
  have hcard2 : ∀ y ∈ S₀, 2 ≤ (F y).card := fun y hy ↦ by
    have hyD : y ∈ D := hSD ((Set.Finite.mem_toFinset hSfin).mp hy)
    obtain ⟨s, t, hne, hs, ht⟩ := hyD
    exact Finset.one_lt_card.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
      t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, hne⟩
  have hsum : 6 ≤ (S₀.biUnion F).card := by
    calc 6 = ∑ _ ∈ S₀, 2 := by rw [Finset.sum_const, hS₀card]; rfl
      _ ≤ ∑ y ∈ S₀, (F y).card := Finset.sum_le_sum hcard2
      _ = (S₀.biUnion F).card := (Finset.card_biUnion hdisj).symm
  have hle4 : (S₀.biUnion F).card ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  omega

private lemma gyarfas_cover_of_star {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 4 → Set V} (hf : ∀ t : Fin 4, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {a b : Fin 4} (hab : a ≠ b) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    {c : V} (hc : ∀ t : Fin 4, hP.partVertex (hf t) a = c) :
    H.vertexCoverNum ≤ 3 := by
  classical
  let d : Fin 4 → V := fun t ↦ hP.partVertex (hf t) b
  let D₂ : Set V := {y : V | ∃ s t : Fin 4, s ≠ t ∧ d s = y ∧ d t = y}
  have hcov : H.IsVertexCover ({c} ∪ D₂) := by
    rw [isVertexCover_iff]
    intro g hg
    by_cases hcg : c ∈ g
    · exact ⟨c, hcg, Or.inl rfl⟩
    · let S₀ : Finset (Fin 4) := Finset.univ.filter fun t ↦
        hP.partVertex (hf t) 0 = hP.partVertex hg 0
      let S₁ : Finset (Fin 4) := Finset.univ.filter fun t ↦
        hP.partVertex (hf t) 1 = hP.partVertex hg 1
      have hS₀ : S₀.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
        exact hx₀ (hs.trans ht.symm)
      have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
        exact hx₁ (hs.trans ht.symm)
      let S : Finset (Fin 4) := Finset.univ \ (S₀ ∪ S₁)
      have hScard : 1 < S.card := by
        have hsub : (S₀ ∪ S₁).card ≤ 2 :=
          (Finset.card_union_le S₀ S₁).trans (Nat.add_le_add hS₀ hS₁)
        have hle4 : (S₀ ∪ S₁).card ≤ 4 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
        have hcompl : S.card = 4 - (S₀ ∪ S₁).card := by
          simp [S, Finset.card_sdiff]
        omega
      obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp hScard
      have hhit : ∀ u ∈ S, d u = hP.partVertex hg b := fun u hu ↦ by
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
          S₀, S₁, Finset.mem_filter, true_and, not_or] at hu
        obtain ⟨v, hvg, hvf⟩ := hinter.exists_mem_set hg (hf u)
        obtain ⟨i, hvi⟩ := hP.exists_mem_part_of_mem_edge (hf u) hvf
        have hi0 : i ≠ 0 := by
          rintro rfl
          apply hu.1
          calc hP.partVertex (hf u) 0 = v := hP.partVertex_eq_of_mem (hf u) hvf hvi
            _ = hP.partVertex hg 0 := (hP.partVertex_eq_of_mem hg hvg hvi).symm
        have hi1 : i ≠ 1 := by
          rintro rfl
          apply hu.2
          calc hP.partVertex (hf u) 1 = v := hP.partVertex_eq_of_mem (hf u) hvf hvi
            _ = hP.partVertex hg 1 := (hP.partVertex_eq_of_mem hg hvg hvi).symm
        have hia : i ≠ a := by
          rintro rfl
          have hvc : v = c := (hP.partVertex_eq_of_mem (hf u) hvf hvi).symm.trans (hc u)
          exact hcg (hvc ▸ hvg)
        have hib : i = b := by
          fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
        subst hib
        calc d u = v := hP.partVertex_eq_of_mem (hf u) hvf hvi
          _ = hP.partVertex hg i := (hP.partVertex_eq_of_mem hg hvg hvi).symm
      refine ⟨hP.partVertex hg b, hP.partVertex_mem_edge hg b,
        Or.inr ⟨s, t, hst, hhit s hs, hhit t ht⟩⟩
  calc H.vertexCoverNum ≤ ({c} ∪ D₂).encard := hcov.vertexCoverNum_le_encard
    _ ≤ ({c} : Set V).encard + D₂.encard := Set.encard_union_le {c} D₂
    _ ≤ (1 : ℕ∞) + 2 := add_le_add (by simp) (encard_repeated_fin_four_le_two d)
    _ = 3 := rfl

/-- **Gyárfás's `r = 4` theorem.** Every intersecting `4`-partite `4`-uniform hypergraph with
finite vertex set has vertex-cover number at most `3`. -/
theorem IsPartite.vertexCoverNum_le_three_of_intersecting {H : Hypergraph V} (hV : V(H).Finite)
    (hp : H.IsPartite 4) (hinter : E(H).Intersecting) :
    H.vertexCoverNum ≤ 3 := by
  classical
  obtain ⟨P, hP⟩ := isPartite_iff_exists_isPartiteWith.mp hp
  let B := H.twoPartProj P 0 1
  by_cases hB : B.matchingNum ≤ 3
  · exact (hP.vertexCoverNum_le_twoPartProj_matchingNum hV (by decide : (0 : Fin 4) ≠ 1)).trans hB
  · have hlt : (3 : ℕ∞) < B.matchingNum := lt_of_not_ge hB
    have hfin : B.matchingNum < ⊤ := matchingNum_lt_top (hP.twoPartProj_vertexSet_finite hV 0 1)
    obtain ⟨M, hM, hMcard⟩ := exists_finset_matching_encard_eq_matchingNum hfin
    have hM4 : 4 ≤ M.card := by
      rw [← hMcard] at hlt
      exact Nat.cast_lt.mp hlt
    have hM4' : 4 ≤ Fintype.card M := by simpa using hM4
    let eM := Fintype.equivFin M
    let b : Fin 4 → Set V := fun t ↦ (eM.symm (Fin.castLE hM4' t)).val
    have hb_mem : ∀ t : Fin 4, b t ∈ E(B) := fun t ↦
      hM.1 (Finset.mem_coe.mpr (eM.symm (Fin.castLE hM4' t)).property)
    have hb_disj : ∀ {s t : Fin 4}, s ≠ t → Disjoint (b s) (b t) := by
      intro s t hst
      have hne : b s ≠ b t := fun heq ↦ by
        have hsub : eM.symm (Fin.castLE hM4' s) = eM.symm (Fin.castLE hM4' t) := Subtype.ext heq
        exact hst (Fin.ext (by
          simpa [Fin.castLE] using congrArg Fin.val (eM.symm.injective hsub)))
      exact hM.2 (eM.symm (Fin.castLE hM4' s)).property (eM.symm (Fin.castLE hM4' t)).property hne
    choose f hf hfb using fun t ↦ (mem_twoPartProj_edgeSet_iff).mp (hb_mem t)
    have hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0) := by
      intro s t heq
      by_contra hst
      have hs0 : hP.partVertex (hf s) 0 ∈ b s := by
        rw [← hfb s]
        exact ⟨hP.partVertex_mem_edge (hf s) 0, Or.inl (hP.partVertex_mem_part (hf s) 0)⟩
      have ht0 : hP.partVertex (hf t) 0 ∈ b t := by
        rw [← hfb t]
        exact ⟨hP.partVertex_mem_edge (hf t) 0, Or.inl (hP.partVertex_mem_part (hf t) 0)⟩
      dsimp only at heq
      exact Set.disjoint_left.mp (hb_disj hst) hs0 (heq ▸ ht0)
    have hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1) := by
      intro s t heq
      by_contra hst
      have hs1 : hP.partVertex (hf s) 1 ∈ b s := by
        rw [← hfb s]
        exact ⟨hP.partVertex_mem_edge (hf s) 1, Or.inr (hP.partVertex_mem_part (hf s) 1)⟩
      have ht1 : hP.partVertex (hf t) 1 ∈ b t := by
        rw [← hfb t]
        exact ⟨hP.partVertex_mem_edge (hf t) 1, Or.inr (hP.partVertex_mem_part (hf t) 1)⟩
      dsimp only at heq
      exact Set.disjoint_left.mp (hb_disj hst) hs1 (heq ▸ ht1)
    let y₂ : Fin 4 → V := fun t ↦ hP.partVertex (hf t) 2
    let y₃ : Fin 4 → V := fun t ↦ hP.partVertex (hf t) 3
    have hy : ∀ s t : Fin 4, y₂ s = y₂ t ∨ y₃ s = y₃ t := fun s t ↦ by
      by_cases hst : s = t
      · exact Or.inl (congrArg y₂ hst)
      · obtain ⟨v, hvs, hvt⟩ := hinter.exists_mem_set (hf s) (hf t)
        obtain ⟨i, hvi⟩ := hP.exists_mem_part_of_mem_edge (hf s) hvs
        fin_cases i
        · exfalso
          exact hst (hx₀ ((hP.partVertex_eq_of_mem (hf s) hvs hvi).trans
            (hP.partVertex_eq_of_mem (hf t) hvt hvi).symm))
        · exfalso
          exact hst (hx₁ ((hP.partVertex_eq_of_mem (hf s) hvs hvi).trans
            (hP.partVertex_eq_of_mem (hf t) hvt hvi).symm))
        · exact Or.inl ((hP.partVertex_eq_of_mem (hf s) hvs hvi).trans
            (hP.partVertex_eq_of_mem (hf t) hvt hvi).symm)
        · exact Or.inr ((hP.partVertex_eq_of_mem (hf s) hvs hvi).trans
            (hP.partVertex_eq_of_mem (hf t) hvt hvi).symm)
    rcases all_eq_or_all_eq_of_forall_eq_or_eq y₂ y₃ hy with h2 | h3
    · exact gyarfas_cover_of_star hP hinter hf hx₀ hx₁
        (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun t ↦ h2 t 0)
    · exact gyarfas_cover_of_star hP hinter hf hx₀ hx₁
        (a := 3) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun t ↦ h3 t 0)

/-- Every `4`-partite `4`-uniform hypergraph with finite vertex set and `ν(H) ≤ 1` satisfies
`τ(H) ≤ 3`. -/
theorem IsPartite.vertexCoverNum_le_three_of_matchingNum_le_one {H : Hypergraph V}
    (hV : V(H).Finite) (hp : H.IsPartite 4) (hν : H.matchingNum ≤ 1) :
    H.vertexCoverNum ≤ 3 :=
  hp.vertexCoverNum_le_three_of_intersecting hV
    ((hp.hasNonemptyEdges (by omega)).intersecting_iff_matchingNum_le_one.mpr hν)

/-- Ryser's bound `τ(H) ≤ 3 * ν(H)` holds for every finite `4`-partite `4`-uniform hypergraph
with `ν(H) ≤ 1`. -/
theorem ryserConjectureFor_four_of_matchingNum_le_one (n : ℕ) (H : Hypergraph (Fin n))
    (hp : H.IsPartite 4) (hν : H.matchingNum ≤ 1) :
    H.vertexCoverNum ≤ 3 * H.matchingNum := by
  rcases eq_or_ne H.matchingNum 0 with h0 | hne0
  · have hemp : E(H) = ∅ := by
      by_contra hne
      have hpos :=
        (H.matchingNum_pos_iff_edgeSet_nonempty).mpr (Set.ne_empty_iff_nonempty.mp hne)
      rw [h0] at hpos
      simp at hpos
    have hcov0 : H.IsVertexCover ∅ := by simp [isVertexCover_iff, hemp]
    have hvc0 : H.vertexCoverNum = 0 :=
      nonpos_iff_eq_zero.mp (by simpa using hcov0.vertexCoverNum_le_encard)
    rw [h0, hvc0]
    simp
  · have h1 : H.matchingNum = 1 :=
      le_antisymm hν (Order.add_one_le_of_lt (pos_iff_ne_zero.mpr hne0))
    rw [h1, mul_one]
    exact hp.vertexCoverNum_le_three_of_matchingNum_le_one (Set.toFinite _) hν

end IntersectingAndGyarfas

section TruncatedProjPlaneThree

/-- The truncated projective plane `PG(2, 3)` on `Fin 4 × Fin 3`: the `4`-partite `4`-uniform
intersecting hypergraph with `9` hyperedges `{(0, u), (1, v), (2, u + v), (3, u - v)}`. -/
def truncatedProjPlaneThree : Hypergraph (Fin 4 × Fin 3) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ u v : Fin 3, e = {(0, u), (1, v), (2, u + v), (3, u - v)}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `truncatedProjPlaneThree` is `Set.univ`. -/
@[simp]
theorem truncatedProjPlaneThree_vertexSet : V(truncatedProjPlaneThree) = Set.univ := by rfl

/-- The hyperedge set of `truncatedProjPlaneThree`. -/
theorem truncatedProjPlaneThree_edgeSet :
    E(truncatedProjPlaneThree) =
      {e | ∃ u v : Fin 3, e = {(0, u), (1, v), (2, u + v), (3, u - v)}} := by rfl

/-- Membership characterization for `E(truncatedProjPlaneThree)`. -/
@[simp, grind =]
theorem mem_truncatedProjPlaneThree_edgeSet_iff {e : Set (Fin 4 × Fin 3)} :
    e ∈ E(truncatedProjPlaneThree) ↔
      ∃ u v : Fin 3, e = {(0, u), (1, v), (2, u + v), (3, u - v)} := by rfl

/-- The canonical `4`-partition `fun i ↦ {x : Fin 4 × Fin 3 | x.1 = i}` of
`truncatedProjPlaneThree`. -/
def truncatedProjPlaneThreeParts : Fin 4 → Set (Fin 4 × Fin 3) :=
  fun i ↦ {x | x.1 = i}

/-- Definitional unfolding of `Hypergraph.truncatedProjPlaneThreeParts`. -/
lemma truncatedProjPlaneThreeParts_def :
    truncatedProjPlaneThreeParts = fun i : Fin 4 ↦ {x : Fin 4 × Fin 3 | x.1 = i} := by rfl

/-- Evaluation of `truncatedProjPlaneThreeParts` at `i : Fin 4`. -/
@[simp]
theorem truncatedProjPlaneThreeParts_apply (i : Fin 4) :
    truncatedProjPlaneThreeParts i = {x : Fin 4 × Fin 3 | x.1 = i} := by rfl

/-- `truncatedProjPlaneThree` is `4`-partite with parts `truncatedProjPlaneThreeParts`. -/
theorem isPartiteWith_truncatedProjPlaneThree :
    truncatedProjPlaneThree.IsPartiteWith truncatedProjPlaneThreeParts := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨k, y⟩ hi hj
    simp only [truncatedProjPlaneThreeParts_apply, Set.mem_ofPred_eq] at hi hj
    exact hij (hi.symm.trans hj)
  · ext ⟨i, y⟩
    simp
  · intro e he i
    rw [mem_truncatedProjPlaneThree_edgeSet_iff] at he
    obtain ⟨u, v, rfl⟩ := he
    fin_cases i
    · refine ⟨(0, u), ⟨by simp, by simp⟩, ?_⟩
      rintro ⟨k, y⟩ ⟨hy, hk⟩
      simp only [truncatedProjPlaneThreeParts_apply, Set.mem_ofPred_eq] at hk
      subst hk
      simp_all
    · refine ⟨(1, v), ⟨by simp, by simp⟩, ?_⟩
      rintro ⟨k, y⟩ ⟨hy, hk⟩
      simp only [truncatedProjPlaneThreeParts_apply, Set.mem_ofPred_eq] at hk
      subst hk
      simp_all
    · refine ⟨(2, u + v), ⟨by simp, by simp⟩, ?_⟩
      rintro ⟨k, y⟩ ⟨hy, hk⟩
      simp only [truncatedProjPlaneThreeParts_apply, Set.mem_ofPred_eq] at hk
      subst hk
      simp_all
    · refine ⟨(3, u - v), ⟨by simp, by simp⟩, ?_⟩
      rintro ⟨k, y⟩ ⟨hy, hk⟩
      simp only [truncatedProjPlaneThreeParts_apply, Set.mem_ofPred_eq] at hk
      subst hk
      simp_all

/-- `truncatedProjPlaneThree` is `4`-partite. -/
theorem isPartite_truncatedProjPlaneThree : truncatedProjPlaneThree.IsPartite 4 :=
  isPartiteWith_truncatedProjPlaneThree.isPartite

/-- Every two hyperedges of `truncatedProjPlaneThree` intersect. -/
theorem intersecting_truncatedProjPlaneThree : E(truncatedProjPlaneThree).Intersecting := by
  rw [Set.intersecting_iff_pairwise_not_disjoint]
  refine ⟨?_, ?_⟩
  · rintro e₁ he₁ e₂ he₂ -
    rw [mem_truncatedProjPlaneThree_edgeSet_iff] at he₁ he₂
    obtain ⟨u₁, v₁, rfl⟩ := he₁
    obtain ⟨u₂, v₂, rfl⟩ := he₂
    have hcoord : u₁ = u₂ ∨ v₁ = v₂ ∨ u₁ + v₁ = u₂ + v₂ ∨ u₁ - v₁ = u₂ - v₂ := by
      revert u₁ v₁ u₂ v₂
      decide
    rw [Set.not_disjoint_iff]
    rcases hcoord with h0 | h1 | h2 | h3
    · exact ⟨(0, u₁), by simp, by simp [h0]⟩
    · exact ⟨(1, v₁), by simp, by simp [h1]⟩
    · exact ⟨(2, u₁ + v₁), by simp, by simp [h2]⟩
    · exact ⟨(3, u₁ - v₁), by simp, by simp [h3]⟩
  · intro hbot
    have hmem : ({(0, 0), (1, 0), (2, 0), (3, 0)} : Set (Fin 4 × Fin 3)) ∈
        E(truncatedProjPlaneThree) := by
      rw [mem_truncatedProjPlaneThree_edgeSet_iff]
      exact ⟨0, 0, by simp⟩
    rw [hbot, Set.mem_singleton_iff] at hmem
    exact (Set.insert_nonempty _ _).ne_empty hmem

/-- The extended matching number of `truncatedProjPlaneThree` is `1`. -/
@[simp]
theorem matchingNum_truncatedProjPlaneThree : truncatedProjPlaneThree.matchingNum = 1 := by
  refine le_antisymm (matchingNum_le_one_of_intersecting intersecting_truncatedProjPlaneThree) ?_
  have hM : truncatedProjPlaneThree.IsMatching
      {{(0, 0), (1, 0), (2, 0), (3, 0)}} :=
    ⟨Set.singleton_subset_iff.mpr
        (by rw [mem_truncatedProjPlaneThree_edgeSet_iff]; exact ⟨0, 0, by simp⟩),
      Set.pairwise_singleton _ _⟩
  simpa using hM.encard_le_matchingNum

private def badV (u : Fin 3) (p : Fin 4 × Fin 3) : Fin 3 :=
  match p.1 with
  | 0 => 0
  | 1 => p.2
  | 2 => p.2 - u
  | 3 => u - p.2

private lemma not_mem_edge_of_avoid (a b : Fin 4 × Fin 3) :
    ∃ u v : Fin 3,
      a ∉ ({(0, u), (1, v), (2, u + v), (3, u - v)} : Set (Fin 4 × Fin 3)) ∧
      b ∉ ({(0, u), (1, v), (2, u + v), (3, u - v)} : Set (Fin 4 × Fin 3)) := by
  classical
  let U : Finset (Fin 3) := (if a.1 = 0 then {a.2} else ∅) ∪ (if b.1 = 0 then {b.2} else ∅)
  have hUcard : U.card < (Finset.univ : Finset (Fin 3)).card := by
    have h1 : (if a.1 = 0 then ({a.2} : Finset (Fin 3)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if b.1 = 0 then ({b.2} : Finset (Fin 3)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hU : U.card ≤ 2 := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    simpa using hU.trans_lt (by decide : 2 < 3)
  obtain ⟨u, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hUcard
  let Vu : Finset (Fin 3) :=
    (if a.1 ≠ 0 then {badV u a} else ∅) ∪ (if b.1 ≠ 0 then {badV u b} else ∅)
  have hVcard : Vu.card < (Finset.univ : Finset (Fin 3)).card := by
    have h1 : (if a.1 ≠ 0 then ({badV u a} : Finset (Fin 3)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if b.1 ≠ 0 then ({badV u b} : Finset (Fin 3)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hV : Vu.card ≤ 2 := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    simpa using hV.trans_lt (by decide : 2 < 3)
  obtain ⟨v, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hVcard
  have huv_avoid : ∀ (p : Fin 4 × Fin 3),
      (p.1 = 0 → u ≠ p.2) → (p.1 ≠ 0 → v ≠ badV u p) →
      p ∉ ({(0, u), (1, v), (2, u + v), (3, u - v)} : Set (Fin 4 × Fin 3)) := by
    rintro ⟨i, y⟩ hp0 hp1 hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp0 rfl rfl
    · exact hp1 (by decide : (1 : Fin 4) ≠ 0) (by simp [badV])
    · exact hp1 (by decide : (2 : Fin 4) ≠ 0) (by simp [badV])
    · exact hp1 (by decide : (3 : Fin 4) ≠ 0) (by simp [badV])
  refine ⟨u, v, huv_avoid a ?_ ?_, huv_avoid b ?_ ?_⟩
  · intro ha0 ha2
    apply hu.2
    simp [U, ha0, ha2]
  · intro ha0 hva
    apply hv.2
    simp [Vu, ha0, hva]
  · intro hb0 hb2
    apply hu.2
    simp [U, hb0, hb2]
  · intro hb0 hvb
    apply hv.2
    simp [Vu, hb0, hvb]

/-- The extended vertex-cover number of `truncatedProjPlaneThree` is `3`. -/
@[simp]
theorem vertexCoverNum_truncatedProjPlaneThree :
    truncatedProjPlaneThree.vertexCoverNum = 3 := by
  refine le_antisymm ?_ ?_
  · exact isPartite_truncatedProjPlaneThree.vertexCoverNum_le_three_of_intersecting
      (Set.toFinite _) intersecting_truncatedProjPlaneThree
  · refine le_sInf fun _ ⟨T, hT, hm⟩ ↦ hm ▸ ?_
    by_contra! hlt
    have hTle : T.encard ≤ 2 := Order.le_of_lt_add_one (show T.encard < (2 : ℕ∞) + 1 from hlt)
    have hTfin : T.Finite := Set.finite_of_encard_le_coe hTle
    have hTpair : ∃ a b : Fin 4 × Fin 3, T ⊆ {a, b} := by
      have hcard : hTfin.toFinset.card ≤ 2 := by
        have h' := hTle
        rw [hTfin.encard_eq_coe_toFinset_card] at h'
        exact Nat.cast_le.mp h'
      match hc : hTfin.toFinset.card with
      | 0 =>
        refine ⟨(0, 0), (0, 0), fun x hx ↦ ?_⟩
        have hx' := (Set.Finite.mem_toFinset hTfin).mpr hx
        rw [Finset.card_eq_zero.mp hc] at hx'
        exact absurd hx' (Finset.notMem_empty _)
      | 1 =>
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        refine ⟨a, a, fun x hx ↦ ?_⟩
        have hx' := (Set.Finite.mem_toFinset hTfin).mpr hx
        rw [ha, Finset.mem_singleton] at hx'
        simp [hx']
      | 2 =>
        obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hc
        refine ⟨a, b, fun x hx ↦ ?_⟩
        have hx' := (Set.Finite.mem_toFinset hTfin).mpr hx
        rw [hab, Finset.mem_insert, Finset.mem_singleton] at hx'
        simpa using hx'
      | _ + 3 => omega
    obtain ⟨a, b, hTab⟩ := hTpair
    obtain ⟨u, v, hauv, hbuv⟩ := not_mem_edge_of_avoid a b
    obtain ⟨x, hxe, hxT⟩ := hT _ (mem_truncatedProjPlaneThree_edgeSet_iff.mpr ⟨u, v, rfl⟩)
    rcases hTab hxT with rfl | rfl
    · exact hauv hxe
    · exact hbuv hxe

private def pg23Coord (i : Fin 4) (u v : Fin 3) : Fin 3 :=
  match i with
  | 0 => u
  | 1 => v
  | 2 => u + v
  | 3 => u - v

private def pg23ProjPair (i j : Fin 4) (t : Fin 3) : Fin 3 × Fin 3 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (t, t)
  else if i ≠ 1 ∧ j ≠ 1 then (t, 0)
  else (0, t)

private lemma pg23Coord_projPair_inj (i j : Fin 4) (hij : i ≠ j) :
    Function.Injective (fun t ↦ pg23Coord i (pg23ProjPair i j t).1 (pg23ProjPair i j t).2) ∧
    Function.Injective (fun t ↦ pg23Coord j (pg23ProjPair i j t).1 (pg23ProjPair i j t).2) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pg23ProjPair, pg23Coord, Function.Injective, neg_inj]

/-- Every two-part projection of `truncatedProjPlaneThree` onto distinct parts `i ≠ j` has
extended matching number `3` (attaining the boundary of the case split in Gyárfás's theorem). -/
theorem twoPartProj_matchingNum_truncatedProjPlaneThree {i j : Fin 4} (hij : i ≠ j) :
    (truncatedProjPlaneThree.twoPartProj truncatedProjPlaneThreeParts i j).matchingNum = 3 := by
  let B := truncatedProjPlaneThree.twoPartProj truncatedProjPlaneThreeParts i j
  have hBp : B.IsPartite 2 := isPartiteWith_truncatedProjPlaneThree.twoPartProj_isPartite hij
  have hpart_card : ∀ k : Fin 4, (truncatedProjPlaneThreeParts k).encard = 3 := fun k ↦ by
    have hrange : Set.range (fun y : Fin 3 ↦ (k, y)) = truncatedProjPlaneThreeParts k := by
      ext ⟨a, y⟩
      simp [eq_comm]
    have hinj : Function.Injective (fun y : Fin 3 ↦ (k, y)) := fun y₁ y₂ h ↦ (Prod.ext_iff.mp h).2
    rw [← hrange, ← Set.image_univ, hinj.encard_image]
    simp
  have hle : B.matchingNum ≤ 3 := by
    have hmul : (2 : ℕ∞) * B.matchingNum ≤ V(B).encard := hBp.mul_matchingNum_le_encard_vertexSet
    have hV6 : V(B).encard ≤ 6 := by
      rw [show V(B) = truncatedProjPlaneThreeParts i ∪ truncatedProjPlaneThreeParts j from
        twoPartProj_vertexSet _ _ _ _]
      calc (truncatedProjPlaneThreeParts i ∪ truncatedProjPlaneThreeParts j).encard
          ≤ (truncatedProjPlaneThreeParts i).encard + (truncatedProjPlaneThreeParts j).encard :=
            Set.encard_union_le _ _
        _ = 3 + 3 := by rw [hpart_card i, hpart_card j]
        _ = 6 := rfl
    have h2le6 : (2 : ℕ∞) * B.matchingNum ≤ 6 := hmul.trans hV6
    have hfin : B.matchingNum < ⊤ := matchingNum_lt_top (Set.toFinite _)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    rw [← hm] at h2le6 ⊢
    norm_cast at h2le6 ⊢
    omega
  have hge : 3 ≤ B.matchingNum := by
    let u : Fin 3 → Fin 3 := fun t ↦ (pg23ProjPair i j t).1
    let v : Fin 3 → Fin 3 := fun t ↦ (pg23ProjPair i j t).2
    let b : Fin 3 → Set (Fin 4 × Fin 3) := fun t ↦
      {(0, u t), (1, v t), (2, u t + v t), (3, u t - v t)} ∩
        (truncatedProjPlaneThreeParts i ∪ truncatedProjPlaneThreeParts j)
    have hmem : ∀ t : Fin 3, b t ∈ E(B) := fun t ↦
      (mem_twoPartProj_edgeSet_iff).mpr
        ⟨_, mem_truncatedProjPlaneThree_edgeSet_iff.mpr ⟨u t, v t, rfl⟩, rfl⟩
    have hcoord_mem : ∀ (t : Fin 3) (k : Fin 4),
        (k, pg23Coord k (u t) (v t)) ∈
          ({(0, u t), (1, v t), (2, u t + v t), (3, u t - v t)} :
            Set (Fin 4 × Fin 3)) := fun t k ↦ by
      fin_cases k <;> simp [pg23Coord]
    have hmem_coord : ∀ (t : Fin 3) (x : Fin 4 × Fin 3),
        x ∈ b t → (x.1 = i ∨ x.1 = j) ∧ x.2 = pg23Coord x.1 (u t) (v t) := fun t ⟨k, y⟩ hx ↦ by
      simp only [b, Set.mem_inter_iff, Set.mem_union, truncatedProjPlaneThreeParts_apply,
        Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      refine ⟨hx.2, ?_⟩
      rcases hx.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    obtain ⟨hi_inj, hj_inj⟩ := pg23Coord_projPair_inj i j hij
    have hdisj : ∀ {s t : Fin 3}, s ≠ t → Disjoint (b s) (b t) := fun {s t} hst ↦ by
      rw [Set.disjoint_left]
      intro x hxs hxt
      obtain ⟨hk, hxs'⟩ := hmem_coord s x hxs
      obtain ⟨-, hxt'⟩ := hmem_coord t x hxt
      have heq : pg23Coord x.1 (u s) (v s) = pg23Coord x.1 (u t) (v t) := hxs'.symm.trans hxt'
      rcases hk with hxi | hxj
      · rw [hxi] at heq; exact hst (hi_inj heq)
      · rw [hxj] at heq; exact hst (hj_inj heq)
    have hbinj : Function.Injective b := fun s t heq ↦ by
      by_contra hst
      have hx : (i, pg23Coord i (u s) (v s)) ∈ b s :=
        ⟨hcoord_mem s i, Or.inl (by simp)⟩
      exact Set.disjoint_left.mp (hdisj hst) hx (heq ▸ hx)
    have hM : B.IsMatching (Set.range b) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨t, rfl⟩; exact hmem t
      · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
        exact hdisj (fun h ↦ hne (congrArg b h))
    have hcard3 : (Set.range b).encard = 3 := by
      rw [← Set.image_univ, hbinj.encard_image]
      simp
    exact hcard3 ▸ hM.encard_le_matchingNum
  exact le_antisymm hle hge

end TruncatedProjPlaneThree

end Hypergraph
