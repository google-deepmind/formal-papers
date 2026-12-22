module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Order.Lattice.Nat

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Pósa Rotations: External Neighborhoods, Longest Paths, Boosters, and Path Lists

This module develops the foundational definitions and structural lemmas for Pósa's
rotation--extension method on simple graphs:

1. **External neighborhood helpers** (`SimpleGraph.externalNeighborFinset_mono`,
   `SimpleGraph.card_externalNeighborFinset_le`, `SimpleGraph.ncard_externalNeighborSet_coe`):
   monotonicity, cardinality bounds, and `Set.ncard` compatibility for the canonical
   `SimpleGraph.externalNeighborFinset` / `SimpleGraph.externalNeighborSet` carriers from
   `PaperLib.Combinatorics.SimpleGraph.GraphTransport`.
2. **Longest paths and Pósa boosters** (`SimpleGraph.longestPathLength`, `SimpleGraph.IsBooster`,
   `SimpleGraph.boosterFinset`): maximum path length in finite graphs, attainment on nonempty vertex
   types, characterization of Hamiltonian paths via `longestPathLength = Fintype.card V - 1`,
   connectedness lower bounds, and non-edge booster predicates and finsets.
3. **Path-list representation and single Pósa rotation** (`SimpleGraph.IsPathList`,
   `SimpleGraph.pathListEdgeFinset`, `SimpleGraph.posaRotateList`): equivalence between simple
   walks and duplicate-free adjacency chains, path edge finsets, degree-two characterization of
   internal path vertices, and invariance and edge-deletion bounds under a single Pósa rotation.

## Main declarations

* `SimpleGraph.externalNeighborFinset_mono`, `SimpleGraph.card_externalNeighborFinset_le`,
  `SimpleGraph.ncard_externalNeighborSet_coe`.
* `SimpleGraph.longestPathLength`, `SimpleGraph.longestPathLength_def`,
  `SimpleGraph.Walk.IsPath.length_le_longestPathLength`,
  `SimpleGraph.exists_isPath_length_eq_longestPathLength`, `SimpleGraph.longestPathLength_lt_card`,
  `SimpleGraph.longestPathLength_eq_card_sub_one_iff_hasHamiltonianPath`,
  `SimpleGraph.longestPathLength_mono`, `SimpleGraph.one_le_longestPathLength_of_connected`.
* `SimpleGraph.IsBooster`, `SimpleGraph.isBooster_def`, `SimpleGraph.isBooster_mk`,
  `SimpleGraph.not_isBooster_diag`, `SimpleGraph.not_isBooster_of_mem_edgeSet`,
  `SimpleGraph.boosterFinset`, `SimpleGraph.mem_boosterFinset`.
* `SimpleGraph.IsPathList`, `SimpleGraph.isPathList_def`,
  `SimpleGraph.Walk.IsPath.isPathList_support`, `SimpleGraph.IsPathList.exists_walk`.
* `SimpleGraph.pathListEdgeFinset`, `SimpleGraph.mem_pathListEdgeFinset_iff`,
  `SimpleGraph.pathListEdgeFinset_subset_edgeFinset_of_isPathList`,
  `SimpleGraph.degree_two_in_pathListEdgeFinset`.
* `SimpleGraph.posaRotateList`, `SimpleGraph.posaRotateList_ne_nil`,
  `SimpleGraph.isPathList_posaRotateList`, `SimpleGraph.length_posaRotateList`,
  `SimpleGraph.head_posaRotateList`, `SimpleGraph.getLast_posaRotateList`,
  `SimpleGraph.toFinset_posaRotateList`, `SimpleGraph.pathListEdgeFinset_sdiff_posaRotateList`,
  `SimpleGraph.exists_posaRotateList_of_mem_internal`.

## References

* Guorui Ma, Zhifei Yan, *Sharp threshold for Hamilton cycles in randomly perturbed sparse
  graphs*, arXiv:2605.29553 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. External Neighborhood Helpers -/

section ExternalNeighborhood

/-- External neighborhoods are monotone with respect to spanning supergraphs. -/
@[gcongr, mono]
theorem externalNeighborFinset_mono {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hGH : G ≤ H) (X : Finset V) :
    G.externalNeighborFinset X ⊆ H.externalNeighborFinset X := by
  intro y hy
  rw [mem_externalNeighborFinset_iff] at hy ⊢
  exact ⟨hy.1, hy.2.imp fun x ⟨hx, hadj⟩ ↦ ⟨hx, hGH hadj⟩⟩

/-- Cardinality bound `#(G.externalNeighborFinset X) ≤ Fintype.card V - #X`. -/
theorem card_externalNeighborFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) :
    #(G.externalNeighborFinset X) ≤ Fintype.card V - #X := by
  classical
  calc
    #(G.externalNeighborFinset X) ≤ #(Finset.univ \ X) :=
      Finset.card_le_card (G.externalNeighborFinset_subset_sdiff fun _ _ _ _ ↦ Finset.mem_univ _)
    _ = Fintype.card V - #X := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]

/-- The set cardinality `(G.externalNeighborSet (X : Set V)).ncard` equals
`#(G.externalNeighborFinset X)`. -/
@[simp]
theorem ncard_externalNeighborSet_coe {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) :
    (G.externalNeighborSet (X : Set V)).ncard = #(G.externalNeighborFinset X) := by
  rw [← G.coe_externalNeighborFinset X, Set.ncard_coe_finset]

end ExternalNeighborhood

/-! ### 2. Longest Path Length and Pósa Boosters -/

section LongestPathAndBoosters

private lemma bddAbove_pathLengths {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n} := by
  let _ := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨_, _, _, hp, hn⟩ ↦ hn ▸ hp.length_lt.le⟩

/-- The maximum length (number of edges) of a simple path in `G` (defaulting to `0` when `V` is
empty). -/
noncomputable def longestPathLength {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n}

/-- Definitional unfolding of `SimpleGraph.longestPathLength`. -/
theorem longestPathLength_def {V : Type*} (G : SimpleGraph V) :
    G.longestPathLength =
      sSup {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n} :=
  rfl

/-- Every simple path in `G` has length at most `G.longestPathLength` on a finite vertex type. -/
theorem Walk.IsPath.length_le_longestPathLength {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length ≤ G.longestPathLength :=
  le_csSup (bddAbove_pathLengths G) ⟨u, v, p, hp, rfl⟩

/-- On a nonempty finite vertex type, `G.longestPathLength` is attained by some simple path. -/
theorem exists_isPath_length_eq_longestPathLength {V : Type*} [Finite V]
    [Nonempty V] (G : SimpleGraph V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = G.longestPathLength := by
  obtain ⟨x⟩ := ‹Nonempty V›
  exact Nat.sSup_mem
    (⟨0, ⟨x, x, Walk.nil, Walk.IsPath.nil, rfl⟩⟩ :
      {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n}.Nonempty)
    (bddAbove_pathLengths G)

/-- On a nonempty finite vertex type, `G.longestPathLength < Fintype.card V`. -/
theorem longestPathLength_lt_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : G.longestPathLength < Fintype.card V := by
  obtain ⟨u, v, p, hp, hlen⟩ := G.exists_isPath_length_eq_longestPathLength
  exact hlen ▸ hp.length_lt

/-- On a nonempty finite vertex type, `G.longestPathLength = Fintype.card V - 1` if and only if
`G` has a Hamiltonian path. -/
theorem longestPathLength_eq_card_sub_one_iff_hasHamiltonianPath {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    G.longestPathLength = Fintype.card V - 1 ↔ G.HasHamiltonianPath := by
  rw [hasHamiltonianPath_def]
  constructor
  · intro h
    obtain ⟨u, v, p, hp, hlen⟩ := G.exists_isPath_length_eq_longestPathLength
    exact ⟨u, v, p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp, hlen.trans h⟩⟩
  · rintro ⟨u, v, p, hp⟩
    obtain ⟨hp_path, hlen⟩ := Walk.isHamiltonian_iff_isPath_and_length_eq.mp hp
    have hle : Fintype.card V - 1 ≤ G.longestPathLength :=
      hlen ▸ hp_path.length_le_longestPathLength
    have hlt : G.longestPathLength < Fintype.card V := G.longestPathLength_lt_card
    omega

/-- Longest path length is monotone under spanning supergraphs on a finite vertex type. -/
@[gcongr, mono]
theorem longestPathLength_mono {V : Type*} [Finite V]
    {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.longestPathLength ≤ H.longestPathLength := by
  cases isEmpty_or_nonempty V
  · simp [longestPathLength]
  · obtain ⟨u, v, p, hp, hlen⟩ := G.exists_isPath_length_eq_longestPathLength
    have hpH : (p.mapLe hGH).IsPath :=
      Walk.IsPath.mk' (by rw [p.support_mapLe_eq_support hGH]; exact hp.support_nodup)
    calc
      G.longestPathLength = p.length := hlen.symm
      _ = (p.mapLe hGH).length := (p.length_mapLe hGH).symm
      _ ≤ H.longestPathLength := hpH.length_le_longestPathLength

/-- In a connected graph on at least `3` vertices, the longest path length is at least `1`. -/
theorem one_le_longestPathLength_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hconn : G.Connected) :
    1 ≤ G.longestPathLength := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w, hadj⟩ := (hconn.preconnected u v).nonempty_neighborSet_left huv.symm
  have hadj' : G.Adj u w := hadj
  exact (hadj'.length_toWalk).symm.le.trans hadj'.isPath_toWalk.length_le_longestPathLength

/-- A non-edge `e : Sym2 V` is a *booster* for `G` if `e` is not diagonal, `e ∉ G.edgeSet`, and
adjoining `e` to `G` either creates a Hamiltonian cycle or increases `longestPathLength`. -/
def IsBooster {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧
    ((G ⊔ SimpleGraph.fromEdgeSet {e}).IsHamiltonian ∨
      G.longestPathLength < (G ⊔ SimpleGraph.fromEdgeSet {e}).longestPathLength)

/-- Definitional unfolding of `SimpleGraph.IsBooster`. -/
theorem isBooster_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) :
    G.IsBooster e =
      (¬ e.IsDiag ∧ e ∉ G.edgeSet ∧
        ((G ⊔ SimpleGraph.fromEdgeSet {e}).IsHamiltonian ∨
          G.longestPathLength < (G ⊔ SimpleGraph.fromEdgeSet {e}).longestPathLength)) :=
  rfl

/-- Characterization of `G.IsBooster s(u, v)` in terms of distinctness, non-adjacency, and
Hamiltonicity or path-length increase under `G ⊔ SimpleGraph.edge u v`. -/
@[simp]
theorem isBooster_mk {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    G.IsBooster s(u, v) ↔
      u ≠ v ∧ ¬ G.Adj u v ∧
        ((G ⊔ SimpleGraph.edge u v).IsHamiltonian ∨
          G.longestPathLength < (G ⊔ SimpleGraph.edge u v).longestPathLength) := by
  simp [IsBooster, SimpleGraph.edge]

/-- A diagonal pair `s(u, u)` is never a booster. -/
theorem not_isBooster_diag {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u : V) :
    ¬ G.IsBooster s(u, u) :=
  fun h ↦ h.1 rfl

/-- An existing edge `e ∈ G.edgeSet` is never a booster. -/
theorem not_isBooster_of_mem_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) : ¬ G.IsBooster e :=
  fun h ↦ h.2.1 he

/-- The finset of all boosters of `G`. -/
noncomputable def boosterFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter G.IsBooster

/-- Membership characterization for `SimpleGraph.boosterFinset`. -/
@[simp]
theorem mem_boosterFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {e : Sym2 V} : e ∈ G.boosterFinset ↔ G.IsBooster e := by
  classical
  simp [boosterFinset]

end LongestPathAndBoosters

/-! ### 3. Path-List Representation and Single Pósa Rotation -/

section PathListAndRotation

/-- A vertex list `L : List V` represents a valid simple path in `G` if it is nonempty,
duplicate-free, and consecutive vertices are adjacent in `G`. -/
def IsPathList {V : Type*} (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj

/-- Definitional unfolding of `SimpleGraph.IsPathList`. -/
theorem isPathList_def {V : Type*} (G : SimpleGraph V) (L : List V) :
    G.IsPathList L = (L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj) :=
  rfl

/-- The vertex support of a simple path forms a valid path list. -/
theorem Walk.IsPath.isPathList_support {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : G.IsPathList p.support :=
  ⟨p.support_ne_nil, hp.support_nodup, p.isChain_adj_support⟩

/-- Every valid path list `L` in `G` is the support of a simple walk of length `L.length - 1`. -/
theorem IsPathList.exists_walk {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : G.IsPathList L) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support = L ∧ p.length = L.length - 1 := by
  refine ⟨L.head hL.1, L.getLast hL.1, Walk.ofSupport L hL.1 hL.2.2, ?_,
    Walk.support_ofSupport hL.1 hL.2.2, Walk.length_ofSupport hL.1 hL.2.2⟩
  exact Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hL.2.1)

/-- The finset of undirected edges traversed by consecutive vertices of `L`. -/
def pathListEdgeFinset {V : Type*} [DecidableEq V] (L : List V) : Finset (Sym2 V) :=
  (L.zipWith Sym2.mk L.tail).toFinset

private lemma mem_zipWith_sym2_mk_tail {V : Type*} {L : List V} {e : Sym2 V} :
    e ∈ L.zipWith Sym2.mk L.tail ↔ ∃ u v : V, [u, v] <:+: L ∧ e = s(u, v) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil =>
      simp only [List.tail_cons, List.zipWith_nil_right, List.not_mem_nil, false_iff,
        not_exists, not_and]
      intro u v huv
      have hlen := huv.length_le
      simp at hlen
    | cons b L =>
      simp only [List.tail_cons, List.zipWith_cons_cons, List.mem_cons] at ih ⊢
      rw [ih]
      constructor
      · rintro (rfl | ⟨u, v, huv, rfl⟩)
        · exact ⟨a, b, ⟨[], L, rfl⟩, rfl⟩
        · exact ⟨u, v, huv.trans ⟨[a], [], by simp⟩, rfl⟩
      · rintro ⟨u, v, ⟨s, t, hst⟩, rfl⟩
        cases s with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
          rcases hst with ⟨rfl, rfl, _⟩
          exact Or.inl rfl
        | cons c s =>
          simp only [List.cons_append, List.cons.injEq] at hst
          exact Or.inr ⟨u, v, ⟨s, t, hst.2⟩, rfl⟩

/-- Membership in `pathListEdgeFinset L` characterizes pairs of consecutive vertices in `L`. -/
theorem mem_pathListEdgeFinset_iff {V : Type*} [DecidableEq V] {L : List V} {e : Sym2 V} :
    e ∈ pathListEdgeFinset L ↔ ∃ u v : V, [u, v] <:+: L ∧ e = s(u, v) := by
  rw [pathListEdgeFinset, List.mem_toFinset, mem_zipWith_sym2_mk_tail]

/-- Every edge in `pathListEdgeFinset L` belongs to `G.edgeFinset` when `G.IsPathList L`. -/
theorem pathListEdgeFinset_subset_edgeFinset_of_isPathList {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {L : List V} (hL : G.IsPathList L) :
    pathListEdgeFinset L ⊆ G.edgeFinset := by
  intro e he
  rw [mem_pathListEdgeFinset_iff] at he
  obtain ⟨u, v, ⟨s, t, rfl⟩, rfl⟩ := he
  rw [mem_edgeFinset, mem_edgeSet]
  have hchain := List.isChain_append_cons_cons.mp (by simpa [List.append_assoc] using hL.2.2)
  exact hchain.2.1

/-- In a valid path list `L` containing three consecutive vertices `[a, y, b]`, the edges `s(a, y)`
and `s(y, b)` belong to `pathListEdgeFinset L`, `a ≠ b`, and `s(a, y)` and `s(y, b)` are the only
edges in `pathListEdgeFinset L` incident to `y`. -/
theorem degree_two_in_pathListEdgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} (hL : G.IsPathList L) {a y b : V} (hab : [a, y, b] <:+: L) :
    s(a, y) ∈ pathListEdgeFinset L ∧ s(y, b) ∈ pathListEdgeFinset L ∧ a ≠ b ∧
      ∀ e ∈ pathListEdgeFinset L, y ∈ e → e = s(a, y) ∨ e = s(y, b) := by
  obtain ⟨s, t, rfl⟩ := hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mem_pathListEdgeFinset_iff.mpr ⟨a, y, ⟨s, b :: t, by simp⟩, rfl⟩
  · exact mem_pathListEdgeFinset_iff.mpr ⟨y, b, ⟨s ++ [a], t, by simp⟩, rfl⟩
  · have hinf : [a, y, b] <:+: s ++ [a, y, b] ++ t := ⟨s, t, rfl⟩
    have hnodup_sub : [a, y, b].Nodup := hL.2.1.sublist hinf.sublist
    simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hnodup_sub
    exact hnodup_sub.1.2.1
  · intro e he hy
    obtain ⟨u, v, ⟨p, q, hpq⟩, rfl⟩ := mem_pathListEdgeFinset_iff.mp he
    let M := s ++ [a, y, b] ++ t
    have hM : M.Nodup := hL.2.1
    have hpq' : p ++ [u, v] ++ q = M := hpq
    let k := s.length
    let i := p.length
    have hlenM : M.length = s.length + 3 + t.length := by simp [M]; omega
    have hlenM' : M.length = p.length + 2 + q.length := by
      have h := congrArg List.length hpq'.symm
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hk2 : k + 2 < M.length := by omega
    have hi1 : i + 1 < M.length := by omega
    have hMk : M[k]'(by omega) = a := by simp [M, k]
    have hMk1 : M[k + 1]'(by omega) = y := by simp [M, k]
    have hMk2 : M[k + 2]'(by omega) = b := by simp [M, k]
    have hMi : M[i]'(by omega) = u := by simp [← hpq', i]
    have hMi1 : M[i + 1]'(by omega) = v := by simp [← hpq', i]
    have hinj := List.nodup_iff_injective_getElem.mp hM
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    · have hik : (⟨i, by omega⟩ : Fin M.length) = ⟨k + 1, by omega⟩ :=
        hinj (by simp [hMi, hMk1])
      have hik_val : i = k + 1 := congrArg Fin.val hik
      have hv : v = b := hMi1.symm.trans (by simp [hik_val, hMk2])
      rw [hv]
      exact Or.inr rfl
    · have hik : (⟨i + 1, by omega⟩ : Fin M.length) = ⟨k + 1, by omega⟩ :=
        hinj (by simp [hMi1, hMk1])
      have hik_val : i + 1 = k + 1 := congrArg Fin.val hik
      have hik' : i = k := by omega
      have hu : u = a := hMi.symm.trans (by simp [hik', hMk])
      rw [hu]
      exact Or.inl rfl

/-- Single elementary Pósa rotation of a path list `L₁ ++ [x] ++ L₂` around pivot `x`:
`L₁ ++ [x] ++ L₂.reverse`. -/
def posaRotateList {V : Type*} (L₁ : List V) (x : V) (L₂ : List V) : List V :=
  L₁ ++ [x] ++ L₂.reverse

/-- A rotated path list `posaRotateList L₁ x L₂` is always nonempty. -/
@[simp]
theorem posaRotateList_ne_nil {V : Type*} (L₁ : List V) (x : V) (L₂ : List V) :
    posaRotateList L₁ x L₂ ≠ [] := by
  simp [posaRotateList]

/-- Rotating a valid path list `L₁ ++ [x] ++ L₂` along an edge from the last vertex of `L₂` to
`x` produces a valid path list. -/
theorem isPathList_posaRotateList {V : Type*} {G : SimpleGraph V}
    {L₁ : List V} {x : V} {L₂ : List V} (hL₂ : L₂ ≠ [])
    (hL : G.IsPathList (L₁ ++ [x] ++ L₂)) (hadj : G.Adj (L₂.getLast hL₂) x) :
    G.IsPathList (posaRotateList L₁ x L₂) := by
  refine ⟨posaRotateList_ne_nil L₁ x L₂, ?_, ?_⟩
  · exact hL.2.1.perm (List.Perm.append_left _ (List.reverse_perm L₂).symm)
  · have hsp := List.isChain_split.mp (by simpa [List.append_assoc] using hL.2.2)
    have h1 : (L₁ ++ [x]).IsChain G.Adj := hsp.1
    have h2 : L₂.IsChain G.Adj := hsp.2.tail
    have h2rev : L₂.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (h2.imp fun _ _ h ↦ h.symm)
    rw [posaRotateList]
    refine h1.append h2rev fun a ha b hb ↦ ?_
    have h1last : (L₁ ++ [x]).getLast? = some x := by
      rw [List.getLast?_eq_some_getLast (by simp)]
      simp
    rw [h1last, Option.mem_some_iff] at ha
    subst ha
    have hrev_ne : L₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hL₂
    rw [List.head?_eq_some_head hrev_ne, Option.mem_some_iff] at hb
    rw [← hb, List.head_reverse]
    exact hadj.symm

/-- Elementary Pósa rotation preserves list length. -/
theorem length_posaRotateList {V : Type*} (L₁ : List V) (x : V) (L₂ : List V) :
    (posaRotateList L₁ x L₂).length = (L₁ ++ [x] ++ L₂).length := by
  simp [posaRotateList]

/-- Elementary Pósa rotation preserves the head vertex. -/
theorem head_posaRotateList {V : Type*} (L₁ : List V) (x : V) (L₂ : List V)
    (hne : posaRotateList L₁ x L₂ ≠ [] := posaRotateList_ne_nil L₁ x L₂) :
    (posaRotateList L₁ x L₂).head hne = (L₁ ++ [x] ++ L₂).head (by simp) := by
  cases L₁ with
  | nil => simp [posaRotateList]
  | cons a L₁ =>
    simp only [posaRotateList, List.cons_append, List.head_cons]

/-- When `L₂ ≠ []`, the last vertex of `posaRotateList L₁ x L₂` is `L₂.head hL₂`. -/
theorem getLast_posaRotateList {V : Type*} (L₁ : List V) (x : V) {L₂ : List V}
    (hL₂ : L₂ ≠ []) (hne : posaRotateList L₁ x L₂ ≠ [] := posaRotateList_ne_nil L₁ x L₂) :
    (posaRotateList L₁ x L₂).getLast hne = L₂.head hL₂ := by
  have hrev : L₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hL₂
  simp only [posaRotateList, List.getLast_append_of_ne_nil _ hrev, List.getLast_reverse]

/-- Elementary Pósa rotation preserves the vertex finset. -/
@[simp]
theorem toFinset_posaRotateList {V : Type*} [DecidableEq V] (L₁ : List V) (x : V)
    (L₂ : List V) :
    (posaRotateList L₁ x L₂).toFinset = (L₁ ++ [x] ++ L₂).toFinset := by
  ext v
  simp [posaRotateList]

private lemma infix_pair_append {α : Type*} {u v : α} {A B : List α}
    (h : [u, v] <:+: A ++ B) :
    [u, v] <:+: A ∨ [u, v] <:+: B ∨
      ∃ (hA : A ≠ []) (hB : B ≠ []), u = A.getLast hA ∧ v = B.head hB := by
  induction A with
  | nil => exact Or.inr (Or.inl h)
  | cons a A ih =>
    rcases h with ⟨s, t, hst⟩
    cases s with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
      rcases hst with ⟨rfl, hvt⟩
      cases A with
      | nil =>
        simp only [List.nil_append] at hvt
        subst hvt
        exact Or.inr (Or.inr ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl, rfl⟩)
      | cons b A =>
        simp only [List.cons_append, List.cons.injEq] at hvt
        rcases hvt with ⟨hvb, _⟩
        exact Or.inl ⟨[], A, by simp [hvb]⟩
    | cons c s =>
      simp only [List.cons_append, List.cons.injEq] at hst
      rcases ih ⟨s, t, hst.2⟩ with hA | hB | ⟨hA, hB, hu, hv⟩
      · exact Or.inl (hA.trans ⟨[a], [], by simp⟩)
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr ⟨List.cons_ne_nil _ _, hB, by simp [List.getLast_cons hA, hu], hv⟩)

/-- At most the broken edge `s(x, L₂.head hL₂)` is lost from `pathListEdgeFinset` under an
elementary Pósa rotation. -/
theorem pathListEdgeFinset_sdiff_posaRotateList {V : Type*} [DecidableEq V]
    (L₁ : List V) (x : V) {L₂ : List V} (hL₂ : L₂ ≠ []) :
    pathListEdgeFinset (L₁ ++ [x] ++ L₂) \ pathListEdgeFinset (posaRotateList L₁ x L₂) ⊆
      {s(x, L₂.head hL₂)} := by
  intro e he
  rw [Finset.mem_sdiff, mem_pathListEdgeFinset_iff, mem_pathListEdgeFinset_iff] at he
  obtain ⟨⟨u, v, huv, rfl⟩, hnot⟩ := he
  rw [Finset.mem_singleton]
  rcases infix_pair_append huv with h1 | h2 | ⟨_, _, hu, hv⟩
  · exfalso
    apply hnot
    exact ⟨u, v, h1.trans ⟨[], L₂.reverse, by simp [posaRotateList]⟩, rfl⟩
  · exfalso
    apply hnot
    exact ⟨v, u, h2.reverse.trans ⟨L₁ ++ [x], [], by simp [posaRotateList]⟩, Sym2.eq_swap⟩
  · simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x []),
      List.getLast_singleton] at hu
    rw [hu, hv]

/-- Given a valid path list `L` in `G` and a vertex `y ∈ L` distinct from `L.getLast` and adjacent
to `L.getLast`, there exists a valid rotated path list `L'` with the same length, head, and vertex
finset, losing at most `s(y, L'.getLast)`, and having `[y, L'.getLast]` as a contiguous infix of
`L`. -/
theorem exists_posaRotateList_of_mem_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} (hL : G.IsPathList L) {y : V} (hy : y ∈ L) (hy_last : y ≠ L.getLast hL.1)
    (hadj : G.Adj (L.getLast hL.1) y) :
    ∃ (L' : List V) (hL' : G.IsPathList L'),
      L'.length = L.length ∧
      L'.head hL'.1 = L.head hL.1 ∧
      L'.toFinset = L.toFinset ∧
      pathListEdgeFinset L \ pathListEdgeFinset L' ⊆ {s(y, L'.getLast hL'.1)} ∧
      [y, L'.getLast hL'.1] <:+: L := by
  obtain ⟨L₁, L₂, hL_eq⟩ := List.mem_iff_append.mp hy
  have hL_eq' : L = L₁ ++ [y] ++ L₂ := by simpa using hL_eq
  have hL₂ : L₂ ≠ [] := by
    rintro rfl
    apply hy_last
    symm
    rw [List.getLast_eq_iff_getLast?_eq_some]
    simp [hL_eq']
  have hadj' : G.Adj (L₂.getLast hL₂) y := by
    have hlast : L.getLast hL.1 = L₂.getLast hL₂ := by
      have h1 : L.getLast hL.1 = (L₁ ++ [y] ++ L₂).getLast (by simp) := by congr 1
      rw [h1, List.getLast_append_of_ne_nil _ hL₂]
    rwa [← hlast]
  have hL_split : G.IsPathList (L₁ ++ [y] ++ L₂) := hL_eq' ▸ hL
  have hL' : G.IsPathList (posaRotateList L₁ y L₂) :=
    isPathList_posaRotateList hL₂ hL_split hadj'
  refine ⟨posaRotateList L₁ y L₂, hL', ?_, ?_, ?_, ?_, ?_⟩
  · rw [length_posaRotateList, ← hL_eq']
  · rw [head_posaRotateList]
    simp only [← hL_eq']
  · rw [toFinset_posaRotateList, ← hL_eq']
  · rw [getLast_posaRotateList L₁ y hL₂ hL'.1]
    simpa [← hL_eq'] using pathListEdgeFinset_sdiff_posaRotateList L₁ y hL₂
  · rw [getLast_posaRotateList L₁ y hL₂ hL'.1]
    obtain ⟨z, L₂', rfl⟩ := List.exists_cons_of_ne_nil hL₂
    rw [List.head_cons]
    exact ⟨L₁, L₂', by simpa using hL_eq'.symm⟩

end PathListAndRotation

end SimpleGraph
