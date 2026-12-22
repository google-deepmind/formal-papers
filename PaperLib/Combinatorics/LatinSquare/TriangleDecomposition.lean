module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Tripartite Graphs, Partite Minimum Degree, and Triangle Decompositions

This module develops cross-neighborhoods, cross-degrees, tripartite vertex partitions, partite
minimum degree $\widehat{\delta}_{X, Y, Z}(G)$, triangle-divisibility, and integral and fractional
$K_3$-decompositions on finite simple graphs.

For a finite simple graph $G$ on `V`, `SimpleGraph.IsTripartiteWith G X Y Z` partitions all of
`Finset.univ` into three pairwise disjoint independent `Finset`s `X, Y, Z : Finset V` (unlike
`SimpleGraph.IsBipartiteWith` on `Set V`, which only covers `G.support`, isolated vertices belong to
a definite part and part cardinalities are tracked directly). Using the canonical bijection
`SimpleGraph.IsTripartiteWith.cliqueFinsetThreeEquiv` between `G.cliqueFinset 3` and ordered
cross-part triangles `G.tripartiteTriangleFinset X Y Z`, we characterize fractional triangle
decompositions via cross-part triple weightings, prove that fractional and integral decompositions
imply triangle-divisibility, establish `SimpleGraph.Iso` transport and `DecidableRel` congruence,
and exhibit positive and negative `[Nontrivial]` witnesses on `Fin 3`.

## Main declarations

- `SimpleGraph.crossNeighbors`, `SimpleGraph.crossDegree`, `SimpleGraph.tripartiteTriangleFinset`,
  `SimpleGraph.crossDegreeSet`, `SimpleGraph.partiteMinDegree`
- `SimpleGraph.IsTripartiteWith`, `SimpleGraph.IsTripartiteWith.cliqueFinsetThreeEquiv`,
  `SimpleGraph.IsTriangleDivisible`
- `SimpleGraph.IsTriangleDecomposition`, `SimpleGraph.HasTriangleDecomposition`,
  `SimpleGraph.IsFractionalTriangleDecomposition`, `SimpleGraph.HasFractionalTriangleDecomposition`,
  `SimpleGraph.IsTripartiteFractionalTriangleDecomp`
- `SimpleGraph.IsTripartiteWith.hasFractionalTriangleDecomposition_iff_exists_tripartite`,
  `SimpleGraph.HasFractionalTriangleDecomposition.isTriangleDivisible`,
  `SimpleGraph.HasTriangleDecomposition.isTriangleDivisible`
- `SimpleGraph.Iso.partiteMinDegree_map`, `SimpleGraph.Iso.isTripartiteWith_map`,
  `SimpleGraph.Iso.isTriangleDivisible_map`, `SimpleGraph.Iso.hasTriangleDecomposition_iff_of_iso`,
  `SimpleGraph.Iso.hasFractionalTriangleDecomposition_iff_of_iso`
- `SimpleGraph.singleEdgeFinThree`: single-edge tripartite graph on `Fin 3` separating
  tripartiteness from triangle-divisibility and triangle decomposability

## References

* Naivedya Amarnani, Amaury De Burgos, Wayne Broughton, *Packing and Covering Triangles in
  Bilaterally-Complete Tripartite Graphs*, arXiv:2307.08824 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace SimpleGraph

section CrossDegreesAndPartiteMinDegree

variable {V : Type*}

/-- Cross-neighborhood $\{u \in W \mid G.\mathrm{Adj}\ v\ u\}$ of `v` inside a finite set `W`. -/
def crossNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) : Finset V :=
  W.filter (G.Adj v)

/-- Definitional unfolding of `SimpleGraph.crossNeighbors`. -/
lemma crossNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :
    G.crossNeighbors W v = W.filter (G.Adj v) := rfl

/-- Membership in `G.crossNeighbors W v` holds if and only if `u ∈ W` and `G.Adj v u`. -/
@[simp, grind =]
lemma mem_crossNeighbors_iff (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v u : V) :
    u ∈ G.crossNeighbors W v ↔ u ∈ W ∧ G.Adj v u := Finset.mem_filter

/-- Cross-degree $d_G(v, W) = |N_G(v) \cap W|$ of `v` into a finite set `W`. -/
def crossDegree (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) : ℕ :=
  (G.crossNeighbors W v).card

/-- Definitional unfolding of `SimpleGraph.crossDegree`. -/
lemma crossDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :
    G.crossDegree W v = (G.crossNeighbors W v).card := rfl

/-- For any finite subset `W` and vertex `v`, the cross-degree $d_G(v, W)$ is at most `W.card`. -/
lemma crossDegree_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :
    G.crossDegree W v ≤ W.card := Finset.card_filter_le W (G.Adj v)

/-- Summing cross-degrees $\sum_{x \in X} d_G(x, Y)$ counts `{(x, y) ∈ X ×ˢ Y | G.Adj x y}`. -/
lemma sum_crossDegree_eq_card_filter_product (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    ∑ x ∈ X, G.crossDegree Y x = ((X ×ˢ Y).filter (fun p ↦ G.Adj p.1 p.2)).card := by
  simp only [crossDegree_def, crossNeighbors_def, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product]

/-- Double-counting cross-edges gives $\sum_{x \in X} d_G(x, Y) = \sum_{y \in Y} d_G(y, X)$. -/
lemma sum_crossDegree_comm (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    ∑ x ∈ X, G.crossDegree Y x = ∑ y ∈ Y, G.crossDegree X y := by
  rw [G.sum_crossDegree_eq_card_filter_product X Y, G.sum_crossDegree_eq_card_filter_product Y X]
  exact Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2,
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩, (Finset.mem_filter.mp hp).2.symm⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2,
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩, (Finset.mem_filter.mp hp).2.symm⟩,
      Prod.swap_swap p⟩)

/-- Ordered cross-part triangles $(x, y, z) \in X \times Y \times Z$ pairwise adjacent in `G`. -/
def tripartiteTriangleFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y Z : Finset V) : Finset (V × V × V) :=
  (X ×ˢ (Y ×ˢ Z)).filter (fun t ↦ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1)

/-- Definitional unfolding of `SimpleGraph.tripartiteTriangleFinset`. -/
lemma tripartiteTriangleFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V) :
    G.tripartiteTriangleFinset X Y Z = (X ×ˢ (Y ×ˢ Z)).filter
      (fun t ↦ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1) := rfl

/-- Membership of `t` in `G.tripartiteTriangleFinset X Y Z` characterizes ordered cross-part
triangles of `G`. -/
@[simp, grind =]
lemma mem_tripartiteTriangleFinset_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y Z : Finset V) (t : V × V × V) :
    t ∈ G.tripartiteTriangleFinset X Y Z ↔
      t.1 ∈ X ∧ t.2.1 ∈ Y ∧ t.2.2 ∈ Z ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1 := by
  simp only [tripartiteTriangleFinset_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Set $D_{X, Y, Z}(G)$ of cross-degrees across all six ordered pairs among `X`, `Y`, and `Z`. -/
def crossDegreeSet (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V) : Finset ℕ :=
  X.image (G.crossDegree Y) ∪ X.image (G.crossDegree Z) ∪ Y.image (G.crossDegree X) ∪
    Y.image (G.crossDegree Z) ∪ Z.image (G.crossDegree X) ∪ Z.image (G.crossDegree Y)

/-- Definitional unfolding of `SimpleGraph.crossDegreeSet`. -/
lemma crossDegreeSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V) :
    G.crossDegreeSet X Y Z =
      X.image (G.crossDegree Y) ∪ X.image (G.crossDegree Z) ∪ Y.image (G.crossDegree X) ∪
        Y.image (G.crossDegree Z) ∪ Z.image (G.crossDegree X) ∪ Z.image (G.crossDegree Y) := rfl

/-- Membership in `G.crossDegreeSet X Y Z` realizes one of the six ordered cross-degrees. -/
lemma mem_crossDegreeSet_iff (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V) (d : ℕ) :
    d ∈ G.crossDegreeSet X Y Z ↔
      (∃ x ∈ X, G.crossDegree Y x = d) ∨ (∃ x ∈ X, G.crossDegree Z x = d) ∨
        (∃ y ∈ Y, G.crossDegree X y = d) ∨ (∃ y ∈ Y, G.crossDegree Z y = d) ∨
        (∃ z ∈ Z, G.crossDegree X z = d) ∨ (∃ z ∈ Z, G.crossDegree Y z = d) := by
  simp only [crossDegreeSet_def, Finset.mem_union, Finset.mem_image, or_assoc]

/-- `G.crossDegreeSet X Y Z` is nonempty iff at least one of `X`, `Y`, `Z` is nonempty. -/
lemma crossDegreeSet_nonempty_iff (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V) :
    (G.crossDegreeSet X Y Z).Nonempty ↔ X.Nonempty ∨ Y.Nonempty ∨ Z.Nonempty := by
  simp only [crossDegreeSet_def, ← Finset.ne_empty_iff_nonempty, ne_eq, Finset.union_eq_empty,
    Finset.image_eq_empty]
  tauto

/-- Partite minimum degree $\widehat{\delta}_{X, Y, Z}(G)$ across distinct parts (`0` on `∅`). -/
def partiteMinDegree (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V) : ℕ :=
  if h : (G.crossDegreeSet X Y Z).Nonempty then (G.crossDegreeSet X Y Z).min' h else 0

/-- Definitional unfolding of `SimpleGraph.partiteMinDegree`. -/
lemma partiteMinDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V) :
    G.partiteMinDegree X Y Z =
      if h : (G.crossDegreeSet X Y Z).Nonempty then (G.crossDegreeSet X Y Z).min' h else 0 := rfl

/-- When `X`, `Y`, or `Z` is nonempty, `G.partiteMinDegree X Y Z ∈ G.crossDegreeSet X Y Z`. -/
lemma partiteMinDegree_mem_crossDegreeSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y Z : Finset V} (hne : X.Nonempty ∨ Y.Nonempty ∨ Z.Nonempty) :
    G.partiteMinDegree X Y Z ∈ G.crossDegreeSet X Y Z := by
  have hcs := (G.crossDegreeSet_nonempty_iff X Y Z).mpr hne
  simpa only [partiteMinDegree_def, hcs, dite_true] using Finset.min'_mem _ hcs

/-- If `X`, `Y`, `Z` each have size `n` (including `n = 0`), `G.partiteMinDegree X Y Z ≤ n`. -/
lemma partiteMinDegree_le_of_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y Z : Finset V} {n : ℕ} (hX : X.card = n) (hY : Y.card = n) (hZ : Z.card = n) :
    G.partiteMinDegree X Y Z ≤ n := by
  by_cases hcs : (G.crossDegreeSet X Y Z).Nonempty
  · rcases (mem_crossDegreeSet_iff G X Y Z _).mp
      (G.partiteMinDegree_mem_crossDegreeSet ((G.crossDegreeSet_nonempty_iff X Y Z).mp hcs)) with
      ⟨x, _, hd⟩ | ⟨x, _, hd⟩ | ⟨y, _, hd⟩ | ⟨y, _, hd⟩ | ⟨z, _, hd⟩ | ⟨z, _, hd⟩
    exacts [hd ▸ hY ▸ G.crossDegree_le_card Y x, hd ▸ hZ ▸ G.crossDegree_le_card Z x,
      hd ▸ hX ▸ G.crossDegree_le_card X y, hd ▸ hZ ▸ G.crossDegree_le_card Z y,
      hd ▸ hX ▸ G.crossDegree_le_card X z, hd ▸ hY ▸ G.crossDegree_le_card Y z]
  · simp [partiteMinDegree_def, hcs]

/-- When at least one of `X`, `Y`, `Z` is nonempty, `k ≤ G.partiteMinDegree X Y Z` holds if and
only if every cross-degree across distinct parts is at least `k`. -/
lemma le_partiteMinDegree_iff_of_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y Z : Finset V} (hne : X.Nonempty ∨ Y.Nonempty ∨ Z.Nonempty) {k : ℕ} :
    k ≤ G.partiteMinDegree X Y Z ↔
      (∀ x ∈ X, k ≤ G.crossDegree Y x ∧ k ≤ G.crossDegree Z x) ∧
        (∀ y ∈ Y, k ≤ G.crossDegree X y ∧ k ≤ G.crossDegree Z y) ∧
        (∀ z ∈ Z, k ≤ G.crossDegree X z ∧ k ≤ G.crossDegree Y z) := by
  have hcs := (G.crossDegreeSet_nonempty_iff X Y Z).mpr hne
  simp only [partiteMinDegree_def, hcs, dite_true, Finset.le_min'_iff, mem_crossDegreeSet_iff]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ⟨h _ (Or.inl ⟨x, hx, rfl⟩), h _ (Or.inr (Or.inl ⟨x, hx, rfl⟩))⟩,
      fun y hy ↦ ⟨h _ (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))),
        h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))))⟩,
      fun z hz ↦ ⟨h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, hz, rfl⟩))))),
        h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, hz, rfl⟩)))))⟩⟩, fun h d hd ↦ ?_⟩
  rcases hd with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩ |
    ⟨z, hz, rfl⟩
  exacts [(h.1 x hx).1, (h.1 x hx).2, (h.2.1 y hy).1, (h.2.1 y hy).2, (h.2.2 z hz).1,
    (h.2.2 z hz).2]

/-- For finite subsets `X`, `Y`, `Z` each of cardinality `n` (including `n = 0`) and any `k ≤ n`,
`k ≤ G.partiteMinDegree X Y Z` iff every cross-degree across distinct parts is at least `k`. -/
lemma le_partiteMinDegree_iff_of_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y Z : Finset V} {n k : ℕ} (hX : X.card = n) (hY : Y.card = n) (hZ : Z.card = n)
    (hk : k ≤ n) :
    k ≤ G.partiteMinDegree X Y Z ↔
      (∀ x ∈ X, k ≤ G.crossDegree Y x ∧ k ≤ G.crossDegree Z x) ∧
        (∀ y ∈ Y, k ≤ G.crossDegree X y ∧ k ≤ G.crossDegree Z y) ∧
        (∀ z ∈ Z, k ≤ G.crossDegree X z ∧ k ≤ G.crossDegree Y z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.eq_zero_of_le_zero hk, Finset.card_eq_zero.mp hX, Finset.card_eq_zero.mp hY,
      Finset.card_eq_zero.mp hZ]
  · exact G.le_partiteMinDegree_iff_of_nonempty (Or.inl (Finset.card_pos.mp (hX.symm ▸ hn)))

end CrossDegreesAndPartiteMinDegree

section TripartitePartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `(X, Y, Z)` partitions `Finset.univ` into three pairwise disjoint `Finset`s independent in `G`
(unlike `SimpleGraph.IsBipartiteWith` on `Set V`, isolated vertices belong to a definite part). -/
def IsTripartiteWith (G : SimpleGraph V) (X Y Z : Finset V) : Prop :=
  Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∪ Y ∪ Z = Finset.univ ∧
    (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) ∧
    (∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v)

/-- Characterization of `G.IsTripartiteWith X Y Z` by disjointness, covering, and independence of
`X`, `Y`, and `Z`. -/
@[simp, grind =]
lemma isTripartiteWith_iff (G : SimpleGraph V) (X Y Z : Finset V) :
    G.IsTripartiteWith X Y Z ↔
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∪ Y ∪ Z = Finset.univ ∧
        (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) ∧
        (∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) := Iff.rfl

/-- Every `t ∈ G.tripartiteTriangleFinset X Y Z` gives `{t.1, t.2.1, t.2.2} ∈ G.cliqueFinset 3`. -/
lemma mem_cliqueFinset_three_of_mem_tripartiteTriangleFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y Z : Finset V} {t : V × V × V}
    (ht : t ∈ G.tripartiteTriangleFinset X Y Z) :
    ({t.1, t.2.1, t.2.2} : Finset V) ∈ G.cliqueFinset 3 := by
  rw [mem_tripartiteTriangleFinset_iff] at ht
  exact mem_cliqueFinset_iff.mpr
    (is3Clique_triple_iff.mpr ⟨ht.2.2.2.1, ht.2.2.2.2.2.symm, ht.2.2.2.2.1⟩)

namespace IsTripartiteWith

variable {G : SimpleGraph V} {X Y Z : Finset V}

/-- Every vertex of a graph tripartite on `(X, Y, Z)` belongs to `X`, `Y`, or `Z`. -/
lemma mem_parts (h : G.IsTripartiteWith X Y Z) (v : V) : v ∈ X ∨ v ∈ Y ∨ v ∈ Z := by
  simpa only [Finset.mem_union, or_assoc] using
    (h.2.2.2.1.symm ▸ Finset.mem_univ v : v ∈ X ∪ Y ∪ Z)

/-- Swapping `X` and `Y` preserves `SimpleGraph.IsTripartiteWith`. -/
lemma symm_xy (h : G.IsTripartiteWith X Y Z) : G.IsTripartiteWith Y X Z :=
  ⟨h.1.symm, h.2.2.1, h.2.1, Finset.union_comm Y X ▸ h.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Swapping `Y` and `Z` preserves `SimpleGraph.IsTripartiteWith`. -/
lemma symm_yz (h : G.IsTripartiteWith X Y Z) : G.IsTripartiteWith X Z Y :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by ext; simp only [← h.2.2.2.1, Finset.mem_union]; tauto,
    h.2.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩

/-- Rotating `(X, Y, Z)` left to `(Y, Z, X)` preserves `SimpleGraph.IsTripartiteWith`. -/
lemma rotate_left (h : G.IsTripartiteWith X Y Z) : G.IsTripartiteWith Y Z X := h.symm_xy.symm_yz

/-- Rotating `(X, Y, Z)` right to `(Z, X, Y)` preserves `SimpleGraph.IsTripartiteWith`. -/
lemma rotate_right (h : G.IsTripartiteWith X Y Z) : G.IsTripartiteWith Z X Y := h.symm_yz.symm_xy

/-- Every edge of `G` tripartite on `(X, Y, Z)` joins `X` to `Y`, `Y` to `Z`, or `Z` to `X`. -/
lemma mem_edgeFinset_cases [DecidableRel G.Adj] (h : G.IsTripartiteWith X Y Z) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    (∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)) ∨ (∃ y ∈ Y, ∃ z ∈ Z, e = s(y, z)) ∨
      (∃ z ∈ Z, ∃ x ∈ X, e = s(z, x)) := by
  induction e with | _ u v =>
  rw [mem_edgeFinset] at he
  rcases h.mem_parts u with hu | hu | hu <;> rcases h.mem_parts v with hv | hv | hv
  exacts [False.elim (h.2.2.2.2.1 u hu v hv he), Or.inl ⟨u, hu, v, hv, rfl⟩,
    Or.inr (Or.inr ⟨v, hv, u, hu, Sym2.eq_swap⟩), Or.inl ⟨v, hv, u, hu, Sym2.eq_swap⟩,
    False.elim (h.2.2.2.2.2.1 u hu v hv he), Or.inr (Or.inl ⟨u, hu, v, hv, rfl⟩),
    Or.inr (Or.inr ⟨u, hu, v, hv, rfl⟩), Or.inr (Or.inl ⟨v, hv, u, hu, Sym2.eq_swap⟩),
    False.elim (h.2.2.2.2.2.2 u hu v hv he)]

/-- For `x ∈ X` in a tripartite graph, `G.degree x = G.crossDegree Y x + G.crossDegree Z x`. -/
lemma degree_eq_of_mem_left [DecidableRel G.Adj] (h : G.IsTripartiteWith X Y Z) {x : V}
    (hx : x ∈ X) : G.degree x = G.crossDegree Y x + G.crossDegree Z x := by
  have hnb : G.neighborFinset x = G.crossNeighbors Y x ∪ G.crossNeighbors Z x := by
    ext v; simp only [mem_neighborFinset, Finset.mem_union, mem_crossNeighbors_iff]
    refine ⟨fun hadj ↦ ?_, fun hv ↦ hv.elim And.right And.right⟩
    rcases h.mem_parts v with hv | hv | hv
    exacts [False.elim (h.2.2.2.2.1 x hx v hv hadj), Or.inl ⟨hv, hadj⟩, Or.inr ⟨hv, hadj⟩]
  rw [← card_neighborFinset_eq_degree, hnb]
  exact Finset.card_union_of_disjoint
    (h.2.2.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

omit [Fintype V] in
private lemma eq_fst_of_mem_triple {A B C : Finset V} (hdAB : Disjoint A B) (hdAC : Disjoint A C)
    {a a' b' c' : V} (ha : a ∈ A) (hb' : b' ∈ B) (hc' : c' ∈ C)
    (hm : a ∈ ({a', b', c'} : Finset V)) : a = a' := by
  rcases Finset.mem_insert.mp hm with rfl | hm₁; · rfl
  rcases Finset.mem_insert.mp hm₁ with rfl | hm₂
  exacts [False.elim (Finset.disjoint_left.mp hdAB ha hb'),
    False.elim (Finset.disjoint_left.mp hdAC ha (Finset.mem_singleton.mp hm₂ ▸ hc'))]

private lemma triple_eq_of_subset (h : G.IsTripartiteWith X Y Z) {x₁ y₁ z₁ x₂ y₂ z₂ : V}
    (hx₁ : x₁ ∈ X) (hy₁ : y₁ ∈ Y) (hz₁ : z₁ ∈ Z) (hx₂ : x₂ ∈ X) (hy₂ : y₂ ∈ Y) (hz₂ : z₂ ∈ Z)
    (hsub : ({x₁, y₁, z₁} : Finset V) ⊆ {x₂, y₂, z₂}) : x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have hpermY : ({x₂, y₂, z₂} : Finset V) = {y₂, z₂, x₂} := by ext; simp; tauto
  have hpermZ : ({x₂, y₂, z₂} : Finset V) = {z₂, x₂, y₂} := by ext; simp; tauto
  exact ⟨eq_fst_of_mem_triple h.1 h.2.1 hx₁ hy₂ hz₂ (hsub (by simp)),
    eq_fst_of_mem_triple h.2.2.1 h.1.symm hy₁ hz₂ hx₂ (hpermY ▸ hsub (by simp)),
    eq_fst_of_mem_triple h.2.1.symm h.2.2.1.symm hz₁ hx₂ hy₂ (hpermZ ▸ hsub (by simp))⟩

/-- Every $3$-clique `T ∈ G.cliqueFinset 3` of a tripartite graph `G` on `(X, Y, Z)` equals
`{x, y, z}` for a unique ordered triple `(x, y, z) ∈ G.tripartiteTriangleFinset X Y Z`. -/
lemma existsUnique_mem_tripartiteTriangleFinset [DecidableRel G.Adj]
    (h : G.IsTripartiteWith X Y Z) {T : Finset V} (hT : T ∈ G.cliqueFinset 3) :
    ∃! t : V × V × V, t ∈ G.tripartiteTriangleFinset X Y Z ∧ T = {t.1, t.2.1, t.2.2} := by
  have hcl := mem_cliqueFinset_iff.mp hT
  have hle : ∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → (T ∩ A).card ≤ 1 :=
    fun A hA ↦ Finset.card_le_one.mpr fun u hu v hv ↦ by_contra fun hne ↦
      hA u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
        (hcl.isClique (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 hne)
  have hunion : T ∩ X ∪ T ∩ Y ∪ T ∩ Z = T := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hv ↦ hv.elim (fun h1 ↦ h1.elim And.left And.left) And.left,
      fun hv ↦ (h.mem_parts v).elim (fun hx ↦ Or.inl (Or.inl ⟨hv, hx⟩))
        (fun hyz ↦ hyz.elim (fun hy ↦ Or.inl (Or.inr ⟨hv, hy⟩)) (fun hz ↦ Or.inr ⟨hv, hz⟩))⟩
  have hsum : (T ∩ X).card + (T ∩ Y).card + (T ∩ Z).card = 3 := by
    have hdXY : Disjoint (T ∩ X) (T ∩ Y) := h.1.mono inf_le_right inf_le_right
    have hdZ : Disjoint (T ∩ X ∪ T ∩ Y) (T ∩ Z) := Finset.disjoint_union_left.mpr
      ⟨h.2.1.mono inf_le_right inf_le_right, h.2.2.1.mono inf_le_right inf_le_right⟩
    rw [← Finset.card_union_of_disjoint hdXY, ← Finset.card_union_of_disjoint hdZ, hunion,
      hcl.card_eq]
  have hcX := hle X h.2.2.2.2.1; have hcY := hle Y h.2.2.2.2.2.1; have hcZ := hle Z h.2.2.2.2.2.2
  rcases Finset.card_eq_one.mp (by omega : (T ∩ X).card = 1) with ⟨x, hx⟩
  rcases Finset.card_eq_one.mp (by omega : (T ∩ Y).card = 1) with ⟨y, hy⟩
  rcases Finset.card_eq_one.mp (by omega : (T ∩ Z).card = 1) with ⟨z, hz⟩
  have hx' := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
  have hy' := Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)
  have hz' := Finset.mem_inter.mp (hz ▸ Finset.mem_singleton_self z)
  have hTeq : T = {x, y, z} := by rw [← hunion, hx, hy, hz]; ext; simp
  have hadj {u v : V} {A B : Finset V} (hd : Disjoint A B) (hu : u ∈ T ∧ u ∈ A)
      (hv : v ∈ T ∧ v ∈ B) : G.Adj u v :=
    hcl.isClique hu.1 hv.1 fun heq ↦ Finset.disjoint_left.mp hd hu.2 (heq ▸ hv.2)
  have ht : (x, y, z) ∈ G.tripartiteTriangleFinset X Y Z := mem_tripartiteTriangleFinset_iff
    G X Y Z _ |>.mpr ⟨hx'.2, hy'.2, hz'.2, hadj h.1 hx' hy', hadj h.2.2.1 hy' hz',
      hadj h.2.1.symm hz' hx'⟩
  refine ⟨(x, y, z), ⟨ht, hTeq⟩, fun ⟨x', y', z'⟩ ⟨ht', hT'eq⟩ ↦ ?_⟩
  rw [mem_tripartiteTriangleFinset_iff] at ht'
  have heq := h.triple_eq_of_subset ht'.1 ht'.2.1 ht'.2.2.1 hx'.2 hy'.2 hz'.2
    (by rw [← hT'eq, hTeq])
  exact Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)

/-- Canonical equivalence between unordered $3$-cliques `G.cliqueFinset 3` and ordered cross-part
triangle triples `G.tripartiteTriangleFinset X Y Z` on a tripartite graph `G`. -/
noncomputable def cliqueFinsetThreeEquiv [DecidableRel G.Adj] (h : G.IsTripartiteWith X Y Z) :
    G.cliqueFinset 3 ≃ G.tripartiteTriangleFinset X Y Z where
  toFun T := ⟨(h.existsUnique_mem_tripartiteTriangleFinset T.property).choose,
    (h.existsUnique_mem_tripartiteTriangleFinset T.property).choose_spec.1.1⟩
  invFun t := ⟨{t.val.1, t.val.2.1, t.val.2.2},
    mem_cliqueFinset_three_of_mem_tripartiteTriangleFinset t.property⟩
  left_inv T :=
    Subtype.ext (h.existsUnique_mem_tripartiteTriangleFinset T.property).choose_spec.1.2.symm
  right_inv t := Subtype.ext <|
    let hT := mem_cliqueFinset_three_of_mem_tripartiteTriangleFinset t.property
    (h.existsUnique_mem_tripartiteTriangleFinset hT).unique
      (h.existsUnique_mem_tripartiteTriangleFinset hT).choose_spec.1 ⟨t.property, rfl⟩

/-- Definitional evaluation of `cliqueFinsetThreeEquiv` on a $3$-clique `T`. -/
lemma cliqueFinsetThreeEquiv_apply [DecidableRel G.Adj] (h : G.IsTripartiteWith X Y Z)
    (T : G.cliqueFinset 3) : (h.cliqueFinsetThreeEquiv T : V × V × V) =
      (h.existsUnique_mem_tripartiteTriangleFinset T.property).choose := rfl

/-- Evaluating `cliqueFinsetThreeEquiv.symm` on an ordered cross-part triangle `t` returns its
underlying unordered triple `{t.1.1, t.1.2.1, t.1.2.2}`. -/
@[simp, grind =]
lemma cliqueFinsetThreeEquiv_symm_apply [DecidableRel G.Adj] (h : G.IsTripartiteWith X Y Z)
    (t : G.tripartiteTriangleFinset X Y Z) :
    ((h.cliqueFinsetThreeEquiv.symm t : G.cliqueFinset 3) : Finset V) =
      {t.val.1, t.val.2.1, t.val.2.2} := rfl

/-- Evaluating `cliqueFinsetThreeEquiv` on `{x, y, z}` for a cross-part triangle `(x, y, z)`
recovers `(x, y, z)`. -/
@[simp, grind =]
lemma cliqueFinsetThreeEquiv_apply_of_mem [DecidableRel G.Adj]
    (h : G.IsTripartiteWith X Y Z) {x y z : V}
    (ht : (x, y, z) ∈ G.tripartiteTriangleFinset X Y Z) :
    (h.cliqueFinsetThreeEquiv
      ⟨{x, y, z}, mem_cliqueFinset_three_of_mem_tripartiteTriangleFinset ht⟩ : V × V × V) =
      (x, y, z) :=
  congrArg Subtype.val (h.cliqueFinsetThreeEquiv.right_inv ⟨(x, y, z), ht⟩)

/-- In a tripartite graph, `(G.cliqueFinset 3).card = (G.tripartiteTriangleFinset X Y Z).card`. -/
lemma card_cliqueFinset_three_eq [DecidableRel G.Adj] (h : G.IsTripartiteWith X Y Z) :
    (G.cliqueFinset 3).card = (G.tripartiteTriangleFinset X Y Z).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr h.cliqueFinsetThreeEquiv

end IsTripartiteWith

end TripartitePartitions

section TriangleDivisibility

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Finset V}

variable (G X Y Z) in
/-- `G` is tripartite on `(X, Y, Z)` and cross-degrees into the other parts agree at each `v`. -/
def IsTriangleDivisible : Prop :=
  G.IsTripartiteWith X Y Z ∧ (∀ x ∈ X, G.crossDegree Y x = G.crossDegree Z x) ∧
    (∀ y ∈ Y, G.crossDegree X y = G.crossDegree Z y) ∧
    (∀ z ∈ Z, G.crossDegree X z = G.crossDegree Y z)

variable (G X Y Z) in
/-- Characterization of `G.IsTriangleDivisible X Y Z` by tripartiteness and equal cross-degrees
into the other two parts at every vertex. -/
@[simp, grind =]
lemma isTriangleDivisible_iff :
    G.IsTriangleDivisible X Y Z ↔
      G.IsTripartiteWith X Y Z ∧ (∀ x ∈ X, G.crossDegree Y x = G.crossDegree Z x) ∧
        (∀ y ∈ Y, G.crossDegree X y = G.crossDegree Z y) ∧
        (∀ z ∈ Z, G.crossDegree X z = G.crossDegree Y z) := Iff.rfl

namespace IsTriangleDivisible

/-- Every vertex of a triangle-divisible tripartite graph has even total degree. -/
lemma even_degree (h : G.IsTriangleDivisible X Y Z) (v : V) : Even (G.degree v) := by
  rcases h.1.mem_parts v with hv | hv | hv
  · rw [h.1.degree_eq_of_mem_left hv, h.2.1 v hv]; exact ⟨G.crossDegree Z v, rfl⟩
  · rw [h.1.symm_xy.degree_eq_of_mem_left hv, h.2.2.1 v hv]; exact ⟨G.crossDegree Z v, rfl⟩
  · rw [h.1.rotate_right.degree_eq_of_mem_left hv, h.2.2.2 v hv]; exact ⟨G.crossDegree Y v, rfl⟩

/-- In a triangle-divisible graph, the number of `X`-`Y` edges equals that of `Y`-`Z` edges. -/
lemma sum_crossDegree_xy_eq_yz (h : G.IsTriangleDivisible X Y Z) :
    ∑ x ∈ X, G.crossDegree Y x = ∑ y ∈ Y, G.crossDegree Z y :=
  (G.sum_crossDegree_comm X Y).trans (Finset.sum_congr rfl fun y hy ↦ h.2.2.1 y hy)

/-- In a triangle-divisible graph, the number of `X`-`Y` edges equals that of `Z`-`X` edges. -/
lemma sum_crossDegree_xy_eq_zx (h : G.IsTriangleDivisible X Y Z) :
    ∑ x ∈ X, G.crossDegree Y x = ∑ z ∈ Z, G.crossDegree X z :=
  (Finset.sum_congr rfl fun x hx ↦ h.2.1 x hx).trans (G.sum_crossDegree_comm X Z)

end IsTriangleDivisible

variable (G X Y Z) in
/-- `G.IsTriangleDivisible X Y Z` holds if and only if `G` is tripartite on `(X, Y, Z)`, every
vertex has even degree, and cross-degrees into the other two parts agree at every vertex. -/
lemma isTriangleDivisible_iff_even_degree_and_crossDegree_eq :
    G.IsTriangleDivisible X Y Z ↔
      G.IsTripartiteWith X Y Z ∧ (∀ v : V, Even (G.degree v)) ∧
        (∀ x ∈ X, G.crossDegree Y x = G.crossDegree Z x) ∧
        (∀ y ∈ Y, G.crossDegree X y = G.crossDegree Z y) ∧
        (∀ z ∈ Z, G.crossDegree X z = G.crossDegree Y z) :=
  ⟨fun h ↦ ⟨h.1, h.even_degree, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

end TriangleDivisibility

/-- Nonnegative triple-weighting `w : V → V → V → ℝ` supported on
`G.tripartiteTriangleFinset X Y Z` and summing to `1` across the third part on each cross-edge. -/
def IsTripartiteFractionalTriangleDecomp {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y Z : Finset V) (w : V → V → V → ℝ) : Prop :=
  (∀ x y z, 0 ≤ w x y z) ∧
    (∀ x y z, (x, y, z) ∉ G.tripartiteTriangleFinset X Y Z → w x y z = 0) ∧
    (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∑ z ∈ Z, w x y z = 1) ∧
    (∀ y ∈ Y, ∀ z ∈ Z, G.Adj y z → ∑ x ∈ X, w x y z = 1) ∧
    (∀ z ∈ Z, ∀ x ∈ X, G.Adj z x → ∑ y ∈ Y, w x y z = 1)

/-- Characterization of `G.IsTripartiteFractionalTriangleDecomp X Y Z w` by nonnegativity,
triangle support, and unit cross-edge weight sums. -/
@[simp, grind =]
lemma isTripartiteFractionalTriangleDecomp_iff {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y Z : Finset V) (w : V → V → V → ℝ) :
    G.IsTripartiteFractionalTriangleDecomp X Y Z w ↔
      (∀ x y z, 0 ≤ w x y z) ∧
        (∀ x y z, (x, y, z) ∉ G.tripartiteTriangleFinset X Y Z → w x y z = 0) ∧
        (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∑ z ∈ Z, w x y z = 1) ∧
        (∀ y ∈ Y, ∀ z ∈ Z, G.Adj y z → ∑ x ∈ X, w x y z = 1) ∧
        (∀ z ∈ Z, ∀ x ∈ X, G.Adj z x → ∑ y ∈ Y, w x y z = 1) := Iff.rfl

section TriangleDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- `𝓣` consists of $3$-cliques of `G` and every edge of `G` lies in a unique `T ∈ 𝓣`. -/
def IsTriangleDecomposition (𝓣 : Finset (Finset V)) : Prop :=
  (∀ T ∈ 𝓣, T ∈ G.cliqueFinset 3) ∧ ∀ e ∈ G.edgeFinset, ∃! T, T ∈ 𝓣 ∧ ∀ v ∈ e, v ∈ T

variable (G) in
/-- Characterization of `G.IsTriangleDecomposition 𝓣` by $3$-clique membership and unique edge
coverage. -/
@[simp, grind =]
lemma isTriangleDecomposition_iff (𝓣 : Finset (Finset V)) :
    G.IsTriangleDecomposition 𝓣 ↔
      (∀ T ∈ 𝓣, T ∈ G.cliqueFinset 3) ∧ ∀ e ∈ G.edgeFinset, ∃! T, T ∈ 𝓣 ∧ ∀ v ∈ e, v ∈ T :=
  Iff.rfl

variable (G) in
/-- Predicate that `G` admits an integral triangle decomposition. -/
def HasTriangleDecomposition : Prop := ∃ 𝓣 : Finset (Finset V), G.IsTriangleDecomposition 𝓣

variable (G) in
/-- Characterization of `G.HasTriangleDecomposition` as existence of an integral triangle
decomposition `𝓣`. -/
@[simp, grind =]
lemma hasTriangleDecomposition_iff :
    G.HasTriangleDecomposition ↔ ∃ 𝓣 : Finset (Finset V), G.IsTriangleDecomposition 𝓣 := Iff.rfl

variable (G) in
/-- Nonnegative weights `w : Finset V → ℝ` vanishing outside `G.cliqueFinset 3` and summing to `1`
over triangles containing each edge of `G`. -/
def IsFractionalTriangleDecomposition (w : Finset V → ℝ) : Prop :=
  (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ G.cliqueFinset 3 → w T = 0) ∧
    ∀ e ∈ G.edgeFinset, ∑ T ∈ (G.cliqueFinset 3).filter (fun T ↦ ∀ v ∈ e, v ∈ T), w T = 1

variable (G) in
/-- Characterization of `G.IsFractionalTriangleDecomposition w` by nonnegativity, $3$-clique
support, and unit edge weight sums. -/
@[simp, grind =]
lemma isFractionalTriangleDecomposition_iff (w : Finset V → ℝ) :
    G.IsFractionalTriangleDecomposition w ↔
      (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ G.cliqueFinset 3 → w T = 0) ∧
        ∀ e ∈ G.edgeFinset, ∑ T ∈ (G.cliqueFinset 3).filter (fun T ↦ ∀ v ∈ e, v ∈ T), w T = 1 :=
  Iff.rfl

variable (G) in
/-- Predicate that `G` admits a fractional triangle decomposition. -/
def HasFractionalTriangleDecomposition : Prop := ∃ w, G.IsFractionalTriangleDecomposition w

variable (G) in
/-- Characterization of `G.HasFractionalTriangleDecomposition` as existence of a fractional
triangle decomposition `w`. -/
@[simp, grind =]
lemma hasFractionalTriangleDecomposition_iff :
    G.HasFractionalTriangleDecomposition ↔ ∃ w, G.IsFractionalTriangleDecomposition w := Iff.rfl

/-- Indicator weights convert an integral triangle decomposition into a fractional one. -/
lemma IsTriangleDecomposition.isFractionalTriangleDecomposition {𝓣 : Finset (Finset V)}
    (h𝓣 : G.IsTriangleDecomposition 𝓣) :
    G.IsFractionalTriangleDecomposition (fun T ↦ if T ∈ 𝓣 then (1 : ℝ) else 0) := by
  refine ⟨fun T ↦ by dsimp; split_ifs <;> norm_num,
    fun T hnot ↦ ite_eq_right_iff.mpr fun hT ↦ (hnot (h𝓣.1 T hT)).elim, fun e he ↦ ?_⟩
  rcases h𝓣.2 e he with ⟨T₀, ⟨hT₀mem, hT₀e⟩, huniq⟩
  refine (Finset.sum_eq_single T₀ (fun T hTcl hne ↦ ite_eq_right fun hTm ↦
    hne (huniq T ⟨hTm, (Finset.mem_filter.mp hTcl).2⟩))
    (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨h𝓣.1 T₀ hT₀mem, hT₀e⟩)))).trans ?_
  simp [hT₀mem]

/-- Every integral triangle decomposition induces a fractional triangle decomposition. -/
lemma HasTriangleDecomposition.hasFractionalTriangleDecomposition
    (h : G.HasTriangleDecomposition) : G.HasFractionalTriangleDecomposition :=
  let ⟨_, h𝓣⟩ := h; ⟨_, h𝓣.isFractionalTriangleDecomposition⟩

private lemma IsTripartiteWith.sum_filter_cliqueFinset_three_edge_eq {X Y Z : Finset V}
    (hG : G.IsTripartiteWith X Y Z) (w : Finset V → ℝ) {x y : V} (hx : x ∈ X) (hy : y ∈ Y)
    (hxy : G.Adj x y) :
    ∑ T ∈ (G.cliqueFinset 3).filter (fun T ↦ ∀ v ∈ s(x, y), v ∈ T), w T =
      ∑ z ∈ Z.filter (fun z ↦ G.Adj y z ∧ G.Adj z x), w {x, y, z} := by
  symm
  refine Finset.sum_bij (fun z _ ↦ ({x, y, z} : Finset V)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro z hz; rw [Finset.mem_filter] at hz ⊢
    refine ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hxy, hz.2.2.symm, hz.2.1⟩),
      fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
  · exact fun z₁ hz₁ z₂ hz₂ heq ↦ (hG.triple_eq_of_subset hx hy (Finset.mem_filter.mp hz₁).1 hx hy
      (Finset.mem_filter.mp hz₂).1 (by rw [heq])).2.2
  · intro T hT; rw [Finset.mem_filter] at hT
    rcases (hG.existsUnique_mem_tripartiteTriangleFinset hT.1).exists with ⟨⟨x', y', z'⟩, ht, rfl⟩
    rw [mem_tripartiteTriangleFinset_iff] at ht
    have hpermY : ({x', y', z'} : Finset V) = {y', z', x'} := by ext; simp; tauto
    have hxeq : x = x' := IsTripartiteWith.eq_fst_of_mem_triple hG.1 hG.2.1 hx ht.2.1 ht.2.2.1
      (hT.2 x (Sym2.mem_mk_left x y))
    have hyeq : y = y' := IsTripartiteWith.eq_fst_of_mem_triple hG.2.2.1 hG.1.symm hy
      ht.2.2.1 ht.1 (hpermY ▸ hT.2 y (Sym2.mem_mk_right x y))
    subst hxeq hyeq
    exact ⟨z', Finset.mem_filter.mpr ⟨ht.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩, rfl⟩

/-- A tripartite graph `G` on `(X, Y, Z)` admits a fractional triangle decomposition if and only
if it admits a tripartite fractional triangle decomposition weighting on `(X, Y, Z)`. -/
theorem IsTripartiteWith.hasFractionalTriangleDecomposition_iff_exists_tripartite
    {X Y Z : Finset V} (hG : G.IsTripartiteWith X Y Z) :
    G.HasFractionalTriangleDecomposition ↔
      ∃ w : V → V → V → ℝ, G.IsTripartiteFractionalTriangleDecomp X Y Z w := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun x y z ↦ if (x, y, z) ∈ G.tripartiteTriangleFinset X Y Z then
      w {x, y, z} else 0, ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  · refine ⟨fun x y z ↦ by dsimp; split_ifs; exacts [hw.1 _, le_rfl],
      fun x y z hnot ↦ ite_eq_right hnot, fun x hx y hy hxy ↦ ?_, fun y hy z hz hyz ↦ ?_,
      fun z hz x hx hzx ↦ ?_⟩
    · rw [← hw.2.2 s(x, y) (mem_edgeFinset.mpr hxy),
        hG.sum_filter_cliqueFinset_three_edge_eq w hx hy hxy, Finset.sum_filter]
      exact Finset.sum_congr rfl fun z hz ↦ by simp [hx, hy, hz, hxy]
    · have hperm : ∀ x : V, ({x, y, z} : Finset V) = {y, z, x} := fun _ ↦ by ext; simp; tauto
      rw [← hw.2.2 s(y, z) (mem_edgeFinset.mpr hyz),
        hG.rotate_left.sum_filter_cliqueFinset_three_edge_eq w hy hz hyz, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x hx ↦ by
        simp only [mem_tripartiteTriangleFinset_iff, hx, hy, hz, hyz, true_and, hperm x, and_comm]
    · have hperm : ∀ y : V, ({x, y, z} : Finset V) = {z, x, y} := fun _ ↦ by ext; simp; tauto
      rw [← hw.2.2 s(z, x) (mem_edgeFinset.mpr hzx),
        hG.rotate_right.sum_filter_cliqueFinset_three_edge_eq w hz hx hzx, Finset.sum_filter]
      exact Finset.sum_congr rfl fun y hy ↦ by simp [hx, hy, hz, hzx, hperm y]
  · let wSet : Finset V → ℝ := fun T ↦
      if hT : T ∈ G.cliqueFinset 3 then
        let t := (hG.cliqueFinsetThreeEquiv ⟨T, hT⟩).val; w t.1 t.2.1 t.2.2
      else 0
    have hwPerm : ∀ {x y z : V}, x ∈ X → y ∈ Y → z ∈ Z → G.Adj x y → G.Adj y z → G.Adj z x →
        wSet {x, y, z} = w x y z := fun {x y z} hx hy hz hxy hyz hzx ↦ by
      have ht : (x, y, z) ∈ G.tripartiteTriangleFinset X Y Z := by simp [hx, hy, hz, hxy, hyz, hzx]
      have hT := mem_cliqueFinset_three_of_mem_tripartiteTriangleFinset ht
      simp only [wSet, hT, dite_true, hG.cliqueFinsetThreeEquiv_apply_of_mem ht]
    refine ⟨wSet, fun T ↦ by dsimp [wSet]; split_ifs with hT; exacts [hw.1 _ _ _, le_rfl],
      fun T hnot ↦ dite_eq_right hnot, fun e he ↦ ?_⟩
    rcases hG.mem_edgeFinset_cases he with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, z, hz, rfl⟩ |
      ⟨z, hz, x, hx, rfl⟩
    · have hxy : G.Adj x y := mem_edgeFinset.mp he
      rw [hG.sum_filter_cliqueFinset_three_edge_eq wSet hx hy hxy, Finset.sum_congr rfl
        fun z hz' ↦ hwPerm hx hy (Finset.mem_filter.mp hz').1 hxy
          (Finset.mem_filter.mp hz').2.1 (Finset.mem_filter.mp hz').2.2, Finset.sum_filter,
        ← hw.2.2.1 x hx y hy hxy]
      exact Finset.sum_congr rfl fun z hz ↦ by
        by_cases h : G.Adj y z ∧ G.Adj z x
        · simp [h]
        · simp [h, hw.2.1 x y z (by simp [hx, hy, hz, hxy, h])]
    · have hyz : G.Adj y z := mem_edgeFinset.mp he
      have hset : ∀ x : V, ({y, z, x} : Finset V) = {x, y, z} := fun _ ↦ by ext; simp; tauto
      rw [hG.rotate_left.sum_filter_cliqueFinset_three_edge_eq wSet hy hz hyz,
        Finset.sum_congr rfl fun x hx' ↦ (congrArg wSet (hset x)).trans
          (hwPerm (Finset.mem_filter.mp hx').1 hy hz (Finset.mem_filter.mp hx').2.2 hyz
            (Finset.mem_filter.mp hx').2.1), Finset.sum_filter, ← hw.2.2.2.1 y hy z hz hyz]
      exact Finset.sum_congr rfl fun x hx ↦ by
        by_cases h : G.Adj z x ∧ G.Adj x y
        · simp [h]
        · simp [h, hw.2.1 x y z (by simp [hx, hy, hz, hyz]; tauto)]
    · have hzx : G.Adj z x := mem_edgeFinset.mp he
      have hset : ∀ y : V, ({z, x, y} : Finset V) = {x, y, z} := fun _ ↦ by ext; simp; tauto
      rw [hG.rotate_right.sum_filter_cliqueFinset_three_edge_eq wSet hz hx hzx,
        Finset.sum_congr rfl fun y hy' ↦ (congrArg wSet (hset y)).trans
          (hwPerm hx (Finset.mem_filter.mp hy').1 hz (Finset.mem_filter.mp hy').2.1
            (Finset.mem_filter.mp hy').2.2 hzx), Finset.sum_filter, ← hw.2.2.2.2 z hz x hx hzx]
      exact Finset.sum_congr rfl fun y hy ↦ by
        by_cases h : G.Adj x y ∧ G.Adj y z
        · simp [h]
        · simp [h, hw.2.1 x y z (by simp [hx, hy, hz, hzx]; tauto)]

/-- Every tripartite graph admitting a fractional triangle decomposition is triangle-divisible. -/
theorem HasFractionalTriangleDecomposition.isTriangleDivisible {X Y Z : Finset V}
    (hfrac : G.HasFractionalTriangleDecomposition) (hG : G.IsTripartiteWith X Y Z) :
    G.IsTriangleDivisible X Y Z := by
  have cross_eq : ∀ {A B C : Finset V}, G.IsTripartiteWith A B C →
      ∀ a ∈ A, G.crossDegree B a = G.crossDegree C a := fun {A B C} hABC a ha ↦ by
    rcases hABC.hasFractionalTriangleDecomposition_iff_exists_tripartite.mp hfrac with ⟨w, hw⟩
    apply Nat.cast_injective (R := ℝ)
    have hB : (G.crossDegree B a : ℝ) = ∑ b ∈ B, ∑ c ∈ C, w a b c := by
      have hdegB : (G.crossDegree B a : ℝ) = ∑ _ ∈ G.crossNeighbors B a, 1 := by
        simp [crossDegree_def]
      rw [hdegB, Finset.sum_congr rfl fun b hb ↦
        (hw.2.2.1 a ha b (mem_crossNeighbors_iff G B a b |>.mp hb).1
          (mem_crossNeighbors_iff G B a b |>.mp hb).2).symm, crossNeighbors_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun b hb ↦ by
        by_cases hab : G.Adj a b
        · simp [hab]
        · simp [hab, Finset.sum_eq_zero fun c _ ↦ hw.2.1 a b c (by simp [hab])]
    have hC : (G.crossDegree C a : ℝ) = ∑ c ∈ C, ∑ b ∈ B, w a b c := by
      have hdegC : (G.crossDegree C a : ℝ) = ∑ _ ∈ G.crossNeighbors C a, 1 := by
        simp [crossDegree_def]
      rw [hdegC, Finset.sum_congr rfl fun c hc ↦
        (hw.2.2.2.2 c (mem_crossNeighbors_iff G C a c |>.mp hc).1 a ha
          (mem_crossNeighbors_iff G C a c |>.mp hc).2.symm).symm,
        crossNeighbors_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun c hc ↦ by
        by_cases hac : G.Adj a c
        · simp [hac]
        · simp [hac, Finset.sum_eq_zero fun b _ ↦ hw.2.1 a b c (by simp [hac, adj_comm])]
    rw [hB, hC, Finset.sum_comm]
  exact ⟨hG, cross_eq hG, cross_eq hG.symm_xy, cross_eq hG.rotate_right⟩

/-- Every tripartite graph admitting an integral triangle decomposition is triangle-divisible. -/
theorem HasTriangleDecomposition.isTriangleDivisible {X Y Z : Finset V}
    (hint : G.HasTriangleDecomposition) (hG : G.IsTripartiteWith X Y Z) :
    G.IsTriangleDivisible X Y Z :=
  hint.hasFractionalTriangleDecomposition.isTriangleDivisible hG

end TriangleDecompositions

namespace Iso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph isomorphism `φ : G ≃g H` maps cross-neighborhoods equivariantly. -/
lemma crossNeighbors_map [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (S : Finset V) (v : V) :
    H.crossNeighbors (S.map φ.toEquiv.toEmbedding) (φ v) =
      (G.crossNeighbors S v).map φ.toEquiv.toEmbedding := by
  ext w; simp only [mem_crossNeighbors_iff, Finset.mem_map, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv]
  refine ⟨fun ⟨⟨u, hu, hφ⟩, hadj⟩ ↦ ⟨u, ⟨hu, ?_⟩, hφ⟩, fun ⟨u, ⟨hu, hadj⟩, hφ⟩ ↦ ?_⟩
  · subst hφ; exact φ.map_adj_iff.mp hadj
  · subst hφ; exact ⟨⟨u, hu, rfl⟩, φ.map_adj_iff.mpr hadj⟩

/-- A graph isomorphism `φ : G ≃g H` preserves cross-degrees. -/
lemma crossDegree_map [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (S : Finset V) (v : V) :
    H.crossDegree (S.map φ.toEquiv.toEmbedding) (φ v) = G.crossDegree S v := by
  simp only [crossDegree_def, φ.crossNeighbors_map, Finset.card_map]

/-- A graph isomorphism `φ : G ≃g H` preserves `SimpleGraph.partiteMinDegree`. -/
lemma partiteMinDegree_map [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (X Y Z : Finset V) :
    H.partiteMinDegree (X.map φ.toEquiv.toEmbedding) (Y.map φ.toEquiv.toEmbedding)
      (Z.map φ.toEquiv.toEmbedding) = G.partiteMinDegree X Y Z := by
  have himg : ∀ A B : Finset V,
      (A.map φ.toEquiv.toEmbedding).image (H.crossDegree (B.map φ.toEquiv.toEmbedding)) =
        A.image (G.crossDegree B) := fun A B ↦ by
    ext d; simp only [Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hd⟩ ↦ ⟨a, ha, by rwa [φ.crossDegree_map] at hd⟩,
      fun ⟨a, ha, hd⟩ ↦ ⟨φ a, ⟨a, ha, rfl⟩, by rwa [φ.crossDegree_map]⟩⟩
  have hcs : H.crossDegreeSet (X.map φ.toEquiv.toEmbedding) (Y.map φ.toEquiv.toEmbedding)
      (Z.map φ.toEquiv.toEmbedding) = G.crossDegreeSet X Y Z := by
    simp only [crossDegreeSet_def, himg]
  simp only [partiteMinDegree_def, hcs]

/-- A graph isomorphism `φ : G ≃g H` transports `SimpleGraph.IsTripartiteWith`. -/
lemma isTripartiteWith_map [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (φ : G ≃g H) {X Y Z : Finset V} :
    H.IsTripartiteWith (X.map φ.toEquiv.toEmbedding) (Y.map φ.toEquiv.toEmbedding)
      (Z.map φ.toEquiv.toEmbedding) ↔ G.IsTripartiteWith X Y Z := by
  have huniv : X.map φ.toEquiv.toEmbedding ∪ Y.map φ.toEquiv.toEmbedding ∪
        Z.map φ.toEquiv.toEmbedding = Finset.univ ↔ X ∪ Y ∪ Z = Finset.univ := by
    rw [← Finset.map_union, ← Finset.map_union, ← Finset.map_univ_equiv φ.toEquiv]
    exact ⟨fun h ↦ Finset.map_injective φ.toEquiv.toEmbedding h,
      fun h ↦ congrArg (Finset.map φ.toEquiv.toEmbedding) h⟩
  have hindep : ∀ A : Finset V,
      (∀ u ∈ A.map φ.toEquiv.toEmbedding, ∀ v ∈ A.map φ.toEquiv.toEmbedding, ¬ H.Adj u v) ↔
        ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := fun A ↦
    ⟨fun h u hu v hv hadj ↦ h (φ u) (Finset.mem_map_of_mem _ hu)
      (φ v) (Finset.mem_map_of_mem _ hv) (φ.map_adj_iff.mpr hadj), fun h u hu v hv hadj ↦ by
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
      exact h u' hu' v' hv' (φ.map_adj_iff.mp hadj)⟩
  simp only [isTripartiteWith_iff, Finset.disjoint_map, huniv, hindep]

/-- A graph isomorphism `φ : G ≃g H` transports `SimpleGraph.IsTriangleDivisible`. -/
lemma isTriangleDivisible_map [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) {X Y Z : Finset V} :
    H.IsTriangleDivisible (X.map φ.toEquiv.toEmbedding) (Y.map φ.toEquiv.toEmbedding)
      (Z.map φ.toEquiv.toEmbedding) ↔ G.IsTriangleDivisible X Y Z := by
  have hcd : ∀ A B C : Finset V,
      (∀ a ∈ A.map φ.toEquiv.toEmbedding, H.crossDegree (B.map φ.toEquiv.toEmbedding) a =
        H.crossDegree (C.map φ.toEquiv.toEmbedding) a) ↔
        ∀ a ∈ A, G.crossDegree B a = G.crossDegree C a := fun A B C ↦
    ⟨fun h a ha ↦ by simpa only [φ.crossDegree_map] using h (φ a) (Finset.mem_map_of_mem _ ha),
      fun h _ hw ↦ by
        rcases Finset.mem_map.mp hw with ⟨a, ha, rfl⟩
        simpa only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, φ.crossDegree_map] using
          h a ha⟩
  simp only [isTriangleDivisible_iff, φ.isTripartiteWith_map, hcd]

/-- A graph isomorphism `φ : G ≃g H` maps $k$-cliques of `G` onto $k$-cliques of `H`. -/
lemma mem_cliqueFinset_map_iff [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) {k : ℕ} {T : Finset V} :
    T.map φ.toEquiv.toEmbedding ∈ H.cliqueFinset k ↔ T ∈ G.cliqueFinset k := by
  simp only [mem_cliqueFinset_iff, isNClique_iff, Finset.card_map, and_congr_left_iff]
  refine fun _ ↦ ⟨fun h u hu v hv hne ↦ φ.map_adj_iff.mp
      (h (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hu))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hv)) (φ.injective.ne hne)),
    fun h u hu v hv hne ↦ ?_⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨u', hu', rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨v', hv', rfl⟩
  exact φ.map_adj_iff.mpr (h hu' hv' fun heq ↦ hne (congrArg φ heq))

private lemma sym2_mem_map_of_mem_symm (φ : G ≃g H) {u' v' : W} {T : Finset V}
    (h : ∀ x ∈ s(φ.symm u', φ.symm v'), x ∈ T) :
    ∀ w ∈ s(u', v'), w ∈ T.map φ.toEquiv.toEmbedding := fun w hw ↦ by
  rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
    simpa using Finset.mem_map_of_mem φ.toEquiv.toEmbedding (h (φ.symm w) (by simp))

private lemma hasTriangleDecomposition_of_iso [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H)
    (hG : G.HasTriangleDecomposition) : H.HasTriangleDecomposition := by
  rcases hG with ⟨𝓣, h𝓣⟩
  let f : Finset V ↪ Finset W := ⟨Finset.map φ.toEquiv.toEmbedding, Finset.map_injective _⟩
  refine ⟨𝓣.map f, fun T' hT' ↦ ?_, fun e' he' ↦ ?_⟩
  · rcases Finset.mem_map.mp hT' with ⟨T, hT, rfl⟩
    exact φ.mem_cliqueFinset_map_iff.mpr (h𝓣.1 T hT)
  · induction e' with | _ u' v' =>
    rcases h𝓣.2 s(φ.symm u', φ.symm v')
      (mem_edgeFinset.mpr (φ.symm.map_adj_iff.mpr (mem_edgeFinset.mp he'))) with
      ⟨T₀, ⟨hT₀, he₀⟩, huniq⟩
    refine ⟨f T₀, ⟨Finset.mem_map_of_mem f hT₀, φ.sym2_mem_map_of_mem_symm he₀⟩,
      fun T' ⟨hT', he'₀⟩ ↦ ?_⟩
    rcases Finset.mem_map.mp hT' with ⟨T, hT, rfl⟩
    congr 1; refine huniq T ⟨hT, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · rcases Finset.mem_map.mp (he'₀ u' (Sym2.mem_mk_left _ _)) with ⟨a, ha, haeq⟩
      exact (φ.injective (by simpa using haeq) : a = φ.symm u') ▸ ha
    · rcases Finset.mem_map.mp (he'₀ v' (Sym2.mem_mk_right _ _)) with ⟨a, ha, haeq⟩
      exact (φ.injective (by simpa using haeq) : a = φ.symm v') ▸ ha

/-- A graph isomorphism `φ : G ≃g H` preserves `SimpleGraph.HasTriangleDecomposition`. -/
lemma hasTriangleDecomposition_iff_of_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    G.HasTriangleDecomposition ↔ H.HasTriangleDecomposition :=
  ⟨φ.hasTriangleDecomposition_of_iso, φ.symm.hasTriangleDecomposition_of_iso⟩

private lemma hasFractionalTriangleDecomposition_of_iso [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H)
    (hG : G.HasFractionalTriangleDecomposition) : H.HasFractionalTriangleDecomposition := by
  rcases hG with ⟨w, hw⟩
  refine ⟨fun T' ↦ w (T'.map φ.symm.toEquiv.toEmbedding), fun T' ↦ hw.1 _,
    fun T' hnot ↦ hw.2.1 _ (φ.symm.mem_cliqueFinset_map_iff.not.mpr hnot), fun e' he' ↦ ?_⟩
  induction e' with | _ u' v' =>
  rw [← hw.2.2 s(φ.symm u', φ.symm v')
    (mem_edgeFinset.mpr (φ.symm.map_adj_iff.mpr (mem_edgeFinset.mp he')))]
  refine Finset.sum_bij (fun T' _ ↦ T'.map φ.symm.toEquiv.toEmbedding) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro T' hT'; rw [Finset.mem_filter] at hT' ⊢
    refine ⟨φ.symm.mem_cliqueFinset_map_iff.mpr hT'.1, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Finset.mem_map_of_mem _ (hT'.2 u' (Sym2.mem_mk_left _ _))
    · exact Finset.mem_map_of_mem _ (hT'.2 v' (Sym2.mem_mk_right _ _))
  · exact fun _ _ _ _ heq ↦ Finset.map_injective φ.symm.toEquiv.toEmbedding heq
  · intro T hT; rw [Finset.mem_filter] at hT
    have hback : (T.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = T := by
      ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, heq⟩ ↦ (φ.symm_apply_apply a ▸ heq : a = x) ▸ ha,
        fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩⟩
    exact ⟨T.map φ.toEquiv.toEmbedding, Finset.mem_filter.mpr
      ⟨φ.mem_cliqueFinset_map_iff.mpr hT.1, φ.sym2_mem_map_of_mem_symm hT.2⟩, hback⟩

/-- A graph isomorphism `φ : G ≃g H` preserves `SimpleGraph.HasFractionalTriangleDecomposition`. -/
lemma hasFractionalTriangleDecomposition_iff_of_iso [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    G.HasFractionalTriangleDecomposition ↔ H.HasFractionalTriangleDecomposition :=
  ⟨φ.hasFractionalTriangleDecomposition_of_iso, φ.symm.hasFractionalTriangleDecomposition_of_iso⟩

end Iso

section DecidableRelCongruence

variable {V : Type*}

/-- `SimpleGraph.partiteMinDegree` is independent of the `DecidableRel` instance on `G`. -/
lemma partiteMinDegree_congr_decidable (G : SimpleGraph V) (inst₁ inst₂ : DecidableRel G.Adj)
    (X Y Z : Finset V) :
    @partiteMinDegree V G inst₁ X Y Z = @partiteMinDegree V G inst₂ X Y Z := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- `SimpleGraph.IsTriangleDivisible` is independent of the `DecidableRel` instance on `G`. -/
lemma isTriangleDivisible_congr_decidable [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) (X Y Z : Finset V) :
    @IsTriangleDivisible V _ _ G inst₁ X Y Z ↔ @IsTriangleDivisible V _ _ G inst₂ X Y Z := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- `SimpleGraph.HasTriangleDecomposition` is independent of the `DecidableRel` instance on `G`. -/
lemma hasTriangleDecomposition_congr_decidable [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @HasTriangleDecomposition V _ _ G inst₁ ↔ @HasTriangleDecomposition V _ _ G inst₂ := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- `HasFractionalTriangleDecomposition` is independent of the `DecidableRel` instance on `G`. -/
lemma hasFractionalTriangleDecomposition_congr_decidable [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (inst₁ inst₂ : DecidableRel G.Adj) :
    @HasFractionalTriangleDecomposition V _ _ G inst₁ ↔
      @HasFractionalTriangleDecomposition V _ _ G inst₂ := by rw [Subsingleton.elim inst₁ inst₂]

end DecidableRelCongruence

/-- Concrete single-edge graph on `Fin 3` whose sole edge joins `0` and `1`. -/
def singleEdgeFinThree : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun v h ↦ by rcases h with ⟨rfl, h1⟩ | ⟨rfl, h0⟩ <;> omega⟩

/-- Definitional unfolding of `SimpleGraph.singleEdgeFinThree`. -/
lemma singleEdgeFinThree_def :
    singleEdgeFinThree =
      { Adj := fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
        symm := ⟨fun _ _ h ↦
          h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun v h ↦ by rcases h with ⟨rfl, h1⟩ | ⟨rfl, h0⟩ <;> omega⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.singleEdgeFinThree`: only `{0, 1}` is an edge. -/
@[simp, grind =]
lemma singleEdgeFinThree_adj (u v : Fin 3) :
    singleEdgeFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := Iff.rfl

/-- Computable `DecidableRel` instance on `SimpleGraph.singleEdgeFinThree`. -/
scoped instance instDecidableRelSingleEdgeFinThree : DecidableRel singleEdgeFinThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

/-- Positive witness: `⊤ : SimpleGraph (Fin 3)` ($K_3$) is tripartite on `{0}`, `{1}`, `{2}`. -/
lemma isTripartiteWith_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsTripartiteWith {0} {1} {2} :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Negative witness: `⊤ : SimpleGraph (Fin 3)` is not tripartite on `{0, 1}`, `{2}`, `∅`. -/
lemma not_isTripartiteWith_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsTripartiteWith {0, 1} {2} ∅ :=
  fun h ↦ h.2.2.2.2.1 0 (by simp) 1 (by simp) (by decide)

/-- Positive witness: `⊤ : SimpleGraph (Fin 3)` is triangle-divisible on `{0}`, `{1}`, `{2}`. -/
lemma isTriangleDivisible_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsTriangleDivisible {0} {1} {2} :=
  ⟨isTripartiteWith_top_fin_three, by decide, by decide, by decide⟩

/-- Singleton `{{0, 1, 2}}` is an integral triangle decomposition of `⊤ : SimpleGraph (Fin 3)`. -/
lemma isTriangleDecomposition_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsTriangleDecomposition {{0, 1, 2}} := by
  refine ⟨fun T hT ↦ ?_, fun e _ ↦ ⟨{0, 1, 2}, ⟨by simp, fun v _ ↦ ?_⟩,
    fun T ⟨hT, _⟩ ↦ Finset.mem_singleton.mp hT⟩⟩
  · obtain rfl := Finset.mem_singleton.mp hT; decide
  · rcases eq_or_ne v 0 with rfl | h0; · simp
    rcases eq_or_ne v 1 with rfl | h1; · simp
    exact (Fin.ext (by have := v.isLt; omega) : v = 2) ▸ (by simp)

/-- Negative witness: `∅` is not a triangle decomposition of `⊤ : SimpleGraph (Fin 3)`. -/
lemma not_isTriangleDecomposition_top_fin_three_empty :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsTriangleDecomposition ∅ := fun h ↦
  let ⟨_, ⟨hm, _⟩, _⟩ := h.2 s(0, 1) (mem_edgeFinset.mpr (by decide)); Finset.notMem_empty _ hm

/-- Positive witness: `⊤ : SimpleGraph (Fin 3)` admits an integral triangle decomposition. -/
lemma hasTriangleDecomposition_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).HasTriangleDecomposition :=
  ⟨{{0, 1, 2}}, isTriangleDecomposition_top_fin_three⟩

/-- Positive witness: indicator of `{0, 1, 2}` is a fractional triangle decomposition of `⊤` on
`Fin 3`. -/
lemma isFractionalTriangleDecomposition_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsFractionalTriangleDecomposition
      (fun T ↦ if T ∈ ({{0, 1, 2}} : Finset (Finset (Fin 3))) then (1 : ℝ) else 0) :=
  isTriangleDecomposition_top_fin_three.isFractionalTriangleDecomposition

/-- Negative witness: the zero weighting is not a fractional triangle decomposition of `⊤` on
`Fin 3`. -/
lemma not_isFractionalTriangleDecomposition_top_fin_three_zero :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsFractionalTriangleDecomposition (fun _ ↦ 0) := fun h ↦ by
  have hs := h.2.2 s(0, 1) (mem_edgeFinset.mpr (by decide)); simp at hs

/-- Positive witness: `⊤ : SimpleGraph (Fin 3)` admits a fractional triangle decomposition. -/
lemma hasFractionalTriangleDecomposition_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).HasFractionalTriangleDecomposition :=
  hasTriangleDecomposition_top_fin_three.hasFractionalTriangleDecomposition

/-- Positive witness: indicator of `(0, 1, 2)` is a tripartite fractional triangle decomposition
of `⊤ : SimpleGraph (Fin 3)` on `{0}`, `{1}`, `{2}`. -/
lemma isTripartiteFractionalTriangleDecomp_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsTripartiteFractionalTriangleDecomp {0} {1} {2}
      (fun x y z ↦ if (x, y, z) = (0, 1, 2) then 1 else 0) := by
  refine ⟨fun x y z ↦ by dsimp; split_ifs <;> norm_num,
    fun x y z hnot ↦ ite_eq_right fun h : (x, y, z) = (0, 1, 2) ↦ hnot (h ▸ by decide),
    fun x hx y hy _ ↦ ?_, fun y hy z hz _ ↦ ?_, fun z hz x hx _ ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy; simp
  · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hz; simp
  · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hz, Finset.mem_singleton.mp hx; simp

/-- Negative witness: the zero triple weighting is not a tripartite fractional triangle
decomposition of `⊤ : SimpleGraph (Fin 3)` on `{0}`, `{1}`, `{2}`. -/
lemma not_isTripartiteFractionalTriangleDecomp_top_fin_three_zero :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsTripartiteFractionalTriangleDecomp
      {0} {1} {2} (fun _ _ _ ↦ 0) := fun h ↦ by
  have hs := h.2.2.1 0 (by simp) 1 (by simp) (by decide); simp at hs

/-- Negative witness setup: `singleEdgeFinThree` is tripartite on `{0}`, `{1}`, `{2}`. -/
lemma isTripartiteWith_singleEdgeFinThree : singleEdgeFinThree.IsTripartiteWith {0} {1} {2} :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Negative witness: `singleEdgeFinThree` is not triangle-divisible on `{0}`, `{1}`, `{2}`. -/
lemma not_isTriangleDivisible_singleEdgeFinThree :
    ¬ singleEdgeFinThree.IsTriangleDivisible {0} {1} {2} := fun h ↦ by
  have hcd := h.2.1 0 (by simp)
  have h1 : singleEdgeFinThree.crossDegree {1} 0 = 1 := by decide
  have h2 : singleEdgeFinThree.crossDegree {2} 0 = 0 := by decide
  omega

/-- Negative witness: `SimpleGraph.singleEdgeFinThree` has no fractional triangle decomposition. -/
lemma not_hasFractionalTriangleDecomposition_singleEdgeFinThree :
    ¬ singleEdgeFinThree.HasFractionalTriangleDecomposition := fun h ↦
  not_isTriangleDivisible_singleEdgeFinThree
    (h.isTriangleDivisible isTripartiteWith_singleEdgeFinThree)

/-- Negative witness: `SimpleGraph.singleEdgeFinThree` has no integral triangle decomposition. -/
lemma not_hasTriangleDecomposition_singleEdgeFinThree :
    ¬ singleEdgeFinThree.HasTriangleDecomposition := fun h ↦
  not_hasFractionalTriangleDecomposition_singleEdgeFinThree h.hasFractionalTriangleDecomposition

example : Nontrivial (SimpleGraph (Fin 3)) :=
  ⟨⟨⊥, ⊤, fun h ↦ (h ▸ (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) :
    (⊥ : SimpleGraph (Fin 3)).Adj 0 1)⟩⟩

end SimpleGraph
