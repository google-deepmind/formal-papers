module

public import PaperLib.Combinatorics.Grid.TriangularLattice
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The Planar Hexagonal (Honeycomb) Lattice Graph

This module constructs the planar hexagonal (honeycomb) lattice graph
`SimpleGraph.hexagonalLatticeGraph` as the canonical induced subgraph of
`SimpleGraph.triangularLatticeGraph` on the non-zero $3$-coloring classes
`Combinatorics.Grid.hexagonalVertSet` $= \{p \in \mathbb{Z} \times \mathbb{Z} \mid
(p_1 + p_2) \bmod 3 \neq 0\}$, and establishes its explicit $3$-element neighbor finsets,
$3$-regularity, canonical bipartition, triangle-freeness, lattice symmetries, connectedness, and
existence of a $6$-cycle.

## Main declarations

- `Combinatorics.Grid.hexagonalVertSet`: the honeycomb vertex subset
  $\{p \in \mathbb{Z} \times \mathbb{Z} \mid (p_1 + p_2) \bmod 3 \neq 0\}$.
- `SimpleGraph.hexagonalLatticeGraph`: the planar hexagonal lattice graph induced from
  `SimpleGraph.triangularLatticeGraph` on `Combinatorics.Grid.hexagonalVertSet`.
- `SimpleGraph.hexagonalNeighbors`, `SimpleGraph.hexagonalLatticeGraph_degree`,
  `SimpleGraph.isRegularOfDegree_hexagonalLatticeGraph`: explicit $3$-element neighbor finsets,
  vertex degree $3$, and $3$-regularity.
- `SimpleGraph.hexagonalPartOne`, `SimpleGraph.hexagonalPartTwo`,
  `SimpleGraph.isBipartiteWith_hexagonalLatticeGraph`,
  `SimpleGraph.isBipartite_hexagonalLatticeGraph`,
  `SimpleGraph.cliqueFree_three_hexagonalLatticeGraph`: canonical bipartition into the residue
  classes $p_1 + p_2 \equiv 1, 2 \pmod{3}$ and triangle-freeness.
- `SimpleGraph.hexagonalNegIso`, `SimpleGraph.hexagonalSwapIso`,
  `SimpleGraph.hexagonalTranslateIso`: central-inversion, coordinate-swap, and sum-divisible-by-$3$
  translation automorphisms.
- `SimpleGraph.connected_hexagonalLatticeGraph`: connectedness of
  `SimpleGraph.hexagonalLatticeGraph`.
- `SimpleGraph.exists_six_cycle_hexagonalLatticeGraph`: existence of a $6$-cycle in
  `SimpleGraph.hexagonalLatticeGraph`.

## References

* Chaipattana Juntarapomdach, Teeradej Kittipassorn, *Transparent Rectangle Visibility Graphs*,
  arXiv:2506.14522 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

/-- The vertex set $\{p \in \mathbb{Z} \times \mathbb{Z} \mid (p_1 + p_2) \bmod 3 \neq 0\}$ of the
planar hexagonal (honeycomb) lattice, obtained by deleting the color-$0$ sublattice
$p_1 + p_2 \equiv 0 \pmod{3}$ from $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def hexagonalVertSet : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | (p.1 + p.2) % 3 ≠ 0}

/-- Definitional unfolding of `Combinatorics.Grid.hexagonalVertSet`. -/
lemma hexagonalVertSet_def :
    hexagonalVertSet = {p : ℤ × ℤ | (p.1 + p.2) % 3 ≠ 0} := by rfl

/-- Membership characterization for `Combinatorics.Grid.hexagonalVertSet`. -/
@[simp, grind =]
lemma mem_hexagonalVertSet {p : ℤ × ℤ} :
    p ∈ hexagonalVertSet ↔ (p.1 + p.2) % 3 ≠ 0 := by rfl

/-- Decidable membership in `Combinatorics.Grid.hexagonalVertSet`. -/
instance instDecidableMemHexagonalVertSet (p : ℤ × ℤ) : Decidable (p ∈ hexagonalVertSet) :=
  inferInstanceAs (Decidable ((p.1 + p.2) % 3 ≠ 0))

/-- Every vertex in `Combinatorics.Grid.hexagonalVertSet` has coordinate sum congruent to $1$ or
$2$ modulo $3$. -/
lemma emod_three_eq_one_or_two_of_mem_hexagonalVertSet {p : ℤ × ℤ} (hp : p ∈ hexagonalVertSet) :
    (p.1 + p.2) % 3 = 1 ∨ (p.1 + p.2) % 3 = 2 := by
  rw [mem_hexagonalVertSet] at hp
  omega

/-- Parametric characterization of the deleted sublattice complement of
`Combinatorics.Grid.hexagonalVertSet`. -/
lemma notMem_hexagonalVertSet_iff {p : ℤ × ℤ} :
    p ∉ hexagonalVertSet ↔ ∃ a b : ℤ, p = (a + 3 * b, -a) := by
  rw [mem_hexagonalVertSet, Classical.not_not]
  constructor
  · intro h
    refine ⟨-p.2, (p.1 + p.2) / 3, ?_⟩
    ext
    · dsimp only; omega
    · simp
  · rintro ⟨a, b, rfl⟩
    dsimp only
    omega

/-- Negation preserves membership in `Combinatorics.Grid.hexagonalVertSet`. -/
lemma neg_mem_hexagonalVertSet {p : ℤ × ℤ} (hp : p ∈ hexagonalVertSet) :
    -p ∈ hexagonalVertSet := by
  rw [mem_hexagonalVertSet] at hp ⊢
  rcases p with ⟨x, y⟩
  dsimp only at hp
  change (-x + -y) % 3 ≠ 0
  omega

/-- Coordinate swap preserves membership in `Combinatorics.Grid.hexagonalVertSet`. -/
lemma swap_mem_hexagonalVertSet {p : ℤ × ℤ} (hp : p ∈ hexagonalVertSet) :
    p.swap ∈ hexagonalVertSet := by
  rw [mem_hexagonalVertSet] at hp ⊢
  rcases p with ⟨x, y⟩
  dsimp only at hp
  change (y + x) % 3 ≠ 0
  omega

/-- Translation by $t = (t_1, t_2)$ with $3 \mid t_1 + t_2$ preserves membership in
`Combinatorics.Grid.hexagonalVertSet`. -/
lemma add_mem_hexagonalVertSet {p t : ℤ × ℤ} (hp : p ∈ hexagonalVertSet)
    (ht : (t.1 + t.2) % 3 = 0) : p + t ∈ hexagonalVertSet := by
  rw [mem_hexagonalVertSet] at hp ⊢
  rcases p with ⟨x, y⟩
  rcases t with ⟨a, b⟩
  dsimp only at hp ht
  change (x + a + (y + b)) % 3 ≠ 0
  omega

end Combinatorics.Grid

namespace SimpleGraph

open Combinatorics.Grid

/-- **The Planar Hexagonal (Honeycomb) Lattice Graph**: the induced subgraph of
`SimpleGraph.triangularLatticeGraph` on `Combinatorics.Grid.hexagonalVertSet`. -/
@[expose] def hexagonalLatticeGraph : SimpleGraph hexagonalVertSet :=
  triangularLatticeGraph.induce hexagonalVertSet

/-- Definitional unfolding of `SimpleGraph.hexagonalLatticeGraph`. -/
lemma hexagonalLatticeGraph_def :
    hexagonalLatticeGraph = triangularLatticeGraph.induce hexagonalVertSet := by rfl

/-- Adjacency in `SimpleGraph.hexagonalLatticeGraph` is adjacency of the underlying lattice points
in `SimpleGraph.triangularLatticeGraph`. -/
@[simp, grind =]
lemma hexagonalLatticeGraph_adj {u v : hexagonalVertSet} :
    hexagonalLatticeGraph.Adj u v ↔ triangularLatticeGraph.Adj u.val v.val := by rfl

/-- Decidable adjacency relation on `SimpleGraph.hexagonalLatticeGraph`. -/
instance instDecidableRelHexagonalLatticeGraphAdj :
    DecidableRel hexagonalLatticeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (triangularLatticeGraph.Adj u.val v.val))

private lemma step_pos_one_mem {x y : ℤ} (h : (x + y) % 3 = 1) :
    (x + 1, y) ∈ hexagonalVertSet ∧ (x, y + 1) ∈ hexagonalVertSet ∧
      (x - 1, y - 1) ∈ hexagonalVertSet := by
  simp only [mem_hexagonalVertSet]
  exact ⟨by omega, by omega, by omega⟩

private lemma step_pos_two_mem {x y : ℤ} (h : (x + y) % 3 = 2) :
    (x - 1, y) ∈ hexagonalVertSet ∧ (x, y - 1) ∈ hexagonalVertSet ∧
      (x + 1, y + 1) ∈ hexagonalVertSet := by
  simp only [mem_hexagonalVertSet]
  exact ⟨by omega, by omega, by omega⟩

/-- Explicit $3$-element `Finset` of neighbors of $u$ in `SimpleGraph.hexagonalLatticeGraph`,
branching on whether $(u_1 + u_2) \bmod 3 = 1$ or $2$. -/
def hexagonalNeighbors (u : hexagonalVertSet) : Finset hexagonalVertSet :=
  if h : (u.val.1 + u.val.2) % 3 = 1 then
    {⟨(u.val.1 + 1, u.val.2), (step_pos_one_mem h).1⟩,
     ⟨(u.val.1, u.val.2 + 1), (step_pos_one_mem h).2.1⟩,
     ⟨(u.val.1 - 1, u.val.2 - 1), (step_pos_one_mem h).2.2⟩}
  else
    have h2 : (u.val.1 + u.val.2) % 3 = 2 :=
      (emod_three_eq_one_or_two_of_mem_hexagonalVertSet u.property).resolve_left h
    {⟨(u.val.1 - 1, u.val.2), (step_pos_two_mem h2).1⟩,
     ⟨(u.val.1, u.val.2 - 1), (step_pos_two_mem h2).2.1⟩,
     ⟨(u.val.1 + 1, u.val.2 + 1), (step_pos_two_mem h2).2.2⟩}

/-- Membership in `SimpleGraph.hexagonalNeighbors` characterizes adjacency in
`SimpleGraph.hexagonalLatticeGraph`. -/
@[simp, grind =]
lemma mem_hexagonalNeighbors {u v : hexagonalVertSet} :
    v ∈ hexagonalNeighbors u ↔ hexagonalLatticeGraph.Adj u v := by
  rcases u with ⟨⟨x₁, y₁⟩, hu⟩
  rcases v with ⟨⟨x₂, y₂⟩, hv⟩
  rw [mem_hexagonalVertSet] at hu hv
  dsimp only at hu hv
  unfold hexagonalNeighbors
  rw [hexagonalLatticeGraph_adj, ← mem_triangularNeighbors, triangularNeighbors_def]
  dsimp only
  split_ifs with h1
  · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
    omega

/-- Every vertex in `SimpleGraph.hexagonalLatticeGraph` has exactly $3$ neighbors in
`SimpleGraph.hexagonalNeighbors`. -/
@[simp, grind =]
lemma card_hexagonalNeighbors (u : hexagonalVertSet) :
    (hexagonalNeighbors u).card = 3 := by
  rcases u with ⟨⟨x, y⟩, hu⟩
  unfold hexagonalNeighbors
  dsimp only
  split_ifs with h1
  · repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq];
          omega)]
    rfl
  · repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq];
          omega)]
    rfl

/-- Finite neighbor set instance on `SimpleGraph.hexagonalLatticeGraph`. -/
instance instFintypeHexagonalLatticeGraphNeighborSet (u : hexagonalVertSet) :
    Fintype (hexagonalLatticeGraph.neighborSet u) :=
  Fintype.ofFinset (hexagonalNeighbors u) fun _ ↦ mem_hexagonalNeighbors

/-- The `neighborFinset` of $u$ in `SimpleGraph.hexagonalLatticeGraph` equals
`SimpleGraph.hexagonalNeighbors` $u$. -/
@[simp]
lemma hexagonalLatticeGraph_neighborFinset (u : hexagonalVertSet) :
    hexagonalLatticeGraph.neighborFinset u = hexagonalNeighbors u := by
  ext v
  simp only [mem_neighborFinset, mem_hexagonalNeighbors]

/-- Every vertex of `SimpleGraph.hexagonalLatticeGraph` has degree $3$. -/
@[simp]
theorem hexagonalLatticeGraph_degree (u : hexagonalVertSet) :
    hexagonalLatticeGraph.degree u = 3 := by
  rw [← card_neighborFinset_eq_degree, hexagonalLatticeGraph_neighborFinset,
    card_hexagonalNeighbors]

/-- The planar hexagonal lattice graph `SimpleGraph.hexagonalLatticeGraph` is regular of degree
$3$. -/
theorem isRegularOfDegree_hexagonalLatticeGraph :
    hexagonalLatticeGraph.IsRegularOfDegree 3 :=
  hexagonalLatticeGraph_degree

/-- First color class $\{u \in \mathrm{hexagonalVertSet} \mid (u_1 + u_2) \bmod 3 = 1\}$ of the
canonical bipartition of `SimpleGraph.hexagonalLatticeGraph`. -/
def hexagonalPartOne : Set hexagonalVertSet :=
  {u : hexagonalVertSet | (u.val.1 + u.val.2) % 3 = 1}

/-- Second color class $\{u \in \mathrm{hexagonalVertSet} \mid (u_1 + u_2) \bmod 3 = 2\}$ of the
canonical bipartition of `SimpleGraph.hexagonalLatticeGraph`. -/
def hexagonalPartTwo : Set hexagonalVertSet :=
  {u : hexagonalVertSet | (u.val.1 + u.val.2) % 3 = 2}

/-- Membership characterization for `SimpleGraph.hexagonalPartOne`. -/
@[simp, grind =]
lemma mem_hexagonalPartOne {u : hexagonalVertSet} :
    u ∈ hexagonalPartOne ↔ (u.val.1 + u.val.2) % 3 = 1 := by rfl

/-- Membership characterization for `SimpleGraph.hexagonalPartTwo`. -/
@[simp, grind =]
lemma mem_hexagonalPartTwo {u : hexagonalVertSet} :
    u ∈ hexagonalPartTwo ↔ (u.val.1 + u.val.2) % 3 = 2 := by rfl

/-- `SimpleGraph.hexagonalLatticeGraph` is bipartite with parts `SimpleGraph.hexagonalPartOne` and
`SimpleGraph.hexagonalPartTwo`. -/
theorem isBipartiteWith_hexagonalLatticeGraph :
    hexagonalLatticeGraph.IsBipartiteWith hexagonalPartOne hexagonalPartTwo where
  disjoint := Set.disjoint_left.mpr fun u h1 h2 ↦ by
    rw [mem_hexagonalPartOne] at h1
    rw [mem_hexagonalPartTwo] at h2
    omega
  mem_of_adj u v hadj := by
    rcases u with ⟨⟨x₁, y₁⟩, hu⟩
    rcases v with ⟨⟨x₂, y₂⟩, hv⟩
    rw [mem_hexagonalVertSet] at hu hv
    rw [hexagonalLatticeGraph_adj, ← mem_triangularNeighbors, triangularNeighbors_def] at hadj
    dsimp only at hu hv hadj
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hadj
    simp only [mem_hexagonalPartOne, mem_hexagonalPartTwo]
    omega

/-- The planar hexagonal lattice graph `SimpleGraph.hexagonalLatticeGraph` is bipartite. -/
theorem isBipartite_hexagonalLatticeGraph :
    hexagonalLatticeGraph.IsBipartite :=
  isBipartiteWith_hexagonalLatticeGraph.isBipartite

/-- The planar hexagonal lattice graph `SimpleGraph.hexagonalLatticeGraph` is triangle-free. -/
theorem cliqueFree_three_hexagonalLatticeGraph :
    hexagonalLatticeGraph.CliqueFree 3 := by
  intro s hs
  rw [is3Clique_iff] at hs
  rcases hs with ⟨u, v, w, huv, huw, hvw, rfl⟩
  have hb := isBipartiteWith_hexagonalLatticeGraph
  rcases hb.mem_of_adj huv with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
  · rcases hb.mem_of_adj huw with ⟨_, hw2⟩ | ⟨hu2, _⟩
    · rcases hb.mem_of_adj hvw with ⟨hv1, _⟩ | ⟨_, hw1⟩
      · exact Set.disjoint_left.mp hb.disjoint hv1 hv2
      · exact Set.disjoint_left.mp hb.disjoint hw1 hw2
    · exact Set.disjoint_left.mp hb.disjoint hu1 hu2
  · rcases hb.mem_of_adj huw with ⟨hu1, _⟩ | ⟨_, hw1⟩
    · exact Set.disjoint_left.mp hb.disjoint hu1 hu2
    · rcases hb.mem_of_adj hvw with ⟨_, hw2⟩ | ⟨hv2, _⟩
      · exact Set.disjoint_left.mp hb.disjoint hw1 hw2
      · exact Set.disjoint_left.mp hb.disjoint hv1 hv2

/-- Central inversion $u \mapsto -u$ as a graph automorphism of
`SimpleGraph.hexagonalLatticeGraph`. -/
def hexagonalNegIso : hexagonalLatticeGraph ≃g hexagonalLatticeGraph where
  toFun u := ⟨-u.val, neg_mem_hexagonalVertSet u.property⟩
  invFun u := ⟨-u.val, neg_mem_hexagonalVertSet u.property⟩
  left_inv u := Subtype.ext (neg_neg u.val)
  right_inv u := Subtype.ext (neg_neg u.val)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, hexagonalLatticeGraph_adj, triangularLatticeGraph_adj,
      triangularDist_neg]

/-- Forward evaluation of `SimpleGraph.hexagonalNegIso`. -/
@[simp, grind =]
lemma hexagonalNegIso_apply_coe (u : hexagonalVertSet) :
    (hexagonalNegIso u).val = -u.val := by rfl

/-- Coordinate reflection $(x, y) \mapsto (y, x)$ as a graph automorphism of
`SimpleGraph.hexagonalLatticeGraph`. -/
def hexagonalSwapIso : hexagonalLatticeGraph ≃g hexagonalLatticeGraph where
  toFun u := ⟨u.val.swap, swap_mem_hexagonalVertSet u.property⟩
  invFun u := ⟨u.val.swap, swap_mem_hexagonalVertSet u.property⟩
  left_inv u := Subtype.ext (Prod.swap_swap u.val)
  right_inv u := Subtype.ext (Prod.swap_swap u.val)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, hexagonalLatticeGraph_adj, triangularLatticeGraph_adj,
      triangularDist_swap]

/-- Forward evaluation of `SimpleGraph.hexagonalSwapIso`. -/
@[simp, grind =]
lemma hexagonalSwapIso_apply_coe (u : hexagonalVertSet) :
    (hexagonalSwapIso u).val = u.val.swap := by rfl

/-- Translation by $t = (t_1, t_2) \in \mathbb{Z} \times \mathbb{Z}$ with $(t_1 + t_2) \bmod 3 = 0$
as a graph automorphism of `SimpleGraph.hexagonalLatticeGraph`. -/
@[expose] def hexagonalTranslateIso (t : ℤ × ℤ) (ht : (t.1 + t.2) % 3 = 0) :
    hexagonalLatticeGraph ≃g hexagonalLatticeGraph where
  toFun u := ⟨u.val + t, add_mem_hexagonalVertSet u.property ht⟩
  invFun u := ⟨u.val + (-t), add_mem_hexagonalVertSet u.property (by
    rcases t with ⟨a, b⟩; dsimp only at ht; change (-a + -b) % 3 = 0; omega)⟩
  left_inv u := Subtype.ext (add_neg_cancel_right u.val t)
  right_inv u := Subtype.ext (neg_add_cancel_right u.val t)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, hexagonalLatticeGraph_adj, triangularLatticeGraph_adj,
      triangularDist_add_right]

/-- Forward evaluation of `SimpleGraph.hexagonalTranslateIso`. -/
@[simp, grind =]
lemma hexagonalTranslateIso_apply_coe (t : ℤ × ℤ) (ht : (t.1 + t.2) % 3 = 0)
    (u : hexagonalVertSet) : (hexagonalTranslateIso t ht u).val = u.val + t := by rfl

private lemma reachable_shift_diag {x y : ℤ} (h : (x + y) % 3 = 1) :
    hexagonalLatticeGraph.Reachable
      ⟨(x, y), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩
      ⟨(x + 1, y - 1), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩ := by
  have hm0 : (x, y) ∈ hexagonalVertSet := by rw [mem_hexagonalVertSet]; dsimp only; omega
  have hm : (x + 1, y) ∈ hexagonalVertSet := (step_pos_one_mem h).1
  have hm1 : (x + 1, y - 1) ∈ hexagonalVertSet := by rw [mem_hexagonalVertSet]; dsimp only; omega
  have hadj1 : hexagonalLatticeGraph.Adj ⟨(x, y), hm0⟩ ⟨(x + 1, y), hm⟩ := by
    rw [hexagonalLatticeGraph_adj, ← mem_triangularNeighbors, triangularNeighbors_def]
    simp
  have hadj2 : hexagonalLatticeGraph.Adj ⟨(x + 1, y), hm⟩ ⟨(x + 1, y - 1), hm1⟩ := by
    rw [hexagonalLatticeGraph_adj, ← mem_triangularNeighbors, triangularNeighbors_def]
    simp
  exact hadj1.reachable.trans hadj2.reachable

private lemma reachable_shift_three {x : ℤ} (h : (x + 0) % 3 = 1) :
    hexagonalLatticeGraph.Reachable
      ⟨(x, 0), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩
      ⟨(x + 3, 0), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩ := by
  have h0 : (x, 0) ∈ hexagonalVertSet := by rw [mem_hexagonalVertSet]; dsimp only; omega
  have h1 : (x + 1, 0) ∈ hexagonalVertSet := by rw [mem_hexagonalVertSet]; dsimp only; omega
  have h2 : (x + 2, 1) ∈ hexagonalVertSet := by rw [mem_hexagonalVertSet]; dsimp only; omega
  have h3 : (x + 3, 1) ∈ hexagonalVertSet := by rw [mem_hexagonalVertSet]; dsimp only; omega
  have h4 : (x + 3, 0) ∈ hexagonalVertSet := by rw [mem_hexagonalVertSet]; dsimp only; omega
  have a1 : hexagonalLatticeGraph.Adj ⟨(x, 0), h0⟩ ⟨(x + 1, 0), h1⟩ := by
    rw [hexagonalLatticeGraph_adj, ← mem_triangularNeighbors, triangularNeighbors_def]; simp
  have a2 : hexagonalLatticeGraph.Adj ⟨(x + 1, 0), h1⟩ ⟨(x + 2, 1), h2⟩ := by
    rw [hexagonalLatticeGraph_adj, ← mem_triangularNeighbors, triangularNeighbors_def]; simp; omega
  have a3 : hexagonalLatticeGraph.Adj ⟨(x + 2, 1), h2⟩ ⟨(x + 3, 1), h3⟩ := by
    rw [hexagonalLatticeGraph_adj, ← mem_triangularNeighbors, triangularNeighbors_def]; simp; omega
  have a4 : hexagonalLatticeGraph.Adj ⟨(x + 3, 1), h3⟩ ⟨(x + 3, 0), h4⟩ := by
    rw [hexagonalLatticeGraph_adj, ← mem_triangularNeighbors, triangularNeighbors_def]; simp
  exact a1.reachable.trans (a2.reachable.trans (a3.reachable.trans a4.reachable))

private lemma reachable_to_axis :
    ∀ (n : ℕ) {x y : ℤ} (h : (x + y) % 3 = 1) (_ : y.natAbs = n),
      hexagonalLatticeGraph.Reachable
        ⟨(x, y), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩
        ⟨(x + y, 0), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩
  | 0, x, y, h, hy => by
      have hy0 : y = 0 := Int.natAbs_eq_zero.mp hy
      subst hy0
      simp
  | n + 1, x, y, h, hy => by
      rcases lt_or_gt_of_ne (Int.natAbs_ne_zero.mp (by omega : y.natAbs ≠ 0)) with hneg | hpos
      · have step := (reachable_shift_diag (x := x - 1) (y := y + 1) (by omega)).symm
        have heq : (⟨(x - 1 + 1, y + 1 - 1), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩ :
            hexagonalVertSet) = ⟨(x, y), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩ := by
          ext <;> simp
        rw [← heq]
        refine step.trans ?_
        have ih := reachable_to_axis n (x := x - 1) (y := y + 1) (by omega) (by omega)
        convert ih using 2
        ext
        · dsimp only; omega
        · rfl
      · have step := reachable_shift_diag h
        refine step.trans ?_
        have ih := reachable_to_axis n (x := x + 1) (y := y - 1) (by omega) (by omega)
        convert ih using 2
        ext
        · dsimp only; omega
        · rfl

private lemma reachable_origin_axis :
    ∀ (k : ℕ) (q : ℤ) (_ : q.natAbs = k),
      hexagonalLatticeGraph.Reachable
        ⟨(1, 0), by decide⟩
        ⟨(3 * q + 1, 0), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩
  | 0, q, hq => by
      have hq0 : q = 0 := Int.natAbs_eq_zero.mp hq
      subst hq0
      rfl
  | k + 1, q, hq => by
      rcases lt_or_gt_of_ne (Int.natAbs_ne_zero.mp (by omega : q.natAbs ≠ 0)) with hneg | hpos
      · have ih := reachable_origin_axis k (q + 1) (by omega)
        have step := (reachable_shift_three (x := 3 * q + 1) (by omega)).symm
        refine ih.trans ?_
        convert step using 2
        ext
        · dsimp only; omega
        · rfl
      · have ih := reachable_origin_axis k (q - 1) (by omega)
        have step := reachable_shift_three (x := 3 * (q - 1) + 1) (by omega)
        refine ih.trans ?_
        convert step using 2
        ext
        · dsimp only; omega
        · rfl

/-- The planar hexagonal lattice graph `SimpleGraph.hexagonalLatticeGraph` is connected. -/
theorem connected_hexagonalLatticeGraph :
    hexagonalLatticeGraph.Connected where
  preconnected u v := by
    suffices hbase : ∀ w : hexagonalVertSet,
        hexagonalLatticeGraph.Reachable ⟨(1, 0), by decide⟩ w from
      (hbase u).symm.trans (hbase v)
    intro ⟨⟨x, y⟩, hw⟩
    rcases emod_three_eq_one_or_two_of_mem_hexagonalVertSet hw with h1 | h2
    · dsimp only at h1
      have hax := reachable_to_axis y.natAbs h1 rfl
      have hq := reachable_origin_axis ((x + y - 1) / 3).natAbs ((x + y - 1) / 3) rfl
      refine hq.trans ?_
      have heq : (⟨(3 * ((x + y - 1) / 3) + 1, 0),
          by rw [mem_hexagonalVertSet]; dsimp only; omega⟩ : hexagonalVertSet) =
          ⟨(x + y, 0), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩ := by
        ext
        · dsimp only; omega
        · rfl
      rw [heq]
      exact hax.symm
    · dsimp only at h2
      have hm : (x - 1, y) ∈ hexagonalVertSet := (step_pos_two_mem h2).1
      have hadj : hexagonalLatticeGraph.Adj ⟨(x - 1, y), hm⟩ ⟨(x, y), hw⟩ := by
        rw [hexagonalLatticeGraph_adj, ← mem_triangularNeighbors, triangularNeighbors_def]
        simp
      have h1 : (x - 1 + y) % 3 = 1 := by omega
      have hax := reachable_to_axis y.natAbs h1 rfl
      have hq := reachable_origin_axis ((x - 1 + y - 1) / 3).natAbs ((x - 1 + y - 1) / 3) rfl
      refine hq.trans ?_
      have heq : (⟨(3 * ((x - 1 + y - 1) / 3) + 1, 0),
          by rw [mem_hexagonalVertSet]; dsimp only; omega⟩ : hexagonalVertSet) =
          ⟨(x - 1 + y, 0), by rw [mem_hexagonalVertSet]; dsimp only; omega⟩ := by
        ext
        · dsimp only; omega
        · rfl
      rw [heq]
      exact hax.symm.trans hadj.reachable
  nonempty := ⟨⟨(1, 0), by decide⟩⟩

/-- The $6$ vertices surrounding the deleted origin $(0, 0)$ form a simple $6$-cycle in
`SimpleGraph.hexagonalLatticeGraph`. -/
theorem exists_six_cycle_hexagonalLatticeGraph :
    ∃ (u : hexagonalVertSet) (c : hexagonalLatticeGraph.Walk u u),
      c.IsCycle ∧ c.length = 6 := by
  let v0 : hexagonalVertSet := ⟨(1, 0), by decide⟩
  let v1 : hexagonalVertSet := ⟨(1, 1), by decide⟩
  let v2 : hexagonalVertSet := ⟨(0, 1), by decide⟩
  let v3 : hexagonalVertSet := ⟨(-1, 0), by decide⟩
  let v4 : hexagonalVertSet := ⟨(-1, -1), by decide⟩
  let v5 : hexagonalVertSet := ⟨(0, -1), by decide⟩
  have a01 : hexagonalLatticeGraph.Adj v0 v1 := by decide
  have a12 : hexagonalLatticeGraph.Adj v1 v2 := by decide
  have a23 : hexagonalLatticeGraph.Adj v2 v3 := by decide
  have a34 : hexagonalLatticeGraph.Adj v3 v4 := by decide
  have a45 : hexagonalLatticeGraph.Adj v4 v5 := by decide
  have a50 : hexagonalLatticeGraph.Adj v5 v0 := by decide
  let c : hexagonalLatticeGraph.Walk v0 v0 :=
    .cons a01 (.cons a12 (.cons a23 (.cons a34 (.cons a45 (.cons a50 .nil)))))
  refine ⟨v0, c, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨?_, by simp [c], ?_⟩
  · rw [Walk.isTrail_def]
    simp only [c, Walk.edges_cons, Walk.edges_nil]
    decide
  · simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons]
    decide

end SimpleGraph
