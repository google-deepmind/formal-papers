module

public import PaperLib.Combinatorics.Grid.IntLattice

/-!
# The Planar Triangular Lattice and Hexagonal Metric Balls

This module develops the planar triangular lattice graph `SimpleGraph.triangularLatticeGraph`
on $\mathbb{Z} \times \mathbb{Z}$ with step vectors $\{\pm(1, 0), \pm(0, 1), \pm(1, 1)\}$, defines
its closed-form hexagonal norm `Combinatorics.Grid.triangularNorm`, metric
`Combinatorics.Grid.triangularDist`, finite closed hexagonal balls
`Combinatorics.Grid.triangularBall`, and hexagonal spheres `Combinatorics.Grid.triangularSphere`,
and establishes explicit $6$-element neighbor finsets, $6$-regularity, bounded-degree $6^n$ rooted
walk counts, translation, central-inversion, and coordinate-swap automorphisms, connectedness,
exact closed-form shortest-path graph distance, and sphere-crossing edge existence along walks
exiting a hexagonal ball.

## Main declarations

- `Combinatorics.Grid.triangularNorm`, `Combinatorics.Grid.triangularDist`: closed-form hexagonal
  norm and distance on $\mathbb{Z} \times \mathbb{Z}$.
- `Combinatorics.Grid.triangularBall`, `Combinatorics.Grid.triangularSphere`: finite hexagonal
  closed balls and spheres in $\mathbb{Z} \times \mathbb{Z}$.
- `SimpleGraph.triangularLatticeGraph`, `SimpleGraph.triangularNeighbors`: the $6$-regular planar
  triangular lattice graph on $\mathbb{Z} \times \mathbb{Z}$ and its explicit $6$-element neighbor
  finsets.
- `SimpleGraph.triangularTranslateIso`, `SimpleGraph.triangularNegIso`,
  `SimpleGraph.triangularSwapIso`: translation, central-inversion, and coordinate-swap
  automorphisms of `SimpleGraph.triangularLatticeGraph`.
- `SimpleGraph.triangularLatticeGraph_degree`,
  `SimpleGraph.isRegularOfDegree_triangularLatticeGraph`,
  `SimpleGraph.card_finsetRootedWalkLength_triangularLatticeGraph_le`: vertex degree $6$,
  $6$-regularity, and $6^n$ rooted walk bound.
- `SimpleGraph.connected_triangularLatticeGraph`,
  `SimpleGraph.triangularLatticeGraph_dist_eq_triangularDist`,
  `SimpleGraph.exists_mem_triangularSphere_adj_of_walk`: connectedness, exact graph distance, and
  sphere-crossing edge existence along walks leaving a hexagonal ball.

## References

* Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein, et al.,
  *Total Difference Labeling of Regular Infinite Graphs*, arXiv:2107.11706 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section TriangularLatticeNormAndBalls

namespace Combinatorics.Grid

/-- Closed-form hexagonal norm $\max(|x|, |y|, |x - y|)$ on $\mathbb{Z} \times \mathbb{Z}$
associated with the unit-step set $\{\pm(1, 0), \pm(0, 1), \pm(1, 1)\}$, valued in
$\mathbb{N}$. -/
def triangularNorm (p : ℤ × ℤ) : ℕ :=
  max (max p.1.natAbs p.2.natAbs) (p.1 - p.2).natAbs

/-- Definitional unfolding of `Combinatorics.Grid.triangularNorm`. -/
lemma triangularNorm_def (p : ℤ × ℤ) :
    triangularNorm p = max (max p.1.natAbs p.2.natAbs) (p.1 - p.2).natAbs := rfl

/-- Coordinate evaluation of `Combinatorics.Grid.triangularNorm` on a pair $(x, y)$. -/
@[simp, grind =]
lemma triangularNorm_mk (x y : ℤ) :
    triangularNorm (x, y) = max (max x.natAbs y.natAbs) (x - y).natAbs := rfl

/-- The hexagonal norm of the origin $(0, 0)$ is $0$. -/
@[simp, grind =]
lemma triangularNorm_zero : triangularNorm (0 : ℤ × ℤ) = 0 := by
  simp [triangularNorm_def]

/-- Negation preserves `Combinatorics.Grid.triangularNorm`. -/
@[simp, grind =]
lemma triangularNorm_neg (p : ℤ × ℤ) : triangularNorm (-p) = triangularNorm p := by
  rcases p with ⟨x, y⟩
  simp only [Prod.neg_mk, triangularNorm_mk, Int.natAbs_neg]
  rw [show (-x - -y).natAbs = (x - y).natAbs by omega]

/-- Coordinate swap preserves `Combinatorics.Grid.triangularNorm`. -/
@[simp, grind =]
lemma triangularNorm_swap (p : ℤ × ℤ) : triangularNorm p.swap = triangularNorm p := by
  rcases p with ⟨x, y⟩
  simp only [Prod.swap_prod_mk, triangularNorm_mk]
  rw [max_comm y.natAbs x.natAbs, show (y - x).natAbs = (x - y).natAbs by omega]

/-- `Combinatorics.Grid.triangularNorm` vanishes if and only if the lattice point is $0$. -/
@[simp, grind =]
lemma triangularNorm_eq_zero_iff {p : ℤ × ℤ} :
    triangularNorm p = 0 ↔ p = 0 := by
  rcases p with ⟨x, y⟩
  simp only [triangularNorm_mk, Prod.mk_eq_zero]
  omega

/-- `Combinatorics.Grid.triangularNorm` is positive if and only if the lattice point is nonzero. -/
lemma triangularNorm_pos_iff {p : ℤ × ℤ} :
    0 < triangularNorm p ↔ p ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, triangularNorm_eq_zero_iff]

/-- Coordinatewise characterization of `triangularNorm p ≤ r`: $|x| \le r$, $|y| \le r$, and
$|x - y| \le r$. -/
lemma triangularNorm_le_iff {p : ℤ × ℤ} {r : ℕ} :
    triangularNorm p ≤ r ↔
      p.1.natAbs ≤ r ∧ p.2.natAbs ≤ r ∧ (p.1 - p.2).natAbs ≤ r := by
  simp [triangularNorm_def]

/-- Subadditivity (triangle inequality) of `Combinatorics.Grid.triangularNorm`. -/
lemma triangularNorm_add_le (p q : ℤ × ℤ) :
    triangularNorm (p + q) ≤ triangularNorm p + triangularNorm q := by
  rw [triangularNorm_le_iff]
  have hp := triangularNorm_le_iff.mp (le_refl (triangularNorm p))
  have hq := triangularNorm_le_iff.mp (le_refl (triangularNorm q))
  refine ⟨(Int.natAbs_add_le p.1 q.1).trans (Nat.add_le_add hp.1 hq.1),
    (Int.natAbs_add_le p.2 q.2).trans (Nat.add_le_add hp.2.1 hq.2.1), ?_⟩
  have hsub : p.1 + q.1 - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2) := by omega
  rw [Prod.fst_add, Prod.snd_add, hsub]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hp.2.2 hq.2.2)

/-- Closed-form hexagonal distance $\max(|x_1 - x_2|, |y_1 - y_2|, |(x_1 - x_2) - (y_1 - y_2)|)$
between two lattice points $p, q \in \mathbb{Z} \times \mathbb{Z}$, valued in $\mathbb{N}$. -/
def triangularDist (p q : ℤ × ℤ) : ℕ :=
  triangularNorm (p - q)

/-- Definitional unfolding of `Combinatorics.Grid.triangularDist`. -/
lemma triangularDist_def (p q : ℤ × ℤ) :
    triangularDist p q = triangularNorm (p - q) := rfl

/-- Reflexivity of `Combinatorics.Grid.triangularDist`. -/
@[simp, grind =]
lemma triangularDist_self (p : ℤ × ℤ) : triangularDist p p = 0 := by
  simp [triangularDist_def]

/-- Hexagonal distance from the origin equals `Combinatorics.Grid.triangularNorm`. -/
@[simp, grind =]
lemma triangularDist_zero_left (p : ℤ × ℤ) : triangularDist 0 p = triangularNorm p := by
  simp [triangularDist_def]

/-- Hexagonal distance to the origin equals `Combinatorics.Grid.triangularNorm`. -/
@[simp, grind =]
lemma triangularDist_zero_right (p : ℤ × ℤ) : triangularDist p 0 = triangularNorm p := by
  simp [triangularDist_def]

/-- Symmetry of `Combinatorics.Grid.triangularDist`. -/
lemma triangularDist_comm (p q : ℤ × ℤ) : triangularDist p q = triangularDist q p := by
  rw [triangularDist_def, triangularDist_def, ← triangularNorm_neg, neg_sub]

/-- `Combinatorics.Grid.triangularDist` vanishes if and only if the two points are equal. -/
@[simp, grind =]
lemma triangularDist_eq_zero_iff {p q : ℤ × ℤ} :
    triangularDist p q = 0 ↔ p = q := by
  rw [triangularDist_def, triangularNorm_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `Combinatorics.Grid.triangularDist`. -/
lemma triangularDist_triangle (p q s : ℤ × ℤ) :
    triangularDist p s ≤ triangularDist p q + triangularDist q s := by
  rw [triangularDist_def, triangularDist_def, triangularDist_def, ← sub_add_sub_cancel p q s]
  exact triangularNorm_add_le (p - q) (q - s)

/-- Left translation invariance of `Combinatorics.Grid.triangularDist`. -/
@[simp, grind =]
lemma triangularDist_add_left (t p q : ℤ × ℤ) :
    triangularDist (t + p) (t + q) = triangularDist p q := by
  rw [triangularDist_def, triangularDist_def, add_sub_add_left_eq_sub]

/-- Right translation invariance of `Combinatorics.Grid.triangularDist`. -/
@[simp, grind =]
lemma triangularDist_add_right (p q t : ℤ × ℤ) :
    triangularDist (p + t) (q + t) = triangularDist p q := by
  rw [triangularDist_def, triangularDist_def, add_sub_add_right_eq_sub]

/-- Central inversion preserves `Combinatorics.Grid.triangularDist`. -/
@[simp, grind =]
lemma triangularDist_neg (p q : ℤ × ℤ) :
    triangularDist (-p) (-q) = triangularDist p q := by
  rw [triangularDist_def, neg_sub_neg, ← triangularDist_def, triangularDist_comm]

/-- Coordinate swap preserves `Combinatorics.Grid.triangularDist`. -/
@[simp, grind =]
lemma triangularDist_swap (p q : ℤ × ℤ) :
    triangularDist p.swap q.swap = triangularDist p q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  rw [triangularDist_def, triangularDist_def, Prod.swap_prod_mk, Prod.swap_prod_mk,
    Prod.mk_sub_mk, Prod.mk_sub_mk]
  exact triangularNorm_swap (x₁ - x₂, y₁ - y₂)

/-- The finite closed hexagonal ball $B^{\mathrm{tri}}_r(c) = \{p \in \mathbb{Z} \times \mathbb{Z}
\mid \mathrm{triangularDist}(c, p) \le r\}$ centered at $c \in \mathbb{Z} \times \mathbb{Z}$ of
radius $r \in \mathbb{N}$. -/
def triangularBall (c : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ))) ×ˢ
    (Finset.Icc (c.2 - (r : ℤ)) (c.2 + (r : ℤ)))).filter
    fun p ↦ triangularDist c p ≤ r

/-- Definitional unfolding of `Combinatorics.Grid.triangularBall`. -/
lemma triangularBall_def (c : ℤ × ℤ) (r : ℕ) :
    triangularBall c r =
      ((Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ))) ×ˢ
        (Finset.Icc (c.2 - (r : ℤ)) (c.2 + (r : ℤ)))).filter
        fun p ↦ triangularDist c p ≤ r := rfl

/-- Membership characterization for `Combinatorics.Grid.triangularBall`: $p \in
B^{\mathrm{tri}}_r(c)$ if and only if $\mathrm{triangularDist}(c, p) \le r$. -/
@[simp, grind =]
lemma mem_triangularBall {c p : ℤ × ℤ} {r : ℕ} :
    p ∈ triangularBall c r ↔ triangularDist c p ≤ r := by
  rw [triangularBall_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have h' := triangularNorm_le_iff.mp h
  rw [Prod.fst_sub, Prod.snd_sub] at h'
  omega

/-- The finite hexagonal sphere $S^{\mathrm{tri}}_r(c) = \{p \in \mathbb{Z} \times \mathbb{Z} \mid
\mathrm{triangularDist}(c, p) = r\}$ centered at $c \in \mathbb{Z} \times \mathbb{Z}$ of radius
$r \in \mathbb{N}$. -/
def triangularSphere (c : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (triangularBall c r).filter fun p ↦ triangularDist c p = r

/-- Definitional unfolding of `Combinatorics.Grid.triangularSphere`. -/
lemma triangularSphere_def (c : ℤ × ℤ) (r : ℕ) :
    triangularSphere c r = (triangularBall c r).filter fun p ↦ triangularDist c p = r := rfl

/-- Membership characterization for `Combinatorics.Grid.triangularSphere`: $p \in
S^{\mathrm{tri}}_r(c)$ if and only if $\mathrm{triangularDist}(c, p) = r$. -/
@[simp, grind =]
lemma mem_triangularSphere {c p : ℤ × ℤ} {r : ℕ} :
    p ∈ triangularSphere c r ↔ triangularDist c p = r := by
  rw [triangularSphere_def, Finset.mem_filter, mem_triangularBall]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- Every center $c \in \mathbb{Z} \times \mathbb{Z}$ belongs to its own hexagonal ball
$B^{\mathrm{tri}}_r(c)$. -/
lemma self_mem_triangularBall (c : ℤ × ℤ) (r : ℕ) : c ∈ triangularBall c r := by
  simp

/-- The radius-$0$ hexagonal ball around $c$ is the singleton $\{c\}$. -/
lemma triangularBall_zero (c : ℤ × ℤ) : triangularBall c 0 = {c} := by
  ext p
  rw [mem_triangularBall, Finset.mem_singleton, Nat.le_zero, triangularDist_eq_zero_iff, eq_comm]

/-- The radius-$0$ hexagonal sphere around $c$ is the singleton $\{c\}$. -/
lemma triangularSphere_zero (c : ℤ × ℤ) : triangularSphere c 0 = {c} := by
  ext p
  rw [mem_triangularSphere, Finset.mem_singleton, triangularDist_eq_zero_iff, eq_comm]

/-- Every hexagonal sphere $S^{\mathrm{tri}}_r(c)$ is a subset of $B^{\mathrm{tri}}_r(c)$. -/
lemma triangularSphere_subset_triangularBall (c : ℤ × ℤ) (r : ℕ) :
    triangularSphere c r ⊆ triangularBall c r :=
  fun _ hp ↦ mem_triangularBall.mpr (mem_triangularSphere.mp hp).le

/-- Monotonicity of hexagonal balls with respect to radius: $r_1 \le r_2$ implies
$B^{\mathrm{tri}}_{r_1}(c) \subseteq B^{\mathrm{tri}}_{r_2}(c)$. -/
lemma triangularBall_mono (c : ℤ × ℤ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    triangularBall c r₁ ⊆ triangularBall c r₂ :=
  fun _ hp ↦ mem_triangularBall.mpr ((mem_triangularBall.mp hp).trans h)

/-- Shell decomposition: $S^{\mathrm{tri}}_{r+1}(c) = B^{\mathrm{tri}}_{r+1}(c) \setminus
B^{\mathrm{tri}}_r(c)$. -/
lemma triangularSphere_eq_sdiff (c : ℤ × ℤ) (r : ℕ) :
    triangularSphere c (r + 1) = triangularBall c (r + 1) \ triangularBall c r := by
  ext p
  simp only [mem_triangularSphere, Finset.mem_sdiff, mem_triangularBall]
  omega

/-- Translating $S^{\mathrm{tri}}_r(0)$ by $c$ yields $S^{\mathrm{tri}}_r(c)$. -/
lemma triangularSphere_map_add_left (c : ℤ × ℤ) (r : ℕ) :
    (triangularSphere 0 r).map ⟨fun p ↦ c + p, add_right_injective c⟩ =
      triangularSphere c r := by
  ext p
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_triangularSphere,
    triangularDist_zero_left]
  refine ⟨?_, fun h ↦ ⟨p - c, ?_, add_sub_cancel c p⟩⟩
  · rintro ⟨q, hq, rfl⟩
    have hsub : c - (c + q) = -q := sub_add_cancel_left c q
    rw [triangularDist_def, hsub, triangularNorm_neg, hq]
  · rw [← triangularNorm_neg, neg_sub]
    exact h

end Combinatorics.Grid

end TriangularLatticeNormAndBalls

section TriangularLatticeGraphAndAutomorphisms

open Combinatorics.Grid

namespace SimpleGraph

/-- **The Planar Triangular Lattice Graph** on $\mathbb{Z} \times \mathbb{Z}$: two lattice points
$p, q \in \mathbb{Z} \times \mathbb{Z}$ are adjacent if and only if
$\mathrm{triangularDist}(p, q) = 1$, i.e.,
$q - p \in \{(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)\}$. -/
def triangularLatticeGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := triangularDist p q = 1
  symm.symm p q h := (triangularDist_comm q p).trans h
  loopless.irrefl p h := by simp at h

/-- Definitional unfolding of `SimpleGraph.triangularLatticeGraph`. -/
lemma triangularLatticeGraph_def :
    triangularLatticeGraph =
      { Adj := fun p q ↦ triangularDist p q = 1
        symm.symm := fun p q h ↦ (triangularDist_comm q p).trans h
        loopless.irrefl := fun _ h ↦ by simp at h } := rfl

/-- Adjacency in `SimpleGraph.triangularLatticeGraph` is unit hexagonal distance. -/
@[simp, grind =]
lemma triangularLatticeGraph_adj {p q : ℤ × ℤ} :
    triangularLatticeGraph.Adj p q ↔ triangularDist p q = 1 := Iff.rfl

/-- Decidable adjacency relation on `SimpleGraph.triangularLatticeGraph`. -/
instance instDecidableRelTriangularLatticeGraphAdj :
    DecidableRel triangularLatticeGraph.Adj :=
  fun p q ↦ inferInstanceAs (Decidable (triangularDist p q = 1))

/-- Non-vacuity witness: the diagonal unit step $(0, 0) \sim (1, 1)$ is an edge of
`SimpleGraph.triangularLatticeGraph`. -/
lemma triangularLatticeGraph_adj_zero_one_one :
    triangularLatticeGraph.Adj (0, 0) (1, 1) := by decide

/-- Non-tautology witness: the anti-diagonal displacement $(0, 0)$ to $(1, -1)$ has hexagonal
distance $2$ and is not an edge of `SimpleGraph.triangularLatticeGraph`. -/
lemma not_triangularLatticeGraph_adj_zero_one_neg_one :
    ¬ triangularLatticeGraph.Adj (0, 0) (1, -1) := by decide

/-- Explicit $6$-element `Finset` of unit-step neighbors of $p = (x, y)$ in
`SimpleGraph.triangularLatticeGraph`. -/
def triangularNeighbors (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1),
   (p.1 + 1, p.2 + 1), (p.1 - 1, p.2 - 1)}

/-- Definitional unfolding of `SimpleGraph.triangularNeighbors`. -/
lemma triangularNeighbors_def (p : ℤ × ℤ) :
    triangularNeighbors p =
      {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1),
       (p.1 + 1, p.2 + 1), (p.1 - 1, p.2 - 1)} := rfl

/-- A lattice point $q$ belongs to `SimpleGraph.triangularNeighbors` $p$ if and only if $p$ and
$q$ are adjacent in `SimpleGraph.triangularLatticeGraph`. -/
@[simp, grind =]
lemma mem_triangularNeighbors {p q : ℤ × ℤ} :
    q ∈ triangularNeighbors p ↔ triangularLatticeGraph.Adj p q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp only [triangularNeighbors_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    triangularLatticeGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
  omega

/-- Every lattice point $p \in \mathbb{Z} \times \mathbb{Z}$ has $6$ neighbors in
`SimpleGraph.triangularNeighbors`. -/
@[simp, grind =]
lemma card_triangularNeighbors (p : ℤ × ℤ) :
    (triangularNeighbors p).card = 6 := by
  rcases p with ⟨x, y⟩
  rw [triangularNeighbors_def]
  repeat rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rfl

/-- Every vertex in `SimpleGraph.triangularLatticeGraph` has a finite $6$-element neighbor set
enumerated by `SimpleGraph.triangularNeighbors`. -/
instance instFintypeTriangularLatticeGraphNeighborSet (p : ℤ × ℤ) :
    Fintype (triangularLatticeGraph.neighborSet p) :=
  Fintype.ofFinset (triangularNeighbors p) fun _ ↦ mem_triangularNeighbors

/-- The `neighborFinset` of $p$ in `SimpleGraph.triangularLatticeGraph` equals
`SimpleGraph.triangularNeighbors` $p$. -/
@[simp]
lemma triangularLatticeGraph_neighborFinset (p : ℤ × ℤ) :
    triangularLatticeGraph.neighborFinset p = triangularNeighbors p := by
  ext q
  simp only [mem_neighborFinset, mem_triangularNeighbors]

/-- Every vertex in $\mathbb{Z} \times \mathbb{Z}$ has degree $6$ in
`SimpleGraph.triangularLatticeGraph`. -/
@[simp]
theorem triangularLatticeGraph_degree (p : ℤ × ℤ) :
    triangularLatticeGraph.degree p = 6 := by
  rw [← card_neighborFinset_eq_degree, triangularLatticeGraph_neighborFinset,
    card_triangularNeighbors]

/-- The planar triangular lattice graph `SimpleGraph.triangularLatticeGraph` is regular of degree
$6$. -/
theorem isRegularOfDegree_triangularLatticeGraph :
    triangularLatticeGraph.IsRegularOfDegree 6 :=
  triangularLatticeGraph_degree

/-- In `SimpleGraph.triangularLatticeGraph`, the number of rooted walks of length $n$ starting at
any vertex $p \in \mathbb{Z} \times \mathbb{Z}$ is at most $6^n$. -/
theorem card_finsetRootedWalkLength_triangularLatticeGraph_le (n : ℕ) (p : ℤ × ℤ) :
    (triangularLatticeGraph.finsetRootedWalkLength n p).card ≤ 6 ^ n :=
  card_finsetRootedWalkLength_le triangularLatticeGraph (fun v ↦ by simp) n p

/-- Translation by $t \in \mathbb{Z} \times \mathbb{Z}$ as a graph automorphism of
`SimpleGraph.triangularLatticeGraph`. -/
def triangularTranslateIso (t : ℤ × ℤ) :
    triangularLatticeGraph ≃g triangularLatticeGraph where
  toFun p := p + t
  invFun p := p - t
  left_inv p := add_sub_cancel_right p t
  right_inv p := sub_add_cancel p t
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, triangularLatticeGraph_adj, triangularDist_add_right, implies_true]

/-- Definitional unfolding of the underlying map of `SimpleGraph.triangularTranslateIso`. -/
lemma triangularTranslateIso_def (t : ℤ × ℤ) :
    (triangularTranslateIso t : ℤ × ℤ → ℤ × ℤ) = fun p ↦ p + t := rfl

/-- Forward action of `SimpleGraph.triangularTranslateIso`: translation $p \mapsto p + t$. -/
@[simp, grind =]
lemma triangularTranslateIso_apply (t p : ℤ × ℤ) :
    triangularTranslateIso t p = p + t := rfl

/-- Inverse action of `SimpleGraph.triangularTranslateIso`: subtraction $p \mapsto p - t$. -/
@[simp, grind =]
lemma triangularTranslateIso_symm_apply (t p : ℤ × ℤ) :
    (triangularTranslateIso t).symm p = p - t := rfl

/-- Translation by $0$ is the identity automorphism of `SimpleGraph.triangularLatticeGraph`. -/
lemma triangularTranslateIso_zero :
    triangularTranslateIso 0 = Iso.refl := by
  ext p <;> simp

/-- Composing translations by $s$ and $t$ yields translation by $s + t$. -/
lemma triangularTranslateIso_add (s t : ℤ × ℤ) :
    (triangularTranslateIso s).trans (triangularTranslateIso t) =
      triangularTranslateIso (s + t) := by
  ext p <;> simp [add_assoc]

/-- The inverse of translation by $t$ is translation by $-t$. -/
lemma triangularTranslateIso_symm (t : ℤ × ℤ) :
    (triangularTranslateIso t).symm = triangularTranslateIso (-t) := by
  ext p <;> simp [sub_eq_add_neg]

/-- Central inversion $p \mapsto -p$ as a graph automorphism of
`SimpleGraph.triangularLatticeGraph`. -/
def triangularNegIso : triangularLatticeGraph ≃g triangularLatticeGraph where
  toEquiv := Equiv.neg (ℤ × ℤ)
  map_rel_iff' := by
    simp only [Equiv.neg_apply, triangularLatticeGraph_adj, triangularDist_neg, implies_true]

/-- Definitional unfolding of the underlying map of `SimpleGraph.triangularNegIso`. -/
lemma triangularNegIso_def :
    (triangularNegIso : ℤ × ℤ → ℤ × ℤ) = fun p ↦ -p := rfl

/-- Forward action of `SimpleGraph.triangularNegIso`: central inversion $p \mapsto -p$. -/
@[simp, grind =]
lemma triangularNegIso_apply (p : ℤ × ℤ) :
    triangularNegIso p = -p := rfl

/-- Inverse action of `SimpleGraph.triangularNegIso`: central inversion $p \mapsto -p$. -/
@[simp, grind =]
lemma triangularNegIso_symm_apply (p : ℤ × ℤ) :
    triangularNegIso.symm p = -p := rfl

/-- Central inversion `SimpleGraph.triangularNegIso` is self-inverse. -/
lemma triangularNegIso_symm :
    triangularNegIso.symm = triangularNegIso := by
  ext p <;> rfl

/-- Composing `SimpleGraph.triangularNegIso` with itself yields the identity automorphism. -/
lemma triangularNegIso_trans_self :
    triangularNegIso.trans triangularNegIso = Iso.refl := by
  ext p <;> simp

/-- Coordinate reflection $(x, y) \mapsto (y, x)$ across the main diagonal as a graph automorphism
of `SimpleGraph.triangularLatticeGraph`. -/
def triangularSwapIso : triangularLatticeGraph ≃g triangularLatticeGraph where
  toEquiv := Equiv.prodComm ℤ ℤ
  map_rel_iff' := by
    simp only [Equiv.prodComm_apply, triangularLatticeGraph_adj, triangularDist_swap, implies_true]

/-- Definitional unfolding of the underlying map of `SimpleGraph.triangularSwapIso`. -/
lemma triangularSwapIso_def :
    (triangularSwapIso : ℤ × ℤ → ℤ × ℤ) = Prod.swap := rfl

/-- Forward action of `SimpleGraph.triangularSwapIso`: coordinate swap
$p \mapsto p.\mathrm{swap}$. -/
@[simp, grind =]
lemma triangularSwapIso_apply (p : ℤ × ℤ) :
    triangularSwapIso p = p.swap := rfl

/-- Inverse action of `SimpleGraph.triangularSwapIso`: coordinate swap
$p \mapsto p.\mathrm{swap}$. -/
@[simp, grind =]
lemma triangularSwapIso_symm_apply (p : ℤ × ℤ) :
    triangularSwapIso.symm p = p.swap := rfl

/-- Coordinate swap `SimpleGraph.triangularSwapIso` is self-inverse. -/
lemma triangularSwapIso_symm :
    triangularSwapIso.symm = triangularSwapIso := by
  ext p <;> rfl

/-- Composing `SimpleGraph.triangularSwapIso` with itself yields the identity automorphism. -/
lemma triangularSwapIso_trans_self :
    triangularSwapIso.trans triangularSwapIso = Iso.refl := by
  ext p <;> simp

end SimpleGraph

end TriangularLatticeGraphAndAutomorphisms

section TriangularLatticeMetricAndSphereCrossing

open Combinatorics.Grid

namespace SimpleGraph

/-- Under adjacency in `SimpleGraph.triangularLatticeGraph`, the hexagonal distance from any center
$c \in \mathbb{Z} \times \mathbb{Z}$ changes by at most $1$. -/
theorem triangularDist_le_add_one_of_adj (c : ℤ × ℤ) {p q : ℤ × ℤ}
    (hadj : triangularLatticeGraph.Adj p q) :
    triangularDist c p ≤ triangularDist c q + 1 := by
  have hqp : triangularDist q p = 1 := by
    rw [triangularDist_comm]; exact hadj
  exact (triangularDist_triangle c q p).trans (by rw [hqp])

/-- Every walk from $p$ to $q$ in `SimpleGraph.triangularLatticeGraph` has length at least
`Combinatorics.Grid.triangularDist` $p\;q$. -/
lemma triangularDist_le_walk_length {p q : ℤ × ℤ} (w : triangularLatticeGraph.Walk p q) :
    triangularDist p q ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj rest ih =>
    rw [Walk.length_cons]
    calc
      triangularDist a c ≤ triangularDist a b + triangularDist b c :=
        triangularDist_triangle a b c
      _ = 1 + triangularDist b c := by rw [hadj]
      _ ≤ 1 + rest.length := Nat.add_le_add_left ih 1
      _ = rest.length + 1 := Nat.add_comm 1 rest.length

private lemma exists_step_triangularNorm_pred {d : ℤ × ℤ} {n : ℕ}
    (hd : triangularNorm d = n + 1) :
    ∃ u : ℤ × ℤ, triangularNorm u = 1 ∧ triangularNorm (d - u) = n := by
  rcases d with ⟨x, y⟩
  simp only [triangularNorm_mk] at hd
  by_cases hpos : 0 < x ∧ 0 < y
  · refine ⟨(1, 1), by decide, ?_⟩
    simp only [Prod.mk_sub_mk, triangularNorm_mk]; omega
  · by_cases hneg : x < 0 ∧ y < 0
    · refine ⟨(-1, -1), by decide, ?_⟩
      simp only [Prod.mk_sub_mk, triangularNorm_mk]; omega
    · by_cases hx0 : y.natAbs ≤ x.natAbs ∧ x ≠ 0
      · by_cases hxp : 0 < x
        · refine ⟨(1, 0), by decide, ?_⟩
          simp only [Prod.mk_sub_mk, triangularNorm_mk]; omega
        · refine ⟨(-1, 0), by decide, ?_⟩
          simp only [Prod.mk_sub_mk, triangularNorm_mk]; omega
      · by_cases hyp : 0 < y
        · refine ⟨(0, 1), by decide, ?_⟩
          simp only [Prod.mk_sub_mk, triangularNorm_mk]; omega
        · refine ⟨(0, -1), by decide, ?_⟩
          simp only [Prod.mk_sub_mk, triangularNorm_mk]; omega

/-- Between any two lattice points $p, q \in \mathbb{Z} \times \mathbb{Z}$, there exists a walk in
`SimpleGraph.triangularLatticeGraph` of length equal to `Combinatorics.Grid.triangularDist`
$p\;q$. -/
lemma exists_walk_length_eq_triangularDist (p q : ℤ × ℤ) :
    ∃ w : triangularLatticeGraph.Walk p q, w.length = triangularDist p q := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, triangularDist p q = n := ⟨triangularDist p q, rfl⟩
  induction n generalizing p with
  | zero =>
    have hpq : p = q := triangularDist_eq_zero_iff.mp hn
    subst hpq
    exact ⟨Walk.nil, by simp⟩
  | succ n ih =>
    have hnorm : triangularNorm (q - p) = n + 1 := by
      rw [← triangularDist_def, triangularDist_comm, hn]
    obtain ⟨u, hu1, hrem⟩ := exists_step_triangularNorm_pred hnorm
    let p' : ℤ × ℤ := p + u
    have hadj : triangularLatticeGraph.Adj p p' := by
      have hsub : p - p' = -u := sub_add_cancel_left p u
      rw [triangularLatticeGraph_adj, triangularDist_def, hsub, triangularNorm_neg]
      exact hu1
    have hdist' : triangularDist p' q = n := by
      have hsub : q - p' = (q - p) - u := sub_add_eq_sub_sub q p u
      rw [triangularDist_comm, triangularDist_def, hsub]
      exact hrem
    obtain ⟨rest, hrest⟩ := ih p' hdist'
    exact ⟨Walk.cons hadj rest, by rw [Walk.length_cons, hrest, hdist', hn]⟩

/-- The planar triangular lattice graph `SimpleGraph.triangularLatticeGraph` is connected. -/
theorem connected_triangularLatticeGraph : triangularLatticeGraph.Connected where
  preconnected p q := let ⟨w, _⟩ := exists_walk_length_eq_triangularDist p q; ⟨w⟩
  nonempty := ⟨0⟩

/-- Graph distance on `SimpleGraph.triangularLatticeGraph` coincides with
`Combinatorics.Grid.triangularDist` for all $p, q \in \mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =]
theorem triangularLatticeGraph_dist_eq_triangularDist (p q : ℤ × ℤ) :
    triangularLatticeGraph.dist p q = triangularDist p q := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_length_eq_triangularDist p q
    exact (triangularLatticeGraph.dist_le w).trans hw.le
  · obtain ⟨w, hw⟩ := connected_triangularLatticeGraph.exists_walk_length_eq_dist p q
    exact (triangularDist_le_walk_length w).trans hw.le

/-- Any walk $w$ in `SimpleGraph.triangularLatticeGraph` starting inside $B^{\mathrm{tri}}_r(c)$ and
ending outside $B^{\mathrm{tri}}_r(c)$ traverses an edge $s(a, b) \in w.\mathrm{edges}$ from
$a \in S^{\mathrm{tri}}_r(c)$ to $b \in S^{\mathrm{tri}}_{r+1}(c)$. -/
theorem exists_mem_triangularSphere_adj_of_walk {c u v : ℤ × ℤ} {r : ℕ}
    (w : triangularLatticeGraph.Walk u v)
    (hu : u ∈ triangularBall c r) (hv : v ∉ triangularBall c r) :
    ∃ a b : ℤ × ℤ, s(a, b) ∈ w.edges ∧ a ∈ w.support ∧ b ∈ w.support ∧
      triangularLatticeGraph.Adj a b ∧ a ∈ triangularSphere c r ∧
      b ∈ triangularSphere c (r + 1) := by
  rw [mem_triangularBall] at hu hv
  have hstep : ∀ ⦃x y : ℤ × ℤ⦄, triangularLatticeGraph.Adj x y →
      triangularDist c y ≤ triangularDist c x + 1 :=
    fun _ _ hadj ↦ triangularDist_le_add_one_of_adj c hadj.symm
  obtain ⟨a, b, he, ha, hb, hab, hfa, hfb⟩ :=
    Walk.exists_dart_of_step_le_one hstep w hu (by omega)
  exact ⟨a, b, he, ha, hb, hab, mem_triangularSphere.mpr hfa, mem_triangularSphere.mpr hfb⟩

/-- Non-vacuity witness for sphere crossing: for every center $c \in \mathbb{Z} \times \mathbb{Z}$
and radius $r \in \mathbb{N}$, there exists a vertex $v \notin B^{\mathrm{tri}}_r(c)$ joined to
$c \in B^{\mathrm{tri}}_r(c)$ by a walk in `SimpleGraph.triangularLatticeGraph`. -/
lemma exists_walk_mem_notMem_triangularBall (c : ℤ × ℤ) (r : ℕ) :
    ∃ (v : ℤ × ℤ) (w : triangularLatticeGraph.Walk c v),
      w.length = r + 1 ∧ c ∈ triangularBall c r ∧ v ∉ triangularBall c r := by
  let v : ℤ × ℤ := c + (((r + 1 : ℕ) : ℤ), 0)
  have hv_dist : triangularDist c v = r + 1 := by
    rw [triangularDist_def, sub_add_cancel_left, triangularNorm_neg, triangularNorm_mk]
    omega
  obtain ⟨w, hw⟩ := exists_walk_length_eq_triangularDist c v
  refine ⟨v, w, hw.trans hv_dist, self_mem_triangularBall c r, ?_⟩
  rw [mem_triangularBall, hv_dist]
  omega

end SimpleGraph

end TriangularLatticeMetricAndSphereCrossing
