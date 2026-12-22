module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Planar Lattice Polyominoes and Projection Perimeter Bounds

This module develops the combinatorial and geometric foundation of planar lattice polyominoes
($n$-ominoes) on $\mathbb{Z} \times \mathbb{Z}$, including induced contact graphs, the
perimeter–contact handshaking identity, extreme corner cells of degree at most $2$, and universal
coordinate-projection bounds on perimeter and internal contacts.

## Main declarations
- `Combinatorics.Grid.gridGraphZ2`, `Combinatorics.Grid.gridNeighbors`,
  `Combinatorics.Grid.gridTranslateIso`, `Combinatorics.Grid.gridReflectXIso`,
  `Combinatorics.Grid.gridReflectYIso`, `Combinatorics.Grid.gridSwapIso`,
  `Combinatorics.Grid.gridRotate90Iso`: the planar square grid graph on
  $\mathbb{Z} \times \mathbb{Z}$ with unit $\ell_1$-step adjacency, explicit $4$-element
  neighborhoods, $4$-regularity, and lattice automorphisms.
- `Combinatorics.Grid.polyominoGraph`, `Combinatorics.Grid.IsPolyomino`,
  `Combinatorics.Grid.IsNOmino`, `Combinatorics.Grid.polyominoGraphMapIso`: induced grid graphs on
  finite cell configurations, connected polyominoes, $n$-ominoes, and automorphism transport.
- `Combinatorics.Grid.internalEdges`, `Combinatorics.Grid.exposedBoundary`,
  `Combinatorics.Grid.polyominoPerimeter`,
  `Combinatorics.Grid.two_mul_internalEdges_add_polyominoPerimeter`,
  `Combinatorics.Grid.internalEdges_insert`: internal shared-side contacts, exposed boundary sides,
  perimeter, handshaking identity $2 e(P) + \mathrm{perim}(P) = 4 |P|$, and cell insertion.
- `Combinatorics.Grid.exists_mem_degree_le_two`,
  `Combinatorics.Grid.polyominoGraph_minDegree_le_two`: extreme corner cell of degree at most $2$.
- `Combinatorics.Grid.projX`, `Combinatorics.Grid.projY`, `Combinatorics.Grid.horizBoundary`,
  `Combinatorics.Grid.vertBoundary`, `Combinatorics.Grid.two_mul_card_proj_le_polyominoPerimeter`,
  `Combinatorics.Grid.two_mul_ceil_two_mul_sqrt_le_polyominoPerimeter`,
  `Combinatorics.Grid.internalEdges_le_floor`,
  `Combinatorics.Grid.two_mul_sub_two_mul_sqrt_nonneg`,
  `Combinatorics.Grid.natCast_floor_two_mul_sub_two_mul_sqrt`,
  `Combinatorics.Grid.floor_two_mul_sub_two_mul_sqrt_add_ceil`: coordinate projections, perimeter
  lower bounds, internal-contact upper bound, and floor-ceiling duality.

## References

* Mike Warburton, *Ulam-Warburton Automaton - Counting Cells with Quadratics*, arXiv:1901.10565
  (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Grid

section GridGraphZ2

/-- The planar unit-step square grid graph on $\mathbb{Z} \times \mathbb{Z}$, where two lattice
cells $(x_1, y_1)$ and $(x_2, y_2)$ are adjacent if and only if
$|x_1 - x_2| + |y_1 - y_2| = 1$. -/
def gridGraphZ2 : SimpleGraph (ℤ × ℤ) where
  Adj u v := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Definitional unfolding of `Combinatorics.Grid.gridGraphZ2`. -/
lemma gridGraphZ2_def :
    gridGraphZ2 =
      { Adj := fun u v ↦ (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1
        symm := ⟨fun _ _ h ↦ by omega⟩
        loopless := ⟨fun _ h ↦ by simp at h⟩ } := rfl

/-- Adjacency in `Combinatorics.Grid.gridGraphZ2` is unit $\ell_1$ distance. -/
@[simp, grind =] lemma gridGraphZ2_adj {u v : ℤ × ℤ} :
    gridGraphZ2.Adj u v ↔ (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1 := Iff.rfl

/-- Coordinate characterization of adjacency in `Combinatorics.Grid.gridGraphZ2`: two lattice
points are adjacent if and only if they share a coordinate and differ by $\pm 1$ in the other. -/
lemma gridGraphZ2_adj_iff {u v : ℤ × ℤ} :
    gridGraphZ2.Adj u v ↔
      (u.1 = v.1 ∧ (u.2 = v.2 + 1 ∨ u.2 = v.2 - 1)) ∨
        (u.2 = v.2 ∧ (u.1 = v.1 + 1 ∨ u.1 = v.1 - 1)) := by
  rw [gridGraphZ2_adj]; omega

/-- Stepping $+1$ in the first coordinate produces an adjacent vertex in
`Combinatorics.Grid.gridGraphZ2`. -/
lemma gridGraphZ2_adj_add_one_fst (x y : ℤ) : gridGraphZ2.Adj (x, y) (x + 1, y) := by
  rw [gridGraphZ2_adj]; omega

/-- Stepping $-1$ in the first coordinate produces an adjacent vertex in
`Combinatorics.Grid.gridGraphZ2`. -/
lemma gridGraphZ2_adj_sub_one_fst (x y : ℤ) : gridGraphZ2.Adj (x, y) (x - 1, y) := by
  rw [gridGraphZ2_adj]; omega

/-- Stepping $-1$ in the second coordinate produces an adjacent vertex in
`Combinatorics.Grid.gridGraphZ2`. -/
lemma gridGraphZ2_adj_sub_one_snd (x y : ℤ) : gridGraphZ2.Adj (x, y) (x, y - 1) := by
  rw [gridGraphZ2_adj]; omega

/-- Adjacency in `Combinatorics.Grid.gridGraphZ2` is decidable. -/
instance instDecidableRelGridGraphZ2Adj : DecidableRel gridGraphZ2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1))

/-- The explicit four-element `Finset` of unit-step grid neighbors of $(x, y) \in \mathbb{Z}^2$:
$\{(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)\}$. -/
def gridNeighbors (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)}

/-- Definitional unfolding of `Combinatorics.Grid.gridNeighbors`. -/
lemma gridNeighbors_def (v : ℤ × ℤ) :
    gridNeighbors v = {(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)} := rfl

/-- Explicit four-neighbor membership characterization for `Combinatorics.Grid.gridNeighbors`. -/
lemma mem_gridNeighbors_iff {v w : ℤ × ℤ} :
    w ∈ gridNeighbors v ↔
      w = (v.1 + 1, v.2) ∨ w = (v.1 - 1, v.2) ∨ w = (v.1, v.2 + 1) ∨ w = (v.1, v.2 - 1) := by
  simp only [gridNeighbors_def, Finset.mem_insert, Finset.mem_singleton]

/-- A lattice point $w$ belongs to `Combinatorics.Grid.gridNeighbors` $v$ if and only if $v$ and
$w$ are adjacent in `Combinatorics.Grid.gridGraphZ2`. -/
@[simp, grind =] lemma mem_gridNeighbors {v w : ℤ × ℤ} :
    w ∈ gridNeighbors v ↔ gridGraphZ2.Adj v w := by
  simp only [mem_gridNeighbors_iff, Prod.ext_iff, gridGraphZ2_adj_iff]
  omega

/-- Every lattice point $v \in \mathbb{Z} \times \mathbb{Z}$ has exactly $4$ neighbors in
`Combinatorics.Grid.gridNeighbors`. -/
@[simp, grind =] lemma card_gridNeighbors (v : ℤ × ℤ) : (gridNeighbors v).card = 4 := by
  rw [gridNeighbors_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega

/-- Every vertex in `Combinatorics.Grid.gridGraphZ2` has a finite neighbor set, canonically
enumerated by `Combinatorics.Grid.gridNeighbors`. -/
instance instFintypeGridGraphZ2NeighborSet (v : ℤ × ℤ) : Fintype (gridGraphZ2.neighborSet v) :=
  Fintype.ofFinset (gridNeighbors v) fun _ ↦ mem_gridNeighbors

/-- The `neighborFinset` of $v$ in `Combinatorics.Grid.gridGraphZ2` equals
`Combinatorics.Grid.gridNeighbors` $v$. -/
@[simp, grind =] lemma gridGraphZ2_neighborFinset (v : ℤ × ℤ) :
    gridGraphZ2.neighborFinset v = gridNeighbors v := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, mem_gridNeighbors]

/-- Every lattice point in $\mathbb{Z} \times \mathbb{Z}$ has degree $4$ in
`Combinatorics.Grid.gridGraphZ2`. -/
@[simp, grind =] lemma gridGraphZ2_degree (v : ℤ × ℤ) : gridGraphZ2.degree v = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, gridGraphZ2_neighborFinset, card_gridNeighbors]

/-- The planar square grid graph `Combinatorics.Grid.gridGraphZ2` is regular of degree $4$. -/
lemma isRegularOfDegree_gridGraphZ2 : gridGraphZ2.IsRegularOfDegree 4 :=
  gridGraphZ2_degree

/-- Translation by $t \in \mathbb{Z} \times \mathbb{Z}$ as a graph automorphism of
`Combinatorics.Grid.gridGraphZ2`. -/
def gridTranslateIso (t : ℤ × ℤ) : gridGraphZ2 ≃g gridGraphZ2 where
  toFun v := v + t
  invFun v := v - t
  left_inv v := add_sub_cancel_right v t
  right_inv v := sub_add_cancel v t
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, gridGraphZ2_adj, Prod.fst_add, Prod.snd_add]; omega


/-- Forward action of `Combinatorics.Grid.gridTranslateIso`: translation by $t$. -/
@[simp, grind =] lemma gridTranslateIso_apply (t v : ℤ × ℤ) : gridTranslateIso t v = v + t := rfl

/-- Inverse action of `Combinatorics.Grid.gridTranslateIso`: subtraction of $t$. -/
@[simp, grind =] lemma gridTranslateIso_symm_apply (t v : ℤ × ℤ) :
    (gridTranslateIso t).symm v = v - t := rfl

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ as a graph automorphism of
`Combinatorics.Grid.gridGraphZ2`. -/
def gridReflectXIso : gridGraphZ2 ≃g gridGraphZ2 where
  toFun v := (-v.1, v.2)
  invFun v := (-v.1, v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, gridGraphZ2_adj]; omega


/-- Forward action of `Combinatorics.Grid.gridReflectXIso`: horizontal reflection. -/
@[simp, grind =] lemma gridReflectXIso_apply (v : ℤ × ℤ) : gridReflectXIso v = (-v.1, v.2) := rfl

/-- Inverse action of `Combinatorics.Grid.gridReflectXIso`: horizontal reflection. -/
@[simp, grind =] lemma gridReflectXIso_symm_apply (v : ℤ × ℤ) :
    gridReflectXIso.symm v = (-v.1, v.2) := rfl

/-- Vertical reflection $(x, y) \mapsto (x, -y)$ as a graph automorphism of
`Combinatorics.Grid.gridGraphZ2`. -/
def gridReflectYIso : gridGraphZ2 ≃g gridGraphZ2 where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, gridGraphZ2_adj]; omega


/-- Forward action of `Combinatorics.Grid.gridReflectYIso`: vertical reflection. -/
@[simp, grind =] lemma gridReflectYIso_apply (v : ℤ × ℤ) : gridReflectYIso v = (v.1, -v.2) := rfl

/-- Inverse action of `Combinatorics.Grid.gridReflectYIso`: vertical reflection. -/
@[simp, grind =] lemma gridReflectYIso_symm_apply (v : ℤ × ℤ) :
    gridReflectYIso.symm v = (v.1, -v.2) := rfl

/-- Coordinate swap $(x, y) \mapsto (y, x)$ as a graph automorphism of
`Combinatorics.Grid.gridGraphZ2`. -/
def gridSwapIso : gridGraphZ2 ≃g gridGraphZ2 where
  toEquiv := Equiv.prodComm ℤ ℤ
  map_rel_iff' := by
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, gridGraphZ2_adj]; omega


/-- Forward action of `Combinatorics.Grid.gridSwapIso`: coordinate swap. -/
@[simp, grind =] lemma gridSwapIso_apply (v : ℤ × ℤ) : gridSwapIso v = v.swap := rfl

/-- Inverse action of `Combinatorics.Grid.gridSwapIso`: coordinate swap. -/
@[simp, grind =] lemma gridSwapIso_symm_apply (v : ℤ × ℤ) : gridSwapIso.symm v = v.swap := rfl

/-- Counterclockwise $90^\circ$ rotation $(x, y) \mapsto (-y, x)$ as a graph automorphism of
`Combinatorics.Grid.gridGraphZ2`. -/
def gridRotate90Iso : gridGraphZ2 ≃g gridGraphZ2 where
  toFun v := (-v.2, v.1)
  invFun v := (v.2, -v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, gridGraphZ2_adj]; omega


/-- Forward action of `Combinatorics.Grid.gridRotate90Iso`: counterclockwise $90^\circ$ rotation. -/
@[simp, grind =] lemma gridRotate90Iso_apply (v : ℤ × ℤ) : gridRotate90Iso v = (-v.2, v.1) := rfl

/-- Inverse action of `Combinatorics.Grid.gridRotate90Iso`: clockwise $90^\circ$ rotation. -/
@[simp, grind =] lemma gridRotate90Iso_symm_apply (v : ℤ × ℤ) :
    gridRotate90Iso.symm v = (v.2, -v.1) := rfl

end GridGraphZ2

section PolyominoPerimeter

/-- The induced grid graph $G(P)$ on a finite configuration $P \subseteq \mathbb{Z} \times
\mathbb{Z}$ of lattice cells, with two cells adjacent if and only if they share a unit side in
`Combinatorics.Grid.gridGraphZ2`. -/
def polyominoGraph (P : Finset (ℤ × ℤ)) : SimpleGraph P :=
  gridGraphZ2.induce (P : Set (ℤ × ℤ))

/-- Definitional unfolding of `Combinatorics.Grid.polyominoGraph`. -/
lemma polyominoGraph_def (P : Finset (ℤ × ℤ)) :
    polyominoGraph P = gridGraphZ2.induce (P : Set (ℤ × ℤ)) := rfl

/-- Two cells in `Combinatorics.Grid.polyominoGraph` $P$ are adjacent if and only if they are
adjacent in `Combinatorics.Grid.gridGraphZ2`. -/
@[simp, grind =] lemma polyominoGraph_adj {P : Finset (ℤ × ℤ)} {u v : P} :
    (polyominoGraph P).Adj u v ↔ gridGraphZ2.Adj u.val v.val := Iff.rfl

/-- Adjacency in `Combinatorics.Grid.polyominoGraph` is decidable. -/
instance instDecidableRelPolyominoGraphAdj (P : Finset (ℤ × ℤ)) :
    DecidableRel (polyominoGraph P).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (gridGraphZ2.Adj u.val v.val))

/-- A finite set of lattice cells $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is a *polyomino* if
it is nonempty and its induced grid graph `Combinatorics.Grid.polyominoGraph` is connected. -/
def IsPolyomino (P : Finset (ℤ × ℤ)) : Prop := P.Nonempty ∧ (polyominoGraph P).Connected

/-- Logical characterization of `Combinatorics.Grid.IsPolyomino`. -/
@[simp, grind =] lemma isPolyomino_iff {P : Finset (ℤ × ℤ)} :
    IsPolyomino P ↔ P.Nonempty ∧ (polyominoGraph P).Connected := Iff.rfl

/-- Every polyomino is a nonempty finite set of lattice cells. -/
lemma IsPolyomino.nonempty {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) : P.Nonempty := hP.1

/-- The induced grid graph of every polyomino is connected. -/
lemma IsPolyomino.connected {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) :
    (polyominoGraph P).Connected := hP.2

/-- A finite set of lattice cells $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is an *$n$-omino* if
it is a polyomino of cardinality $n$. -/
def IsNOmino (n : ℕ) (P : Finset (ℤ × ℤ)) : Prop := IsPolyomino P ∧ P.card = n

/-- Logical characterization of `Combinatorics.Grid.IsNOmino`. -/
@[simp, grind =] lemma isNOmino_iff {n : ℕ} {P : Finset (ℤ × ℤ)} :
    IsNOmino n P ↔ IsPolyomino P ∧ P.card = n := Iff.rfl

/-- Every $n$-omino is a polyomino. -/
lemma IsNOmino.isPolyomino {n : ℕ} {P : Finset (ℤ × ℤ)} (hP : IsNOmino n P) : IsPolyomino P :=
  hP.1

/-- Every $n$-omino has cardinality $n$. -/
lemma IsNOmino.card_eq {n : ℕ} {P : Finset (ℤ × ℤ)} (hP : IsNOmino n P) : P.card = n := hP.2

/-- Every $n$-omino has cardinality $n \ge 1$. -/
lemma IsNOmino.pos {n : ℕ} {P : Finset (ℤ × ℤ)} (hP : IsNOmino n P) : 1 ≤ n := by
  rw [← hP.card_eq]
  exact Finset.card_pos.mpr hP.isPolyomino.nonempty

/-- The number of internal shared unit sides (edges of `Combinatorics.Grid.polyominoGraph`) in a
finite cell configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def internalEdges (P : Finset (ℤ × ℤ)) : ℕ := (polyominoGraph P).edgeFinset.card

/-- Definitional unfolding of `Combinatorics.Grid.internalEdges`. -/
lemma internalEdges_def (P : Finset (ℤ × ℤ)) :
    internalEdges P = (polyominoGraph P).edgeFinset.card := rfl

/-- The `Finset` of directed exposed boundary sides $(u, w)$ of $P \subseteq \mathbb{Z} \times
\mathbb{Z}$, consisting of pairs with $u \in P$, $w \notin P$, and $u, w$ adjacent in
`Combinatorics.Grid.gridGraphZ2`. -/
def exposedBoundary (P : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  P.biUnion fun u ↦ ((gridNeighbors u).filter (· ∉ P)).image fun w ↦ (u, w)

/-- Definitional unfolding of `Combinatorics.Grid.exposedBoundary`. -/
lemma exposedBoundary_def (P : Finset (ℤ × ℤ)) :
    exposedBoundary P =
      P.biUnion fun u ↦ ((gridNeighbors u).filter (· ∉ P)).image fun w ↦ (u, w) := rfl

/-- Membership characterization for `Combinatorics.Grid.exposedBoundary`: $(u, w)$ lies in the
exposed boundary of $P$ if and only if $u \in P$, $w \notin P$, and $u \sim w$ in
`Combinatorics.Grid.gridGraphZ2`. -/
@[simp, grind =] lemma mem_exposedBoundary {P : Finset (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ exposedBoundary P ↔ e.1 ∈ P ∧ e.2 ∉ P ∧ gridGraphZ2.Adj e.1 e.2 := by
  rcases e with ⟨u, w⟩
  simp only [exposedBoundary_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    mem_gridNeighbors, Prod.mk.injEq]
  exact ⟨fun ⟨_, hu', _, ⟨hw'1, hw'2⟩, rfl, rfl⟩ ↦ ⟨hu', hw'2, hw'1⟩,
    fun ⟨hu, hw, hadj⟩ ↦ ⟨u, hu, w, ⟨hadj, hw⟩, rfl, rfl⟩⟩

/-- The exposed boundary perimeter of a finite cell configuration $P \subseteq \mathbb{Z} \times
\mathbb{Z}$, defined as the cardinality of `Combinatorics.Grid.exposedBoundary`. -/
def polyominoPerimeter (P : Finset (ℤ × ℤ)) : ℕ := (exposedBoundary P).card

/-- Definitional unfolding of `Combinatorics.Grid.polyominoPerimeter`. -/
lemma polyominoPerimeter_def (P : Finset (ℤ × ℤ)) :
    polyominoPerimeter P = (exposedBoundary P).card := rfl

/-- The empty lattice configuration has zero internal shared sides. -/
@[simp, grind =] lemma internalEdges_empty : internalEdges ∅ = 0 := by
  simp only [internalEdges_def, SimpleGraph.edgeFinset_eq_empty.mpr (Subsingleton.elim _ _),
    Finset.card_empty]

/-- The empty lattice configuration has empty exposed boundary. -/
@[simp, grind =] lemma exposedBoundary_empty : exposedBoundary ∅ = ∅ := by
  simp [exposedBoundary_def]

/-- The empty lattice configuration has zero exposed boundary perimeter. -/
@[simp, grind =] lemma polyominoPerimeter_empty : polyominoPerimeter ∅ = 0 := by
  rw [polyominoPerimeter_def, exposedBoundary_empty, Finset.card_empty]

/-- Pushing the `neighborFinset` of $u \in P$ in `Combinatorics.Grid.polyominoGraph` $P$ into
$\mathbb{Z} \times \mathbb{Z}$ yields the grid neighbors of $u$ lying in $P$. -/
lemma map_subtype_neighborFinset_polyominoGraph (P : Finset (ℤ × ℤ)) (u : P) :
    ((polyominoGraph P).neighborFinset u).map (Function.Embedding.subtype (· ∈ P)) =
      (gridNeighbors u.val).filter (· ∈ P) := by
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, polyominoGraph_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter, mem_gridNeighbors]
  constructor
  · rintro ⟨w', hw', hadj, rfl⟩
    exact ⟨hadj, hw'⟩
  · rintro ⟨hadj, hw⟩
    exact ⟨w, hw, hadj, rfl⟩

/-- The degree of a cell $u \in P$ in `Combinatorics.Grid.polyominoGraph` equals the number of its
four grid neighbors lying in $P$. -/
lemma polyominoGraph_degree (P : Finset (ℤ × ℤ)) (u : P) :
    (polyominoGraph P).degree u = ((gridNeighbors u.val).filter (· ∈ P)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype (· ∈ P)),
    map_subtype_neighborFinset_polyominoGraph]

/-- Every cell in $P$ has degree at most $4$ in `Combinatorics.Grid.polyominoGraph`. -/
lemma polyominoGraph_degree_le_four (P : Finset (ℤ × ℤ)) (u : P) :
    (polyominoGraph P).degree u ≤ 4 := by
  rw [polyominoGraph_degree]
  exact (Finset.card_filter_le _ _).trans_eq (card_gridNeighbors u.val)

/-- Twice `Combinatorics.Grid.internalEdges` equals the sum over $u \in P$ of the number of grid
neighbors of $u$ lying in $P$. -/
lemma two_mul_internalEdges_eq_sum (P : Finset (ℤ × ℤ)) :
    2 * internalEdges P = ∑ u ∈ P, ((gridNeighbors u).filter (· ∈ P)).card := by
  rw [internalEdges_def, ← (polyominoGraph P).sum_degrees_eq_twice_card_edges]
  simp_rw [polyominoGraph_degree, Finset.univ_eq_attach]
  exact Finset.sum_attach P fun u ↦ ((gridNeighbors u).filter (· ∈ P)).card

/-- `Combinatorics.Grid.polyominoPerimeter` equals the sum over $u \in P$ of the number of grid
neighbors of $u$ lying outside $P$. -/
lemma polyominoPerimeter_eq_sum (P : Finset (ℤ × ℤ)) :
    polyominoPerimeter P = ∑ u ∈ P, ((gridNeighbors u).filter (· ∉ P)).card := by
  rw [polyominoPerimeter_def, exposedBoundary_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    simp only [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨_, _, rfl⟩
    rcases he₂ with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

/-- For every finite cell configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$, twice the
number of internal shared sides plus the exposed boundary perimeter equals $4 |P|$. -/
theorem two_mul_internalEdges_add_polyominoPerimeter (P : Finset (ℤ × ℤ)) :
    2 * internalEdges P + polyominoPerimeter P = 4 * P.card := by
  rw [two_mul_internalEdges_eq_sum, polyominoPerimeter_eq_sum, ← Finset.sum_add_distrib]
  have hcell : ∀ u ∈ P,
      ((gridNeighbors u).filter (· ∈ P)).card + ((gridNeighbors u).filter (· ∉ P)).card = 4 := by
    intro u _
    rw [Finset.card_filter_add_card_filter_not, card_gridNeighbors]
  rw [Finset.sum_congr rfl hcell, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Any automorphism $e$ of `Combinatorics.Grid.gridGraphZ2` induces a graph isomorphism between
`Combinatorics.Grid.polyominoGraph` on $P$ and on $e(P)$. -/
def polyominoGraphMapIso (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ)) :
    polyominoGraph P ≃g polyominoGraph (P.map e.toEquiv.toEmbedding) where
  toFun u := ⟨e u.val, Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
  invFun v := ⟨e.symm v.val, by
    rcases Finset.mem_map.mp v.property with ⟨u, hu, huv⟩
    have hu' : e u = v.val := huv
    simpa [← hu'] using hu⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, polyominoGraph_adj, e.map_rel_iff]

/-- Definitional unfolding of the underlying map of
`Combinatorics.Grid.polyominoGraphMapIso`. -/
lemma polyominoGraphMapIso_def (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ)) :
    (polyominoGraphMapIso e P : P → P.map e.toEquiv.toEmbedding) =
      fun u ↦ ⟨e u.val, Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩ := rfl

/-- Forward action of `Combinatorics.Grid.polyominoGraphMapIso` on lattice coordinates. -/
@[simp, grind =] lemma polyominoGraphMapIso_apply (e : gridGraphZ2 ≃g gridGraphZ2)
    (P : Finset (ℤ × ℤ)) (u : P) : (polyominoGraphMapIso e P u).val = e u.val := rfl

/-- Inverse action of `Combinatorics.Grid.polyominoGraphMapIso` on lattice coordinates. -/
@[simp, grind =] lemma polyominoGraphMapIso_symm_apply (e : gridGraphZ2 ≃g gridGraphZ2)
    (P : Finset (ℤ × ℤ)) (v : P.map e.toEquiv.toEmbedding) :
    ((polyominoGraphMapIso e P).symm v).val = e.symm v.val := rfl

/-- Automorphisms of `Combinatorics.Grid.gridGraphZ2` preserve `Combinatorics.Grid.IsPolyomino`. -/
lemma isPolyomino_map_iff (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ)) :
    IsPolyomino (P.map e.toEquiv.toEmbedding) ↔ IsPolyomino P := by
  simp only [isPolyomino_iff, Finset.map_nonempty, (polyominoGraphMapIso e P).connected_iff]

/-- Automorphisms of `Combinatorics.Grid.gridGraphZ2` preserve `Combinatorics.Grid.IsNOmino`. -/
lemma isNOmino_map_iff (e : gridGraphZ2 ≃g gridGraphZ2) (n : ℕ) (P : Finset (ℤ × ℤ)) :
    IsNOmino n (P.map e.toEquiv.toEmbedding) ↔ IsNOmino n P := by
  simp only [isNOmino_iff, isPolyomino_map_iff, Finset.card_map]

/-- Automorphisms of `Combinatorics.Grid.gridGraphZ2` preserve
`Combinatorics.Grid.internalEdges`. -/
lemma internalEdges_map (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ)) :
    internalEdges (P.map e.toEquiv.toEmbedding) = internalEdges P := by
  simp only [internalEdges_def, ← SimpleGraph.card_edgeSet]
  exact Fintype.card_congr (polyominoGraphMapIso e P).mapEdgeSet.symm

/-- Automorphisms of `Combinatorics.Grid.gridGraphZ2` preserve
`Combinatorics.Grid.polyominoPerimeter`. -/
lemma polyominoPerimeter_map (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ)) :
    polyominoPerimeter (P.map e.toEquiv.toEmbedding) = polyominoPerimeter P := by
  have h1 := two_mul_internalEdges_add_polyominoPerimeter (P.map e.toEquiv.toEmbedding)
  have h2 := two_mul_internalEdges_add_polyominoPerimeter P
  rw [internalEdges_map, Finset.card_map] at h1
  omega

/-- Adding a new lattice cell $v \notin P$ increases `Combinatorics.Grid.internalEdges` by the
number of grid neighbors of $v$ already in $P$. -/
lemma internalEdges_insert {P : Finset (ℤ × ℤ)} {v : ℤ × ℤ} (hv : v ∉ P) :
    internalEdges (insert v P) = internalEdges P + ((gridNeighbors v).filter (· ∈ P)).card := by
  have hsum := two_mul_internalEdges_eq_sum (insert v P)
  rw [Finset.sum_insert hv] at hsum
  have hv_self : (gridNeighbors v).filter (· ∈ insert v P) = (gridNeighbors v).filter (· ∈ P) := by
    refine Finset.filter_congr fun w hw ↦ ?_
    rw [Finset.mem_insert]
    have hvw : w ≠ v := fun h ↦ by
      rw [h, mem_gridNeighbors] at hw
      exact gridGraphZ2.loopless.irrefl v hw
    exact or_iff_right hvw
  have hu_step : ∀ u ∈ P, ((gridNeighbors u).filter (· ∈ insert v P)).card =
      ((gridNeighbors u).filter (· ∈ P)).card + if u ∈ gridNeighbors v then 1 else 0 := by
    intro u _
    by_cases huv : u ∈ gridNeighbors v
    · have hvu : v ∈ gridNeighbors u := by
        rw [mem_gridNeighbors] at huv ⊢
        exact huv.symm
      have hfilt : (gridNeighbors u).filter (· ∈ insert v P) =
          insert v ((gridNeighbors u).filter (· ∈ P)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hw, rfl | hwP⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hw, hwP⟩
        · rintro (rfl | ⟨hw, hwP⟩)
          · exact ⟨hvu, Or.inl rfl⟩
          · exact ⟨hw, Or.inr hwP⟩
      have hv_not : v ∉ (gridNeighbors u).filter (· ∈ P) := by
        simp only [Finset.mem_filter, not_and]
        exact fun _ ↦ hv
      simp only [huv, ↓reduceIte, hfilt, Finset.card_insert_of_notMem hv_not]
    · have hvu : v ∉ gridNeighbors u := by
        rw [mem_gridNeighbors] at huv ⊢
        exact fun h ↦ huv h.symm
      have hfilt : (gridNeighbors u).filter (· ∈ insert v P) =
          (gridNeighbors u).filter (· ∈ P) := by
        refine Finset.filter_congr fun w hw ↦ ?_
        rw [Finset.mem_insert]
        exact or_iff_right fun hwv ↦ hvu (hwv ▸ hw)
      simp only [huv, ↓reduceIte, hfilt, add_zero]
  have hcount : (∑ u ∈ P, if u ∈ gridNeighbors v then 1 else 0) =
      ((gridNeighbors v).filter (· ∈ P)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp only [Finset.mem_filter, and_comm]
  rw [hv_self, Finset.sum_congr rfl hu_step, Finset.sum_add_distrib, hcount,
    ← two_mul_internalEdges_eq_sum] at hsum
  omega

/-- Adjoining a cell $v$ adjacent to an existing cell $w \in P$ of a polyomino $P$ preserves
`Combinatorics.Grid.IsPolyomino`. -/
lemma IsPolyomino.insert_of_adj {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) {v w : ℤ × ℤ}
    (hw : w ∈ P) (hadj : gridGraphZ2.Adj v w) : IsPolyomino (insert v P) := by
  refine ⟨Finset.insert_nonempty v P, ?_⟩
  let incl : polyominoGraph P →g polyominoGraph (insert v P) :=
    { toFun := fun u ↦ ⟨u.val, Finset.mem_insert_of_mem u.property⟩
      map_rel' := fun h ↦ h }
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨w, Finset.mem_insert_of_mem hw⟩, fun u ↦ ?_⟩
  rcases Finset.mem_insert.mp u.property with hu | hu
  · have hadj' : (polyominoGraph (insert v P)).Adj ⟨w, Finset.mem_insert_of_mem hw⟩ u := by
      rw [polyominoGraph_adj, hu]
      exact hadj.symm
    exact hadj'.reachable
  · exact (hP.connected ⟨w, hw⟩ ⟨u.val, hu⟩).map incl

/-- Every singleton cell $\{v\} \subseteq \mathbb{Z} \times \mathbb{Z}$ is a polyomino. -/
lemma isPolyomino_singleton (v : ℤ × ℤ) : IsPolyomino {v} := by
  refine ⟨Finset.singleton_nonempty v, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, Finset.mem_singleton_self v⟩, fun u ↦ ?_⟩
  have hu : u = ⟨v, Finset.mem_singleton_self v⟩ := Subtype.ext (Finset.mem_singleton.mp u.property)
  rw [hu]

/-- Every singleton cell $\{v\} \subseteq \mathbb{Z} \times \mathbb{Z}$ is a $1$-omino. -/
lemma isNOmino_singleton (v : ℤ × ℤ) : IsNOmino 1 {v} :=
  ⟨isPolyomino_singleton v, Finset.card_singleton v⟩

/-- The empty configuration is not a polyomino. -/
lemma not_isPolyomino_empty : ¬ IsPolyomino ∅ := by simp [isPolyomino_iff]

/-- No finite cell configuration is a $0$-omino. -/
lemma not_isNOmino_zero (P : Finset (ℤ × ℤ)) : ¬ IsNOmino 0 P :=
  fun hP ↦ Finset.card_ne_zero_of_mem hP.isPolyomino.nonempty.choose_spec hP.card_eq

/-- Two non-adjacent cells $\{(0, 0), (2, 0)\}$ have cardinality $2$ without forming a polyomino. -/
lemma not_isPolyomino_disconnected_pair : ¬ IsPolyomino {(0, 0), (2, 0)} := by
  intro hP
  obtain ⟨p⟩ := hP.connected ⟨(0, 0), by simp⟩ ⟨(2, 0), by simp⟩
  generalize hu : (⟨(0, 0), by simp⟩ : ({(0, 0), (2, 0)} : Finset (ℤ × ℤ))) = u at p
  cases p with
  | nil =>
    have h02 : (0 : ℤ) = 2 := congrArg (fun z ↦ z.val.1) hu
    omega
  | @cons _ w _ hadj _ =>
    rw [← hu, polyominoGraph_adj, gridGraphZ2_adj] at hadj
    have hw : w.val = (0, 0) ∨ w.val = (2, 0) := by
      rcases Finset.mem_insert.mp w.property with hw1 | hw2
      · exact Or.inl hw1
      · exact Or.inr (Finset.mem_singleton.mp hw2)
    rcases hw with hw | hw <;> rw [hw] at hadj <;> simp at hadj

/-- Non-vacuity witness for `Combinatorics.Grid.IsPolyomino` on a nontrivial vertex set. -/
lemma exists_isPolyomino : ∃ (P : Finset (ℤ × ℤ)) (_ : Nontrivial P), IsPolyomino P :=
  ⟨{(0, 0), (1, 0)}, ⟨⟨(0, 0), by simp⟩, ⟨(1, 0), by simp⟩, by simp⟩,
    (isPolyomino_singleton (1, 0)).insert_of_adj (Finset.mem_singleton_self _) (by simp)⟩

/-- Nonempty non-tautology witness for `Combinatorics.Grid.IsPolyomino`. -/
lemma exists_not_isPolyomino : ∃ P : Finset (ℤ × ℤ), P.Nonempty ∧ ¬ IsPolyomino P :=
  ⟨{(0, 0), (2, 0)}, by simp, not_isPolyomino_disconnected_pair⟩

/-- Active-cardinality non-tautology witness for `Combinatorics.Grid.IsNOmino` at $n = 2$. -/
lemma exists_card_eq_two_not_isNOmino :
    ∃ P : Finset (ℤ × ℤ), P.card = 2 ∧ ¬ IsNOmino 2 P :=
  ⟨{(0, 0), (2, 0)}, by decide, fun h ↦ not_isPolyomino_disconnected_pair h.isPolyomino⟩

/-- For every $n \in \mathbb{N}$, there exists a finite cell set that is not an $n$-omino. -/
lemma exists_not_isNOmino (n : ℕ) : ∃ P : Finset (ℤ × ℤ), ¬ IsNOmino n P :=
  ⟨{(0, 0), (2, 0)}, fun h ↦ not_isPolyomino_disconnected_pair h.isPolyomino⟩

/-- **Corner Degree Lemma**: every nonempty finite lattice configuration $P \subseteq \mathbb{Z}
\times \mathbb{Z}$ contains an extreme cell $(x, y) \in P$ such that $(x + 1, y) \notin P$,
$(x, y + 1) \notin P$, and the degree of $(x, y)$ in `Combinatorics.Grid.polyominoGraph` is at
most $2$. -/
theorem exists_mem_degree_le_two {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) :
    ∃ x y : ℤ, ∃ hxy : (x, y) ∈ P,
      (x + 1, y) ∉ P ∧ (x, y + 1) ∉ P ∧ (polyominoGraph P).degree ⟨(x, y), hxy⟩ ≤ 2 := by
  let X := P.image Prod.fst
  have hX : X.Nonempty := hP.image Prod.fst
  let x := X.max' hX
  have hxX : x ∈ X := Finset.max'_mem X hX
  obtain ⟨u₀, hu₀P, hu₀x⟩ := Finset.mem_image.mp hxX
  let S := P.filter fun u ↦ u.1 = x
  have hS : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀P, hu₀x⟩⟩
  let Y := S.image Prod.snd
  have hY : Y.Nonempty := hS.image Prod.snd
  let y := Y.max' hY
  obtain ⟨u₁, hu₁S, hu₁y⟩ := Finset.mem_image.mp (Finset.max'_mem Y hY)
  obtain ⟨hu₁P, hu₁x⟩ := Finset.mem_filter.mp hu₁S
  have hxy : (x, y) ∈ P := by
    have hu₁_eq : u₁ = (x, y) := Prod.ext hu₁x hu₁y
    rwa [← hu₁_eq]
  have hx1 : (x + 1, y) ∉ P := fun hmem ↦ by
    have hle : x + 1 ≤ x := Finset.le_max' X (x + 1) (Finset.mem_image_of_mem Prod.fst hmem)
    omega
  have hy1 : (x, y + 1) ∉ P := fun hmem ↦ by
    have hmemS : (x, y + 1) ∈ S := Finset.mem_filter.mpr ⟨hmem, rfl⟩
    have hle : y + 1 ≤ y := Finset.le_max' Y (y + 1) (Finset.mem_image_of_mem Prod.snd hmemS)
    omega
  refine ⟨x, y, hxy, hx1, hy1, ?_⟩
  rw [polyominoGraph_degree]
  have hsub : (gridNeighbors (x, y)).filter (· ∈ P) ⊆ {(x - 1, y), (x, y - 1)} := by
    intro w hw
    obtain ⟨hwN, hwP⟩ := Finset.mem_filter.mp hw
    simp only [mem_gridNeighbors_iff, Finset.mem_insert, Finset.mem_singleton] at hwN ⊢
    rcases hwN with rfl | rfl | rfl | rfl
    · exact False.elim (hx1 hwP)
    · exact Or.inl rfl
    · exact False.elim (hy1 hwP)
    · exact Or.inr rfl
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- Every finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ has minimum
degree at most $2$ in `Combinatorics.Grid.polyominoGraph`. -/
lemma polyominoGraph_minDegree_le_two (P : Finset (ℤ × ℤ)) :
    (polyominoGraph P).minDegree ≤ 2 := by
  by_cases hP : P.Nonempty
  · obtain ⟨x, y, hxy, _, _, hdeg⟩ := exists_mem_degree_le_two hP
    exact ((polyominoGraph P).minDegree_le_degree ⟨(x, y), hxy⟩).trans hdeg
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    subst hP
    simp

end PolyominoPerimeter

section ProjectionPerimeterBound

/-- The horizontal ($x$-coordinate) projection $\pi_X(P) = \{x \in \mathbb{Z} \mid \exists y,\,
(x, y) \in P\}$ of a finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def projX (P : Finset (ℤ × ℤ)) : Finset ℤ := P.image Prod.fst

/-- Definitional unfolding of `Combinatorics.Grid.projX`. -/
lemma projX_def (P : Finset (ℤ × ℤ)) : projX P = P.image Prod.fst := rfl

/-- The vertical ($y$-coordinate) projection $\pi_Y(P) = \{y \in \mathbb{Z} \mid \exists x,\,
(x, y) \in P\}$ of a finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def projY (P : Finset (ℤ × ℤ)) : Finset ℤ := P.image Prod.snd

/-- Definitional unfolding of `Combinatorics.Grid.projY`. -/
lemma projY_def (P : Finset (ℤ × ℤ)) : projY P = P.image Prod.snd := rfl

/-- Membership characterization for the horizontal projection `Combinatorics.Grid.projX`. -/
@[simp, grind =] lemma mem_projX {P : Finset (ℤ × ℤ)} {x : ℤ} :
    x ∈ projX P ↔ ∃ y : ℤ, (x, y) ∈ P := by
  simp only [projX_def, Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right]

/-- Membership characterization for the vertical projection `Combinatorics.Grid.projY`. -/
@[simp, grind =] lemma mem_projY {P : Finset (ℤ × ℤ)} {y : ℤ} :
    y ∈ projY P ↔ ∃ x : ℤ, (x, y) ∈ P := by
  simp only [projY_def, Finset.mem_image, Prod.exists, exists_eq_right]

/-- Every finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is contained in
the Cartesian product $\pi_X(P) \times \pi_Y(P)$ of its coordinate projections. -/
lemma subset_projX_product_projY (P : Finset (ℤ × ℤ)) :
    P ⊆ projX P ×ˢ projY P := by
  intro u hu
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hu,
    Finset.mem_image_of_mem Prod.snd hu⟩

/-- Every finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is contained in
$\pi_X(P) \times \pi_Y(P)$, so $|P| \le |\pi_X(P)| \cdot |\pi_Y(P)|$. -/
lemma card_le_card_projX_mul_card_projY (P : Finset (ℤ × ℤ)) :
    P.card ≤ (projX P).card * (projY P).card :=
  (Finset.card_le_card (subset_projX_product_projY P)).trans_eq (Finset.card_product _ _)

/-- Exposed boundary steps of $P$ along horizontal grid rows ($y_1 = y_2$, i.e. left and right
exposed cell sides). -/
def horizBoundary (P : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (exposedBoundary P).filter fun e ↦ e.1.2 = e.2.2

/-- Definitional unfolding of `Combinatorics.Grid.horizBoundary`. -/
lemma horizBoundary_def (P : Finset (ℤ × ℤ)) :
    horizBoundary P = (exposedBoundary P).filter fun e ↦ e.1.2 = e.2.2 := rfl

/-- Exposed boundary steps of $P$ along vertical grid columns ($x_1 = x_2$, i.e. bottom and top
exposed cell sides). -/
def vertBoundary (P : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (exposedBoundary P).filter fun e ↦ e.1.1 = e.2.1

/-- Definitional unfolding of `Combinatorics.Grid.vertBoundary`. -/
lemma vertBoundary_def (P : Finset (ℤ × ℤ)) :
    vertBoundary P = (exposedBoundary P).filter fun e ↦ e.1.1 = e.2.1 := rfl

/-- The exposed boundary perimeter of $P$ splits as the sum of horizontal and vertical boundary
cardinalities. -/
lemma polyominoPerimeter_eq_horizBoundary_add_vertBoundary (P : Finset (ℤ × ℤ)) :
    polyominoPerimeter P = (horizBoundary P).card + (vertBoundary P).card := by
  have hvert : vertBoundary P = (exposedBoundary P).filter fun e ↦ ¬ e.1.2 = e.2.2 := by
    rw [vertBoundary_def]
    refine Finset.filter_congr fun e he ↦ ?_
    have hadj := (mem_exposedBoundary.mp he).2.2
    rw [gridGraphZ2_adj_iff] at hadj
    omega
  rw [polyominoPerimeter_def, horizBoundary_def, hvert, Finset.card_filter_add_card_filter_not]

/-- Each nonempty row $y \in \pi_Y(P)$ contributes at least two exposed horizontal boundary steps
(at the minimum and maximum $x$-coordinates in row $y$), so $2 |\pi_Y(P)| \le |\partial_H P|$. -/
lemma two_mul_card_projY_le_card_horizBoundary (P : Finset (ℤ × ℤ)) :
    2 * (projY P).card ≤ (horizBoundary P).card := by
  have hfib : horizBoundary P =
      (projY P).biUnion fun y ↦ (horizBoundary P).filter fun e ↦ e.1.2 = y := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro he
      have huP : e.1 ∈ P :=
        (mem_exposedBoundary.mp (Finset.mem_filter.mp (horizBoundary_def P ▸ he)).1).1
      exact ⟨e.1.2, Finset.mem_image_of_mem Prod.snd huP, he, rfl⟩
    · rintro ⟨_, _, he, _⟩
      exact he
  have hdisj : ((projY P : Set ℤ)).PairwiseDisjoint
      fun y ↦ (horizBoundary P).filter fun e ↦ e.1.2 = y := by
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
  rw [hfib, Finset.card_biUnion hdisj]
  have hrow : ∀ y ∈ projY P, 2 ≤ ((horizBoundary P).filter fun e ↦ e.1.2 = y).card := by
    intro y hy
    obtain ⟨x₀, hx₀⟩ := mem_projY.mp hy
    let S := (P.filter fun u ↦ u.2 = y).image Prod.fst
    have hS : S.Nonempty := ⟨x₀, Finset.mem_image.mpr ⟨(x₀, y),
      Finset.mem_filter.mpr ⟨hx₀, rfl⟩, rfl⟩⟩
    let xmin := S.min' hS
    let xmax := S.max' hS
    have hxmin_mem : (xmin, y) ∈ P := by
      obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
      obtain ⟨huP, huy⟩ := Finset.mem_filter.mp hu
      have hueq : u = (xmin, y) := Prod.ext hux huy
      rwa [← hueq]
    have hxmax_mem : (xmax, y) ∈ P := by
      obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
      obtain ⟨huP, huy⟩ := Finset.mem_filter.mp hu
      have hueq : u = (xmax, y) := Prod.ext hux huy
      rwa [← hueq]
    have hxmin_out : (xmin - 1, y) ∉ P := fun hm ↦ by
      have hle : xmin ≤ xmin - 1 := Finset.min'_le S (xmin - 1)
        (Finset.mem_image.mpr ⟨(xmin - 1, y), Finset.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩)
      omega
    have hxmax_out : (xmax + 1, y) ∉ P := fun hm ↦ by
      have hle : xmax + 1 ≤ xmax := Finset.le_max' S (xmax + 1)
        (Finset.mem_image.mpr ⟨(xmax + 1, y), Finset.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩)
      omega
    let eL : (ℤ × ℤ) × (ℤ × ℤ) := ((xmin, y), (xmin - 1, y))
    let eR : (ℤ × ℤ) × (ℤ × ℤ) := ((xmax, y), (xmax + 1, y))
    have heL : eL ∈ (horizBoundary P).filter fun e ↦ e.1.2 = y := by
      rw [horizBoundary_def]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_exposedBoundary.mpr ?_, rfl⟩, rfl⟩
      exact ⟨hxmin_mem, hxmin_out, gridGraphZ2_adj_sub_one_fst xmin y⟩
    have heR : eR ∈ (horizBoundary P).filter fun e ↦ e.1.2 = y := by
      rw [horizBoundary_def]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_exposedBoundary.mpr ?_, rfl⟩, rfl⟩
      exact ⟨hxmax_mem, hxmax_out, gridGraphZ2_adj_add_one_fst xmax y⟩
    have hne : eL ≠ eR := by
      have hle : xmin ≤ xmax := Finset.min'_le S xmax (Finset.max'_mem S hS)
      intro h
      have h2 : xmin - 1 = xmax + 1 := congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) ↦ z.2.1) h
      omega
    have hsub : ({eL, eR} : Finset ((ℤ × ℤ) × (ℤ × ℤ))) ⊆
        (horizBoundary P).filter fun e ↦ e.1.2 = y := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact heL
      · rw [Finset.mem_singleton.mp he]; exact heR
    calc 2 = ({eL, eR} : Finset ((ℤ × ℤ) × (ℤ × ℤ))).card :=
          (Finset.card_pair hne).symm
      _ ≤ ((horizBoundary P).filter fun e ↦ e.1.2 = y).card := Finset.card_le_card hsub
  calc 2 * (projY P).card = ∑ _ ∈ projY P, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ projY P, ((horizBoundary P).filter fun e ↦ e.1.2 = y).card :=
        Finset.sum_le_sum hrow

/-- Each nonempty column $x \in \pi_X(P)$ contributes at least two exposed vertical boundary steps
(at the minimum and maximum $y$-coordinates in column $x$), so $2 |\pi_X(P)| \le |\partial_V P|$. -/
lemma two_mul_card_projX_le_card_vertBoundary (P : Finset (ℤ × ℤ)) :
    2 * (projX P).card ≤ (vertBoundary P).card := by
  let Q := P.map gridSwapIso.toEquiv.toEmbedding
  have hproj : projY Q = projX P := by
    ext x
    simp only [Q, mem_projY, mem_projX, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨a, b⟩, hab, hswap⟩
      have h : (b, a) = (y, x) := hswap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨b, hab⟩
    · rintro ⟨b, hab⟩
      exact ⟨b, (x, b), hab, rfl⟩
  have hcard : (horizBoundary Q).card ≤ (vertBoundary P).card := by
    refine Finset.card_le_card_of_injOn (fun e ↦ (e.1.swap, e.2.swap)) (fun e he ↦ ?_) ?_
    · rw [horizBoundary_def] at he
      obtain ⟨heB, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨huQ, hwQ, hadj⟩ := mem_exposedBoundary.mp heB
      rw [vertBoundary_def]
      refine Finset.mem_filter.mpr ⟨mem_exposedBoundary.mpr ⟨?_, ?_, ?_⟩, he2⟩
      · rcases Finset.mem_map.mp huQ with ⟨u, huP, hu_eq⟩
        have hswap : e.1.swap = u := by
          simpa [Equiv.toEmbedding_apply] using congrArg Prod.swap hu_eq.symm
        dsimp only
        rwa [hswap]
      · intro hwP
        apply hwQ
        refine Finset.mem_map.mpr ⟨e.2.swap, hwP, ?_⟩
        simp [Equiv.toEmbedding_apply]
      · exact (gridSwapIso.map_rel_iff).mp hadj
    · intro e₁ _ e₂ _ h
      exact Prod.ext (Prod.swap_injective (Prod.mk.inj h).1)
        (Prod.swap_injective (Prod.mk.inj h).2)
  calc 2 * (projX P).card = 2 * (projY Q).card := by rw [hproj]
    _ ≤ (horizBoundary Q).card := two_mul_card_projY_le_card_horizBoundary Q
    _ ≤ (vertBoundary P).card := hcard

/-- **Projection Perimeter Lower Bound**: for every finite lattice configuration $P \subseteq
\mathbb{Z} \times \mathbb{Z}$, the exposed boundary perimeter is at least
$2(|\pi_X(P)| + |\pi_Y(P)|)$. -/
theorem two_mul_card_proj_le_polyominoPerimeter (P : Finset (ℤ × ℤ)) :
    2 * ((projX P).card + (projY P).card) ≤ polyominoPerimeter P := by
  have hH := two_mul_card_projY_le_card_horizBoundary P
  have hV := two_mul_card_projX_le_card_vertBoundary P
  have hP := polyominoPerimeter_eq_horizBoundary_add_vertBoundary P
  omega

/-- Arithmetic–geometric mean lower bound $2\sqrt{|P|} \le |\pi_X(P)| + |\pi_Y(P)|$ on the sum of
projection cardinalities. -/
lemma two_mul_sqrt_card_le_card_proj_add (P : Finset (ℤ × ℤ)) :
    (2 : ℝ) * Real.sqrt P.card ≤ ((projX P).card : ℝ) + ((projY P).card : ℝ) := by
  have hmul : (P.card : ℝ) ≤ ((projX P).card : ℝ) * ((projY P).card : ℝ) := by
    exact_mod_cast card_le_card_projX_mul_card_projY P
  have hsq : ((2 : ℝ) * Real.sqrt P.card) ^ 2 = 4 * (P.card : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg P.card)]
    ring
  have hx : (0 : ℝ) ≤ (projX P).card := Nat.cast_nonneg _
  have hy : (0 : ℝ) ≤ (projY P).card := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ Real.sqrt P.card := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (((projX P).card : ℝ) - ((projY P).card : ℝ))]

/-- Natural-ceiling lower bound $\lceil 2\sqrt{|P|}\rceil_+ \le |\pi_X(P)| + |\pi_Y(P)|$ on the sum
of projection cardinalities. -/
lemma ceil_two_mul_sqrt_card_le_card_proj_add (P : Finset (ℤ × ℤ)) :
    ⌈(2 : ℝ) * Real.sqrt P.card⌉₊ ≤ (projX P).card + (projY P).card := by
  refine Nat.ceil_le.mpr ?_
  exact_mod_cast two_mul_sqrt_card_le_card_proj_add P

/-- For every finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$, the exposed
boundary perimeter is at least $2\lceil 2\sqrt{|P|}\rceil_+$. -/
theorem two_mul_ceil_two_mul_sqrt_le_polyominoPerimeter (P : Finset (ℤ × ℤ)) :
    2 * ⌈(2 : ℝ) * Real.sqrt P.card⌉₊ ≤ polyominoPerimeter P :=
  (Nat.mul_le_mul_left 2 (ceil_two_mul_sqrt_card_le_card_proj_add P)).trans
    (two_mul_card_proj_le_polyominoPerimeter P)

private lemma internalEdges_cast_le (P : Finset (ℤ × ℤ)) :
    (internalEdges P : ℝ) ≤ (2 : ℝ) * P.card - 2 * Real.sqrt P.card := by
  have hhand : (2 : ℝ) * (internalEdges P : ℝ) + (polyominoPerimeter P : ℝ) =
      4 * (P.card : ℝ) := by
    exact_mod_cast two_mul_internalEdges_add_polyominoPerimeter P
  have hproj : (2 : ℝ) * (((projX P).card : ℝ) + ((projY P).card : ℝ)) ≤
      (polyominoPerimeter P : ℝ) := by
    exact_mod_cast two_mul_card_proj_le_polyominoPerimeter P
  have hsqrt := two_mul_sqrt_card_le_card_proj_add P
  linarith

/-- **Internal-Contact Upper Bound**: for every finite lattice configuration $P \subseteq
\mathbb{Z} \times \mathbb{Z}$, the number of internal shared sides satisfies
$e(P) \le \lfloor 2 |P| - 2\sqrt{|P|}\rfloor_+$. -/
theorem internalEdges_le_floor (P : Finset (ℤ × ℤ)) :
    internalEdges P ≤ ⌊(2 : ℝ) * P.card - 2 * Real.sqrt P.card⌋₊ :=
  Nat.le_floor (internalEdges_cast_le P)

/-- For every natural number $n$, $2n - 2\sqrt{n} \ge 0$. -/
lemma two_mul_sub_two_mul_sqrt_nonneg (n : ℕ) :
    0 ≤ (2 : ℝ) * n - 2 * Real.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    nlinarith

/-- Coercing the natural floor $\lfloor 2n - 2\sqrt{n}\rfloor_+$ to $\mathbb{Z}$ agrees with the
integer floor $\lfloor 2n - 2\sqrt{n}\rfloor$ for all $n \in \mathbb{N}$ (and in particular for
all $n \ge 1$). -/
theorem natCast_floor_two_mul_sub_two_mul_sqrt (n : ℕ) :
    ((⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ : ℕ) : ℤ) = ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋ :=
  Int.natCast_floor_eq_floor (two_mul_sub_two_mul_sqrt_nonneg n)

/-- Floor-ceiling duality: $\lfloor 2n - 2\sqrt{n}\rfloor_+ + \lceil 2\sqrt{n}\rceil_+ = 2n$ for
every $n \in \mathbb{N}$. -/
theorem floor_two_mul_sub_two_mul_sqrt_add_ceil (n : ℕ) :
    ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ + ⌈(2 : ℝ) * Real.sqrt n⌉₊ = 2 * n := by
  set a : ℝ := (2 : ℝ) * Real.sqrt n
  have ha0 : 0 ≤ a := by positivity
  have ha_le : a ≤ (2 : ℝ) * n := by
    have h := two_mul_sub_two_mul_sqrt_nonneg n
    linarith
  set c : ℕ := ⌈a⌉₊
  have hc_le : c ≤ 2 * n := by
    refine Nat.ceil_le.mpr ?_
    exact_mod_cast ha_le
  rcases eq_or_ne c 0 with hc0 | hc0
  · have ha_le0 : a ≤ 0 := by
      have hle := Nat.le_ceil a
      have hc0' : ⌈a⌉₊ = 0 := hc0
      rw [hc0', Nat.cast_zero] at hle
      exact hle
    have ha_eq : a = 0 := le_antisymm ha_le0 ha0
    have hn0 : n = 0 := by
      have hs0 : Real.sqrt n = 0 := by linarith
      have hsq : (n : ℝ) = 0 := by
        rw [← Real.sq_sqrt (Nat.cast_nonneg n), hs0]
        ring
      exact_mod_cast hsq
    simp [hc0, ha_eq, hn0]
  · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
    have hlt_a : ((c - 1 : ℕ) : ℝ) < a := Nat.lt_ceil.mp (by omega)
    have ha_lec : a ≤ (c : ℝ) := Nat.le_ceil a
    have hfl : ⌊(2 : ℝ) * n - a⌋₊ = 2 * n - c := by
      rw [Nat.floor_eq_iff (by linarith)]
      have hcast1 : ((2 * n - c : ℕ) : ℝ) = (2 : ℝ) * n - c := by
        rw [Nat.cast_sub hc_le, Nat.cast_mul, Nat.cast_ofNat]
      have hcast2 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub hc1, Nat.cast_one]
      rw [hcast1]
      rw [hcast2] at hlt_a
      constructor <;> linarith
    omega

end ProjectionPerimeterBound

end Combinatorics.Grid
