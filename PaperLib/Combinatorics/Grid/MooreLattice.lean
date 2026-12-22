module

public import PaperLib.Combinatorics.Grid.BoundaryConnectivity

/-!
# Moore Neighbor Lattice Graph and Finite Exterior Vertex Boundaries

This module exposes the $d$-dimensional Moore neighbor integer lattice graph
`SimpleGraph.mooreLatticeGraph` on $\mathbb{Z}^d$ (`Fin d → ℤ`) as an alias of the canonical
$\ell_\infty$-adjacency ($*$-connectivity) graph `Combinatorics.Grid.intStarGraph`, along with its
$(3^d - 1)$-element neighbor finsets `SimpleGraph.mooreLatticeNeighbors` (consolidated onto
`Combinatorics.Grid.intStarNeighbors`), degree regularity, lattice translation and inversion
automorphisms, connectedness for every $d \in \mathbb{N}$, comparison with the nearest-neighbor
graph `SimpleGraph.intLatticeGraph`, and the exterior vertex boundary
`SimpleGraph.finsetExteriorBoundary` of a finite vertex subset in a locally finite simple graph.

## Main declarations

- `SimpleGraph.mooreLatticeGraph`, `SimpleGraph.mooreLatticeGraph_eq_intStarGraph`,
  `SimpleGraph.mooreLatticeNeighbors`, `SimpleGraph.mooreLatticeNeighbors_eq_intStarNeighbors`,
  `SimpleGraph.card_mooreLatticeNeighbors`, `SimpleGraph.mooreLatticeGraph_degree`,
  `SimpleGraph.isRegularOfDegree_mooreLatticeGraph`: the Moore neighbor graph on $\mathbb{Z}^d$,
  its $(3^d - 1)$-element neighbor finset, and its regularity.
- `SimpleGraph.mooreLatticeTranslateIso`, `SimpleGraph.mooreLatticeNegIso`: lattice translation
  and central inversion graph automorphisms of `SimpleGraph.mooreLatticeGraph`.
- `SimpleGraph.connected_mooreLatticeGraph`, `SimpleGraph.intLatticeGraph_le_mooreLatticeGraph`,
  `SimpleGraph.mooreLatticeGraph_one_eq_intLatticeGraph`: connectedness of the Moore lattice graph
  and comparison with `SimpleGraph.intLatticeGraph`.
- `SimpleGraph.finsetExteriorBoundary`, `SimpleGraph.mem_finsetExteriorBoundary`,
  `SimpleGraph.finsetExteriorBoundary_singleton`: exterior vertex neighborhood of a finite vertex
  set in a simple graph equipped with explicit neighbor finsets.

## References

* Dan Cheng, John Ginos, *Cluster size distributions of discrete random fields*,
  arXiv:2601.14586 (2026) (source licensed under CC BY 4.0).
-/

public section

open Combinatorics.Grid

namespace SimpleGraph

section MooreLatticeGraph

/-- The $d$-dimensional Moore neighbor integer lattice graph on $\mathbb{Z}^d$ (`Fin d → ℤ`),
consolidated onto `Combinatorics.Grid.intStarGraph` (in which two lattice points $x, y$ are
adjacent if and only if `Combinatorics.Grid.intLInfDist` $x\;y = 1$). -/
@[expose]
def mooreLatticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) :=
  intStarGraph d

/-- Identification of `SimpleGraph.mooreLatticeGraph` with the canonical
`Combinatorics.Grid.intStarGraph`. -/
lemma mooreLatticeGraph_eq_intStarGraph (d : ℕ) :
    mooreLatticeGraph d = intStarGraph d := rfl

/-- Definitional unfolding of `SimpleGraph.mooreLatticeGraph`. -/
lemma mooreLatticeGraph_def (d : ℕ) :
    mooreLatticeGraph d =
      { Adj := fun x y ↦ intLInfDist x y = 1
        symm.symm := fun _ _ h ↦ by rw [intLInfDist_comm]; exact h
        loopless.irrefl := fun _ h ↦ by simp at h } :=
  intStarGraph_def d

/-- Adjacency in `SimpleGraph.mooreLatticeGraph` is unit $\ell_\infty$ distance. -/
@[simp, grind =]
lemma mooreLatticeGraph_adj {d : ℕ} {x y : Fin d → ℤ} :
    (mooreLatticeGraph d).Adj x y ↔ intLInfDist x y = 1 :=
  intStarGraph_adj_iff

/-- Decidable adjacency relation on `SimpleGraph.mooreLatticeGraph`. -/
instance instDecidableRelMooreLatticeGraphAdj (d : ℕ) :
    DecidableRel (mooreLatticeGraph d).Adj :=
  instDecidableRelIntStarGraphAdj d

/-- The explicit $(3^d - 1)$-element `Finset` of Moore neighbors
$\{y \in \mathbb{Z}^d \mid \|x - y\|_\infty = 1\}$ of $x \in \mathbb{Z}^d$, consolidated onto
`Combinatorics.Grid.intStarNeighbors`. -/
@[expose]
def mooreLatticeNeighbors {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  intStarNeighbors x

/-- Identification of `SimpleGraph.mooreLatticeNeighbors` with the canonical
`Combinatorics.Grid.intStarNeighbors`. -/
lemma mooreLatticeNeighbors_eq_intStarNeighbors {d : ℕ} (x : Fin d → ℤ) :
    mooreLatticeNeighbors x = intStarNeighbors x := rfl

/-- Characterization of `SimpleGraph.mooreLatticeNeighbors` as the unit $\ell_\infty$ sphere
`Combinatorics.Grid.intLInfSphere` $x\;1$. -/
lemma mooreLatticeNeighbors_def {d : ℕ} (x : Fin d → ℤ) :
    mooreLatticeNeighbors x = intLInfSphere x 1 := by
  ext y
  simp only [mooreLatticeNeighbors_eq_intStarNeighbors, mem_intStarNeighbors_iff,
    intStarGraph_adj_iff, mem_intLInfSphere]

/-- A lattice point $y$ belongs to `SimpleGraph.mooreLatticeNeighbors` $x$ if and only if $x$ and
$y$ are adjacent in `SimpleGraph.mooreLatticeGraph`. -/
@[simp, grind =]
lemma mem_mooreLatticeNeighbors {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ mooreLatticeNeighbors x ↔ (mooreLatticeGraph d).Adj x y :=
  mem_intStarNeighbors_iff

/-- Every lattice point $x \in \mathbb{Z}^d$ has $3^d - 1$ Moore neighbors. -/
@[simp, grind =]
lemma card_mooreLatticeNeighbors {d : ℕ} (x : Fin d → ℤ) :
    (mooreLatticeNeighbors x).card = 3 ^ d - 1 :=
  card_intStarNeighbors x

/-- Every vertex in `SimpleGraph.mooreLatticeGraph` has a finite neighbor set enumerated by
`SimpleGraph.mooreLatticeNeighbors`. -/
instance instFintypeMooreLatticeGraphNeighborSet (d : ℕ) (x : Fin d → ℤ) :
    Fintype ((mooreLatticeGraph d).neighborSet x) :=
  instFintypeIntStarGraphNeighborSet d x

/-- The `neighborFinset` of $x$ in `SimpleGraph.mooreLatticeGraph` equals
`SimpleGraph.mooreLatticeNeighbors` $x$. -/
@[simp]
lemma mooreLatticeGraph_neighborFinset {d : ℕ} (x : Fin d → ℤ) :
    (mooreLatticeGraph d).neighborFinset x = mooreLatticeNeighbors x :=
  intStarGraph_neighborFinset x

/-- Every lattice point in $\mathbb{Z}^d$ has degree $3^d - 1$ in
`SimpleGraph.mooreLatticeGraph`. -/
@[simp]
theorem mooreLatticeGraph_degree {d : ℕ} (x : Fin d → ℤ) :
    (mooreLatticeGraph d).degree x = 3 ^ d - 1 := by
  rw [← card_neighborFinset_eq_degree, mooreLatticeGraph_neighborFinset,
    card_mooreLatticeNeighbors]

/-- The $d$-dimensional Moore lattice graph `SimpleGraph.mooreLatticeGraph` is regular of degree
$3^d - 1$. -/
theorem isRegularOfDegree_mooreLatticeGraph (d : ℕ) :
    (mooreLatticeGraph d).IsRegularOfDegree (3 ^ d - 1) :=
  fun x ↦ mooreLatticeGraph_degree x

end MooreLatticeGraph

section MooreLatticeIsoAndConnected

/-- Translation by $t \in \mathbb{Z}^d$ is a graph automorphism of
`SimpleGraph.mooreLatticeGraph` $d$. -/
@[expose]
def mooreLatticeTranslateIso {d : ℕ} (t : Fin d → ℤ) :
    mooreLatticeGraph d ≃g mooreLatticeGraph d where
  toEquiv := Equiv.addLeft t
  map_rel_iff' := by simp

/-- Forward application of `SimpleGraph.mooreLatticeTranslateIso`. -/
@[simp, grind =]
lemma mooreLatticeTranslateIso_apply {d : ℕ} (t x : Fin d → ℤ) :
    mooreLatticeTranslateIso t x = t + x := rfl

/-- Inverse application of `SimpleGraph.mooreLatticeTranslateIso`. -/
@[simp, grind =]
lemma mooreLatticeTranslateIso_symm_apply {d : ℕ} (t x : Fin d → ℤ) :
    (mooreLatticeTranslateIso t).symm x = -t + x := rfl

/-- Central inversion $x \mapsto -x$ is a graph automorphism of
`SimpleGraph.mooreLatticeGraph` $d$. -/
@[expose]
def mooreLatticeNegIso (d : ℕ) : mooreLatticeGraph d ≃g mooreLatticeGraph d where
  toEquiv := Equiv.neg (Fin d → ℤ)
  map_rel_iff' := by simp

/-- Forward application of `SimpleGraph.mooreLatticeNegIso`. -/
@[simp, grind =]
lemma mooreLatticeNegIso_apply (d : ℕ) (x : Fin d → ℤ) :
    mooreLatticeNegIso d x = -x := rfl

/-- Inverse application of `SimpleGraph.mooreLatticeNegIso`. -/
@[simp, grind =]
lemma mooreLatticeNegIso_symm_apply (d : ℕ) (x : Fin d → ℤ) :
    (mooreLatticeNegIso d).symm x = -x := rfl

/-- Every nearest-neighbor edge in `SimpleGraph.intLatticeGraph` $d$ is also an edge in
`SimpleGraph.mooreLatticeGraph` $d$. -/
theorem intLatticeGraph_le_mooreLatticeGraph (d : ℕ) :
    intLatticeGraph d ≤ mooreLatticeGraph d :=
  intLatticeGraph_le_intStarGraph d

/-- In dimension $d = 1$, `SimpleGraph.mooreLatticeGraph` $1$ coincides with
`SimpleGraph.intLatticeGraph` $1$. -/
theorem mooreLatticeGraph_one_eq_intLatticeGraph :
    mooreLatticeGraph 1 = intLatticeGraph 1 := by
  refine le_antisymm ?_ (intLatticeGraph_le_mooreLatticeGraph 1)
  intro x y hadj
  rw [mooreLatticeGraph_adj] at hadj
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one]
  have hle : intL1Dist x y ≤ 1 := by
    have := intL1Dist_le_mul_intLInfDist x y
    omega
  have hne : intL1Dist x y ≠ 0 := by
    intro h0
    rw [intL1Dist_eq_zero_iff] at h0
    subst h0
    simp at hadj
  omega

/-- For every dimension $d \in \mathbb{N}$, `SimpleGraph.mooreLatticeGraph` $d$ is connected. -/
theorem connected_mooreLatticeGraph (d : ℕ) :
    (mooreLatticeGraph d).Connected :=
  (connected_intLatticeGraph d).mono (intLatticeGraph_le_mooreLatticeGraph d)

end MooreLatticeIsoAndConnected

section FinsetExteriorBoundary

/-- The exterior vertex boundary $\mathcal{N}_G(D) = \{y \in V \setminus D \mid \exists x \in D,\;
G.\mathrm{Adj}\;x\;y\}$ of a finite vertex set $D : \mathrm{Finset}\;V$, computed via an explicit
neighbor finset map $N : V \to \mathrm{Finset}\;V$. -/
@[expose]
def finsetExteriorBoundary {V : Type*} [DecidableEq V]
    (N : V → Finset V) (D : Finset V) : Finset V :=
  (D.biUnion N) \ D

/-- Definitional unfolding of `SimpleGraph.finsetExteriorBoundary`. -/
lemma finsetExteriorBoundary_def {V : Type*} [DecidableEq V]
    (N : V → Finset V) (D : Finset V) :
    finsetExteriorBoundary N D = (D.biUnion N) \ D := rfl

/-- Membership characterization for `SimpleGraph.finsetExteriorBoundary`: when $N\;x$ enumerates
the neighbors of $x$ in $G$, $y \in \mathcal{N}_G(D)$ if and only if $y \notin D$ and $y$ is
adjacent in $G$ to some $x \in D$. -/
lemma mem_finsetExteriorBoundary {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {N : V → Finset V} (hN : ∀ x y, y ∈ N x ↔ G.Adj x y)
    {D : Finset V} {y : V} :
    y ∈ finsetExteriorBoundary N D ↔ y ∉ D ∧ ∃ x ∈ D, G.Adj x y := by
  simp only [finsetExteriorBoundary_def, Finset.mem_sdiff, Finset.mem_biUnion, hN]
  tauto

/-- A finite vertex set $D$ and its exterior boundary `SimpleGraph.finsetExteriorBoundary` $N\;D$
are disjoint. -/
lemma disjoint_finsetExteriorBoundary {V : Type*} [DecidableEq V]
    (N : V → Finset V) (D : Finset V) :
    Disjoint D (finsetExteriorBoundary N D) :=
  Finset.disjoint_sdiff

/-- When $G$ is irreflexive and $N\;x$ enumerates the neighbors of $x$ in $G$, the exterior
boundary of a singleton $\{x\}$ is $N\;x$. -/
lemma finsetExteriorBoundary_singleton {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {N : V → Finset V} (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (x : V) :
    finsetExteriorBoundary N {x} = N x := by
  ext y
  rw [mem_finsetExteriorBoundary hN]
  simp only [Finset.mem_singleton, exists_eq_left]
  exact ⟨fun h ↦ (hN x y).mpr h.2,
    fun hy ↦ ⟨by rintro rfl; exact G.loopless.irrefl _ ((hN _ _).mp hy), (hN x y).mp hy⟩⟩

/-- Graph isomorphisms commute with `SimpleGraph.finsetExteriorBoundary`. -/
lemma finsetExteriorBoundary_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {N_G : V → Finset V} {N_H : W → Finset W}
    (hNG : ∀ x y, y ∈ N_G x ↔ G.Adj x y) (hNH : ∀ u v, v ∈ N_H u ↔ H.Adj u v)
    (D : Finset V) :
    finsetExteriorBoundary N_H (D.map φ.toEquiv.toEmbedding) =
      (finsetExteriorBoundary N_G D).map φ.toEquiv.toEmbedding := by
  ext w
  obtain ⟨y, rfl⟩ := φ.surjective w
  rw [mem_finsetExteriorBoundary hNH, Finset.mem_map, Equiv.coe_toEmbedding,
    Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hyD, u, huD, hadj⟩
    obtain ⟨x, rfl⟩ := φ.surjective u
    refine ⟨y, (mem_finsetExteriorBoundary hNG).mpr ⟨fun hy ↦ hyD ⟨y, hy, rfl⟩, x, ?_, ?_⟩, rfl⟩
    · rcases Finset.mem_map.mp huD with ⟨x', hx', hxx'⟩
      exact φ.injective hxx' ▸ hx'
    · exact φ.map_rel_iff.mp hadj
  · rintro ⟨y', hy', hyy'⟩
    have hy_eq : y' = y := φ.injective hyy'
    subst hy_eq
    obtain ⟨hyD, x, hxD, hadj⟩ := (mem_finsetExteriorBoundary hNG).mp hy'
    refine ⟨?_, φ x, Finset.mem_map.mpr ⟨x, hxD, rfl⟩, φ.map_rel_iff.mpr hadj⟩
    rintro ⟨x', hx', hxx'⟩
    exact hyD (φ.injective hxx' ▸ hx')

end FinsetExteriorBoundary

end SimpleGraph
