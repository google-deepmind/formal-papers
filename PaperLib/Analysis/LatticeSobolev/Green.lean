/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Discrete Green's Identities, Vertex Boundaries, and Dirichlet Energy on $\mathbb{Z}^d$

This module develops the finite-domain and global discrete Green's identities, vertex boundary
geometry, null extension, bilinear Dirichlet form, Dirichlet energy, and outer normal derivative
on the $d$-dimensional integer lattice $\mathbb{Z}^d$ (`Fin d → ℤ`), building directly on the
lattice difference operators in `PaperLib.DiscreteBox`
(`PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs`) and the nearest-neighbor lattice graph
`SimpleGraph.intLatticeGraph` (`PaperLib.Combinatorics.Grid.IntLattice`).

## Main declarations

* Bridge lemmas between `DiscreteBox.IsLatticeEdge`, `DiscreteBox.discreteLaplacian`,
  `Combinatorics.Grid.intL1Dist`, and `SimpleGraph.intLatticeGraph` /
  `SimpleGraph.intLatticeNeighbors`:
  `DiscreteBox.isLatticeEdge_iff_intLatticeGraph_adj`,
  `DiscreteBox.isLatticeEdge_iff_intL1Dist_eq_one`,
  `DiscreteBox.discreteLaplacian_eq_sum_intLatticeNeighbors`,
  `DiscreteBox.discreteLaplacian_eq_sum_neighbors_sub`.
* Vertex boundary, closure, inner boundary, and null extension for finite lattice domains
  `Ω : Finset (Fin d → ℤ)`:
  `DiscreteBox.latticeVertexBoundary`, `DiscreteBox.latticeClosure`,
  `DiscreteBox.latticeInnerBoundary`, `DiscreteBox.latticeNullExt`, and
  `DiscreteBox.latticeInnerBoundary_nonempty_of_nonempty`.
* Discrete Dirichlet bilinear form, Dirichlet energy, and outer normal derivative:
  `DiscreteBox.latticeDirichletForm`, `DiscreteBox.latticeDirichletEnergy`,
  `DiscreteBox.latticeNormalDeriv`, `DiscreteBox.abs_latticeDirichletForm_le`,
  `DiscreteBox.latticeDirichletEnergy_sub_dirichletForm_ge`,
  `DiscreteBox.latticeDirichletEnergy_le_four_mul_dim_mul_sum_sq`,
  `DiscreteBox.sum_abs_latticeInnerBoundary_le_sum_normalDeriv`.
* Finite-domain and global discrete Green's identities and divergence theorem:
  `DiscreteBox.latticeDirichletForm_eq_neg_sum_laplacian_add_boundary`,
  `DiscreteBox.latticeDirichletForm_eq_neg_sum_laplacian_of_zero_boundary`,
  `DiscreteBox.sum_discreteLaplacian_eq_sum_normalDeriv`,
  `DiscreteBox.tsum_edgeDiff_mul_eq_neg_tsum_laplacian_of_finite_support`.
* Concrete witnesses on $\mathbb{Z}^2$ at $\Omega = \{0\}$:
  `DiscreteBox.witness_latticeVertexBoundary_singleton_zero`,
  `DiscreteBox.witness_latticeDirichletEnergy_singleton_zero`,
  `DiscreteBox.witness_latticeGreen_singleton_zero`.

## References

* Bobo Hua, Genggeng Huang, Jiaxuan Wang, *The existence of topological solutions to the
  Chern-Simons model on lattice graphs*, arXiv:2310.13905 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace DiscreteBox

open PaperLib.DiscreteBox

/-! ### Bridge between `DiscreteBox` operators and `SimpleGraph.intLatticeGraph` -/

section GraphBridge

variable {d : ℕ}

/-- Nearest-neighbor lattice edges coincide with adjacency in `SimpleGraph.intLatticeGraph d`. -/
lemma isLatticeEdge_iff_intLatticeGraph_adj {x y : Fin d → ℤ} :
    IsLatticeEdge x y ↔ (SimpleGraph.intLatticeGraph d).Adj x y := by
  rw [isLatticeEdge_def, SimpleGraph.intLatticeGraph_adj]

/-- Nearest-neighbor lattice edges are characterized by unit $\ell_1$ distance
`Combinatorics.Grid.intL1Dist x y = 1`. -/
lemma isLatticeEdge_iff_intL1Dist_eq_one {x y : Fin d → ℤ} :
    IsLatticeEdge x y ↔ Combinatorics.Grid.intL1Dist x y = 1 := by
  rw [isLatticeEdge_iff_intLatticeGraph_adj, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one]

/-- Summing a function over `SimpleGraph.intLatticeNeighbors x` splits into coordinatewise forward
and backward unit shifts `x + e_i` and `x - e_i`. -/
lemma sum_intLatticeNeighbors {M : Type*} [AddCommMonoid M]
    (f : (Fin d → ℤ) → M) (x : Fin d → ℤ) :
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f y =
      ∑ i : Fin d, (f (x + Pi.single i (1 : ℤ)) + f (x - Pi.single i (1 : ℤ))) := by
  have hplus_inj : Function.Injective (fun i : Fin d ↦ x + Pi.single i (1 : ℤ)) :=
    fun i j h ↦ by
      have h' := lattice_neighbor_injective x (a₁ := (i, true)) (a₂ := (j, true)) h
      exact (Prod.mk.inj h').1
  have hminus_inj : Function.Injective (fun i : Fin d ↦ x - Pi.single i (1 : ℤ)) :=
    fun i j h ↦ by
      have h' := lattice_neighbor_injective x (a₁ := (i, false)) (a₂ := (j, false)) h
      exact (Prod.mk.inj h').1
  have hdisj : Disjoint
      (Finset.univ.image fun i : Fin d ↦ x + Pi.single i (1 : ℤ))
      (Finset.univ.image fun i : Fin d ↦ x - Pi.single i (1 : ℤ)) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hy₂
    have h' := lattice_neighbor_injective x (a₁ := (i, true)) (a₂ := (j, false)) hEq.symm
    exact Bool.noConfusion (Prod.mk.inj h').2
  have hnb : SimpleGraph.intLatticeNeighbors x =
      (Finset.univ.image fun i : Fin d ↦ x + Pi.single i (1 : ℤ)) ∪
        (Finset.univ.image fun i : Fin d ↦ x - Pi.single i (1 : ℤ)) := by
    rw [SimpleGraph.intLatticeNeighbors_def]
    simp only [Combinatorics.Grid.intAxisPoint_def]
  rw [hnb, Finset.sum_union hdisj,
    Finset.sum_image (fun i _ j _ h ↦ hplus_inj h),
    Finset.sum_image (fun i _ j _ h ↦ hminus_inj h),
    Finset.sum_add_distrib]

/-- The discrete Laplacian at `x` equals the sum of neighbor differences `u y - u x` over
`SimpleGraph.intLatticeNeighbors x`. -/
theorem discreteLaplacian_eq_sum_intLatticeNeighbors {𝕜 : Type*} [Ring 𝕜]
    (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian u x = ∑ y ∈ SimpleGraph.intLatticeNeighbors x, (u y - u x) := by
  rw [discreteLaplacian_eq_sum_sub, sum_intLatticeNeighbors]

/-- The discrete Laplacian at `x` equals the sum of neighbor edge gradients `edgeDiff u (x, y)`
over `SimpleGraph.intLatticeNeighbors x`. -/
lemma discreteLaplacian_eq_sum_edgeDiff {𝕜 : Type*} [Ring 𝕜]
    (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian u x = ∑ y ∈ SimpleGraph.intLatticeNeighbors x, edgeDiff u (x, y) := by
  simp only [edgeDiff_pair, discreteLaplacian_eq_sum_intLatticeNeighbors]

/-- The discrete Laplacian at `x` equals `(∑ y ∈ intLatticeNeighbors x, u y) - 2 * d * u x`. -/
theorem discreteLaplacian_eq_sum_neighbors_sub {𝕜 : Type*} [Ring 𝕜]
    (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian u x =
      (∑ y ∈ SimpleGraph.intLatticeNeighbors x, u y) - 2 * (d : 𝕜) * u x := by
  rw [discreteLaplacian_def, sum_intLatticeNeighbors]

end GraphBridge

/-! ### Vertex boundary, closure, inner boundary, and null extension -/

section BoundaryAndNullExt

variable {d : ℕ}

/-- The exterior vertex boundary of a finite lattice subset `Ω : Finset (Fin d → ℤ)`:
all points outside `Ω` that are adjacent in `SimpleGraph.intLatticeGraph d` to some point
of `Ω`. -/
@[expose]
def latticeVertexBoundary (Ω : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (Ω.biUnion SimpleGraph.intLatticeNeighbors).filter (· ∉ Ω)

/-- Definitional unfolding of `DiscreteBox.latticeVertexBoundary`. -/
lemma latticeVertexBoundary_def (Ω : Finset (Fin d → ℤ)) :
    latticeVertexBoundary Ω = (Ω.biUnion SimpleGraph.intLatticeNeighbors).filter (· ∉ Ω) := rfl

/-- Membership characterization for `DiscreteBox.latticeVertexBoundary`. -/
@[simp, grind =]
lemma mem_latticeVertexBoundary {Ω : Finset (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ latticeVertexBoundary Ω ↔
      y ∉ Ω ∧ ∃ x ∈ Ω, (SimpleGraph.intLatticeGraph d).Adj x y := by
  simp only [latticeVertexBoundary_def, Finset.mem_filter, Finset.mem_biUnion,
    SimpleGraph.mem_intLatticeNeighbors, and_comm]

/-- A finite lattice domain `Ω` is disjoint from its exterior vertex boundary. -/
lemma disjoint_latticeVertexBoundary (Ω : Finset (Fin d → ℤ)) :
    Disjoint Ω (latticeVertexBoundary Ω) :=
  Finset.disjoint_left.mpr fun _ hx hbx ↦ (mem_latticeVertexBoundary.mp hbx).1 hx

/-- The exterior vertex boundary of the empty set is empty. -/
@[simp, grind =]
lemma latticeVertexBoundary_empty :
    latticeVertexBoundary (∅ : Finset (Fin d → ℤ)) = ∅ := by ext y; simp

/-- In dimension `d = 0`, `SimpleGraph.intLatticeGraph 0` has no edges, so every subset has empty
vertex boundary. -/
lemma latticeVertexBoundary_eq_empty_of_dim_zero (Ω : Finset (Fin 0 → ℤ)) :
    latticeVertexBoundary Ω = ∅ := by ext y; simp [SimpleGraph.intLatticeGraph_adj]

/-- The exterior vertex boundary of a singleton `{x}` is `SimpleGraph.intLatticeNeighbors x`. -/
lemma latticeVertexBoundary_singleton (x : Fin d → ℤ) :
    latticeVertexBoundary ({x} : Finset (Fin d → ℤ)) = SimpleGraph.intLatticeNeighbors x := by
  ext y
  simp only [mem_latticeVertexBoundary, Finset.mem_singleton, exists_eq_left,
    SimpleGraph.mem_intLatticeNeighbors]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((SimpleGraph.intLatticeGraph d).ne_of_adj h).symm, h⟩⟩

/-- The closed lattice domain `Ω ∪ latticeVertexBoundary Ω` obtained by adjoining the exterior
vertex boundary of `Ω`. -/
@[expose]
def latticeClosure (Ω : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  Ω ∪ latticeVertexBoundary Ω

/-- Definitional unfolding of `DiscreteBox.latticeClosure`. -/
lemma latticeClosure_def (Ω : Finset (Fin d → ℤ)) :
    latticeClosure Ω = Ω ∪ latticeVertexBoundary Ω := rfl

/-- Membership characterization for `DiscreteBox.latticeClosure`. -/
@[simp, grind =]
lemma mem_latticeClosure {Ω : Finset (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ latticeClosure Ω ↔ y ∈ Ω ∨ y ∈ latticeVertexBoundary Ω := by
  rw [latticeClosure_def, Finset.mem_union]

/-- Every finite lattice domain `Ω` is contained in its closure `latticeClosure Ω`. -/
lemma subset_latticeClosure (Ω : Finset (Fin d → ℤ)) : Ω ⊆ latticeClosure Ω :=
  Finset.subset_union_left

/-- The exterior vertex boundary `latticeVertexBoundary Ω` is contained in `latticeClosure Ω`. -/
lemma latticeVertexBoundary_subset_latticeClosure (Ω : Finset (Fin d → ℤ)) :
    latticeVertexBoundary Ω ⊆ latticeClosure Ω :=
  Finset.subset_union_right

/-- Every nearest neighbor of a point in `Ω` belongs to `latticeClosure Ω`. -/
lemma neighbor_mem_latticeClosure_of_mem {Ω : Finset (Fin d → ℤ)} {x y : Fin d → ℤ}
    (hx : x ∈ Ω) (hxy : (SimpleGraph.intLatticeGraph d).Adj x y) :
    y ∈ latticeClosure Ω := by
  rw [mem_latticeClosure]
  by_cases hy : y ∈ Ω
  · exact Or.inl hy
  · exact Or.inr (mem_latticeVertexBoundary.mpr ⟨hy, x, hx, hxy⟩)

/-- The closure of the empty set is empty. -/
@[simp, grind =]
lemma latticeClosure_empty :
    latticeClosure (∅ : Finset (Fin d → ℤ)) = ∅ := by simp [latticeClosure_def]

/-- The inner vertex boundary of a finite lattice subset `Ω : Finset (Fin d → ℤ)`:
all points in `Ω` that are adjacent in `SimpleGraph.intLatticeGraph d` to at least one point
of `latticeVertexBoundary Ω`. -/
@[expose]
def latticeInnerBoundary (Ω : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  Ω.filter fun x ↦ ∃ y ∈ latticeVertexBoundary Ω, (SimpleGraph.intLatticeGraph d).Adj x y

/-- Definitional unfolding of `DiscreteBox.latticeInnerBoundary`. -/
lemma latticeInnerBoundary_def (Ω : Finset (Fin d → ℤ)) :
    latticeInnerBoundary Ω =
      Ω.filter fun x ↦ ∃ y ∈ latticeVertexBoundary Ω, (SimpleGraph.intLatticeGraph d).Adj x y :=
  rfl

/-- Membership characterization for `DiscreteBox.latticeInnerBoundary`. -/
@[simp, grind =]
lemma mem_latticeInnerBoundary {Ω : Finset (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ latticeInnerBoundary Ω ↔
      x ∈ Ω ∧ ∃ y ∈ latticeVertexBoundary Ω, (SimpleGraph.intLatticeGraph d).Adj x y := by
  rw [latticeInnerBoundary_def, Finset.mem_filter]

/-- The inner boundary of `Ω` is a subset of `Ω`. -/
lemma latticeInnerBoundary_subset (Ω : Finset (Fin d → ℤ)) : latticeInnerBoundary Ω ⊆ Ω :=
  Finset.filter_subset _ _

/-- In dimension `d ≥ 1`, every nonempty finite subset `Ω ⊆ ℤ^d` has a nonempty inner boundary. -/
theorem latticeInnerBoundary_nonempty_of_nonempty (hd : 1 ≤ d) {Ω : Finset (Fin d → ℤ)}
    (hΩ : Ω.Nonempty) :
    (latticeInnerBoundary Ω).Nonempty := by
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨x, hxΩ, hmax⟩ := Ω.exists_max_image (fun z : Fin d → ℤ ↦ z i0) hΩ
  let y : Fin d → ℤ := x + Pi.single i0 (1 : ℤ)
  have hxy : (SimpleGraph.intLatticeGraph d).Adj x y :=
    isLatticeEdge_iff_intLatticeGraph_adj.mp (isLatticeEdge_add_single x i0)
  have hyΩ : y ∉ Ω := by
    intro hy
    have hle := hmax y hy
    simp only [y, Pi.add_apply, Pi.single_eq_same] at hle
    omega
  have hyb : y ∈ latticeVertexBoundary Ω := mem_latticeVertexBoundary.mpr ⟨hyΩ, x, hxΩ, hxy⟩
  exact ⟨x, mem_latticeInnerBoundary.mpr ⟨hxΩ, y, hyb, hxy⟩⟩

/-- Zero extension of a real-valued lattice function `u` outside a finite set `Ω`. -/
@[expose]
def latticeNullExt (Ω : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  if x ∈ Ω then u x else 0

/-- Definitional unfolding of `DiscreteBox.latticeNullExt`. -/
lemma latticeNullExt_def (Ω : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    latticeNullExt Ω u x = if x ∈ Ω then u x else 0 := rfl

/-- Evaluation of `latticeNullExt Ω u` at a point inside `Ω`. -/
@[simp, grind =]
lemma latticeNullExt_mem {Ω : Finset (Fin d → ℤ)} {u : (Fin d → ℤ) → ℝ} {x : Fin d → ℤ}
    (hx : x ∈ Ω) : latticeNullExt Ω u x = u x := by simp [latticeNullExt_def, hx]

/-- Evaluation of `latticeNullExt Ω u` at a point outside `Ω`. -/
@[simp, grind =]
lemma latticeNullExt_notMem {Ω : Finset (Fin d → ℤ)} {u : (Fin d → ℤ) → ℝ} {x : Fin d → ℤ}
    (hx : x ∉ Ω) : latticeNullExt Ω u x = 0 := by simp [latticeNullExt_def, hx]

/-- `latticeNullExt Ω u` vanishes at every point of `latticeVertexBoundary Ω`. -/
lemma latticeNullExt_eq_zero_of_mem_boundary {Ω : Finset (Fin d → ℤ)} {u : (Fin d → ℤ) → ℝ}
    {y : Fin d → ℤ} (hy : y ∈ latticeVertexBoundary Ω) :
    latticeNullExt Ω u y = 0 :=
  latticeNullExt_notMem (mem_latticeVertexBoundary.mp hy).1

/-- If `u ≤ 0` on `Ω`, then `latticeNullExt Ω u ≤ 0` everywhere on `ℤ^d`. -/
lemma latticeNullExt_le_zero_of_le_zero {Ω : Finset (Fin d → ℤ)} {u : (Fin d → ℤ) → ℝ}
    (hu : ∀ x ∈ Ω, u x ≤ 0) (x : Fin d → ℤ) :
    latticeNullExt Ω u x ≤ 0 := by
  by_cases hx : x ∈ Ω
  · rw [latticeNullExt_mem hx]; exact hu x hx
  · rw [latticeNullExt_notMem hx]

/-- If `u` vanishes on `latticeVertexBoundary Ω`, then `latticeNullExt Ω u` has the same discrete
Laplacian as `u` at every point of `Ω`. -/
lemma discreteLaplacian_latticeNullExt_eq_of_eq_zero_on_boundary {Ω : Finset (Fin d → ℤ)}
    {u : (Fin d → ℤ) → ℝ} (hu : ∀ y ∈ latticeVertexBoundary Ω, u y = 0)
    {x : Fin d → ℤ} (hx : x ∈ Ω) :
    discreteLaplacian (latticeNullExt Ω u) x = discreteLaplacian u x := by
  rw [discreteLaplacian_eq_sum_intLatticeNeighbors, discreteLaplacian_eq_sum_intLatticeNeighbors]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [latticeNullExt_mem hx]
  have hcl := neighbor_mem_latticeClosure_of_mem hx (SimpleGraph.mem_intLatticeNeighbors.mp hy)
  rcases mem_latticeClosure.mp hcl with hyΩ | hyb
  · rw [latticeNullExt_mem hyΩ]
  · rw [latticeNullExt_eq_zero_of_mem_boundary hyb, hu y hyb]

/-- The support of `latticeNullExt Ω u` is contained in `(Ω : Set (Fin d → ℤ))`. -/
lemma support_latticeNullExt_subset (Ω : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) :
    Function.support (latticeNullExt Ω u) ⊆ (Ω : Set (Fin d → ℤ)) := by
  intro x hx
  by_contra hxΩ
  exact hx (latticeNullExt_notMem hxΩ)

/-- The null extension `latticeNullExt Ω u` has finite support. -/
lemma finite_support_latticeNullExt (Ω : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) :
    (Function.support (latticeNullExt Ω u)).Finite :=
  Ω.finite_toSet.subset (support_latticeNullExt_subset Ω u)

end BoundaryAndNullExt

/-! ### Bilinear Dirichlet form, Dirichlet energy, and outer normal derivative -/

section DirichletFormAndNormalDeriv

variable {d : ℕ}

private lemma sum_adj_comm {M : Type*} [AddCommMonoid M]
    (A B : Finset (Fin d → ℤ)) (F : (Fin d → ℤ) → (Fin d → ℤ) → M) :
    ∑ x ∈ A, ∑ y ∈ B.filter ((SimpleGraph.intLatticeGraph d).Adj x), F x y =
      ∑ y ∈ B, ∑ x ∈ A.filter ((SimpleGraph.intLatticeGraph d).Adj y), F x y := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [SimpleGraph.adj_comm]

private lemma intLatticeNeighbors_eq_filter_union {Ω : Finset (Fin d → ℤ)}
    {x : Fin d → ℤ} (hx : x ∈ Ω) :
    SimpleGraph.intLatticeNeighbors x =
      Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x) ∪
        (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x) := by
  ext y
  simp only [SimpleGraph.mem_intLatticeNeighbors, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hxy
    rcases mem_latticeClosure.mp (neighbor_mem_latticeClosure_of_mem hx hxy) with hyΩ | hyb
    · exact Or.inl ⟨hyΩ, hxy⟩
    · exact Or.inr ⟨hyb, hxy⟩
  · rintro (⟨_, hxy⟩ | ⟨_, hxy⟩) <;> exact hxy

private lemma disjoint_filter_adj_boundary (Ω : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    Disjoint (Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x))
      ((latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x)) :=
  (disjoint_latticeVertexBoundary Ω).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma sum_intLatticeNeighbors_split {M : Type*} [AddCommMonoid M]
    {Ω : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ Ω) (f : (Fin d → ℤ) → M) :
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f y =
      (∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), f y) +
        ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x), f y := by
  rw [intLatticeNeighbors_eq_filter_union hx,
    Finset.sum_union (disjoint_filter_adj_boundary Ω x)]

/-- The discrete Dirichlet bilinear form on a finite lattice domain `Ω : Finset (Fin d → ℤ)`,
summing `(f y - f x) * (g y - g x)` over undirected interior edges (with weight `1 / 2` on
ordered interior pairs) and boundary-crossing edges from `Ω` to `latticeVertexBoundary Ω`. -/
@[expose]
noncomputable def latticeDirichletForm (Ω : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x),
      (f y - f x) * (g y - g x)) +
    ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
      (f y - f x) * (g y - g x)

/-- Definitional unfolding of `DiscreteBox.latticeDirichletForm`. -/
lemma latticeDirichletForm_def (Ω : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω f g =
      (1 / 2 : ℝ) *
        (∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x),
          (f y - f x) * (g y - g x)) +
        ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
          (f y - f x) * (g y - g x) :=
  rfl

/-- The discrete Dirichlet energy of `f` on a finite lattice domain `Ω : Finset (Fin d → ℤ)`. -/
@[expose]
noncomputable def latticeDirichletEnergy (Ω : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) : ℝ :=
  latticeDirichletForm Ω f f

/-- Definitional unfolding of `DiscreteBox.latticeDirichletEnergy`. -/
lemma latticeDirichletEnergy_def (Ω : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    latticeDirichletEnergy Ω f = latticeDirichletForm Ω f f := rfl

/-- The discrete outer normal derivative of `f` at `x` with respect to a finite lattice domain
`Ω : Finset (Fin d → ℤ)`: `∑ y ∈ Ω.filter (Adj x), (f x - f y)`. -/
@[expose]
def latticeNormalDeriv (Ω : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), (f x - f y)

/-- Definitional unfolding of `DiscreteBox.latticeNormalDeriv`. -/
lemma latticeNormalDeriv_def (Ω : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    latticeNormalDeriv Ω f x =
      ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), (f x - f y) := rfl

/-- Symmetry of the discrete Dirichlet bilinear form. -/
lemma latticeDirichletForm_comm (Ω : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω f g = latticeDirichletForm Ω g f := by
  simp only [latticeDirichletForm_def, mul_comm (f _ - f _)]

/-- Left additivity of the discrete Dirichlet bilinear form. -/
lemma latticeDirichletForm_add_left (Ω : Finset (Fin d → ℤ)) (f₁ f₂ g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω (f₁ + f₂) g =
      latticeDirichletForm Ω f₁ g + latticeDirichletForm Ω f₂ g := by
  simp only [latticeDirichletForm_def, Pi.add_apply]
  have h1 : ∀ (A B : Finset (Fin d → ℤ)),
      (∑ x ∈ A, ∑ y ∈ B.filter ((SimpleGraph.intLatticeGraph d).Adj x),
          ((f₁ y + f₂ y - (f₁ x + f₂ x)) * (g y - g x))) =
        (∑ x ∈ A, ∑ y ∈ B.filter ((SimpleGraph.intLatticeGraph d).Adj x),
            (f₁ y - f₁ x) * (g y - g x)) +
          ∑ x ∈ A, ∑ y ∈ B.filter ((SimpleGraph.intLatticeGraph d).Adj x),
            (f₂ y - f₂ x) * (g y - g x) := fun A B ↦ by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1 Ω Ω, h1 Ω (latticeVertexBoundary Ω)]
  ring

/-- Right additivity of the discrete Dirichlet bilinear form. -/
lemma latticeDirichletForm_add_right (Ω : Finset (Fin d → ℤ)) (f g₁ g₂ : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω f (g₁ + g₂) =
      latticeDirichletForm Ω f g₁ + latticeDirichletForm Ω f g₂ := by
  rw [latticeDirichletForm_comm, latticeDirichletForm_add_left,
    latticeDirichletForm_comm Ω g₁ f, latticeDirichletForm_comm Ω g₂ f]

/-- Left homogeneity of the discrete Dirichlet bilinear form. -/
lemma latticeDirichletForm_smul_left (Ω : Finset (Fin d → ℤ)) (c : ℝ) (f g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω (c • f) g = c * latticeDirichletForm Ω f g := by
  simp only [latticeDirichletForm_def, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ (A B : Finset (Fin d → ℤ)),
      (∑ x ∈ A, ∑ y ∈ B.filter ((SimpleGraph.intLatticeGraph d).Adj x),
          (c * f y - c * f x) * (g y - g x)) =
        c * ∑ x ∈ A, ∑ y ∈ B.filter ((SimpleGraph.intLatticeGraph d).Adj x),
          (f y - f x) * (g y - g x) := fun A B ↦ by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1 Ω Ω, h1 Ω (latticeVertexBoundary Ω)]
  ring

/-- Right homogeneity of the discrete Dirichlet bilinear form. -/
lemma latticeDirichletForm_smul_right (Ω : Finset (Fin d → ℤ)) (c : ℝ) (f g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω f (c • g) = c * latticeDirichletForm Ω f g := by
  rw [latticeDirichletForm_comm, latticeDirichletForm_smul_left, latticeDirichletForm_comm]

/-- Left negation of the discrete Dirichlet bilinear form. -/
lemma latticeDirichletForm_neg_left (Ω : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω (-f) g = -latticeDirichletForm Ω f g := by
  simpa using latticeDirichletForm_smul_left Ω (-1 : ℝ) f g

/-- Right negation of the discrete Dirichlet bilinear form. -/
lemma latticeDirichletForm_neg_right (Ω : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω f (-g) = -latticeDirichletForm Ω f g := by
  rw [latticeDirichletForm_comm, latticeDirichletForm_neg_left, latticeDirichletForm_comm]

/-- Left subtractivity of the discrete Dirichlet bilinear form. -/
lemma latticeDirichletForm_sub_left (Ω : Finset (Fin d → ℤ)) (f₁ f₂ g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω (f₁ - f₂) g =
      latticeDirichletForm Ω f₁ g - latticeDirichletForm Ω f₂ g := by
  rw [sub_eq_add_neg, latticeDirichletForm_add_left, latticeDirichletForm_neg_left, sub_eq_add_neg]

/-- Right subtractivity of the discrete Dirichlet bilinear form. -/
lemma latticeDirichletForm_sub_right (Ω : Finset (Fin d → ℤ)) (f g₁ g₂ : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω f (g₁ - g₂) =
      latticeDirichletForm Ω f g₁ - latticeDirichletForm Ω f g₂ := by
  rw [sub_eq_add_neg, latticeDirichletForm_add_right, latticeDirichletForm_neg_right,
    sub_eq_add_neg]

/-- The discrete Dirichlet bilinear form vanishes when its left argument is constant. -/
@[simp]
lemma latticeDirichletForm_const_left (Ω : Finset (Fin d → ℤ)) (c : ℝ) (g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω (fun _ ↦ c) g = 0 := by
  simp [latticeDirichletForm_def]

/-- The discrete Dirichlet bilinear form vanishes when its right argument is constant. -/
@[simp]
lemma latticeDirichletForm_const_right (Ω : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) (c : ℝ) :
    latticeDirichletForm Ω f (fun _ ↦ c) = 0 := by
  simp [latticeDirichletForm_def]

/-- The discrete Dirichlet bilinear form vanishes when its left argument is `0`. -/
@[simp, grind =]
lemma latticeDirichletForm_zero_left (Ω : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω 0 g = 0 :=
  latticeDirichletForm_const_left Ω 0 g

/-- The discrete Dirichlet bilinear form vanishes when its right argument is `0`. -/
@[simp, grind =]
lemma latticeDirichletForm_zero_right (Ω : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω f 0 = 0 :=
  latticeDirichletForm_const_right Ω f 0

/-- Congruence of `latticeDirichletForm Ω` for functions agreeing on `latticeClosure Ω`. -/
lemma latticeDirichletForm_congr {Ω : Finset (Fin d → ℤ)} {f₁ f₂ g₁ g₂ : (Fin d → ℤ) → ℝ}
    (hf : ∀ x ∈ latticeClosure Ω, f₁ x = f₂ x)
    (hg : ∀ x ∈ latticeClosure Ω, g₁ x = g₂ x) :
    latticeDirichletForm Ω f₁ g₁ = latticeDirichletForm Ω f₂ g₂ := by
  simp only [latticeDirichletForm_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hx' := subset_latticeClosure Ω hx
    have hy' := subset_latticeClosure Ω (Finset.mem_filter.mp hy).1
    rw [hf x hx', hf y hy', hg x hx', hg y hy']
  · refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hx' := subset_latticeClosure Ω hx
    have hy' := latticeVertexBoundary_subset_latticeClosure Ω (Finset.mem_filter.mp hy).1
    rw [hf x hx', hf y hy', hg x hx', hg y hy']

/-- Sum-of-squares representation of `DiscreteBox.latticeDirichletEnergy`. -/
lemma latticeDirichletEnergy_eq_sum (Ω : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    latticeDirichletEnergy Ω f =
      (1 / 2 : ℝ) *
        (∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), (f y - f x) ^ 2) +
        ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
          (f y - f x) ^ 2 := by
  simp only [latticeDirichletEnergy_def, latticeDirichletForm_def, sq]

/-- Nonnegativity of `DiscreteBox.latticeDirichletEnergy`. -/
lemma latticeDirichletEnergy_nonneg (Ω : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    0 ≤ latticeDirichletEnergy Ω f := by
  rw [latticeDirichletEnergy_eq_sum]
  refine add_nonneg (mul_nonneg (by norm_num) ?_) ?_
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Dirichlet energy of a constant function vanishes. -/
@[simp]
lemma latticeDirichletEnergy_const (Ω : Finset (Fin d → ℤ)) (c : ℝ) :
    latticeDirichletEnergy Ω (fun _ ↦ c) = 0 :=
  latticeDirichletForm_const_left Ω c (fun _ ↦ c)

/-- The Dirichlet energy of `0` vanishes. -/
@[simp, grind =]
lemma latticeDirichletEnergy_zero (Ω : Finset (Fin d → ℤ)) :
    latticeDirichletEnergy Ω 0 = 0 :=
  latticeDirichletForm_zero_left Ω 0

/-- Congruence of `latticeDirichletEnergy Ω` for functions agreeing on `latticeClosure Ω`. -/
lemma latticeDirichletEnergy_congr {Ω : Finset (Fin d → ℤ)} {f₁ f₂ : (Fin d → ℤ) → ℝ}
    (hf : ∀ x ∈ latticeClosure Ω, f₁ x = f₂ x) :
    latticeDirichletEnergy Ω f₁ = latticeDirichletEnergy Ω f₂ :=
  latticeDirichletForm_congr hf hf

/-- Young / Cauchy–Schwarz upper bound for the discrete Dirichlet bilinear form:
`|latticeDirichletForm Ω f g| ≤ (1 / 2) * latticeDirichletEnergy Ω f +
(1 / 2) * latticeDirichletEnergy Ω g`. -/
theorem abs_latticeDirichletForm_le (Ω : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) :
    |latticeDirichletForm Ω f g| ≤
      (1 / 2 : ℝ) * latticeDirichletEnergy Ω f + (1 / 2 : ℝ) * latticeDirichletEnergy Ω g := by
  have hsub : 0 ≤ latticeDirichletEnergy Ω (f - g) := latticeDirichletEnergy_nonneg Ω (f - g)
  have hadd : 0 ≤ latticeDirichletEnergy Ω (f + g) := latticeDirichletEnergy_nonneg Ω (f + g)
  rw [latticeDirichletEnergy_def, latticeDirichletForm_sub_left, latticeDirichletForm_sub_right,
    latticeDirichletForm_sub_right, latticeDirichletForm_comm Ω g f] at hsub
  rw [latticeDirichletEnergy_def, latticeDirichletForm_add_left, latticeDirichletForm_add_right,
    latticeDirichletForm_add_right, latticeDirichletForm_comm Ω g f] at hadd
  rw [latticeDirichletEnergy_def, latticeDirichletEnergy_def]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Energy absorption inequality for the discrete Dirichlet bilinear form:
`latticeDirichletEnergy Ω g - latticeDirichletForm Ω f g ≥
(1 / 2) * latticeDirichletEnergy Ω g - (1 / 2) * latticeDirichletEnergy Ω f`. -/
theorem latticeDirichletEnergy_sub_dirichletForm_ge (Ω : Finset (Fin d → ℤ))
    (f g : (Fin d → ℤ) → ℝ) :
    latticeDirichletEnergy Ω g - latticeDirichletForm Ω f g ≥
      (1 / 2 : ℝ) * latticeDirichletEnergy Ω g - (1 / 2 : ℝ) * latticeDirichletEnergy Ω f := by
  have h := (abs_le.mp (abs_latticeDirichletForm_le Ω f g)).2
  linarith

/-- Discrete gradient-to-$L^2$ upper bound for functions vanishing on `latticeVertexBoundary Ω`:
`latticeDirichletEnergy Ω u ≤ 4 * d * ∑ x ∈ Ω, u x ^ 2`. -/
theorem latticeDirichletEnergy_le_four_mul_dim_mul_sum_sq {Ω : Finset (Fin d → ℤ)}
    {u : (Fin d → ℤ) → ℝ} (hu : ∀ y ∈ latticeVertexBoundary Ω, u y = 0) :
    latticeDirichletEnergy Ω u ≤ 4 * (d : ℝ) * ∑ x ∈ Ω, u x ^ 2 := by
  rw [latticeDirichletEnergy_eq_sum]
  have hint :
      (1 / 2 : ℝ) *
          (∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), (u y - u x) ^ 2) ≤
        2 * ∑ x ∈ Ω, ∑ _y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), u x ^ 2 := by
    have hstep :
        ∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), (u y - u x) ^ 2 ≤
          ∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x),
            (2 * u y ^ 2 + 2 * u x ^ 2) :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
        nlinarith [sq_nonneg (u y + u x)]
    have hsymm :
        ∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), (2 * u y ^ 2) =
          ∑ x ∈ Ω, ∑ _y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), (2 * u x ^ 2) :=
      sum_adj_comm Ω Ω (fun _ y ↦ 2 * u y ^ 2)
    have hsplit :
        ∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x),
            (2 * u y ^ 2 + 2 * u x ^ 2) =
          4 * ∑ x ∈ Ω, ∑ _y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), u x ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [hsymm]
      simp_rw [← Finset.mul_sum]
      ring
    linarith
  have hbdry :
      ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
          (u y - u x) ^ 2 ≤
        2 * ∑ x ∈ Ω,
          ∑ _y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
            u x ^ 2 := by
    have heq :
        ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
            (u y - u x) ^ 2 =
          ∑ x ∈ Ω,
            ∑ _y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
              u x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      rw [hu y (Finset.mem_filter.mp hy).1, zero_sub, neg_sq]
    have hnonneg :
        0 ≤ ∑ x ∈ Ω,
          ∑ _y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
            u x ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have htot :
      2 * (∑ x ∈ Ω, ∑ _y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), u x ^ 2) +
          2 * ∑ x ∈ Ω,
            ∑ _y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
              u x ^ 2 =
        4 * (d : ℝ) * ∑ x ∈ Ω, u x ^ 2 := by
    have hcomb :
        (∑ x ∈ Ω, ∑ _y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), u x ^ 2) +
            ∑ x ∈ Ω,
              ∑ _y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
                u x ^ 2 =
          ∑ x ∈ Ω, ∑ _y ∈ SimpleGraph.intLatticeNeighbors x, u x ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ (sum_intLatticeNeighbors_split hx _).symm
    have hcard :
        ∑ x ∈ Ω, ∑ _y ∈ SimpleGraph.intLatticeNeighbors x, u x ^ 2 =
          2 * (d : ℝ) * ∑ x ∈ Ω, u x ^ 2 := by
      simp only [Finset.sum_const, SimpleGraph.card_intLatticeNeighbors, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
    linarith
  linarith

/-- Lower bound for the total boundary normal flux of a nonpositive function with zero boundary
values by the $\ell^1$ sum over `latticeInnerBoundary Ω`. -/
theorem sum_abs_latticeInnerBoundary_le_sum_normalDeriv {Ω : Finset (Fin d → ℤ)}
    {u : (Fin d → ℤ) → ℝ} (huΩ : ∀ x ∈ Ω, u x ≤ 0)
    (hub : ∀ y ∈ latticeVertexBoundary Ω, u y = 0) :
    ∑ x ∈ latticeInnerBoundary Ω, |u x| ≤
      ∑ y ∈ latticeVertexBoundary Ω, latticeNormalDeriv Ω u y := by
  have hrhs :
      ∑ y ∈ latticeVertexBoundary Ω, latticeNormalDeriv Ω u y =
        ∑ x ∈ Ω,
          (((latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x)).card : ℝ) *
            |u x| := by
    have h1 :
        ∑ y ∈ latticeVertexBoundary Ω, latticeNormalDeriv Ω u y =
          ∑ y ∈ latticeVertexBoundary Ω,
            ∑ x ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj y), |u x| := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [latticeNormalDeriv_def]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hub y hy, zero_sub, abs_of_nonpos (huΩ x (Finset.mem_filter.mp hx).1)]
    rw [h1, ← sum_adj_comm Ω (latticeVertexBoundary Ω) (fun x _ ↦ |u x|)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hrhs]
  calc
    ∑ x ∈ latticeInnerBoundary Ω, |u x|
      ≤ ∑ x ∈ latticeInnerBoundary Ω,
          (((latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x)).card : ℝ) *
            |u x| := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        obtain ⟨_, y, hyb, hxy⟩ := mem_latticeInnerBoundary.mp hx
        have hpos :
            1 ≤ ((latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x)).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyb, hxy⟩⟩
        have hposR :
            (1 : ℝ) ≤
              (((latticeVertexBoundary Ω).filter
                ((SimpleGraph.intLatticeGraph d).Adj x)).card : ℝ) := by
          exact_mod_cast hpos
        nlinarith [abs_nonneg (u x)]
    _ ≤ ∑ x ∈ Ω,
          (((latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x)).card : ℝ) *
            |u x| :=
        Finset.sum_le_sum_of_subset_of_nonneg (latticeInnerBoundary_subset Ω) fun _ _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

/-- The outer normal derivative vanishes on constant functions. -/
@[simp]
lemma latticeNormalDeriv_const (Ω : Finset (Fin d → ℤ)) (c : ℝ) (x : Fin d → ℤ) :
    latticeNormalDeriv Ω (fun _ ↦ c) x = 0 := by
  simp [latticeNormalDeriv_def]

/-- The outer normal derivative vanishes on `0`. -/
@[simp, grind =]
lemma latticeNormalDeriv_zero (Ω : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    latticeNormalDeriv Ω 0 x = 0 :=
  latticeNormalDeriv_const Ω 0 x

/-- Additivity of the outer normal derivative. -/
lemma latticeNormalDeriv_add (Ω : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    latticeNormalDeriv Ω (f + g) x = latticeNormalDeriv Ω f x + latticeNormalDeriv Ω g x := by
  simp only [latticeNormalDeriv_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Homogeneity of the outer normal derivative. -/
lemma latticeNormalDeriv_smul (Ω : Finset (Fin d → ℤ)) (c : ℝ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) :
    latticeNormalDeriv Ω (c • f) x = c * latticeNormalDeriv Ω f x := by
  simp only [latticeNormalDeriv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Discrete Green's identities -/

/-- **Discrete first Green's identity** on a finite lattice domain `Ω : Finset (Fin d → ℤ)`:
the Dirichlet bilinear form equals minus the interior pairing with `discreteLaplacian` plus the
boundary pairing with `latticeNormalDeriv`. -/
theorem latticeDirichletForm_eq_neg_sum_laplacian_add_boundary
    (Ω : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω f g =
      -(∑ x ∈ Ω, f x * discreteLaplacian g x) +
        ∑ x ∈ latticeVertexBoundary Ω, f x * latticeNormalDeriv Ω g x := by
  have hlap :
      -(∑ x ∈ Ω, f x * discreteLaplacian g x) =
        (∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x),
            f x * (g x - g y)) +
          ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
            f x * (g x - g y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [discreteLaplacian_eq_sum_intLatticeNeighbors, sum_intLatticeNeighbors_split hx,
      mul_add, neg_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint :
      (1 / 2 : ℝ) *
          (∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x),
            (f y - f x) * (g y - g x)) =
        ∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x),
          f x * (g x - g y) := by
    have hsymm :
        ∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), f x * (g x - g y) =
          ∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), f y * (g y - g x) :=
      sum_adj_comm Ω Ω (fun x y ↦ f x * (g x - g y))
    have h2 :
        (∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), f x * (g x - g y)) +
            ∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x), f y * (g y - g x) =
          ∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x),
            (f y - f x) * (g y - g x) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hbdry :
      ∑ x ∈ latticeVertexBoundary Ω, f x * latticeNormalDeriv Ω g x =
        ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
          f y * (g y - g x) := by
    have h1 :
        ∑ x ∈ latticeVertexBoundary Ω, f x * latticeNormalDeriv Ω g x =
          ∑ y ∈ latticeVertexBoundary Ω,
            ∑ x ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj y), f y * (g y - g x) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [latticeNormalDeriv_def, Finset.mul_sum]
    rw [h1, ← sum_adj_comm Ω (latticeVertexBoundary Ω) (fun x y ↦ f y * (g y - g x))]
  have hbdry_comb :
      (∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
          f x * (g x - g y)) +
        ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
          f y * (g y - g x) =
        ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
          (f y - f x) * (g y - g x) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [latticeDirichletForm_def, hlap, hbdry, hint]
  linarith

/-- **Discrete Green's identity with homogeneous Dirichlet boundary condition**: if `f` vanishes on
`latticeVertexBoundary Ω`, then `latticeDirichletForm Ω f g = -(∑ x ∈ Ω, f x * Δ g x)`. -/
theorem latticeDirichletForm_eq_neg_sum_laplacian_of_zero_boundary
    {Ω : Finset (Fin d → ℤ)} {f : (Fin d → ℤ) → ℝ}
    (hf : ∀ x ∈ latticeVertexBoundary Ω, f x = 0) (g : (Fin d → ℤ) → ℝ) :
    latticeDirichletForm Ω f g = -(∑ x ∈ Ω, f x * discreteLaplacian g x) := by
  have hbdry : ∑ x ∈ latticeVertexBoundary Ω, f x * latticeNormalDeriv Ω g x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [hf x hx, zero_mul]
  rw [latticeDirichletForm_eq_neg_sum_laplacian_add_boundary, hbdry, add_zero]

/-- **Discrete divergence theorem** on a finite lattice domain `Ω : Finset (Fin d → ℤ)`:
the sum of `discreteLaplacian g` over `Ω` equals the sum of `latticeNormalDeriv Ω g` over
`latticeVertexBoundary Ω`. -/
theorem sum_discreteLaplacian_eq_sum_normalDeriv
    (Ω : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ Ω, discreteLaplacian g x =
      ∑ x ∈ latticeVertexBoundary Ω, latticeNormalDeriv Ω g x := by
  have h := latticeDirichletForm_eq_neg_sum_laplacian_add_boundary Ω (fun _ ↦ 1) g
  simp only [latticeDirichletForm_const_left, one_mul] at h
  linarith

/-- **Discrete second Green's identity** on a finite lattice domain `Ω : Finset (Fin d → ℤ)`. -/
theorem sum_mul_discreteLaplacian_sub_eq_boundary
    (Ω : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ Ω, (f x * discreteLaplacian g x - g x * discreteLaplacian f x) =
      ∑ x ∈ latticeVertexBoundary Ω,
        (f x * latticeNormalDeriv Ω g x - g x * latticeNormalDeriv Ω f x) := by
  have hfg := latticeDirichletForm_eq_neg_sum_laplacian_add_boundary Ω f g
  have hgf := latticeDirichletForm_eq_neg_sum_laplacian_add_boundary Ω g f
  rw [latticeDirichletForm_comm] at hgf
  simp only [Finset.sum_sub_distrib]
  linarith

/-- **Global discrete Green's identity** on `ℤ^d` for a finitely supported function `f`:
`(1 / 2) * ∑' x, ∑ y ∈ intLatticeNeighbors x, (f y - f x) * (g y - g x) =
-(∑' x, f x * discreteLaplacian g x)`. -/
theorem tsum_edgeDiff_mul_eq_neg_tsum_laplacian_of_finite_support
    {f : (Fin d → ℤ) → ℝ} (hf : (Function.support f).Finite) (g : (Fin d → ℤ) → ℝ) :
    (1 / 2 : ℝ) *
        ∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          (f y - f x) * (g y - g x) =
      -(∑' x : Fin d → ℤ, f x * discreteLaplacian g x) := by
  let S : Finset (Fin d → ℤ) := hf.toFinset
  let Ω : Finset (Fin d → ℤ) := latticeClosure S
  have hf_zero : ∀ z : Fin d → ℤ, z ∉ S → f z = 0 := by
    intro z hz
    by_contra hne
    exact hz (hf.mem_toFinset.mpr hne)
  have hf_outside_Ω : ∀ z : Fin d → ℤ, z ∉ Ω → f z = 0 :=
    fun z hz ↦ hf_zero z fun hzS ↦ hz (subset_latticeClosure S hzS)
  have htsum_lhs :
      ∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, (f y - f x) * (g y - g x) =
        ∑ x ∈ Ω, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, (f y - f x) * (g y - g x) := by
    refine tsum_eq_sum fun x hxΩ ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    have hfx : f x = 0 := hf_outside_Ω x hxΩ
    have hyS : y ∉ S := fun hyS ↦
      hxΩ (neighbor_mem_latticeClosure_of_mem hyS (SimpleGraph.mem_intLatticeNeighbors.mp hy).symm)
    rw [hfx, hf_zero y hyS, sub_self, zero_mul]
  have htsum_rhs :
      ∑' x : Fin d → ℤ, f x * discreteLaplacian g x =
        ∑ x ∈ Ω, f x * discreteLaplacian g x :=
    tsum_eq_sum fun x hxΩ ↦ by rw [hf_outside_Ω x hxΩ, zero_mul]
  have hbdry_zero :
      ∑ x ∈ Ω, ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
          (f y - f x) * (g y - g x) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨hyb, hxy⟩ := Finset.mem_filter.mp hy
    have hyΩ : y ∉ Ω := (mem_latticeVertexBoundary.mp hyb).1
    have hxS : x ∉ S := fun hxS ↦ hyΩ (neighbor_mem_latticeClosure_of_mem hxS hxy)
    rw [hf_outside_Ω y hyΩ, hf_zero x hxS, sub_self, zero_mul]
  have hlhs_form :
      (1 / 2 : ℝ) *
          ∑ x ∈ Ω, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, (f y - f x) * (g y - g x) =
        latticeDirichletForm Ω f g := by
    have hsplit :
        ∑ x ∈ Ω, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, (f y - f x) * (g y - g x) =
          (∑ x ∈ Ω, ∑ y ∈ Ω.filter ((SimpleGraph.intLatticeGraph d).Adj x),
              (f y - f x) * (g y - g x)) +
            ∑ x ∈ Ω,
              ∑ y ∈ (latticeVertexBoundary Ω).filter ((SimpleGraph.intLatticeGraph d).Adj x),
                (f y - f x) * (g y - g x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ sum_intLatticeNeighbors_split hx _
    rw [hsplit, hbdry_zero, add_zero, latticeDirichletForm_def, hbdry_zero, add_zero]
  rw [htsum_lhs, htsum_rhs, hlhs_form]
  exact latticeDirichletForm_eq_neg_sum_laplacian_of_zero_boundary
    (fun y hyb ↦ hf_outside_Ω y (mem_latticeVertexBoundary.mp hyb).1) g

end DirichletFormAndNormalDeriv

/-! ### Concrete witnesses on `ℤ²` at `Ω = {0}` -/

section ConcreteWitnesses

/-- Concrete witness on `ℤ²`: the exterior vertex boundary of `{0}` is
`SimpleGraph.intLatticeNeighbors 0`, has cardinality `4`, contains `e₀`, and omits `(1, 1)`. -/
lemma witness_latticeVertexBoundary_singleton_zero :
    latticeVertexBoundary ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)) =
        SimpleGraph.intLatticeNeighbors (0 : Fin 2 → ℤ) ∧
      (latticeVertexBoundary ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ))).card = 4 ∧
      Pi.single (0 : Fin 2) (1 : ℤ) ∈
        latticeVertexBoundary ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)) ∧
      (fun _ : Fin 2 ↦ (1 : ℤ)) ∉
        latticeVertexBoundary ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)) := by
  have hbd :
      latticeVertexBoundary ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)) =
        SimpleGraph.intLatticeNeighbors (0 : Fin 2 → ℤ) :=
    latticeVertexBoundary_singleton (0 : Fin 2 → ℤ)
  refine ⟨hbd, ?_, ?_, ?_⟩
  · rw [hbd, SimpleGraph.card_intLatticeNeighbors]
  · rw [hbd, SimpleGraph.mem_intLatticeNeighbors, ← isLatticeEdge_iff_intLatticeGraph_adj]
    simpa using isLatticeEdge_add_single (0 : Fin 2 → ℤ) 0
  · rw [hbd, SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeGraph_adj]
    decide

/-- Concrete witness on `ℤ²` at `Ω = {0}`: the Kronecker delta `u = latticeNullExt {0} 1` has
Dirichlet energy `4`, discrete Laplacian `-4` at `0`, and total boundary normal flux `-4`. -/
lemma witness_latticeDirichletEnergy_singleton_zero :
    let Ω : Finset (Fin 2 → ℤ) := {(0 : Fin 2 → ℤ)}
    let u : (Fin 2 → ℤ) → ℝ := latticeNullExt Ω (fun _ ↦ (1 : ℝ))
    latticeDirichletEnergy Ω u = 4 ∧
      discreteLaplacian u (0 : Fin 2 → ℤ) = -4 ∧
      ∑ y ∈ latticeVertexBoundary Ω, latticeNormalDeriv Ω u y = -4 := by
  intro Ω u
  have hbd : latticeVertexBoundary Ω = SimpleGraph.intLatticeNeighbors (0 : Fin 2 → ℤ) :=
    latticeVertexBoundary_singleton (0 : Fin 2 → ℤ)
  have hlap : discreteLaplacian u (0 : Fin 2 → ℤ) = -4 := by
    rw [discreteLaplacian_eq_sum_intLatticeNeighbors]
    have hterm : ∀ y ∈ SimpleGraph.intLatticeNeighbors (0 : Fin 2 → ℤ),
        u y - u (0 : Fin 2 → ℤ) = -1 := by
      intro y hy
      have hy0 : y ∉ Ω := (mem_latticeVertexBoundary.mp (hbd ▸ hy)).1
      simp [u, Ω, latticeNullExt_notMem hy0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, SimpleGraph.card_intLatticeNeighbors]
    norm_num
  have hgreen : latticeDirichletEnergy Ω u = 4 := by
    rw [latticeDirichletEnergy_def,
      latticeDirichletForm_eq_neg_sum_laplacian_of_zero_boundary
        (fun y hy ↦ latticeNullExt_eq_zero_of_mem_boundary hy)]
    simp [Ω, u, hlap]
  have hdiv : ∑ y ∈ latticeVertexBoundary Ω, latticeNormalDeriv Ω u y = -4 := by
    rw [← sum_discreteLaplacian_eq_sum_normalDeriv]
    simp [Ω, hlap]
  exact ⟨hgreen, hlap, hdiv⟩

/-- Concrete non-degenerate Green's identity witness on `ℤ²` at `Ω = {0}` with nonzero interior
and boundary contributions: for `f x = (x 0)^2 + 3` and `g = latticeNullExt {0} 1`, the interior
term is `12`, the boundary term is `-14`, and both sides of Green's identity equal `-2`. -/
lemma witness_latticeGreen_singleton_zero :
    let Ω : Finset (Fin 2 → ℤ) := {(0 : Fin 2 → ℤ)}
    let f : (Fin 2 → ℤ) → ℝ := fun x ↦ (x 0 : ℝ) ^ 2 + 3
    let g : (Fin 2 → ℤ) → ℝ := latticeNullExt Ω (fun _ ↦ (1 : ℝ))
    latticeDirichletForm Ω f g = -2 ∧
      -(∑ x ∈ Ω, f x * discreteLaplacian g x) = 12 ∧
      ∑ y ∈ latticeVertexBoundary Ω, f y * latticeNormalDeriv Ω g y = -14 := by
  intro Ω f g
  have hbd : latticeVertexBoundary Ω = SimpleGraph.intLatticeNeighbors (0 : Fin 2 → ℤ) :=
    latticeVertexBoundary_singleton (0 : Fin 2 → ℤ)
  have hlap : discreteLaplacian g (0 : Fin 2 → ℤ) = -4 :=
    witness_latticeDirichletEnergy_singleton_zero.2.1
  have hint : -(∑ x ∈ Ω, f x * discreteLaplacian g x) = 12 := by
    simp only [Ω, Finset.sum_singleton, hlap, f, Pi.zero_apply, Int.cast_zero]
    norm_num
  have hnorm : ∀ y ∈ latticeVertexBoundary Ω, latticeNormalDeriv Ω g y = -1 := by
    intro y hy
    have h0y : (SimpleGraph.intLatticeGraph 2).Adj y (0 : Fin 2 → ℤ) :=
      (SimpleGraph.mem_intLatticeNeighbors.mp (hbd ▸ hy)).symm
    have hfilt : Ω.filter ((SimpleGraph.intLatticeGraph 2).Adj y) = {(0 : Fin 2 → ℤ)} := by
      ext z
      simp only [Ω, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, hz ▸ h0y⟩⟩
    rw [latticeNormalDeriv_def, hfilt, Finset.sum_singleton]
    dsimp only [g]
    rw [latticeNullExt_eq_zero_of_mem_boundary hy,
      latticeNullExt_mem (Finset.mem_singleton_self (0 : Fin 2 → ℤ))]
    norm_num
  have hbdry : ∑ y ∈ latticeVertexBoundary Ω, f y * latticeNormalDeriv Ω g y = -14 := by
    have h1 :
        ∑ y ∈ latticeVertexBoundary Ω, f y * latticeNormalDeriv Ω g y =
          -(∑ y ∈ SimpleGraph.intLatticeNeighbors (0 : Fin 2 → ℤ), f y) := by
      rw [← Finset.sum_neg_distrib, ← hbd]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [hnorm y hy]
      ring
    rw [h1, sum_intLatticeNeighbors]
    simp only [Fin.sum_univ_two, f, zero_add, zero_sub, Pi.neg_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have hform : latticeDirichletForm Ω f g = -2 := by
    rw [latticeDirichletForm_eq_neg_sum_laplacian_add_boundary, hint, hbdry]
    norm_num
  exact ⟨hform, hint, hbdry⟩

end ConcreteWitnesses

end DiscreteBox
