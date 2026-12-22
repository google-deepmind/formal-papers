/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LatticeSobolev.Green
public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Integer Lattice Graphs, Sequence Embeddings, and Discrete $H^1$ Spaces

This module develops the foundational sequence-space and graph-analytic calculus on the
$N$-dimensional integer lattice $\mathbb{Z}^N$ (`Fin N → ℤ`), building on the canonical lattice
graph `SimpleGraph.intLatticeGraph` (`PaperLib.Combinatorics.Grid.IntLattice`), the discrete
Laplacian `PaperLib.DiscreteBox.discreteLaplacian`
(`PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs`), and the finite-domain Green calculus
(`PaperLib.Analysis.LatticeSobolev.Green`):

1. **Contractive $\ell^p \hookrightarrow \ell^q$ continuous linear inclusions**
   (`lp.continuousLinearMapOfLE`, `lp.norm_continuousLinearMapOfLE_le`) on arbitrary index types
   and real normed space families for $1 \le p \le q \le \infty$, built on Mathlib's
   `lp.inclusionLinearMap` and TauCeti's `lp.norm_le_norm_of_exponent_le`.
2. **Nearest-neighbor integer lattice graph** (`SimpleGraph.integerLatticeGraph N`, factored onto
   `SimpleGraph.intLatticeGraph N`), signed coordinate-unit characterization of adjacency, explicit
   finite neighbor sets `LatticeSobolev.latticeNeighbors N x` (factored onto
   `SimpleGraph.intLatticeNeighbors x`) of cardinality $2N$, and graph connectedness
   `SimpleGraph.connected_integerLatticeGraph N`.
3. **Discrete gradient, Dirichlet energy, and discrete Laplacian** (`LatticeSobolev.gradForm`,
   `LatticeSobolev.gradNormSq`, `LatticeSobolev.gradNorm`, `LatticeSobolev.dirichletEnergy`,
   `LatticeSobolev.gridLaplacian`, `LatticeSobolev.negGridLaplacian`), including $\ell^2$
   summability, the coordinate-difference identity
   `LatticeSobolev.dirichletEnergy_eq_sum_coord_diff`, modulus contraction, translation invariance,
   Dirac single-site energy, disjoint-$2$-neighborhood additivity, discrete integration by parts
   `LatticeSobolev.tsum_gradForm_eq_tsum_negGridLaplacian_mul`, bridges to
   `DiscreteBox.latticeDirichletForm` / `DiscreteBox.latticeDirichletEnergy`, and the discrete
   strong maximum principle `LatticeSobolev.pos_of_nonneg_of_negGridLaplacian_nonneg`.
4. **Discrete Sobolev Hilbert space** `LatticeSobolev.LatticeH1 N` equipped with its genuine $H^1$
   inner product $\langle u, v\rangle_{H^1} = \sum_x \Gamma(u, v)(x) + \sum_x u(x)v(x)$ and norm
   $\|u\|_{H^1} = (\mathcal{E}(u) + \|u\|_{\ell^2}^2)^{1/2}$, its continuous linear equivalence
   `LatticeSobolev.latticeH1EquivLp2 N : LatticeH1 N ≃L[ℝ] lp (fun _ : Fin N → ℤ ↦ ℝ) 2`,
   completeness, and density of finitely supported functions
   `LatticeSobolev.denseRange_finsuppToLatticeH1 N`.

## Main declarations

* `lp.continuousLinearMapOfLE`, `lp.norm_continuousLinearMapOfLE_le`:
  contractive continuous $\mathbb{R}$-linear inclusion `lp E p →L[ℝ] lp E q` for
  $1 \le p \le q \le \infty$.
* `SimpleGraph.integerLatticeGraph`, `SimpleGraph.integerLatticeGraph_adj_iff_exists_single`,
  `SimpleGraph.connected_integerLatticeGraph`: nearest-neighbor graph structure and connectedness
  of $\mathbb{Z}^N$.
* `LatticeSobolev.latticeNeighbors`, `LatticeSobolev.mem_latticeNeighbors_iff`,
  `LatticeSobolev.card_latticeNeighbors`:
  explicit $2N$-element neighbor `Finset` of each vertex $x \in \mathbb{Z}^N$.
* `LatticeSobolev.gradForm`, `LatticeSobolev.gradNormSq`, `LatticeSobolev.gradNorm`,
  `LatticeSobolev.dirichletEnergy`:
  discrete gradient form, pointwise gradient norm, and Dirichlet energy on $\mathbb{Z}^N$.
* `LatticeSobolev.dirichletEnergy_eq_sum_coord_diff`,
  `LatticeSobolev.dirichletEnergy_le_four_mul_tsum_sq`,
  `LatticeSobolev.dirichletEnergy_abs_le`, `LatticeSobolev.dirichletEnergy_translate`,
  `LatticeSobolev.dirichletEnergy_single`, `LatticeSobolev.dirichletEnergy_add_of_disjoint_adj`,
  `LatticeSobolev.tsum_gradForm_latticeNullExt_eq_latticeDirichletForm`,
  `LatticeSobolev.dirichletEnergy_latticeNullExt_eq_latticeDirichletEnergy`:
  calculus of the discrete Dirichlet energy and bridges to `DiscreteBox`.
* `LatticeSobolev.gridLaplacian`, `LatticeSobolev.negGridLaplacian`,
  `LatticeSobolev.tsum_gradForm_eq_tsum_negGridLaplacian_mul`,
  `LatticeSobolev.pos_of_nonneg_of_negGridLaplacian_nonneg`,
  `LatticeSobolev.pos_of_nonneg_of_gridLaplacian_le_zero`: discrete Laplacian, Green's identity, and
  strong maximum principle.
* `LatticeSobolev.LatticeH1`, `LatticeSobolev.latticeH1EquivLp2`,
  `LatticeSobolev.finsuppToLatticeH1`,
  `LatticeSobolev.denseRange_finsuppToLatticeH1`: the real Hilbert space $H^1(\mathbb{Z}^N)$, its
  continuous linear equivalence with $\ell^2(\mathbb{Z}^N)$, and density of finitely supported
  functions.

## References

* Zhentao He, Chao Ji, Yifan Tao, *Existence of normalized solutions to nonlinear Schrödinger
  equations on lattice graphs*, arXiv:2507.01591 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Contractive Continuous Linear Inclusion of `lp` Sequence Spaces -/

namespace lp

section NormOfLE

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]

variable (E) in
/-- For $1 \le p \le q \le \infty$, the canonical inclusion `lp E p →L[ℝ] lp E q` as a continuous
$\mathbb{R}$-linear contraction. -/
@[expose]
def continuousLinearMapOfLE [∀ i, NormedSpace ℝ (E i)]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    lp E p →L[ℝ] lp E q :=
  (lp.inclusionLinearMap ℝ E hpq).mkContinuous 1 fun u ↦ by
    have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    simpa only [one_mul, lp.inclusionLinearMap_apply] using
      lp.norm_le_norm_of_exponent_le hp hpq (f := u) (g := lp.inclusion hpq u)
        fun i ↦ by rw [lp.inclusion_apply]

variable (E) in
theorem continuousLinearMapOfLE_def [∀ i, NormedSpace ℝ (E i)]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    continuousLinearMapOfLE E hpq =
      (lp.inclusionLinearMap ℝ E hpq).mkContinuous 1 fun u ↦ by
        have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
        simpa only [one_mul, lp.inclusionLinearMap_apply] using
          lp.norm_le_norm_of_exponent_le hp hpq (f := u) (g := lp.inclusion hpq u)
            fun i ↦ by rw [lp.inclusion_apply] :=
  rfl

@[simp, grind =]
theorem coe_continuousLinearMapOfLE_apply [∀ i, NormedSpace ℝ (E i)]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (u : lp E p) :
    ⇑(continuousLinearMapOfLE E hpq u) = ⇑u := by
  rw [continuousLinearMapOfLE, LinearMap.mkContinuous_apply, lp.inclusionLinearMap_apply,
    lp.coe_inclusion]

/-- The continuous linear inclusion `lp.continuousLinearMapOfLE E hpq` has operator norm at
most $1$. -/
theorem norm_continuousLinearMapOfLE_le [∀ i, NormedSpace ℝ (E i)]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ‖continuousLinearMapOfLE E hpq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end NormOfLE

end lp

/-! ### 2. Nearest-Neighbor Integer Lattice Graph on `Fin N → ℤ` -/

namespace SimpleGraph

/-- The $N$-dimensional nearest-neighbor integer lattice graph on `Fin N → ℤ`, factored onto
`SimpleGraph.intLatticeGraph N` (where `x` and `y` are adjacent iff
$\sum_{i=1}^N |x_i - y_i| = 1$). -/
@[expose]
def integerLatticeGraph (N : ℕ) : SimpleGraph (Fin N → ℤ) :=
  intLatticeGraph N

/-- Definitional identification of `SimpleGraph.integerLatticeGraph` with
`SimpleGraph.intLatticeGraph`. -/
theorem integerLatticeGraph_eq_intLatticeGraph (N : ℕ) :
    integerLatticeGraph N = intLatticeGraph N :=
  rfl

theorem integerLatticeGraph_def (N : ℕ) :
    integerLatticeGraph N =
      { Adj := fun x y ↦ ∑ i : Fin N, |x i - y i| = 1
        symm := ⟨fun _ _ h ↦ by simpa only [abs_sub_comm] using h⟩
        loopless := ⟨fun x ↦ by simp⟩ } :=
  rfl

/-- Two vertices in `Fin N → ℤ` are adjacent in `integerLatticeGraph N` iff
$\sum_i |x_i - y_i| = 1$. -/
theorem integerLatticeGraph_adj_iff {N : ℕ} {x y : Fin N → ℤ} :
    (integerLatticeGraph N).Adj x y ↔ ∑ i : Fin N, |x i - y i| = 1 :=
  intLatticeGraph_adj

@[simp, grind =]
theorem integerLatticeGraph_adj_add_right {N : ℕ} (x y z : Fin N → ℤ) :
    (integerLatticeGraph N).Adj (x + z) (y + z) ↔ (integerLatticeGraph N).Adj x y :=
  (intLatticeTranslateIso z).map_adj_iff

/-- Two vertices `x, y : Fin N → ℤ` are adjacent in `integerLatticeGraph N` if and only if
`y = x + s • Pi.single i 1` for some coordinate `i : Fin N` and sign `s ∈ {1, -1}`. -/
theorem integerLatticeGraph_adj_iff_exists_single {N : ℕ} {x y : Fin N → ℤ} :
    (integerLatticeGraph N).Adj x y ↔
      ∃ (i : Fin N) (s : ℤ), (s = 1 ∨ s = -1) ∧ y = x + s • Pi.single i 1 := by
  rw [integerLatticeGraph_eq_intLatticeGraph, intLatticeGraph_adj_iff_exists_unique_coord]
  constructor
  · rintro ⟨i, heq, habs⟩
    refine ⟨i, y i - x i, ?_, ?_⟩
    · have h_abs : |y i - x i| = 1 := by rwa [abs_sub_comm]
      rcases abs_cases (y i - x i) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · ext j
      rcases eq_or_ne j i with rfl | hji
      · simp
      · have hij := heq j hji
        simp [hji, hij]
  · rintro ⟨i, s, hs, rfl⟩
    refine ⟨i, fun j hji ↦ by simp [hji], ?_⟩
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    simpa [sub_add_eq_sub_sub] using hs_abs

/-- For every dimension `N : ℕ`, the nearest-neighbor integer lattice graph on `Fin N → ℤ` is
connected. -/
theorem connected_integerLatticeGraph (N : ℕ) : (integerLatticeGraph N).Connected :=
  connected_intLatticeGraph N

end SimpleGraph

/-! ### 3. Neighbor Finsets, Discrete Gradient, Dirichlet Energy, and Discrete Laplacian -/

namespace LatticeSobolev

section Neighbors

/-- Explicit finite set of the $2N$ nearest neighbors $x \pm e_i$ of $x \in \mathbb{Z}^N$,
factored onto `SimpleGraph.intLatticeNeighbors`. -/
@[expose]
def latticeNeighbors (N : ℕ) (x : Fin N → ℤ) : Finset (Fin N → ℤ) :=
  SimpleGraph.intLatticeNeighbors x

/-- Definitional identification of `LatticeSobolev.latticeNeighbors` with
`SimpleGraph.intLatticeNeighbors`. -/
theorem latticeNeighbors_eq_intLatticeNeighbors (N : ℕ) (x : Fin N → ℤ) :
    latticeNeighbors N x = SimpleGraph.intLatticeNeighbors x :=
  rfl

theorem latticeNeighbors_def (N : ℕ) (x : Fin N → ℤ) :
    latticeNeighbors N x =
      Finset.univ.image fun p : Fin N × Bool ↦
        x + (if p.2 then (1 : ℤ) else -1) • Pi.single p.1 (1 : ℤ) := by
  ext y
  rw [latticeNeighbors_eq_intLatticeNeighbors, SimpleGraph.mem_intLatticeNeighbors,
    ← SimpleGraph.integerLatticeGraph_eq_intLatticeGraph,
    SimpleGraph.integerLatticeGraph_adj_iff_exists_single, Finset.mem_image]
  constructor
  · rintro ⟨i, s, rfl | rfl, rfl⟩
    · exact ⟨(i, true), Finset.mem_univ _, by simp⟩
    · exact ⟨(i, false), Finset.mem_univ _, by simp⟩
  · rintro ⟨⟨i, b⟩, _, rfl⟩
    refine ⟨i, if b then 1 else -1, ?_, rfl⟩
    cases b <;> simp

/-- A vertex `y` belongs to `latticeNeighbors N x` iff it is adjacent to `x` in
`SimpleGraph.integerLatticeGraph N`. -/
@[simp, grind =]
theorem mem_latticeNeighbors_iff {N : ℕ} {x y : Fin N → ℤ} :
    y ∈ latticeNeighbors N x ↔ (SimpleGraph.integerLatticeGraph N).Adj x y :=
  SimpleGraph.mem_intLatticeNeighbors

/-- Symmetry of membership in `latticeNeighbors N`. -/
theorem mem_latticeNeighbors_comm {N : ℕ} {x y : Fin N → ℤ} :
    y ∈ latticeNeighbors N x ↔ x ∈ latticeNeighbors N y := by
  simp only [mem_latticeNeighbors_iff, SimpleGraph.adj_comm]

/-- Summing over `latticeNeighbors N x` decomposes into forward and backward coordinate steps
$x + e_i$ and $x - e_i$ over `i : Fin N`. -/
theorem sum_latticeNeighbors {N : ℕ} {M : Type*} [AddCommMonoid M]
    (x : Fin N → ℤ) (f : (Fin N → ℤ) → M) :
    ∑ y ∈ latticeNeighbors N x, f y =
      ∑ i : Fin N, (f (x + Pi.single i 1) + f (x - Pi.single i 1)) :=
  DiscreteBox.sum_intLatticeNeighbors f x

/-- Every vertex $x \in \mathbb{Z}^N$ has exactly $2N$ nearest neighbors. -/
@[simp, grind =]
theorem card_latticeNeighbors (N : ℕ) (x : Fin N → ℤ) :
    (latticeNeighbors N x).card = 2 * N :=
  SimpleGraph.card_intLatticeNeighbors x

/-- Nearest-neighbor sets commute with lattice translation. -/
theorem latticeNeighbors_add (N : ℕ) (x z : Fin N → ℤ) :
    latticeNeighbors N (x + z) = (latticeNeighbors N x).image (· + z) := by
  ext y
  simp only [mem_latticeNeighbors_iff, Finset.mem_image]
  refine ⟨fun h ↦ ⟨y - z, ?_, sub_add_cancel y z⟩, ?_⟩
  · have h' : (SimpleGraph.integerLatticeGraph N).Adj (x + z) (y - z + z) := by
      rwa [sub_add_cancel]
    exact (SimpleGraph.integerLatticeGraph_adj_add_right x (y - z) z).mp h'
  · rintro ⟨w, hw, rfl⟩
    exact (SimpleGraph.integerLatticeGraph_adj_add_right x w z).mpr hw

end Neighbors

/-! ### 3a. Pointwise Bilinear Gradient Form and Gradient Norm -/

section PointwiseGradient

/-- Pointwise bilinear discrete gradient form
$\Gamma(u, v)(x) = \frac{1}{2} \sum_{y \sim x} (u(y) - u(x))(v(y) - v(x))$ on $\mathbb{Z}^N$. -/
@[expose]
def gradForm {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y ∈ latticeNeighbors N x, (u y - u x) * (v y - v x)

theorem gradForm_def {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm u v x = (1 / 2 : ℝ) * ∑ y ∈ latticeNeighbors N x, (u y - u x) * (v y - v x) := rfl

/-- Symmetry $\Gamma(u, v)(x) = \Gamma(v, u)(x)$ of the discrete gradient form. -/
theorem gradForm_comm {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm u v x = gradForm v u x := by
  simp only [gradForm_def]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

@[simp, grind =] theorem gradForm_zero_left {N : ℕ} (v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm 0 v x = 0 := by simp [gradForm_def]

@[simp, grind =] theorem gradForm_zero_right {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm u 0 x = 0 := by simp [gradForm_def]

/-- Additivity of `gradForm` in its first argument. -/
theorem gradForm_add_left {N : ℕ} (u₁ u₂ v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm (u₁ + u₂) v x = gradForm u₁ v x + gradForm u₂ v x := by
  simp only [gradForm_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Additivity of `gradForm` in its second argument. -/
theorem gradForm_add_right {N : ℕ} (u v₁ v₂ : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm u (v₁ + v₂) x = gradForm u v₁ x + gradForm u v₂ x := by
  rw [gradForm_comm, gradForm_add_left, gradForm_comm v₁, gradForm_comm v₂]

@[simp, grind =] theorem gradForm_smul_left {N : ℕ} (c : ℝ) (u v : (Fin N → ℤ) → ℝ)
    (x : Fin N → ℤ) : gradForm (c • u) v x = c * gradForm u v x := by
  simp only [gradForm_def, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm c (1 / 2 : ℝ), mul_assoc]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem gradForm_smul_right {N : ℕ} (c : ℝ) (u v : (Fin N → ℤ) → ℝ)
    (x : Fin N → ℤ) : gradForm u (c • v) x = c * gradForm u v x := by
  rw [gradForm_comm, gradForm_smul_left, gradForm_comm]

@[simp, grind =] theorem gradForm_neg_left {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm (-u) v x = -gradForm u v x := by simpa using gradForm_smul_left (-1 : ℝ) u v x

@[simp, grind =] theorem gradForm_neg_right {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm u (-v) x = -gradForm u v x := by simpa using gradForm_smul_right (-1 : ℝ) u v x

/-- Subtraction in the first argument of `gradForm`. -/
theorem gradForm_sub_left {N : ℕ} (u₁ u₂ v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm (u₁ - u₂) v x = gradForm u₁ v x - gradForm u₂ v x := by
  rw [sub_eq_add_neg, gradForm_add_left, gradForm_neg_left, sub_eq_add_neg]

/-- Subtraction in the second argument of `gradForm`. -/
theorem gradForm_sub_right {N : ℕ} (u v₁ v₂ : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm u (v₁ - v₂) x = gradForm u v₁ x - gradForm u v₂ x := by
  rw [sub_eq_add_neg, gradForm_add_right, gradForm_neg_right, sub_eq_add_neg]

@[simp] theorem gradForm_const_left {N : ℕ} (c : ℝ) (v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradForm (fun _ ↦ c) v x = 0 := by simp [gradForm_def]

@[simp] theorem gradForm_const_right {N : ℕ} (u : (Fin N → ℤ) → ℝ) (c : ℝ) (x : Fin N → ℤ) :
    gradForm u (fun _ ↦ c) x = 0 := by simp [gradForm_def]

/-- Translation covariance of `gradForm`. -/
theorem gradForm_translate {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (z x : Fin N → ℤ) :
    gradForm (fun w ↦ u (w + z)) (fun w ↦ v (w + z)) x = gradForm u v (x + z) := by
  simp only [gradForm_def, sum_latticeNeighbors]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h1 : x + Pi.single i 1 + z = x + z + Pi.single i 1 := by abel
  have h2 : x - Pi.single i 1 + z = x + z - Pi.single i 1 := by abel
  rw [h1, h2]

/-- Pointwise squared discrete gradient norm $\Gamma(u, u)(x)$. -/
@[expose]
def gradNormSq {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) : ℝ :=
  gradForm u u x

theorem gradNormSq_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradNormSq u x = gradForm u u x := rfl

/-- Explicit sum-of-squares formula
$\Gamma(u, u)(x) = \frac{1}{2} \sum_{y \sim x} (u(y) - u(x))^2$. -/
theorem gradNormSq_eq {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradNormSq u x = (1 / 2 : ℝ) * ∑ y ∈ latticeNeighbors N x, (u y - u x) ^ 2 := by
  simp [gradNormSq_def, gradForm_def, sq]

/-- Pointwise nonnegativity $0 \le \Gamma(u, u)(x)$. -/
theorem gradNormSq_nonneg {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    0 ≤ gradNormSq u x := by
  rw [gradNormSq_eq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem gradNormSq_zero {N : ℕ} (x : Fin N → ℤ) :
    gradNormSq (0 : (Fin N → ℤ) → ℝ) x = 0 := by simp [gradNormSq_def]

@[simp, grind =]
theorem gradNormSq_neg {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradNormSq (-u) x = gradNormSq u x := by simp [gradNormSq_def]

/-- Quadratic scaling of `gradNormSq` under scalar multiplication. -/
theorem gradNormSq_smul {N : ℕ} (c : ℝ) (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradNormSq (c • u) x = c ^ 2 * gradNormSq u x := by
  rw [gradNormSq_def, gradForm_smul_left, gradForm_smul_right, ← mul_assoc, sq, gradNormSq_def]

@[simp]
theorem gradNormSq_const {N : ℕ} (c : ℝ) (x : Fin N → ℤ) :
    gradNormSq (fun _ : Fin N → ℤ ↦ c) x = 0 := by simp [gradNormSq_def]

/-- Translation covariance of `gradNormSq`. -/
theorem gradNormSq_translate {N : ℕ} (u : (Fin N → ℤ) → ℝ) (z x : Fin N → ℤ) :
    gradNormSq (fun w ↦ u (w + z)) x = gradNormSq u (x + z) :=
  gradForm_translate u u z x

/-- Pointwise modulus contraction $\Gamma(|u|, |u|)(x) \le \Gamma(u, u)(x)$. -/
theorem gradNormSq_abs_le {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradNormSq (fun z ↦ |u z|) x ≤ gradNormSq u x := by
  rw [gradNormSq_eq, gradNormSq_eq]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ ↦ sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub (u y) (u x)))
    (by positivity)

/-- Pointwise discrete gradient norm $|\nabla u|(x) = \sqrt{\Gamma(u, u)(x)}$. -/
@[expose]
def gradNorm {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) : ℝ :=
  Real.sqrt (gradNormSq u x)

theorem gradNorm_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradNorm u x = Real.sqrt (gradNormSq u x) := rfl

/-- Pointwise nonnegativity $0 \le |\nabla u|(x)$. -/
theorem gradNorm_nonneg {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    0 ≤ gradNorm u x := Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_gradNorm {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    (gradNorm u x) ^ 2 = gradNormSq u x :=
  Real.sq_sqrt (gradNormSq_nonneg u x)

@[simp, grind =]
theorem gradNorm_zero {N : ℕ} (x : Fin N → ℤ) :
    gradNorm (0 : (Fin N → ℤ) → ℝ) x = 0 := by simp [gradNorm_def]

@[simp, grind =]
theorem gradNorm_neg {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradNorm (-u) x = gradNorm u x := by simp [gradNorm_def]

/-- Positive homogeneity $|\nabla (c \cdot u)|(x) = |c|\,|\nabla u|(x)$. -/
theorem gradNorm_smul {N : ℕ} (c : ℝ) (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradNorm (c • u) x = |c| * gradNorm u x := by
  rw [gradNorm_def, gradNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← gradNorm_def]

/-- Pointwise modulus contraction $|\nabla |u||(x) \le |\nabla u|(x)$. -/
theorem gradNorm_abs_le {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gradNorm (fun z ↦ |u z|) x ≤ gradNorm u x :=
  Real.sqrt_le_sqrt (gradNormSq_abs_le u x)

end PointwiseGradient

/-! ### 3b. Discrete Dirichlet Energy and Coordinate-Difference Decomposition -/

section DirichletEnergy

/-- Discrete Dirichlet energy $\mathcal{E}(u) = \sum_{x \in \mathbb{Z}^N} \Gamma(u, u)(x)$. -/
@[expose]
def dirichletEnergy {N : ℕ} (u : (Fin N → ℤ) → ℝ) : ℝ :=
  ∑' x : Fin N → ℤ, gradNormSq u x

theorem dirichletEnergy_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    dirichletEnergy u = ∑' x : Fin N → ℤ, gradNormSq u x := rfl

/-- Nonnegativity $0 \le \mathcal{E}(u)$ of the discrete Dirichlet energy. -/
theorem dirichletEnergy_nonneg {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    0 ≤ dirichletEnergy u :=
  tsum_nonneg fun x ↦ gradNormSq_nonneg u x

@[simp, grind =]
theorem dirichletEnergy_zero {N : ℕ} :
    dirichletEnergy (0 : (Fin N → ℤ) → ℝ) = 0 := by simp [dirichletEnergy_def]

@[simp, grind =]
theorem dirichletEnergy_neg {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    dirichletEnergy (-u) = dirichletEnergy u := by simp [dirichletEnergy_def]

/-- Quadratic scaling $\mathcal{E}(c \cdot u) = c^2 \mathcal{E}(u)$. -/
theorem dirichletEnergy_smul {N : ℕ} (c : ℝ) (u : (Fin N → ℤ) → ℝ) :
    dirichletEnergy (c • u) = c ^ 2 * dirichletEnergy u := by
  simp_rw [dirichletEnergy_def, gradNormSq_smul, tsum_mul_left]

@[simp]
theorem dirichletEnergy_const {N : ℕ} (c : ℝ) :
    dirichletEnergy (fun _ : Fin N → ℤ ↦ c) = 0 := by simp [dirichletEnergy_def]

/-- Translation invariance $\mathcal{E}(u(\cdot + z)) = \mathcal{E}(u)$ of the discrete Dirichlet
energy. -/
theorem dirichletEnergy_translate {N : ℕ} (u : (Fin N → ℤ) → ℝ) (z : Fin N → ℤ) :
    dirichletEnergy (fun x ↦ u (x + z)) = dirichletEnergy u := by
  simp_rw [dirichletEnergy_def, gradNormSq_translate]
  exact (Equiv.addRight z).tsum_eq (gradNormSq u)

private lemma summable_sq_of_memℓp_two {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    Summable fun x : Fin N → ℤ ↦ (u x) ^ 2 := by
  have h := hu.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma summable_sq_shift_of_memℓp_two {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (z : Fin N → ℤ) :
    Summable fun x : Fin N → ℤ ↦ (u (x + z)) ^ 2 :=
  (Equiv.addRight z).summable_iff.mpr (summable_sq_of_memℓp_two hu)

/-- For $u \in \ell^2(\mathbb{Z}^N)$ and each coordinate $i$, the squared forward difference
$x \mapsto (u(x + e_i) - u(x))^2$ is summable. -/
theorem summable_sq_coord_diff {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (i : Fin N) :
    Summable fun x : Fin N → ℤ ↦ (u (x + Pi.single i 1) - u x) ^ 2 := by
  refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun x ↦ by nlinarith [sq_nonneg (u (x + Pi.single i 1) + u x)])
    (((summable_sq_shift_of_memℓp_two hu (Pi.single i 1)).add
      (summable_sq_of_memℓp_two hu)).mul_left 2)

private lemma summable_sq_backward_diff {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (i : Fin N) :
    Summable fun x : Fin N → ℤ ↦ (u (x - Pi.single i 1) - u x) ^ 2 := by
  refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    (((summable_sq_shift_of_memℓp_two hu (-Pi.single i 1)).add
      (summable_sq_of_memℓp_two hu)).mul_left 2)
  simp only [← sub_eq_add_neg]
  nlinarith [sq_nonneg (u (x - Pi.single i 1) + u x)]

/-- If $u \in \ell^2(\mathbb{Z}^N)$, then `gradNormSq u` is summable on $\mathbb{Z}^N$. -/
theorem summable_gradNormSq {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    Summable (gradNormSq u) := by
  have heq : gradNormSq u = fun x ↦ (1 / 2 : ℝ) *
      ∑ i : Fin N, ((u (x + Pi.single i 1) - u x) ^ 2 + (u (x - Pi.single i 1) - u x) ^ 2) :=
    funext fun x ↦ by rw [gradNormSq_eq, sum_latticeNeighbors]
  rw [heq]
  exact (summable_sum fun i _ ↦
    (summable_sq_coord_diff hu i).add (summable_sq_backward_diff hu i)).mul_left (1 / 2 : ℝ)

private lemma summable_mul_coord_diff {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hv : Memℓp v 2) (i : Fin N) :
    Summable fun x : Fin N → ℤ ↦
      (u (x + Pi.single i 1) - u x) * (v (x + Pi.single i 1) - v x) := by
  refine .of_norm_bounded ((summable_sq_coord_diff hu i).add (summable_sq_coord_diff hv i))
    fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|u (x + Pi.single i 1) - u x| - |v (x + Pi.single i 1) - v x|),
    sq_abs (u (x + Pi.single i 1) - u x), sq_abs (v (x + Pi.single i 1) - v x)]

private lemma summable_mul_backward_diff {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hv : Memℓp v 2) (i : Fin N) :
    Summable fun x : Fin N → ℤ ↦
      (u (x - Pi.single i 1) - u x) * (v (x - Pi.single i 1) - v x) := by
  refine .of_norm_bounded ((summable_sq_backward_diff hu i).add (summable_sq_backward_diff hv i))
    fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|u (x - Pi.single i 1) - u x| - |v (x - Pi.single i 1) - v x|),
    sq_abs (u (x - Pi.single i 1) - u x), sq_abs (v (x - Pi.single i 1) - v x)]

/-- If $u, v \in \ell^2(\mathbb{Z}^N)$, then `gradForm u v` is summable on $\mathbb{Z}^N$. -/
theorem summable_gradForm {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hv : Memℓp v 2) :
    Summable (gradForm u v) := by
  have heq : gradForm u v = fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin N,
      ((u (x + Pi.single i 1) - u x) * (v (x + Pi.single i 1) - v x) +
       (u (x - Pi.single i 1) - u x) * (v (x - Pi.single i 1) - v x)) :=
    funext fun x ↦ by rw [gradForm_def, sum_latticeNeighbors]
  rw [heq]
  exact (summable_sum fun i _ ↦
    (summable_mul_coord_diff hu hv i).add (summable_mul_backward_diff hu hv i)).mul_left
      (1 / 2 : ℝ)

/-- Bilinear coordinate-difference decomposition of $\sum_x \Gamma(u, v)(x)$ for
$u, v \in \ell^2(\mathbb{Z}^N)$. -/
theorem tsum_gradForm_eq_sum_coord_diff {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hv : Memℓp v 2) :
    ∑' x : Fin N → ℤ, gradForm u v x =
      ∑ i : Fin N, ∑' x : Fin N → ℤ,
        (u (x + Pi.single i 1) - u x) * (v (x + Pi.single i 1) - v x) := by
  have hback : ∀ i : Fin N,
      (∑' x : Fin N → ℤ, (u (x - Pi.single i 1) - u x) * (v (x - Pi.single i 1) - v x)) =
        ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) * (v (x + Pi.single i 1) - v x) := by
    intro i
    rw [← (Equiv.addRight (Pi.single i (1 : ℤ))).tsum_eq]
    refine tsum_congr fun x ↦ ?_
    change (u (x + Pi.single i 1 - Pi.single i 1) - u (x + Pi.single i 1)) *
        (v (x + Pi.single i 1 - Pi.single i 1) - v (x + Pi.single i 1)) = _
    rw [add_sub_cancel_right]
    ring
  simp_rw [gradForm_def, sum_latticeNeighbors, tsum_mul_left]
  rw [Summable.tsum_finsetSum fun i _ ↦
    (summable_mul_coord_diff hu hv i).add (summable_mul_backward_diff hu hv i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(summable_mul_coord_diff hu hv i).tsum_add (summable_mul_backward_diff hu hv i), hback i]
  ring

/-- Coordinate-difference identity for the discrete Dirichlet energy: for every
$u \in \ell^2(\mathbb{Z}^N)$,
$\mathcal{E}(u) = \sum_{i=1}^N \sum_{x \in \mathbb{Z}^N} (u(x + e_i) - u(x))^2$. -/
theorem dirichletEnergy_eq_sum_coord_diff {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    dirichletEnergy u =
      ∑ i : Fin N, ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2 := by
  simpa only [dirichletEnergy_def, gradNormSq_def, sq] using tsum_gradForm_eq_sum_coord_diff hu hu

/-- Upper bound $\mathcal{E}(u) \le 4N \sum_{x \in \mathbb{Z}^N} u(x)^2$ for every
$u \in \ell^2(\mathbb{Z}^N)$. -/
theorem dirichletEnergy_le_four_mul_tsum_sq {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    dirichletEnergy u ≤ 4 * (N : ℝ) * ∑' x : Fin N → ℤ, (u x) ^ 2 := by
  rw [dirichletEnergy_eq_sum_coord_diff hu]
  have hcoord : ∀ i : Fin N,
      (∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) ≤
        4 * ∑' x : Fin N → ℤ, (u x) ^ 2 := fun i ↦ by
    have hshift : (∑' x : Fin N → ℤ, (u (x + Pi.single i 1)) ^ 2) =
        ∑' x : Fin N → ℤ, (u x) ^ 2 :=
      (Equiv.addRight (Pi.single i (1 : ℤ))).tsum_eq fun x ↦ (u x) ^ 2
    calc
      (∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2)
          ≤ ∑' x : Fin N → ℤ, 2 * ((u (x + Pi.single i 1)) ^ 2 + (u x) ^ 2) :=
        (summable_sq_coord_diff hu i).tsum_le_tsum
          (fun x ↦ by nlinarith [sq_nonneg (u (x + Pi.single i 1) + u x)])
          (((summable_sq_shift_of_memℓp_two hu (Pi.single i 1)).add
            (summable_sq_of_memℓp_two hu)).mul_left 2)
      _ = 2 * ((∑' x : Fin N → ℤ, (u (x + Pi.single i 1)) ^ 2) +
            ∑' x : Fin N → ℤ, (u x) ^ 2) := by
        rw [tsum_mul_left, (summable_sq_shift_of_memℓp_two hu (Pi.single i 1)).tsum_add
          (summable_sq_of_memℓp_two hu)]
      _ = 4 * ∑' x : Fin N → ℤ, (u x) ^ 2 := by rw [hshift]; ring
  calc
    ∑ i : Fin N, ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2
        ≤ ∑ _i : Fin N, 4 * ∑' x : Fin N → ℤ, (u x) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 4 * (N : ℝ) * ∑' x : Fin N → ℤ, (u x) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Modulus contraction $\mathcal{E}(|u|) \le \mathcal{E}(u)$ for $u \in \ell^2(\mathbb{Z}^N)$. -/
theorem dirichletEnergy_abs_le {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    dirichletEnergy (fun x ↦ |u x|) ≤ dirichletEnergy u :=
  (summable_gradNormSq hu.norm).tsum_le_tsum (fun x ↦ gradNormSq_abs_le u x)
    (summable_gradNormSq hu)

/-- Exact Dirichlet energy $\mathcal{E}(c\,\delta_{x_0}) = 2Nc^2$ of a single-site spike. -/
@[simp, grind =]
theorem dirichletEnergy_single {N : ℕ} (c : ℝ) (x₀ : Fin N → ℤ) :
    dirichletEnergy (Pi.single x₀ c) = 2 * (N : ℝ) * c ^ 2 := by
  let f : (Fin N → ℤ) → ℝ := Pi.single x₀ c
  have hfin : Set.Finite {x : Fin N → ℤ | f x ≠ 0} :=
    (Set.finite_singleton x₀).subset fun x hx ↦ by
      by_contra hne
      exact hx (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hne c)
  have hu : Memℓp f 2 := (memℓp_zero hfin).of_exponent_ge bot_le
  change dirichletEnergy f = _
  rw [dirichletEnergy_eq_sum_coord_diff hu]
  have hcoord : ∀ i : Fin N,
      (∑' x : Fin N → ℤ, (f (x + Pi.single i 1) - f x) ^ 2) = 2 * c ^ 2 := fun i ↦ by
    have hne_pts : x₀ ≠ x₀ - Pi.single i 1 := fun heq ↦ by
      have hi := congrFun heq i
      simp at hi
      omega
    rw [tsum_eq_sum (s := ({x₀, x₀ - Pi.single i 1} : Finset (Fin N → ℤ)))]
    · rw [Finset.sum_pair hne_pts]
      have hx1 : x₀ + Pi.single i 1 ≠ x₀ := fun heq ↦ by
        have hi := congrFun heq i
        simp at hi
      have h1 : f (x₀ + Pi.single i 1) = 0 := Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hx1 c
      have h2 : f x₀ = c := Pi.single_eq_same (M := fun _ ↦ ℝ) x₀ c
      have h3 : f (x₀ - Pi.single i 1 + Pi.single i 1) = c := by rw [sub_add_cancel]; exact h2
      have h4 : f (x₀ - Pi.single i 1) = 0 :=
        Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hne_pts.symm c
      rw [h1, h2, h3, h4]
      ring
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hx1 : x + Pi.single i 1 ≠ x₀ := fun h ↦ hx.2 (eq_sub_of_add_eq h)
      have h1 : f (x + Pi.single i 1) = 0 := Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hx1 c
      have h2 : f x = 0 := Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hx.1 c
      rw [h1, h2]
      ring
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- If the supports of `u` and `v` are disjoint and have no adjacent vertex pairs, then
`gradForm u v` vanishes identically. -/
theorem gradForm_eq_zero_of_disjoint_adj {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hdisj : ∀ x y, u x ≠ 0 → v y ≠ 0 →
      x ≠ y ∧ ¬ (SimpleGraph.integerLatticeGraph N).Adj x y)
    (x : Fin N → ℤ) :
    gradForm u v x = 0 := by
  rw [gradForm_def]
  suffices ∑ y ∈ latticeNeighbors N x, (u y - u x) * (v y - v x) = 0 by simp [this]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hadj : (SimpleGraph.integerLatticeGraph N).Adj x y := mem_latticeNeighbors_iff.mp hy
  have huy_vy : u y * v y = 0 := by
    by_contra h; rcases mul_ne_zero_iff.mp h with ⟨huy, hvy⟩; exact (hdisj y y huy hvy).1 rfl
  have hux_vx : u x * v x = 0 := by
    by_contra h; rcases mul_ne_zero_iff.mp h with ⟨hux, hvx⟩; exact (hdisj x x hux hvx).1 rfl
  have huy_vx : u y * v x = 0 := by
    by_contra h; rcases mul_ne_zero_iff.mp h with ⟨huy, hvx⟩
    exact (hdisj y x huy hvx).2 hadj.symm
  have hux_vy : u x * v y = 0 := by
    by_contra h; rcases mul_ne_zero_iff.mp h with ⟨hux, hvy⟩; exact (hdisj x y hux hvy).2 hadj
  linear_combination huy_vy - huy_vx - hux_vy + hux_vx

/-- Additivity $\mathcal{E}(u + v) = \mathcal{E}(u) + \mathcal{E}(v)$ for
$u, v \in \ell^2(\mathbb{Z}^N)$ whose supports are disjoint and contain no adjacent vertices. -/
theorem dirichletEnergy_add_of_disjoint_adj {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hv : Memℓp v 2)
    (hdisj : ∀ x y, u x ≠ 0 → v y ≠ 0 →
      x ≠ y ∧ ¬ (SimpleGraph.integerLatticeGraph N).Adj x y) :
    dirichletEnergy (u + v) = dirichletEnergy u + dirichletEnergy v := by
  have hpt : gradNormSq (u + v) = fun x ↦ gradNormSq u x + gradNormSq v x := funext fun x ↦ by
    rw [gradNormSq_def, gradForm_add_left, gradForm_add_right, gradForm_add_right,
      gradForm_comm v u, gradForm_eq_zero_of_disjoint_adj hdisj x]
    simp [gradNormSq_def]
  rw [dirichletEnergy_def, hpt, (summable_gradNormSq hu).tsum_add (summable_gradNormSq hv),
    ← dirichletEnergy_def, ← dirichletEnergy_def]

/-- For any finite domain `Ω : Finset (Fin N → ℤ)` and functions `f g : (Fin N → ℤ) → ℝ`,
summing `gradForm` of the null extensions equals `DiscreteBox.latticeDirichletForm` of the
null extensions. -/
theorem tsum_gradForm_latticeNullExt_eq_latticeDirichletForm {N : ℕ}
    (Ω : Finset (Fin N → ℤ)) (f g : (Fin N → ℤ) → ℝ) :
    ∑' x : Fin N → ℤ,
      gradForm (DiscreteBox.latticeNullExt Ω f) (DiscreteBox.latticeNullExt Ω g) x =
      DiscreteBox.latticeDirichletForm Ω
        (DiscreteBox.latticeNullExt Ω f) (DiscreteBox.latticeNullExt Ω g) := by
  let u := DiscreteBox.latticeNullExt Ω f
  let v := DiscreteBox.latticeNullExt Ω g
  have h1 :
      ∑' x : Fin N → ℤ, gradForm u v x =
        (1 / 2 : ℝ) * ∑' x : Fin N → ℤ,
          ∑ y ∈ SimpleGraph.intLatticeNeighbors x, (u y - u x) * (v y - v x) := by
    simp_rw [gradForm_def, latticeNeighbors_eq_intLatticeNeighbors, tsum_mul_left]
  rw [h1, DiscreteBox.tsum_edgeDiff_mul_eq_neg_tsum_laplacian_of_finite_support
    (DiscreteBox.finite_support_latticeNullExt Ω f) v]
  have h2 :
      ∑' x : Fin N → ℤ, u x * PaperLib.DiscreteBox.discreteLaplacian v x =
        ∑ x ∈ Ω, u x * PaperLib.DiscreteBox.discreteLaplacian v x :=
    tsum_eq_sum fun x hx ↦ by
      simp [u, DiscreteBox.latticeNullExt_notMem hx]
  rw [h2]
  exact (DiscreteBox.latticeDirichletForm_eq_neg_sum_laplacian_of_zero_boundary
    (fun _ hy ↦ DiscreteBox.latticeNullExt_eq_zero_of_mem_boundary hy) v).symm

/-- For any finite domain `Ω : Finset (Fin N → ℤ)` and `f : (Fin N → ℤ) → ℝ`, the whole-lattice
Dirichlet energy of `DiscreteBox.latticeNullExt Ω f` equals
`DiscreteBox.latticeDirichletEnergy Ω (DiscreteBox.latticeNullExt Ω f)`. -/
theorem dirichletEnergy_latticeNullExt_eq_latticeDirichletEnergy {N : ℕ}
    (Ω : Finset (Fin N → ℤ)) (f : (Fin N → ℤ) → ℝ) :
    dirichletEnergy (DiscreteBox.latticeNullExt Ω f) =
      DiscreteBox.latticeDirichletEnergy Ω (DiscreteBox.latticeNullExt Ω f) :=
  tsum_gradForm_latticeNullExt_eq_latticeDirichletForm Ω f f

/-- When `f` and `g` vanish on `DiscreteBox.latticeVertexBoundary Ω`, summing `gradForm` of their
null extensions equals `DiscreteBox.latticeDirichletForm Ω f g`. -/
theorem tsum_gradForm_latticeNullExt_eq_latticeDirichletForm_of_zero_boundary {N : ℕ}
    {Ω : Finset (Fin N → ℤ)} {f g : (Fin N → ℤ) → ℝ}
    (hf : ∀ y ∈ DiscreteBox.latticeVertexBoundary Ω, f y = 0)
    (hg : ∀ y ∈ DiscreteBox.latticeVertexBoundary Ω, g y = 0) :
    ∑' x : Fin N → ℤ,
      gradForm (DiscreteBox.latticeNullExt Ω f) (DiscreteBox.latticeNullExt Ω g) x =
      DiscreteBox.latticeDirichletForm Ω f g := by
  rw [tsum_gradForm_latticeNullExt_eq_latticeDirichletForm]
  refine DiscreteBox.latticeDirichletForm_congr (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases DiscreteBox.mem_latticeClosure.mp hx with hxΩ | hxb
    · exact DiscreteBox.latticeNullExt_mem hxΩ
    · rw [DiscreteBox.latticeNullExt_eq_zero_of_mem_boundary hxb, hf x hxb]
  · rcases DiscreteBox.mem_latticeClosure.mp hx with hxΩ | hxb
    · exact DiscreteBox.latticeNullExt_mem hxΩ
    · rw [DiscreteBox.latticeNullExt_eq_zero_of_mem_boundary hxb, hg x hxb]

/-- When `f` vanishes on `DiscreteBox.latticeVertexBoundary Ω`, the Dirichlet energy of its null
extension equals `DiscreteBox.latticeDirichletEnergy Ω f`. -/
theorem dirichletEnergy_latticeNullExt_eq_latticeDirichletEnergy_of_zero_boundary {N : ℕ}
    {Ω : Finset (Fin N → ℤ)} {f : (Fin N → ℤ) → ℝ}
    (hf : ∀ y ∈ DiscreteBox.latticeVertexBoundary Ω, f y = 0) :
    dirichletEnergy (DiscreteBox.latticeNullExt Ω f) =
      DiscreteBox.latticeDirichletEnergy Ω f :=
  tsum_gradForm_latticeNullExt_eq_latticeDirichletForm_of_zero_boundary hf hf

end DirichletEnergy

/-! ### 3c. Discrete Laplacian, Green's Identity, and Strong Maximum Principle -/

section Laplacian

/-- Discrete Laplacian $(\Delta u)(x) = \sum_{y \sim x} (u(y) - u(x))$ on $\mathbb{Z}^N$,
factored onto `PaperLib.DiscreteBox.discreteLaplacian`. -/
@[expose]
def gridLaplacian {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) : ℝ :=
  PaperLib.DiscreteBox.discreteLaplacian u x

/-- Definitional identification of `LatticeSobolev.gridLaplacian` with
`PaperLib.DiscreteBox.discreteLaplacian`. -/
theorem gridLaplacian_eq_discreteLaplacian {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gridLaplacian u x = PaperLib.DiscreteBox.discreteLaplacian u x := rfl

theorem gridLaplacian_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    gridLaplacian u x = ∑ y ∈ latticeNeighbors N x, (u y - u x) :=
  DiscreteBox.discreteLaplacian_eq_sum_intLatticeNeighbors u x

/-- Negative discrete Laplacian $(-\Delta u)(x) = \sum_{y \sim x} (u(x) - u(y))$ on
$\mathbb{Z}^N$, factored onto `-PaperLib.DiscreteBox.discreteLaplacian`. -/
@[expose]
def negGridLaplacian {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) : ℝ :=
  -PaperLib.DiscreteBox.discreteLaplacian u x

/-- Definitional identification of `LatticeSobolev.negGridLaplacian` with
`-PaperLib.DiscreteBox.discreteLaplacian`. -/
theorem negGridLaplacian_eq_neg_discreteLaplacian {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    negGridLaplacian u x = -PaperLib.DiscreteBox.discreteLaplacian u x := rfl

theorem negGridLaplacian_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    negGridLaplacian u x = ∑ y ∈ latticeNeighbors N x, (u x - u y) := by
  rw [negGridLaplacian_eq_neg_discreteLaplacian,
    DiscreteBox.discreteLaplacian_eq_sum_intLatticeNeighbors, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- `negGridLaplacian` is the pointwise negation of `gridLaplacian`. -/
theorem negGridLaplacian_eq_neg_gridLaplacian {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    negGridLaplacian u x = -gridLaplacian u x := rfl

/-- Explicit degree-minus-neighbor-sum expansion
$(-\Delta u)(x) = 2N u(x) - \sum_{y \sim x} u(y)$. -/
theorem negGridLaplacian_eq_two_mul_sub_sum {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    negGridLaplacian u x = 2 * (N : ℝ) * u x - ∑ y ∈ latticeNeighbors N x, u y := by
  rw [negGridLaplacian_eq_neg_discreteLaplacian,
    DiscreteBox.discreteLaplacian_eq_sum_neighbors_sub]
  simp [latticeNeighbors_eq_intLatticeNeighbors]

@[simp, grind =]
theorem gridLaplacian_zero {N : ℕ} (x : Fin N → ℤ) :
    gridLaplacian (0 : (Fin N → ℤ) → ℝ) x = 0 :=
  PaperLib.DiscreteBox.discreteLaplacian_zero x

@[simp, grind =]
theorem negGridLaplacian_zero {N : ℕ} (x : Fin N → ℤ) :
    negGridLaplacian (0 : (Fin N → ℤ) → ℝ) x = 0 := by
  simp [negGridLaplacian_eq_neg_gridLaplacian]

/-- Additivity of `negGridLaplacian`. -/
theorem negGridLaplacian_add {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    negGridLaplacian (u + v) x = negGridLaplacian u x + negGridLaplacian v x := by
  simp only [negGridLaplacian_eq_neg_discreteLaplacian,
    PaperLib.DiscreteBox.discreteLaplacian_add]
  ring

@[simp, grind =]
theorem negGridLaplacian_smul {N : ℕ} (c : ℝ) (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    negGridLaplacian (c • u) x = c * negGridLaplacian u x := by
  simp only [negGridLaplacian_eq_neg_discreteLaplacian,
    PaperLib.DiscreteBox.discreteLaplacian_smul, smul_eq_mul]
  ring

private lemma summable_forward_lap_term {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hv : Memℓp v 2) (i : Fin N) :
    Summable fun x : Fin N → ℤ ↦ (u x - u (x + Pi.single i 1)) * v x := by
  refine .of_norm_bounded ((summable_sq_coord_diff hu i).add (summable_sq_of_memℓp_two hv))
    fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (u x)]
  nlinarith [sq_nonneg (|u (x + Pi.single i 1) - u x| - |v x|),
    sq_abs (u (x + Pi.single i 1) - u x), sq_abs (v x)]

private lemma summable_backward_lap_term {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hv : Memℓp v 2) (i : Fin N) :
    Summable fun x : Fin N → ℤ ↦ (u x - u (x - Pi.single i 1)) * v x := by
  refine .of_norm_bounded ((summable_sq_backward_diff hu i).add (summable_sq_of_memℓp_two hv))
    fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (u x)]
  nlinarith [sq_nonneg (|u (x - Pi.single i 1) - u x| - |v x|),
    sq_abs (u (x - Pi.single i 1) - u x), sq_abs (v x)]

/-- For $u, v \in \ell^2(\mathbb{Z}^N)$, the product $x \mapsto (-\Delta u)(x)\,v(x)$ is summable
on $\mathbb{Z}^N$. -/
theorem summable_negGridLaplacian_mul {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hv : Memℓp v 2) :
    Summable fun x : Fin N → ℤ ↦ negGridLaplacian u x * v x := by
  have heq : (fun x ↦ negGridLaplacian u x * v x) = fun x ↦ ∑ i : Fin N,
      ((u x - u (x + Pi.single i 1)) * v x + (u x - u (x - Pi.single i 1)) * v x) :=
    funext fun x ↦ by
      rw [negGridLaplacian_def, sum_latticeNeighbors, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  rw [heq]
  exact summable_sum fun i _ ↦
    (summable_forward_lap_term hu hv i).add (summable_backward_lap_term hu hv i)

/-- **Discrete Green's / integration-by-parts identity**: for all $u, v \in \ell^2(\mathbb{Z}^N)$,
$\sum_{x \in \mathbb{Z}^N} \Gamma(u, v)(x) = \sum_{x \in \mathbb{Z}^N} (-\Delta u)(x)\,v(x)$. -/
theorem tsum_gradForm_eq_tsum_negGridLaplacian_mul {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hv : Memℓp v 2) :
    ∑' x : Fin N → ℤ, gradForm u v x = ∑' x : Fin N → ℤ, negGridLaplacian u x * v x := by
  rw [tsum_gradForm_eq_sum_coord_diff hu hv]
  have heq : (fun x ↦ negGridLaplacian u x * v x) = fun x ↦ ∑ i : Fin N,
      ((u x - u (x + Pi.single i 1)) * v x + (u x - u (x - Pi.single i 1)) * v x) :=
    funext fun x ↦ by
      rw [negGridLaplacian_def, sum_latticeNeighbors, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  rw [heq, Summable.tsum_finsetSum fun i _ ↦
    (summable_forward_lap_term hu hv i).add (summable_backward_lap_term hu hv i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(summable_forward_lap_term hu hv i).tsum_add (summable_backward_lap_term hu hv i)]
  have hshift : (∑' x : Fin N → ℤ, (u x - u (x - Pi.single i 1)) * v x) =
      ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) * v (x + Pi.single i 1) := by
    rw [← (Equiv.addRight (Pi.single i (1 : ℤ))).tsum_eq]
    refine tsum_congr fun x ↦ ?_
    change (u (x + Pi.single i 1) - u (x + Pi.single i 1 - Pi.single i 1)) *
        v (x + Pi.single i 1) = _
    rw [add_sub_cancel_right]
  have hshifted_sum : Summable fun x : Fin N → ℤ ↦
      (u (x + Pi.single i 1) - u x) * v (x + Pi.single i 1) := by
    refine ((Equiv.addRight (Pi.single i (1 : ℤ))).summable_iff.mpr
      (summable_backward_lap_term hu hv i)).congr fun x ↦ ?_
    change (u (x + Pi.single i 1) - u (x + Pi.single i 1 - Pi.single i 1)) *
        v (x + Pi.single i 1) = _
    rw [add_sub_cancel_right]
  rw [hshift, ← (summable_forward_lap_term hu hv i).tsum_add hshifted_sum]
  exact tsum_congr fun x ↦ by ring

/-- **Discrete strong maximum (minimum) principle**: if $u \colon \mathbb{Z}^N \to \mathbb{R}$ is
nonnegative, not identically zero, and satisfies $(-\Delta u)(x) \ge 0$ at every vertex where
$u(x) = 0$, then $u(x) > 0$ for all $x \in \mathbb{Z}^N$. -/
theorem pos_of_nonneg_of_negGridLaplacian_nonneg {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hnonneg : ∀ x, 0 ≤ u x) (hne : ∃ x, u x ≠ 0)
    (hzero : ∀ x, u x = 0 → 0 ≤ negGridLaplacian u x) :
    ∀ x, 0 < u x := by
  have hstep : ∀ z w : Fin N → ℤ,
      (SimpleGraph.integerLatticeGraph N).Adj z w → u z = 0 → u w = 0 := by
    intro z w hadj huz
    have hlap : 0 ≤ negGridLaplacian u z := hzero z huz
    rw [negGridLaplacian_def] at hlap
    have hsum_le : ∑ y ∈ latticeNeighbors N z, u y ≤ 0 := by
      have hrewrite : (∑ y ∈ latticeNeighbors N z, (u z - u y)) =
          -∑ y ∈ latticeNeighbors N z, u y := by simp [huz]
      linarith
    have hsum_zero : ∑ y ∈ latticeNeighbors N z, u y = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun y _ ↦ hnonneg y)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnonneg y).mp hsum_zero w
      (mem_latticeNeighbors_iff.mpr hadj)
  have hwalk : ∀ {z w : Fin N → ℤ},
      (SimpleGraph.integerLatticeGraph N).Walk z w → u z = 0 → u w = 0 := by
    intro z w p
    induction p with
    | nil => exact id
    | @cons a b c hadj p ih => exact fun ha ↦ ih (hstep a b hadj ha)
  intro x
  rcases (hnonneg x).eq_or_lt with hx0 | hx_pos
  · exfalso
    rcases hne with ⟨x₁, hx₁⟩
    rcases SimpleGraph.connected_integerLatticeGraph N x x₁ with ⟨p⟩
    exact hx₁ (hwalk p hx0.symm)
  · exact hx_pos

/-- Equivalent formulation of the discrete strong maximum principle in terms of
`gridLaplacian u x ≤ 0` at zeros of `u`. -/
theorem pos_of_nonneg_of_gridLaplacian_le_zero {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hnonneg : ∀ x, 0 ≤ u x) (hne : ∃ x, u x ≠ 0)
    (hzero : ∀ x, u x = 0 → gridLaplacian u x ≤ 0) :
    ∀ x, 0 < u x :=
  pos_of_nonneg_of_negGridLaplacian_nonneg hnonneg hne fun x hx ↦ by
    rw [negGridLaplacian_eq_neg_gridLaplacian]
    linarith [hzero x hx]

/-- Specialization of the discrete strong maximum principle when $(-\Delta u)(x) = 0$ whenever
$u(x) = 0$ (e.g. for nonnegative nontrivial solutions of $-\Delta u = \lambda u + f(u)$ with
$f(0) = 0$). -/
theorem pos_of_nonneg_of_negGridLaplacian_eq_zero {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hnonneg : ∀ x, 0 ≤ u x) (hne : ∃ x, u x ≠ 0)
    (hzero : ∀ x, u x = 0 → negGridLaplacian u x = 0) :
    ∀ x, 0 < u x :=
  pos_of_nonneg_of_negGridLaplacian_nonneg hnonneg hne fun x hx ↦ (hzero x hx).ge

end Laplacian

/-! ### 4. Lattice Sobolev Hilbert Space `LatticeH1 N` -/

/-- The discrete Sobolev space $H^1(\mathbb{Z}^N)$, consisting of square-summable functions
`toLp : lp (fun _ : Fin N → ℤ ↦ ℝ) 2` equipped with the $H^1$ inner product
$\langle u, v\rangle_{H^1} = \sum_x \Gamma(u, v)(x) + \sum_x u(x)v(x)$ and induced $H^1$ norm
$\|u\|_{H^1} = (\mathcal{E}(u) + \|u\|_{\ell^2}^2)^{1/2}$. -/
structure LatticeH1 (N : ℕ) where
  /-- Underlying element of $\ell^2(\mathbb{Z}^N, \mathbb{R})$. -/
  toLp : lp (fun _ : Fin N → ℤ ↦ ℝ) 2

namespace LatticeH1

section Algebraic

variable {N : ℕ}

/-- Pointwise evaluation on `LatticeH1 N`. -/
instance instFunLike : FunLike (LatticeH1 N) (Fin N → ℤ) ℝ where
  coe u := ⇑u.toLp
  coe_injective u v h := by cases u; cases v; congr; exact lp.ext h

@[simp, grind =]
theorem coe_toLp (u : LatticeH1 N) : (u.toLp : (Fin N → ℤ) → ℝ) = ⇑u := rfl

@[simp, grind =]
theorem coe_mk (f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) :
    ((⟨f⟩ : LatticeH1 N) : (Fin N → ℤ) → ℝ) = ⇑f := rfl

/-- Two elements of `LatticeH1 N` are equal iff they agree at every vertex $x \in \mathbb{Z}^N$. -/
@[ext]
theorem ext {u v : LatticeH1 N} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- `LatticeH1.toLp` is injective. -/
theorem toLp_injective : Function.Injective (LatticeH1.toLp (N := N)) := by
  intro u v h; cases u; cases v; simpa using h

/-- Every `u : LatticeH1 N` belongs to $\ell^2(\mathbb{Z}^N)$. -/
theorem memℓp (u : LatticeH1 N) : Memℓp (⇑u) 2 := u.toLp.memℓp

/-- Zero element of `LatticeH1 N`. -/
instance instZero : Zero (LatticeH1 N) := ⟨⟨0⟩⟩

/-- Addition on `LatticeH1 N`. -/
instance instAdd : Add (LatticeH1 N) := ⟨fun u v ↦ ⟨u.toLp + v.toLp⟩⟩

/-- Negation on `LatticeH1 N`. -/
instance instNeg : Neg (LatticeH1 N) := ⟨fun u ↦ ⟨-u.toLp⟩⟩

/-- Subtraction on `LatticeH1 N`. -/
instance instSub : Sub (LatticeH1 N) := ⟨fun u v ↦ ⟨u.toLp - v.toLp⟩⟩

/-- Natural-number scalar multiplication on `LatticeH1 N`. -/
instance instSMulNat : SMul ℕ (LatticeH1 N) := ⟨fun n u ↦ ⟨n • u.toLp⟩⟩

/-- Integer scalar multiplication on `LatticeH1 N`. -/
instance instSMulInt : SMul ℤ (LatticeH1 N) := ⟨fun n u ↦ ⟨n • u.toLp⟩⟩

/-- Real scalar multiplication on `LatticeH1 N`. -/
instance instSMulReal : SMul ℝ (LatticeH1 N) := ⟨fun c u ↦ ⟨c • u.toLp⟩⟩

@[simp, grind =] theorem toLp_zero : (0 : LatticeH1 N).toLp = 0 := rfl

@[simp, grind =] theorem toLp_add (u v : LatticeH1 N) : (u + v).toLp = u.toLp + v.toLp := rfl

@[simp, grind =] theorem toLp_neg (u : LatticeH1 N) : (-u).toLp = -u.toLp := rfl

@[simp, grind =] theorem toLp_sub (u v : LatticeH1 N) : (u - v).toLp = u.toLp - v.toLp := rfl

@[simp, grind =] theorem toLp_smul (c : ℝ) (u : LatticeH1 N) : (c • u).toLp = c • u.toLp := rfl

@[simp, grind =] theorem coe_zero : ⇑(0 : LatticeH1 N) = 0 := rfl

@[simp, grind =] theorem coe_add (u v : LatticeH1 N) : ⇑(u + v) = ⇑u + ⇑v := rfl

@[simp, grind =] theorem coe_neg (u : LatticeH1 N) : ⇑(-u) = -⇑u := rfl

@[simp, grind =] theorem coe_sub (u v : LatticeH1 N) : ⇑(u - v) = ⇑u - ⇑v := rfl

@[simp, grind =] theorem coe_smul (c : ℝ) (u : LatticeH1 N) : ⇑(c • u) = c • ⇑u := rfl

@[simp, grind =] theorem zero_apply (x : Fin N → ℤ) : (0 : LatticeH1 N) x = 0 := rfl

@[simp, grind =]
theorem add_apply (u v : LatticeH1 N) (x : Fin N → ℤ) : (u + v) x = u x + v x := rfl

@[simp, grind =] theorem neg_apply (u : LatticeH1 N) (x : Fin N → ℤ) : (-u) x = -u x := rfl

@[simp, grind =]
theorem sub_apply (u v : LatticeH1 N) (x : Fin N → ℤ) : (u - v) x = u x - v x := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (u : LatticeH1 N) (x : Fin N → ℤ) : (c • u) x = c * u x := rfl

/-- Additive abelian group structure on `LatticeH1 N`. -/
instance instAddCommGroup : AddCommGroup (LatticeH1 N) :=
  toLp_injective.addCommGroup LatticeH1.toLp rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `LatticeH1 N`. -/
instance instModule : Module ℝ (LatticeH1 N) :=
  toLp_injective.module ℝ
    { toFun := LatticeH1.toLp
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

end Algebraic

section InnerProduct

private lemma summable_mul_apply {N : ℕ} (u v : LatticeH1 N) :
    Summable fun x : Fin N → ℤ ↦ u x * v x := by
  have h := lp.summable_inner (𝕜 := ℝ) u.toLp v.toLp
  simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm, coe_toLp] using h

private lemma lp_tsum_sq_eq_norm_sq {N : ℕ} (f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) :
    (∑' x : Fin N → ℤ, (f x) ^ 2) = ‖f‖ ^ 2 := by
  have h := (lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) f).symm
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact (tsum_congr fun x ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]).symm.trans h

/-- Core real inner product structure on `LatticeH1 N` with
$\langle u, v\rangle_{H^1} = \sum_x \Gamma(u, v)(x) + \sum_x u(x)v(x)$. -/
@[expose, instance_reducible]
def instInnerProductSpaceCore (N : ℕ) : InnerProductSpace.Core ℝ (LatticeH1 N) where
  inner u v := ∑' x : Fin N → ℤ, gradForm u v x + ∑' x : Fin N → ℤ, u x * v x
  conj_inner_symm u v := by
    simp only [conj_trivial]
    exact congrArg₂ (· + ·)
      (tsum_congr fun x ↦ gradForm_comm v u x)
      (tsum_congr fun x ↦ mul_comm (v x) (u x))
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg (dirichletEnergy_nonneg u) (tsum_nonneg fun x ↦ mul_self_nonneg (u x))
  definite u hu := by
    have hdir : 0 ≤ ∑' x : Fin N → ℤ, gradForm u u x := dirichletEnergy_nonneg u
    have hl2 : 0 ≤ ∑' x : Fin N → ℤ, u x * u x := tsum_nonneg fun x ↦ mul_self_nonneg (u x)
    have hl2_zero : ∑' x : Fin N → ℤ, (u x) ^ 2 = 0 := by simp_rw [sq]; linarith
    have hnorm_sq : ‖u.toLp‖ ^ 2 = 0 := (lp_tsum_sq_eq_norm_sq u.toLp).symm.trans hl2_zero
    exact toLp_injective (lp.norm_eq_zero_iff.mp (sq_eq_zero_iff.mp hnorm_sq))
  add_left u₁ u₂ v := by
    have hg : (fun x ↦ gradForm (u₁ + u₂) v x) =
        fun x ↦ gradForm u₁ v x + gradForm u₂ v x := funext fun x ↦ gradForm_add_left u₁ u₂ v x
    have hm : (fun x ↦ (u₁ + u₂) x * v x) = fun x ↦ u₁ x * v x + u₂ x * v x :=
      funext fun x ↦ add_mul (u₁ x) (u₂ x) (v x)
    rw [hg, hm,
      (summable_gradForm u₁.memℓp v.memℓp).tsum_add (summable_gradForm u₂.memℓp v.memℓp),
      (summable_mul_apply u₁ v).tsum_add (summable_mul_apply u₂ v)]
    ring
  smul_left u v c := by
    simp only [conj_trivial, coe_smul, smul_apply, gradForm_smul_left, mul_assoc, tsum_mul_left,
      mul_add]

/-- Normed group structure on `LatticeH1 N` induced by the $H^1$ inner product. -/
instance instNormedAddCommGroup (N : ℕ) : NormedAddCommGroup (LatticeH1 N) :=
  (instInnerProductSpaceCore N).toNormedAddCommGroup

/-- Real inner product space structure on `LatticeH1 N` with the $H^1$ inner product. -/
instance instInnerProductSpace (N : ℕ) : InnerProductSpace ℝ (LatticeH1 N) :=
  InnerProductSpace.ofCore (instInnerProductSpaceCore N).toCore

/-- Explicit formula for the $H^1(\mathbb{Z}^N)$ inner product. -/
theorem inner_def {N : ℕ} (u v : LatticeH1 N) :
    ⟪u, v⟫_ℝ = ∑' x : Fin N → ℤ, gradForm u v x + ∑' x : Fin N → ℤ, u x * v x := rfl

/-- Explicit formula $\|u\|_{H^1} = \sqrt{\mathcal{E}(u) + \sum_x u(x)^2}$ for the $H^1$ norm. -/
theorem norm_def {N : ℕ} (u : LatticeH1 N) :
    ‖u‖ = Real.sqrt (dirichletEnergy u + ∑' x : Fin N → ℤ, (u x) ^ 2) := by
  change Real.sqrt (RCLike.re ⟪u, u⟫_ℝ) = _
  simp only [inner_def, RCLike.re_to_real, dirichletEnergy_def, gradNormSq_def, sq]

/-- Squared $H^1$ norm identity $\|u\|_{H^1}^2 = \mathcal{E}(u) + \sum_x u(x)^2$. -/
theorem norm_sq_eq {N : ℕ} (u : LatticeH1 N) :
    ‖u‖ ^ 2 = dirichletEnergy u + ∑' x : Fin N → ℤ, (u x) ^ 2 := by
  rw [norm_def, Real.sq_sqrt]
  exact add_nonneg (dirichletEnergy_nonneg u) (tsum_nonneg fun x ↦ sq_nonneg (u x))

/-- Explicit neighbor-difference representation
$\|u\|_{H^1} = \sqrt{\frac{1}{2}\sum_x \sum_{y \sim x} (u(y) - u(x))^2 + \sum_x u(x)^2}$. -/
theorem norm_eq_sqrt_sum_neighbors {N : ℕ} (u : LatticeH1 N) :
    ‖u‖ = Real.sqrt ((1 / 2 : ℝ) *
      (∑' x : Fin N → ℤ, ∑ y ∈ latticeNeighbors N x, (u y - u x) ^ 2) +
        ∑' x : Fin N → ℤ, (u x) ^ 2) := by
  rw [norm_def, dirichletEnergy_def]
  simp_rw [gradNormSq_eq, tsum_mul_left]

/-- Identification of $\sum_x u(x)^2$ with $\|u.\mathrm{toLp}\|_{\ell^2}^2$. -/
theorem tsum_sq_eq_norm_toLp_sq {N : ℕ} (u : LatticeH1 N) :
    (∑' x : Fin N → ℤ, (u x) ^ 2) = ‖u.toLp‖ ^ 2 :=
  lp_tsum_sq_eq_norm_sq u.toLp

end InnerProduct

end LatticeH1

/-! ### 5. Equivalence with `ℓ²(ℤ^N)`, Completeness, Density of `Finsupp`, and Benchmarks -/

section EquivalenceAndDensity

/-- Lower bound $\|u.\mathrm{toLp}\|_{\ell^2} \le \|u\|_{H^1}$ for $u \in H^1(\mathbb{Z}^N)$. -/
theorem LatticeH1.norm_toLp_le {N : ℕ} (u : LatticeH1 N) : ‖u.toLp‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg u.toLp) (norm_nonneg u)).mp ?_
  rw [LatticeH1.norm_sq_eq, LatticeH1.tsum_sq_eq_norm_toLp_sq]
  linarith [dirichletEnergy_nonneg u]

/-- Upper bound $\|\langle f\rangle\|_{H^1} \le \sqrt{4N + 1}\,\|f\|_{\ell^2}$ for
$f \in \ell^2(\mathbb{Z}^N)$. -/
theorem LatticeH1.norm_mk_le {N : ℕ} (f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) :
    ‖(⟨f⟩ : LatticeH1 N)‖ ≤ Real.sqrt (4 * (N : ℝ) + 1) * ‖f‖ := by
  let u : LatticeH1 N := ⟨f⟩
  refine (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp ?_
  rw [LatticeH1.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity), LatticeH1.coe_mk]
  have hdir := dirichletEnergy_le_four_mul_tsum_sq f.memℓp
  have hl2 : (∑' x : Fin N → ℤ, (f x) ^ 2) = ‖f‖ ^ 2 := LatticeH1.tsum_sq_eq_norm_toLp_sq u
  nlinarith

/-- Continuous $\mathbb{R}$-linear equivalence between $H^1(\mathbb{Z}^N)$ and
$\ell^2(\mathbb{Z}^N)$ given on underlying functions by the identity map. -/
@[expose]
def latticeH1EquivLp2 (N : ℕ) : LatticeH1 N ≃L[ℝ] lp (fun _ : Fin N → ℤ ↦ ℝ) 2 where
  toFun := LatticeH1.toLp
  invFun f := ⟨f⟩
  left_inv u := by cases u; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (({ toFun := LatticeH1.toLp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } : LatticeH1 N →ₗ[ℝ] lp (fun _ : Fin N → ℤ ↦ ℝ) 2).mkContinuous
      1 fun u ↦ by
        change ‖u.toLp‖ ≤ 1 * ‖u‖
        rw [one_mul]
        exact LatticeH1.norm_toLp_le u).continuous
  continuous_invFun :=
    (({ toFun := fun f ↦ (⟨f⟩ : LatticeH1 N)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 →ₗ[ℝ] LatticeH1 N).mkContinuous
      (Real.sqrt (4 * (N : ℝ) + 1)) fun f ↦ by
        change ‖(⟨f⟩ : LatticeH1 N)‖ ≤ Real.sqrt (4 * (N : ℝ) + 1) * ‖f‖
        exact LatticeH1.norm_mk_le f).continuous

@[simp, grind =]
theorem latticeH1EquivLp2_apply {N : ℕ} (u : LatticeH1 N) :
    latticeH1EquivLp2 N u = u.toLp := rfl

@[simp, grind =]
theorem latticeH1EquivLp2_symm_apply {N : ℕ} (f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) :
    (latticeH1EquivLp2 N).symm f = ⟨f⟩ := rfl

@[simp, grind =]
theorem coe_latticeH1EquivLp2 {N : ℕ} (u : LatticeH1 N) :
    (latticeH1EquivLp2 N u : (Fin N → ℤ) → ℝ) = ⇑u := rfl

@[simp, grind =]
theorem coe_latticeH1EquivLp2_symm {N : ℕ} (f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) :
    ((latticeH1EquivLp2 N).symm f : (Fin N → ℤ) → ℝ) = ⇑f := rfl

/-- Lower norm bound $\|u\|_{\ell^2} \le \|u\|_{H^1}$ for every $u \in H^1(\mathbb{Z}^N)$. -/
theorem norm_lp2_le_norm_latticeH1 {N : ℕ} (u : LatticeH1 N) :
    ‖latticeH1EquivLp2 N u‖ ≤ ‖u‖ :=
  LatticeH1.norm_toLp_le u

/-- Upper norm bound $\|u\|_{H^1} \le \sqrt{4N + 1}\,\|u\|_{\ell^2}$ for every
$u \in H^1(\mathbb{Z}^N)$. -/
theorem norm_latticeH1_le {N : ℕ} (u : LatticeH1 N) :
    ‖u‖ ≤ Real.sqrt (4 * (N : ℝ) + 1) * ‖latticeH1EquivLp2 N u‖ := by
  simpa only [latticeH1EquivLp2_apply] using LatticeH1.norm_mk_le u.toLp

/-- Completeness of the Hilbert space $H^1(\mathbb{Z}^N)$. -/
instance LatticeH1.instCompleteSpace (N : ℕ) : CompleteSpace (LatticeH1 N) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
      ((latticeH1EquivLp2 N).toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
    refine ⟨(latticeH1EquivLp2 N).symm g, ?_⟩
    have hcomp := ((latticeH1EquivLp2 N).symm.continuous.tendsto g).comp hg
    refine hcomp.congr fun n ↦ ?_
    exact (latticeH1EquivLp2 N).symm_apply_apply (u n)

/-- Canonical $\mathbb{R}$-linear embedding of finitely supported functions
$C_c(\mathbb{Z}^N) = ((Fin N → ℤ) →₀ ℝ)$ into $H^1(\mathbb{Z}^N)$. -/
@[expose]
def finsuppToLatticeH1 (N : ℕ) : ((Fin N → ℤ) →₀ ℝ) →ₗ[ℝ] LatticeH1 N where
  toFun f := ⟨⟨⇑f, (memℓp_zero (f.support.finite_toSet.subset fun _ hx ↦
    Finsupp.mem_support_iff.mpr hx)).of_exponent_ge bot_le⟩⟩
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

theorem finsuppToLatticeH1_def (N : ℕ) (f : (Fin N → ℤ) →₀ ℝ) :
    finsuppToLatticeH1 N f =
      ⟨⟨⇑f, (memℓp_zero (f.support.finite_toSet.subset fun _ hx ↦
        Finsupp.mem_support_iff.mpr hx)).of_exponent_ge bot_le⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_finsuppToLatticeH1 {N : ℕ} (f : (Fin N → ℤ) →₀ ℝ) :
    (finsuppToLatticeH1 N f : (Fin N → ℤ) → ℝ) = ⇑f := rfl

@[simp, grind =]
theorem finsuppToLatticeH1_apply {N : ℕ} (f : (Fin N → ℤ) →₀ ℝ) (x : Fin N → ℤ) :
    finsuppToLatticeH1 N f x = f x := rfl

/-- Finitely supported functions are dense in $H^1(\mathbb{Z}^N)$. -/
theorem denseRange_finsuppToLatticeH1 (N : ℕ) : DenseRange (finsuppToLatticeH1 N) := by
  intro u
  have hsum : HasSum (fun x : Fin N → ℤ ↦ lp.single 2 x (u x)) u.toLp :=
    lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) u.toLp
  have htend_lp : Tendsto (fun s : Finset (Fin N → ℤ) ↦ ∑ x ∈ s, lp.single 2 x (u x))
      atTop (𝓝 u.toLp) := hsum
  have hu_eq : (latticeH1EquivLp2 N).symm u.toLp = u :=
    (latticeH1EquivLp2 N).symm_apply_apply u
  have htend_h1 : Tendsto
      (fun s : Finset (Fin N → ℤ) ↦ (latticeH1EquivLp2 N).symm (∑ x ∈ s, lp.single 2 x (u x)))
      atTop (𝓝 u) := by
    rw [← hu_eq]
    exact ((latticeH1EquivLp2 N).symm.continuous.tendsto u.toLp).comp htend_lp
  refine mem_closure_of_tendsto htend_h1 (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ x ∈ s, Finsupp.single x (u x), ?_⟩
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ext y
  simp [Finsupp.coe_single]

/-! ### 6. Concrete Benchmarks and Sharpness Witnesses -/

/-- Scaled Dirac delta mass $c\,\delta_{x_0} \in H^1(\mathbb{Z}^N)$ supported at `x₀`. -/
@[expose]
def LatticeH1.single (N : ℕ) (x₀ : Fin N → ℤ) (c : ℝ) : LatticeH1 N :=
  finsuppToLatticeH1 N (Finsupp.single x₀ c)

@[simp, grind =]
theorem LatticeH1.coe_single {N : ℕ} (x₀ : Fin N → ℤ) (c : ℝ) :
    (LatticeH1.single N x₀ c : (Fin N → ℤ) → ℝ) = Pi.single x₀ c := by
  ext x; simp [LatticeH1.single, Finsupp.coe_single]

@[simp, grind =]
theorem LatticeH1.single_apply {N : ℕ} (x₀ x : Fin N → ℤ) (c : ℝ) :
    LatticeH1.single N x₀ c x = (Pi.single x₀ c : (Fin N → ℤ) → ℝ) x := by
  rw [← LatticeH1.coe_single]

/-- Exact $H^1(\mathbb{Z}^N)$ norm $\|c\,\delta_{x_0}\|_{H^1} = \sqrt{2N + 1}\,|c|$. -/
@[simp, grind =]
theorem LatticeH1.norm_single {N : ℕ} (x₀ : Fin N → ℤ) (c : ℝ) :
    ‖LatticeH1.single N x₀ c‖ = Real.sqrt (2 * (N : ℝ) + 1) * |c| := by
  have hl2 : ‖(LatticeH1.single N x₀ c).toLp‖ = |c| := by
    have heq : (LatticeH1.single N x₀ c).toLp = lp.single 2 x₀ c := by
      ext x; simp
    rw [heq, lp.norm_single (by simp : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]
  have hsq : ‖LatticeH1.single N x₀ c‖ ^ 2 =
      (Real.sqrt (2 * (N : ℝ) + 1) * |c|) ^ 2 := by
    rw [LatticeH1.norm_sq_eq, LatticeH1.tsum_sq_eq_norm_toLp_sq,
      LatticeH1.coe_single, dirichletEnergy_single, hl2, mul_pow,
      Real.sq_sqrt (by positivity), sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For $N \ge 1$ and $c \neq 0$, the $H^1(\mathbb{Z}^N)$ norm of $c\,\delta_{x_0}$ is strictly
larger than its $\ell^2(\mathbb{Z}^N)$ norm, confirming that $H^1(\mathbb{Z}^N)$ carries its
genuine gradient-augmented Hilbert norm rather than the $\ell^2$ norm. -/
theorem norm_lp2_lt_norm_single {N : ℕ} (hN : 1 ≤ N) (x₀ : Fin N → ℤ) {c : ℝ} (hc : c ≠ 0) :
    ‖latticeH1EquivLp2 N (LatticeH1.single N x₀ c)‖ < ‖LatticeH1.single N x₀ c‖ := by
  have hl2 : ‖latticeH1EquivLp2 N (LatticeH1.single N x₀ c)‖ = |c| := by
    have heq : latticeH1EquivLp2 N (LatticeH1.single N x₀ c) = lp.single 2 x₀ c := by
      ext x; simp
    rw [heq, lp.norm_single (by simp : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]
  rw [hl2, LatticeH1.norm_single]
  have hgt : (1 : ℝ) < Real.sqrt (2 * (N : ℝ) + 1) :=
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 * (N : ℝ) + 1) := by
        refine Real.sqrt_lt_sqrt zero_le_one ?_
        have hN' : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
        linarith
  nlinarith [abs_pos.mpr hc]

/-- In dimension $N \ge 1$, no nonzero constant function on $\mathbb{Z}^N$ belongs to $\ell^p$ for
any finite $p < \infty$. -/
theorem not_memℓp_const_of_ne_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : p ≠ ⊤)
    {c : ℝ} (hc : c ≠ 0) :
    ¬ Memℓp (fun _ : Fin N → ℤ ↦ c) p := by
  have _ : Infinite (Fin N → ℤ) :=
    Infinite.of_injective (fun k : ℤ ↦ Pi.single ⟨0, hN⟩ k) fun a b hab ↦ by
      simpa using congrFun hab ⟨0, hN⟩
  intro hmem
  rcases eq_or_ne p 0 with rfl | hp0
  · have hfin := hmem.finite_dsupport
    have huniv : {x : Fin N → ℤ | c ≠ 0} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hc
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  · have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have htend := (hmem.summable hp_real).tendsto_cofinite_zero
    have hval : 0 = ‖c‖ ^ p.toReal := tendsto_nhds_unique htend tendsto_const_nhds
    have hpos : 0 < ‖c‖ ^ p.toReal := Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) p.toReal
    linarith

/-- In dimension $N = 0$, $\mathbb{Z}^0$ is a single point, so every constant function belongs to
$\ell^p(\mathbb{Z}^0)$ for all $p \in [0, \infty]$ (showing $1 \le N$ is sharp in
`not_memℓp_const_of_ne_zero`). -/
theorem memℓp_const_zero_dim (p : ℝ≥0∞) (c : ℝ) :
    Memℓp (fun _ : Fin 0 → ℤ ↦ c) p :=
  (memℓp_zero (Set.toFinite _)).of_exponent_ge bot_le

/-- Sharpness of the sign condition $(-\Delta u)(x) \ge 0$ in
`pos_of_nonneg_of_negGridLaplacian_nonneg`: on $\mathbb{Z}^1$, $u = \delta_0$ is nonnegative and
nontrivial and satisfies $(-\Delta u)(x) \le 0$ whenever $u(x) = 0$, yet fails to be strictly
positive everywhere. -/
theorem exists_nonneg_negGridLaplacian_le_zero_not_pos :
    ∃ u : (Fin 1 → ℤ) → ℝ,
      (∀ x, 0 ≤ u x) ∧ (∃ x, u x ≠ 0) ∧
      (∀ x, u x = 0 → negGridLaplacian u x ≤ 0) ∧ ¬ (∀ x, 0 < u x) := by
  refine ⟨Pi.single 0 1, ?_, ⟨0, by simp⟩, ?_, ?_⟩
  · intro x
    rcases eq_or_ne x 0 with rfl | hx <;> simp [*]
  · intro x hx
    rw [negGridLaplacian_def]
    refine Finset.sum_nonpos fun y _ ↦ ?_
    rw [hx, zero_sub, neg_nonpos]
    rcases eq_or_ne y 0 with rfl | hy <;> simp [*]
  · intro hpos
    let e₀ : Fin 1 → ℤ := Pi.single 0 1
    have h1 : 0 < (Pi.single (M := fun _ : Fin 1 → ℤ ↦ ℝ) 0 1) e₀ := hpos e₀
    have hne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
    have hval : (Pi.single (M := fun _ : Fin 1 → ℤ ↦ ℝ) 0 1) e₀ = 0 :=
      Pi.single_eq_of_ne (M := fun _ : Fin 1 → ℤ ↦ ℝ) hne 1
    linarith

end EquivalenceAndDensity

end LatticeSobolev
