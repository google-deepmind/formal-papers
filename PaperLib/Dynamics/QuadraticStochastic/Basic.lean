module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TauCeti.Geometry.Convex.ConvexSpace.Topology

import Mathlib.Algebra.BigOperators.Field
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Quadratic Stochastic Operators and Cubic Stochastic Heredity Tensors

This module develops the foundational algebraic, convex, topological, and dynamical theory of
cubic stochastic heredity tensors $P = (P_{ij,k})_{i,j,k \in \iota}$ and their induced quadratic
stochastic operators $V_P : \Delta(\iota) \to \Delta(\iota)$ acting on finite standard simplices
`Convexity.StdSimplex R ι`.

Given a cubic tensor $P : \iota \to \iota \to \iota \to R$ on a finite state type $\iota$, its
homogeneous quadratic map sends $x \in R^\iota$ to $(Q_P x)_k = \sum_{i,j} P_{ij,k} x_i x_j$.
Whenever $P_{ij,k} \ge 0$ and $\sum_k P_{ij,k} = 1$ for all $i, j \in \iota$, $Q_P$ preserves
nonnegativity and unit total mass, inducing a canonical self-map of `Convexity.StdSimplex R ι`.
Over linearly ordered fields, replacing $P$ by its symmetrization
$\widetilde{P}_{ij,k} = (P_{ij,k} + P_{ji,k}) / 2$ yields a symmetric cubic stochastic tensor
generating the identical quadratic map and simplex operator. Over topological ordered rings (in
particular $\mathbb{R}$, where `Convexity.StdSimplex ℝ ι` is compact and Hausdorff), every
quadratic stochastic operator is continuous, so any convergent trajectory converges to a fixed
point. We also establish coordinate-face and vertex invariance for Volterra heredity tensors,
pushforward conservation $\pi_*(V_P x) = \pi_*(x)$ under Mendelian state-lumping identities, and
three canonical witnesses (the identity Volterra QSO, constant QSOs, and the symmetric
non-Volterra vertex-swapping QSO on `Fin 2`).

## Main declarations

- `Dynamics.IsCubicStochastic`, `Dynamics.IsSymmetricCubic`, `Dynamics.IsVolterraCubic`:
  cubic stochasticity, parent-index symmetry, and the Volterra condition on cubic tensors.
- `Dynamics.quadraticMap`, `Dynamics.IsCubicStochastic.quadraticSimplexOp`,
  `Dynamics.weights_quadraticSimplexOp_apply`, `Dynamics.IsQuadraticStochasticOp`:
  the homogeneous quadratic map on `ι → R`, the induced simplex self-map on
  `Convexity.StdSimplex R ι`, and the predicate characterizing quadratic stochastic operators.
- `Dynamics.symmetrizeCubic`, `Dynamics.IsCubicStochastic.symmetrizeCubic`,
  `Dynamics.isSymmetricCubic_symmetrizeCubic`, `Dynamics.quadraticMap_symmetrizeCubic`,
  `Dynamics.quadraticSimplexOp_symmetrizeCubic`,
  `Dynamics.isQuadraticStochasticOp_iff_exists_symmetric`: canonical parent-pair symmetrization.
- `Dynamics.IsCubicStochastic.smul_add_smul`, `Dynamics.convex_setOf_isCubicStochastic`:
  convexity of the space of cubic stochastic tensors.
- `Dynamics.tendsto_stdSimplex_iff_weights`,
  `Dynamics.IsCubicStochastic.continuous_quadraticSimplexOp`,
  `Dynamics.IsQuadraticStochasticOp.continuous`,
  `Dynamics.IsQuadraticStochasticOp.isClosed_fixedPoints`,
  `Dynamics.IsQuadraticStochasticOp.isFixedPt_of_tendsto_iterate`,
  `Dynamics.IsQuadraticStochasticOp.mem_fixedPoints_of_tendsto_iterate`:
  coordinatewise simplex convergence, continuity, and fixed-point convergence of trajectories.
- `Dynamics.IsVolterraCubic.quadraticSimplexOp_single`,
  `Dynamics.IsCubicStochastic.map_quadraticSimplexOp_eq`,
  `Dynamics.IsCubicStochastic.map_quadraticSimplexOp_iterate_eq`:
  Volterra vertex invariance and marginal conservation under Mendelian state lumping.
- `Dynamics.idCubic`, `Dynamics.constCubic`, `Dynamics.swapCubic`,
  `Dynamics.not_isVolterraCubic_swapCubic`:
  identity, constant, and symmetric non-Volterra vertex-swapping witnesses.

## References

* A. M. Diyorov, U. A. Rozikov, *Evolutionary behavior in a two-locus system*, arXiv:2210.00247
  (2022) (source licensed under CC0 1.0).
-/

public section

namespace Dynamics

open Convexity Filter Function Set
open scoped Topology

/-! ### Cubic Stochastic Tensors and the Homogeneous Quadratic Map -/

section CubicPredicates

variable {ι R : Type*}

/-- A cubic tensor `P : ι → ι → ι → R` on a finite state type `ι` is cubic stochastic if all
entries are nonnegative and every parent pair `(i, j)` has unit offspring-distribution sum
`∑ k, P i j k = 1`. -/
@[expose]
def IsCubicStochastic [Fintype ι] [Semiring R] [PartialOrder R] (P : ι → ι → ι → R) : Prop :=
  (∀ i j k, 0 ≤ P i j k) ∧ ∀ i j, ∑ k, P i j k = 1

/-- Definitional unfolding of `IsCubicStochastic`. -/
theorem isCubicStochastic_def [Fintype ι] [Semiring R] [PartialOrder R] (P : ι → ι → ι → R) :
    IsCubicStochastic P = ((∀ i j k, 0 ≤ P i j k) ∧ ∀ i j, ∑ k, P i j k = 1) := rfl

/-- Logical characterization of `IsCubicStochastic`. -/
theorem isCubicStochastic_iff [Fintype ι] [Semiring R] [PartialOrder R] {P : ι → ι → ι → R} :
    IsCubicStochastic P ↔ (∀ i j k, 0 ≤ P i j k) ∧ ∀ i j, ∑ k, P i j k = 1 := Iff.rfl

/-- Every entry of a cubic stochastic tensor is nonnegative. -/
theorem IsCubicStochastic.nonneg [Fintype ι] [Semiring R] [PartialOrder R] {P : ι → ι → ι → R}
    (hP : IsCubicStochastic P) (i j k : ι) : 0 ≤ P i j k :=
  hP.1 i j k

/-- Each parent pair `(i, j)` of a cubic stochastic tensor sums to `1` across offspring states. -/
theorem IsCubicStochastic.sum_eq_one [Fintype ι] [Semiring R] [PartialOrder R]
    {P : ι → ι → ι → R} (hP : IsCubicStochastic P) (i j : ι) : ∑ k, P i j k = 1 :=
  hP.2 i j

/-- A cubic tensor `P : ι → ι → ι → R` is symmetric in its two parent indices if
`P i j k = P j i k` for all `i, j, k : ι`. -/
@[expose]
def IsSymmetricCubic (P : ι → ι → ι → R) : Prop :=
  ∀ i j k, P i j k = P j i k

/-- Definitional unfolding of `IsSymmetricCubic`. -/
theorem isSymmetricCubic_def (P : ι → ι → ι → R) :
    IsSymmetricCubic P = ∀ i j k, P i j k = P j i k := rfl

/-- Logical characterization of `IsSymmetricCubic`. -/
theorem isSymmetricCubic_iff {P : ι → ι → ι → R} :
    IsSymmetricCubic P ↔ ∀ i j k, P i j k = P j i k := Iff.rfl

/-- Parent-index exchange identity for a symmetric cubic tensor. -/
theorem IsSymmetricCubic.apply {P : ι → ι → ι → R} (hP : IsSymmetricCubic P) (i j k : ι) :
    P i j k = P j i k :=
  hP i j k

/-- A cubic tensor `P : ι → ι → ι → R` satisfies the Volterra condition if `P i j k = 0` whenever
the offspring state `k` differs from both parent states `i` and `j`. -/
@[expose]
def IsVolterraCubic [Zero R] (P : ι → ι → ι → R) : Prop :=
  ∀ i j k, k ≠ i → k ≠ j → P i j k = 0

/-- Definitional unfolding of `IsVolterraCubic`. -/
theorem isVolterraCubic_def [Zero R] (P : ι → ι → ι → R) :
    IsVolterraCubic P = ∀ i j k, k ≠ i → k ≠ j → P i j k = 0 := rfl

/-- Logical characterization of `IsVolterraCubic`. -/
theorem isVolterraCubic_iff [Zero R] {P : ι → ι → ι → R} :
    IsVolterraCubic P ↔ ∀ i j k, k ≠ i → k ≠ j → P i j k = 0 := Iff.rfl

/-- Vanishing of off-parent entries for a Volterra cubic tensor. -/
theorem IsVolterraCubic.eq_zero [Zero R] {P : ι → ι → ι → R} (hP : IsVolterraCubic P)
    {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) : P i j k = 0 :=
  hP i j k hki hkj

/-- Set-membership formulation of `IsVolterraCubic` in terms of `k ∉ ({i, j} : Set ι)`. -/
theorem isVolterraCubic_iff_notMem_pair [Zero R] {P : ι → ι → ι → R} :
    IsVolterraCubic P ↔ ∀ i j k, k ∉ ({i, j} : Set ι) → P i j k = 0 := by
  simp [IsVolterraCubic, not_or]

/-- The homogeneous quadratic map `Q_P : (ι → R) → (ι → R)` associated with a cubic tensor `P`,
given coordinatewise by `(quadraticMap P x) k = ∑ i, ∑ j, P i j k * x i * x j`. -/
@[expose]
def quadraticMap [Fintype ι] [Semiring R] (P : ι → ι → ι → R) (x : ι → R) : ι → R :=
  fun k ↦ ∑ i, ∑ j, P i j k * x i * x j

/-- Definitional unfolding of `quadraticMap`. -/
theorem quadraticMap_def [Fintype ι] [Semiring R] (P : ι → ι → ι → R) (x : ι → R) :
    quadraticMap P x = fun k ↦ ∑ i, ∑ j, P i j k * x i * x j := rfl

/-- Coordinatewise evaluation of `quadraticMap`. -/
@[simp, grind =]
theorem quadraticMap_apply [Fintype ι] [Semiring R] (P : ι → ι → ι → R) (x : ι → R) (k : ι) :
    quadraticMap P x k = ∑ i, ∑ j, P i j k * x i * x j := rfl

/-- Evaluating `quadraticMap` at the zero vector yields zero. -/
@[simp, grind =]
theorem quadraticMap_zero [Fintype ι] [Semiring R] (P : ι → ι → ι → R) :
    quadraticMap P 0 = 0 := by
  ext k
  simp [quadraticMap]

/-- `quadraticMap P` is homogeneous of degree two with respect to scalar multiplication. -/
theorem quadraticMap_smul [Fintype ι] [CommSemiring R] (P : ι → ι → ι → R) (c : R) (x : ι → R) :
    quadraticMap P (c • x) = (c * c) • quadraticMap P x := by
  ext k
  simp only [quadraticMap_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For a Volterra cubic tensor, any coordinate where `x k = 0` remains zero under
`quadraticMap P`. -/
theorem IsVolterraCubic.quadraticMap_apply_eq_zero [Fintype ι] [Semiring R] {P : ι → ι → ι → R}
    (hV : IsVolterraCubic P) {x : ι → R} {k : ι} (hxk : x k = 0) :
    quadraticMap P x k = 0 := by
  rw [quadraticMap_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp [hxk]
  · by_cases hkj : k = j
    · subst hkj
      simp [hxk]
    · simp [hV.eq_zero hki hkj]

end CubicPredicates

/-! ### Induced Quadratic Stochastic Operators on the Standard Simplex -/

section SimplexOperator

variable {ι R : Type*} [Fintype ι] [CommSemiring R] [PartialOrder R]

/-- Summing all coordinates of `quadraticMap P x` for a cubic stochastic tensor `P` yields the
square `(∑ i, x i) * (∑ j, x j)` of the coordinate sum of `x`. -/
theorem IsCubicStochastic.sum_quadraticMap {P : ι → ι → ι → R} (hP : IsCubicStochastic P)
    (x : ι → R) :
    ∑ k, quadraticMap P x k = (∑ i, x i) * ∑ j, x j := by
  calc
    ∑ k, ∑ i, ∑ j, P i j k * x i * x j
      = ∑ i, ∑ k, ∑ j, P i j k * x i * x j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, P i j k * (x i * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ i, ∑ j, (∑ k, P i j k) * (x i * x j) := by
          simp_rw [Finset.sum_mul]
    _ = ∑ i, ∑ j, x i * x j := by
          simp [hP.sum_eq_one]
    _ = (∑ i, x i) * ∑ j, x j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]

/-- `quadraticMap P` preserves unit total mass whenever `P` is cubic stochastic. -/
theorem IsCubicStochastic.sum_quadraticMap_eq_one {P : ι → ι → ι → R} (hP : IsCubicStochastic P)
    {x : ι → R} (hx : ∑ i, x i = 1) :
    ∑ k, quadraticMap P x k = 1 := by
  rw [hP.sum_quadraticMap, hx, mul_one]

variable [IsOrderedRing R]

/-- `quadraticMap P` preserves coordinatewise nonnegativity when `P` is cubic stochastic. -/
theorem IsCubicStochastic.quadraticMap_nonneg {P : ι → ι → ι → R} (hP : IsCubicStochastic P)
    {x : ι → R} (hx : ∀ i, 0 ≤ x i) (k : ι) :
    0 ≤ quadraticMap P x k :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hP.nonneg i j k) (hx i)) (hx j)

/-- The quadratic stochastic operator `V_P : StdSimplex R ι → StdSimplex R ι` induced by a cubic
stochastic tensor `P`. -/
@[expose]
noncomputable def IsCubicStochastic.quadraticSimplexOp {P : ι → ι → ι → R}
    (hP : IsCubicStochastic P) (x : StdSimplex R ι) : StdSimplex R ι where
  weights := Finsupp.equivFunOnFinite.symm (quadraticMap P x.weights)
  nonneg k := by
    simpa using hP.quadraticMap_nonneg x.weights_nonneg k
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using hP.sum_quadraticMap_eq_one x.total_of_fintype

/-- Coordinate weights of `hP.quadraticSimplexOp x` are given by `quadraticMap P x.weights`. -/
@[simp, grind =]
theorem weights_quadraticSimplexOp_apply {P : ι → ι → ι → R} (hP : IsCubicStochastic P)
    (x : StdSimplex R ι) (k : ι) :
    (hP.quadraticSimplexOp x).weights k = quadraticMap P x.weights k := by
  simp [IsCubicStochastic.quadraticSimplexOp]

/-- Function coercion of the weights of `hP.quadraticSimplexOp x`. -/
@[simp]
theorem coe_weights_quadraticSimplexOp {P : ι → ι → ι → R} (hP : IsCubicStochastic P)
    (x : StdSimplex R ι) :
    ⇑(hP.quadraticSimplexOp x).weights = quadraticMap P x.weights := by
  ext k
  exact weights_quadraticSimplexOp_apply hP x k

/-- A map `V : StdSimplex R ι → StdSimplex R ι` is a quadratic stochastic operator if it is induced
by some cubic stochastic heredity tensor `P : ι → ι → ι → R`. -/
@[expose]
def IsQuadraticStochasticOp (V : StdSimplex R ι → StdSimplex R ι) : Prop :=
  ∃ (P : ι → ι → ι → R) (hP : IsCubicStochastic P), V = hP.quadraticSimplexOp

/-- Definitional unfolding of `IsQuadraticStochasticOp`. -/
theorem isQuadraticStochasticOp_def (V : StdSimplex R ι → StdSimplex R ι) :
    IsQuadraticStochasticOp V =
      ∃ (P : ι → ι → ι → R) (hP : IsCubicStochastic P), V = hP.quadraticSimplexOp := rfl

/-- Logical characterization of `IsQuadraticStochasticOp`. -/
theorem isQuadraticStochasticOp_iff {V : StdSimplex R ι → StdSimplex R ι} :
    IsQuadraticStochasticOp V ↔
      ∃ (P : ι → ι → ι → R) (hP : IsCubicStochastic P), V = hP.quadraticSimplexOp := Iff.rfl

/-- Every operator `hP.quadraticSimplexOp` induced by a cubic stochastic tensor satisfies
`IsQuadraticStochasticOp`. -/
theorem IsCubicStochastic.isQuadraticStochasticOp {P : ι → ι → ι → R}
    (hP : IsCubicStochastic P) : IsQuadraticStochasticOp hP.quadraticSimplexOp :=
  ⟨P, hP, rfl⟩

/-- Coordinatewise characterization of `IsQuadraticStochasticOp`. -/
theorem isQuadraticStochasticOp_iff_weights {V : StdSimplex R ι → StdSimplex R ι} :
    IsQuadraticStochasticOp V ↔
      ∃ P : ι → ι → ι → R, IsCubicStochastic P ∧
        ∀ (x : StdSimplex R ι) (k : ι), (V x).weights k = quadraticMap P x.weights k := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, hP, fun x k ↦ weights_quadraticSimplexOp_apply hP x k⟩
  · rintro ⟨P, hP, hV⟩
    refine ⟨P, hP, funext fun x ↦ StdSimplex.ext (Finsupp.ext fun k ↦ ?_)⟩
    rw [hV x k, weights_quadraticSimplexOp_apply]

/-! ### Convexity of Cubic Stochastic Tensors -/

omit [PartialOrder R] [IsOrderedRing R] in
/-- `quadraticMap` is affine-linear in the cubic tensor `P`. -/
@[simp, grind =]
theorem quadraticMap_smul_add_smul (a b : R) (P₁ P₂ : ι → ι → ι → R) (x : ι → R) :
    quadraticMap (a • P₁ + b • P₂) x = a • quadraticMap P₁ x + b • quadraticMap P₂ x := by
  ext k
  simp only [quadraticMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Convex combinations of cubic stochastic tensors are cubic stochastic. -/
theorem IsCubicStochastic.smul_add_smul {P₁ P₂ : ι → ι → ι → R}
    (hP₁ : IsCubicStochastic P₁) (hP₂ : IsCubicStochastic P₂)
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsCubicStochastic (a • P₁ + b • P₂) := by
  refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hP₁.nonneg i j k)) (mul_nonneg hb (hP₂.nonneg i j k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hP₁.sum_eq_one, hP₂.sum_eq_one, mul_one, hab]

/-- The set of cubic stochastic tensors on `ι` over `R` is convex. -/
theorem convex_setOf_isCubicStochastic :
    Convex R {P : ι → ι → ι → R | IsCubicStochastic P} :=
  fun _ hP₁ _ hP₂ _ _ ha hb hab ↦ hP₁.smul_add_smul hP₂ ha hb hab

end SimplexOperator

/-! ### Parent-Pair Symmetrization -/

section Symmetrization

variable {ι R : Type*}

/-- Parent-pair symmetrization `P̃_{ij,k} = (P_{ij,k} + P_{ji,k}) / 2` of a cubic tensor over a
characteristic-zero field. -/
@[expose, nolint unusedArguments]
def symmetrizeCubic [Field R] [CharZero R] (P : ι → ι → ι → R) : ι → ι → ι → R :=
  fun i j k ↦ (P i j k + P j i k) / 2

/-- Definitional unfolding of `symmetrizeCubic`. -/
theorem symmetrizeCubic_def [Field R] [CharZero R] (P : ι → ι → ι → R) :
    symmetrizeCubic P = fun i j k ↦ (P i j k + P j i k) / 2 := rfl

/-- Entrywise evaluation of `symmetrizeCubic`. -/
@[simp, grind =]
theorem symmetrizeCubic_apply [Field R] [CharZero R] (P : ι → ι → ι → R) (i j k : ι) :
    symmetrizeCubic P i j k = (P i j k + P j i k) / 2 := rfl

/-- The symmetrization of any cubic tensor over a characteristic-zero field is symmetric in its
parent indices. -/
theorem isSymmetricCubic_symmetrizeCubic [Field R] [CharZero R] (P : ι → ι → ι → R) :
    IsSymmetricCubic (symmetrizeCubic P) := by
  intro i j k
  simp [symmetrizeCubic, add_comm]

/-- Symmetrizing an already symmetric cubic tensor over a characteristic-zero field leaves it
unchanged. -/
theorem IsSymmetricCubic.symmetrizeCubic_eq [Field R] [CharZero R] {P : ι → ι → ι → R}
    (hP : IsSymmetricCubic P) : symmetrizeCubic P = P := by
  ext i j k
  rw [symmetrizeCubic_apply, hP.apply j i k, add_self_div_two]

/-- Symmetrization over a characteristic-zero field preserves the Volterra condition. -/
theorem IsVolterraCubic.symmetrizeCubic [Field R] [CharZero R] {P : ι → ι → ι → R}
    (hV : IsVolterraCubic P) : IsVolterraCubic (symmetrizeCubic P) := by
  intro i j k hki hkj
  simp [hV.eq_zero hki hkj, hV.eq_zero hkj hki]

/-- Symmetrization does not alter the homogeneous quadratic map `quadraticMap`. -/
@[simp, grind =]
theorem quadraticMap_symmetrizeCubic [Fintype ι] [Field R] [CharZero R]
    (P : ι → ι → ι → R) (x : ι → R) :
    quadraticMap (symmetrizeCubic P) x = quadraticMap P x := by
  ext k
  have hswap : ∑ i, ∑ j, P j i k * x i * x j = ∑ i, ∑ j, P i j k * x i * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htwo : (2 : R) ≠ 0 := two_ne_zero
  calc
    quadraticMap (symmetrizeCubic P) x k
      = (∑ i, ∑ j, P i j k * x i * x j + ∑ i, ∑ j, P j i k * x i * x j) / 2 := by
          rw [quadraticMap_apply, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [symmetrizeCubic_apply]
          ring
    _ = (quadraticMap P x k + quadraticMap P x k) / 2 := by
          rw [hswap, quadraticMap_apply]
    _ = quadraticMap P x k := by
          field_simp [htwo]
          ring

/-- Symmetrization preserves cubic stochasticity over any linearly ordered field. -/
theorem IsCubicStochastic.symmetrizeCubic [Fintype ι] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : ι → ι → ι → R} (hP : IsCubicStochastic P) :
    IsCubicStochastic (symmetrizeCubic P) := by
  refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · exact div_nonneg (add_nonneg (hP.nonneg i j k) (hP.nonneg j i k)) zero_le_two
  · simp only [symmetrizeCubic_apply, ← Finset.sum_div, Finset.sum_add_distrib, hP.sum_eq_one]
    exact add_self_div_two (1 : R)

/-- The symmetrized cubic tensor induces the exact same quadratic stochastic operator on
`StdSimplex R ι` as the original tensor. -/
@[grind =]
theorem quadraticSimplexOp_symmetrizeCubic [Fintype ι] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : ι → ι → ι → R} (hP : IsCubicStochastic P) :
    hP.symmetrizeCubic.quadraticSimplexOp = hP.quadraticSimplexOp := by
  ext x k
  rw [weights_quadraticSimplexOp_apply, weights_quadraticSimplexOp_apply,
    quadraticMap_symmetrizeCubic]

/-- Over a linearly ordered field, an operator on `StdSimplex R ι` is a quadratic stochastic
operator if and only if it is induced by a symmetric cubic stochastic tensor. -/
theorem isQuadraticStochasticOp_iff_exists_symmetric [Fintype ι] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {V : StdSimplex R ι → StdSimplex R ι} :
    IsQuadraticStochasticOp V ↔
      ∃ (P : ι → ι → ι → R) (hP : IsCubicStochastic P),
        IsSymmetricCubic P ∧ V = hP.quadraticSimplexOp := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨symmetrizeCubic P, hP.symmetrizeCubic, isSymmetricCubic_symmetrizeCubic P,
      (quadraticSimplexOp_symmetrizeCubic hP).symm⟩
  · rintro ⟨P, hP, _, rfl⟩
    exact ⟨P, hP, rfl⟩

end Symmetrization

/-! ### Simplex Topology, Continuity, and Fixed Points of Convergent Trajectories -/

section Topology

variable {ι R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  [TopologicalSpace R] [IsTopologicalRing R]

/-- Filter convergence in a finite standard simplex `StdSimplex R ι` is equivalent to
coordinatewise convergence of weights in `R`. -/
theorem tendsto_stdSimplex_iff_weights [Finite ι] {α : Type*} {l : Filter α}
    {u : α → StdSimplex R ι} {x : StdSimplex R ι} :
    Tendsto u l (𝓝 x) ↔ ∀ i : ι, Tendsto (fun a ↦ (u a).weights i) l (𝓝 (x.weights i)) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights R ι).tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

variable [Fintype ι]

/-- Every quadratic stochastic operator `hP.quadraticSimplexOp` on a finite standard simplex over a
topological ordered commutative ring is continuous. -/
@[fun_prop]
theorem IsCubicStochastic.continuous_quadraticSimplexOp {P : ι → ι → ι → R}
    (hP : IsCubicStochastic P) : Continuous hP.quadraticSimplexOp := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights R ι).continuous_iff, continuous_pi_iff]
  intro k
  simp only [Function.comp_def, weights_quadraticSimplexOp_apply, quadraticMap_apply]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_const.mul (StdSimplex.continuous_weights_apply R i)).mul
    (StdSimplex.continuous_weights_apply R j))

/-- Every quadratic stochastic operator on `StdSimplex R ι` is continuous. -/
theorem IsQuadraticStochasticOp.continuous {V : StdSimplex R ι → StdSimplex R ι}
    (hV : IsQuadraticStochasticOp V) : Continuous V := by
  obtain ⟨P, hP, rfl⟩ := hV
  exact hP.continuous_quadraticSimplexOp

variable [T2Space R]

/-- The fixed-point set of any quadratic stochastic operator on `StdSimplex R ι` over a Hausdorff
topological ordered commutative ring is closed. -/
theorem IsQuadraticStochasticOp.isClosed_fixedPoints {V : StdSimplex R ι → StdSimplex R ι}
    (hV : IsQuadraticStochasticOp V) : IsClosed (fixedPoints V) :=
  _root_.isClosed_fixedPoints hV.continuous

/-- If the trajectory `(hP.quadraticSimplexOp^[n] x₀)` converges to `xStar` in `StdSimplex R ι`,
then `xStar` is a fixed point of `hP.quadraticSimplexOp`. -/
theorem IsCubicStochastic.isFixedPt_of_tendsto_iterate {P : ι → ι → ι → R}
    (hP : IsCubicStochastic P) {x₀ xStar : StdSimplex R ι}
    (hx : Tendsto (fun n ↦ hP.quadraticSimplexOp^[n] x₀) atTop (𝓝 xStar)) :
    IsFixedPt hP.quadraticSimplexOp xStar :=
  _root_.isFixedPt_of_tendsto_iterate hx hP.continuous_quadraticSimplexOp.continuousAt

/-- If the trajectory `(V^[n] x₀)` of a quadratic stochastic operator `V` converges to `xStar`,
then `xStar` is a fixed point of `V`. -/
theorem IsQuadraticStochasticOp.isFixedPt_of_tendsto_iterate
    {V : StdSimplex R ι → StdSimplex R ι} (hV : IsQuadraticStochasticOp V)
    {x₀ xStar : StdSimplex R ι} (hx : Tendsto (fun n ↦ V^[n] x₀) atTop (𝓝 xStar)) :
    IsFixedPt V xStar :=
  _root_.isFixedPt_of_tendsto_iterate hx hV.continuous.continuousAt

/-- Membership form of `IsQuadraticStochasticOp.isFixedPt_of_tendsto_iterate`: the limit of any
convergent QSO trajectory belongs to `Function.fixedPoints V`. -/
theorem IsQuadraticStochasticOp.mem_fixedPoints_of_tendsto_iterate
    {V : StdSimplex R ι → StdSimplex R ι} (hV : IsQuadraticStochasticOp V)
    {x₀ xStar : StdSimplex R ι} (hx : Tendsto (fun n ↦ V^[n] x₀) atTop (𝓝 xStar)) :
    xStar ∈ fixedPoints V :=
  hV.isFixedPt_of_tendsto_iterate hx

/-- Coordinatewise trajectory convergence of a quadratic stochastic operator implies both simplex
convergence and fixed-point invariance of the limit distribution. -/
theorem IsQuadraticStochasticOp.tendsto_and_isFixedPt_of_tendsto_weights
    {V : StdSimplex R ι → StdSimplex R ι} (hV : IsQuadraticStochasticOp V)
    {x₀ xStar : StdSimplex R ι}
    (hx : ∀ i : ι, Tendsto (fun n ↦ (V^[n] x₀).weights i) atTop (𝓝 (xStar.weights i))) :
    Tendsto (fun n ↦ V^[n] x₀) atTop (𝓝 xStar) ∧ IsFixedPt V xStar := by
  have htend : Tendsto (fun n ↦ V^[n] x₀) atTop (𝓝 xStar) :=
    tendsto_stdSimplex_iff_weights.mpr hx
  exact ⟨htend, hV.isFixedPt_of_tendsto_iterate htend⟩

end Topology

/-! ### Volterra Vertex Invariance and Mendelian State Lumping -/

section VolterraAndLumping

variable {ι κ R : Type*} [Fintype ι]

/-- Evaluating a quadratic stochastic operator at a vertex `StdSimplex.single i` extracts the
diagonal offspring distribution `k ↦ P i i k`. -/
theorem weights_quadraticSimplexOp_single_apply [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {P : ι → ι → ι → R} (hP : IsCubicStochastic P) (i k : ι) :
    (hP.quadraticSimplexOp (StdSimplex.single i)).weights k = P i i k := by
  rw [weights_quadraticSimplexOp_apply, quadraticMap_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Finsupp.single_eq_of_ne' (Ne.symm hji)]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · intro a _ hai
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Finsupp.single_eq_of_ne' (Ne.symm hai)]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Under a Volterra QSO, any vanishing coordinate of `x` remains zero in one step. -/
theorem IsVolterraCubic.weights_quadraticSimplexOp_eq_zero [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {P : ι → ι → ι → R} (hV : IsVolterraCubic P) (hP : IsCubicStochastic P)
    {x : StdSimplex R ι} {k : ι} (hxk : x.weights k = 0) :
    (hP.quadraticSimplexOp x).weights k = 0 := by
  rw [weights_quadraticSimplexOp_apply]
  exact hV.quadraticMap_apply_eq_zero hxk

/-- Every Volterra quadratic stochastic operator fixes every vertex `StdSimplex.single i` of the
standard simplex. -/
@[grind =]
theorem IsVolterraCubic.quadraticSimplexOp_single [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {P : ι → ι → ι → R} (hV : IsVolterraCubic P)
    (hP : IsCubicStochastic P) (i : ι) :
    hP.quadraticSimplexOp (StdSimplex.single i) = StdSimplex.single i := by
  classical
  ext k
  rw [weights_quadraticSimplexOp_single_apply]
  by_cases hki : k = i
  · subst hki
    have hsum := hP.sum_eq_one k k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
    have herase : ∑ m ∈ Finset.univ.erase k, P k k m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : m ≠ k := Finset.ne_of_mem_erase hm
      exact hV.eq_zero hmk hmk
    rw [herase, add_zero] at hsum
    simp [hsum]
  · rw [hV.eq_zero hki hki, StdSimplex.weights_single, Finsupp.single_eq_of_ne' (Ne.symm hki)]

/-- **Mendelian state-lumping conservation.** If a projection `π : ι → κ` satisfies the pairwise
fiber-sum identity
`∑ k with π k = c, (P i j k + P j i k) = (if π i = c then 1 else 0) + (if π j = c then 1 else 0)`
for all `i, j : ι` and `c : κ`, then `hP.quadraticSimplexOp` preserves the simplex pushforward
`StdSimplex.map π`. -/
theorem IsCubicStochastic.map_quadraticSimplexOp_eq [DecidableEq κ] [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R] {P : ι → ι → ι → R} (hP : IsCubicStochastic P)
    (π : ι → κ)
    (hπ : ∀ i j c, ∑ k with π k = c, (P i j k + P j i k) =
      (if π i = c then 1 else 0) + (if π j = c then 1 else 0))
    (x : StdSimplex R ι) :
    (hP.quadraticSimplexOp x).map π = x.map π := by
  ext c
  have hdouble :
      ((hP.quadraticSimplexOp x).map π).weights c +
        ((hP.quadraticSimplexOp x).map π).weights c =
      (x.map π).weights c + (x.map π).weights c := by
    rw [StdSimplex.weights_map_apply (x := hP.quadraticSimplexOp x)]
    simp only [weights_quadraticSimplexOp_apply, quadraticMap_apply]
    have hcomm₁ :
        ∑ k with π k = c, ∑ i, ∑ j, P i j k * x.weights i * x.weights j =
          ∑ i, ∑ j, (∑ k with π k = c, P i j k) * (x.weights i * x.weights j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hcomm₂ :
        ∑ k with π k = c, ∑ i, ∑ j, P i j k * x.weights i * x.weights j =
          ∑ i, ∑ j, (∑ k with π k = c, P j i k) * (x.weights i * x.weights j) := by
      rw [hcomm₁, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    nth_rw 1 [hcomm₁]
    nth_rw 1 [hcomm₂]
    rw [← Finset.sum_add_distrib]
    have hcomb :
        ∑ i, (∑ j, (∑ k with π k = c, P i j k) * (x.weights i * x.weights j) +
              ∑ j, (∑ k with π k = c, P j i k) * (x.weights i * x.weights j)) =
          ∑ i, ∑ j, ((if π i = c then (1 : R) else 0) * x.weights i * x.weights j +
            (if π j = c then (1 : R) else 0) * x.weights i * x.weights j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfib :
          ∑ k with π k = c, P i j k + ∑ k with π k = c, P j i k =
            (if π i = c then (1 : R) else 0) + (if π j = c then 1 else 0) := by
        rw [← Finset.sum_add_distrib, hπ i j c]
      calc
        (∑ k with π k = c, P i j k) * (x.weights i * x.weights j) +
            (∑ k with π k = c, P j i k) * (x.weights i * x.weights j)
          = (∑ k with π k = c, P i j k + ∑ k with π k = c, P j i k) *
              (x.weights i * x.weights j) := by ring
        _ = ((if π i = c then (1 : R) else 0) + (if π j = c then 1 else 0)) *
              (x.weights i * x.weights j) := by rw [hfib]
        _ = (if π i = c then (1 : R) else 0) * x.weights i * x.weights j +
              (if π j = c then (1 : R) else 0) * x.weights i * x.weights j := by ring
    rw [hcomb]
    simp_rw [Finset.sum_add_distrib]
    have hleft :
        ∑ i, ∑ j, (if π i = c then (1 : R) else 0) * x.weights i * x.weights j =
          (x.map π).weights c := by
      calc
        ∑ i, ∑ j, (if π i = c then (1 : R) else 0) * x.weights i * x.weights j
          = ∑ i, ((if π i = c then (1 : R) else 0) * x.weights i) * ∑ j, x.weights j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ i, (if π i = c then x.weights i else 0) := by
              simp [x.total_of_fintype]
        _ = (x.map π).weights c := by
              rw [StdSimplex.weights_map_apply, Finset.sum_filter]
    have hright :
        ∑ i, ∑ j, (if π j = c then (1 : R) else 0) * x.weights i * x.weights j =
          (x.map π).weights c := by
      rw [Finset.sum_comm]
      calc
        ∑ j, ∑ i, (if π j = c then (1 : R) else 0) * x.weights i * x.weights j
          = ∑ j, ((if π j = c then (1 : R) else 0) * x.weights j) * ∑ i, x.weights i := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j, (if π j = c then x.weights j else 0) := by
              simp [x.total_of_fintype]
        _ = (x.map π).weights c := by
              rw [StdSimplex.weights_map_apply, Finset.sum_filter]
    rw [hleft, hright]
  rcases lt_trichotomy (((hP.quadraticSimplexOp x).map π).weights c) ((x.map π).weights c) with
      hlt | heq | hgt
  · exact (ne_of_lt (add_lt_add hlt hlt) hdouble).elim
  · exact heq
  · exact (ne_of_gt (add_lt_add hgt hgt) hdouble).elim

/-- Iterated Mendelian state-lumping conservation: every iterate `hP.quadraticSimplexOp^[n]`
preserves the pushforward `StdSimplex.map π`. -/
theorem IsCubicStochastic.map_quadraticSimplexOp_iterate_eq [DecidableEq κ] [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R] {P : ι → ι → ι → R} (hP : IsCubicStochastic P)
    (π : ι → κ)
    (hπ : ∀ i j c, ∑ k with π k = c, (P i j k + P j i k) =
      (if π i = c then 1 else 0) + (if π j = c then 1 else 0))
    (n : ℕ) (x : StdSimplex R ι) :
    (hP.quadraticSimplexOp^[n] x).map π = x.map π := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', hP.map_quadraticSimplexOp_eq π hπ, ih]

/-- Symmetric-tensor Mendelian state-lumping conservation over a linearly ordered field: if `P` is
symmetric and
`∑ k with π k = c, P i j k = ((if π i = c then 1 else 0) + (if π j = c then 1 else 0)) / 2`,
then `hP.quadraticSimplexOp` preserves `StdSimplex.map π`. -/
theorem IsCubicStochastic.map_quadraticSimplexOp_eq_of_isSymmetricCubic [DecidableEq κ] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] {P : ι → ι → ι → R} (hP : IsCubicStochastic P)
    (hSym : IsSymmetricCubic P) (π : ι → κ)
    (hπ : ∀ i j c, ∑ k with π k = c, P i j k =
      ((if π i = c then 1 else 0) + (if π j = c then 1 else 0)) / 2)
    (x : StdSimplex R ι) :
    (hP.quadraticSimplexOp x).map π = x.map π := by
  refine hP.map_quadraticSimplexOp_eq π (fun i j c ↦ ?_) x
  have hsym_sum :
      ∑ k with π k = c, (P i j k + P j i k) =
        ∑ k with π k = c, P i j k + ∑ k with π k = c, P i j k := by
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (hSym.apply i j k).symm
  rw [hsym_sum, hπ i j c]
  ring

end VolterraAndLumping

/-! ### Canonical Witnesses: Identity, Constant, and Two-State Vertex-Swapping QSOs -/

section Witnesses

/-- The pure Mendelian (identity) cubic tensor `P^{\mathrm{id}}_{ij,k} = (δ_{ik} + δ_{jk}) / 2`
over a characteristic-zero field. -/
@[expose, nolint unusedArguments]
def idCubic {ι R : Type*} [DecidableEq ι] [Field R] [CharZero R] : ι → ι → ι → R :=
  fun i j k ↦ ((if i = k then 1 else 0) + (if j = k then 1 else 0)) / 2

/-- Definitional unfolding of `idCubic`. -/
theorem idCubic_def {ι R : Type*} [DecidableEq ι] [Field R] [CharZero R] :
    (idCubic : ι → ι → ι → R) =
      fun i j k ↦ ((if i = k then 1 else 0) + (if j = k then 1 else 0)) / 2 := rfl

/-- Entrywise evaluation of `idCubic`. -/
@[simp, grind =]
theorem idCubic_apply {ι R : Type*} [DecidableEq ι] [Field R] [CharZero R] (i j k : ι) :
    (idCubic : ι → ι → ι → R) i j k =
      ((if i = k then 1 else 0) + (if j = k then 1 else 0)) / 2 := rfl

/-- `idCubic` is symmetric in its parent indices. -/
theorem isSymmetricCubic_idCubic {ι R : Type*} [DecidableEq ι] [Field R] [CharZero R] :
    IsSymmetricCubic (idCubic : ι → ι → ι → R) := by
  intro i j k
  simp [idCubic, add_comm]

/-- `idCubic` satisfies the Volterra condition. -/
theorem isVolterraCubic_idCubic {ι R : Type*} [DecidableEq ι] [Field R] [CharZero R] :
    IsVolterraCubic (idCubic : ι → ι → ι → R) := by
  intro i j k hki hkj
  simp [idCubic, hki.symm, hkj.symm]

/-- `idCubic` is cubic stochastic on any finite state type over a linearly ordered field. -/
theorem isCubicStochastic_idCubic {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] :
    IsCubicStochastic (idCubic : ι → ι → ι → R) := by
  refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · refine div_nonneg (add_nonneg ?_ ?_) zero_le_two <;> split_ifs <;> norm_num
  · simp only [idCubic_apply, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact add_self_div_two (1 : R)

/-- The quadratic stochastic operator induced by `idCubic` fixes every state in `StdSimplex R ι`
(and in particular every state in `StdSimplex ℝ (Fin 2)`). -/
@[simp, grind =]
theorem quadraticSimplexOp_idCubic {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] (x : StdSimplex R ι) :
    (isCubicStochastic_idCubic (ι := ι) (R := R)).quadraticSimplexOp x = x := by
  ext k
  rw [weights_quadraticSimplexOp_apply, quadraticMap_apply]
  have hterm :
      ∑ i, ∑ j, ((if i = k then (1 : R) else 0) + (if j = k then 1 else 0)) / 2 *
          x.weights i * x.weights j =
        ((∑ i, (if i = k then x.weights i else 0)) * ∑ j, x.weights j +
          (∑ i, x.weights i) * ∑ j, (if j = k then x.weights j else 0)) / 2 := by
    calc
      ∑ i, ∑ j, ((if i = k then (1 : R) else 0) + (if j = k then 1 else 0)) / 2 *
          x.weights i * x.weights j
        = (∑ i, ∑ j, (if i = k then x.weights i else 0) * x.weights j +
            ∑ i, ∑ j, x.weights i * (if j = k then x.weights j else 0)) / 2 := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
      _ = ((∑ i, (if i = k then x.weights i else 0)) * ∑ j, x.weights j +
            (∑ i, x.weights i) * ∑ j, (if j = k then x.weights j else 0)) / 2 := by
            congr 2
            · rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
            · rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  simp only [idCubic_apply, hterm, x.total_of_fintype, mul_one, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact add_self_div_two (x.weights k)

/-- The constant cubic tensor `P^{(q)}_{ij,k} = q.weights k` associated with a target simplex
distribution `q : StdSimplex R ι`. -/
@[expose]
def constCubic {ι R : Type*} [PartialOrder R] [Semiring R] (q : StdSimplex R ι) :
    ι → ι → ι → R :=
  fun _ _ k ↦ q.weights k

/-- Definitional unfolding of `constCubic`. -/
theorem constCubic_def {ι R : Type*} [PartialOrder R] [Semiring R] (q : StdSimplex R ι) :
    constCubic q = fun _ _ k ↦ q.weights k := rfl

/-- Entrywise evaluation of `constCubic`. -/
@[simp, grind =]
theorem constCubic_apply {ι R : Type*} [PartialOrder R] [Semiring R] (q : StdSimplex R ι)
    (i j k : ι) : constCubic q i j k = q.weights k := rfl

/-- Every constant cubic tensor `constCubic q` is symmetric. -/
theorem isSymmetricCubic_constCubic {ι R : Type*} [PartialOrder R] [Semiring R]
    (q : StdSimplex R ι) : IsSymmetricCubic (constCubic q) :=
  fun _ _ _ ↦ rfl

/-- Every constant cubic tensor `constCubic q` is cubic stochastic. -/
theorem isCubicStochastic_constCubic {ι R : Type*} [Fintype ι] [PartialOrder R] [Semiring R]
    (q : StdSimplex R ι) : IsCubicStochastic (constCubic q) :=
  ⟨fun _ _ k ↦ q.weights_nonneg k, fun _ _ ↦ q.total_of_fintype⟩

/-- The quadratic stochastic operator induced by `constCubic q` maps every state `x` to `q`. -/
@[simp, grind =]
theorem quadraticSimplexOp_constCubic {ι R : Type*} [Fintype ι] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (q x : StdSimplex R ι) :
    (isCubicStochastic_constCubic q).quadraticSimplexOp x = q := by
  ext k
  rw [weights_quadraticSimplexOp_apply, quadraticMap_apply]
  have hfactor :
      ∑ i, ∑ j, q.weights k * x.weights i * x.weights j =
        q.weights k * ((∑ i, x.weights i) * ∑ j, x.weights j) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp [constCubic_apply, hfactor, x.total_of_fintype]

/-- On `Fin 2`, the constant cubic tensor attached to the uniform barycenter `(1/2, 1/2)` is not
Volterra. -/
theorem not_isVolterraCubic_constCubic_barycenter :
    ¬ IsVolterraCubic (constCubic (StdSimplex.barycenter : StdSimplex ℝ (Fin 2))) := by
  intro hV
  have h01 : constCubic (StdSimplex.barycenter : StdSimplex ℝ (Fin 2)) 0 0 1 = 0 :=
    hV.eq_zero (by decide) (by decide)
  norm_num [constCubic_apply, StdSimplex.weights_barycenter_apply] at h01

/-- The symmetric non-Volterra vertex-swapping cubic tensor on `Fin 2` over `ℝ`, given by
`P^{\mathrm{swap}}_{ij,k} = 1 - ((if i = k then 1 else 0) + (if j = k then 1 else 0)) / 2`. -/
@[expose]
noncomputable def swapCubic : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun i j k ↦ 1 - ((if i = k then (1 : ℝ) else 0) + (if j = k then 1 else 0)) / 2

/-- Definitional unfolding of `swapCubic`. -/
theorem swapCubic_def :
    swapCubic =
      fun i j k : Fin 2 ↦ 1 - ((if i = k then (1 : ℝ) else 0) + (if j = k then 1 else 0)) / 2 :=
  rfl

/-- Entrywise evaluation of `swapCubic`. -/
@[simp, grind =]
theorem swapCubic_apply (i j k : Fin 2) :
    swapCubic i j k =
      1 - ((if i = k then (1 : ℝ) else 0) + (if j = k then 1 else 0)) / 2 := rfl

/-- `swapCubic` is symmetric in its parent indices. -/
theorem isSymmetricCubic_swapCubic : IsSymmetricCubic swapCubic := by
  intro i j k
  simp [swapCubic, add_comm]

/-- `swapCubic` is cubic stochastic on `Fin 2`. -/
theorem isCubicStochastic_swapCubic : IsCubicStochastic swapCubic := by
  refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [swapCubic]
  · fin_cases i <;> fin_cases j <;> norm_num [swapCubic, Fin.sum_univ_two]

/-- `swapCubic` is not Volterra on `Fin 2`, since parents `(0, 0)` produce offspring `1` with
probability `1`. -/
theorem not_isVolterraCubic_swapCubic : ¬ IsVolterraCubic swapCubic := by
  intro hV
  have h001 : swapCubic 0 0 1 = 0 := hV.eq_zero (by decide) (by decide)
  norm_num [swapCubic] at h001

/-- At coordinate `0`, the quadratic stochastic operator induced by `swapCubic` outputs
`x.weights 1`. -/
theorem weights_quadraticSimplexOp_swapCubic_zero (x : StdSimplex ℝ (Fin 2)) :
    (isCubicStochastic_swapCubic.quadraticSimplexOp x).weights 0 = x.weights 1 := by
  have htot : x.weights 0 + x.weights 1 = 1 := x.total_fin_two
  rw [weights_quadraticSimplexOp_apply, quadraticMap_apply, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, swapCubic_apply, Fin.isValue]
  norm_num
  linarith [mul_add (x.weights 1) (x.weights 0) (x.weights 1),
    congrArg (fun t ↦ x.weights 1 * t) htot, mul_comm (x.weights 0) (x.weights 1)]

/-- At coordinate `1`, the quadratic stochastic operator induced by `swapCubic` outputs
`x.weights 0`. -/
theorem weights_quadraticSimplexOp_swapCubic_one (x : StdSimplex ℝ (Fin 2)) :
    (isCubicStochastic_swapCubic.quadraticSimplexOp x).weights 1 = x.weights 0 := by
  have htot : x.weights 0 + x.weights 1 = 1 := x.total_fin_two
  rw [weights_quadraticSimplexOp_apply, quadraticMap_apply, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, swapCubic_apply, Fin.isValue]
  norm_num
  linarith [mul_add (x.weights 0) (x.weights 0) (x.weights 1),
    congrArg (fun t ↦ x.weights 0 * t) htot, mul_comm (x.weights 0) (x.weights 1)]

/-- `swapCubic` sends vertex `StdSimplex.single 0` to `StdSimplex.single 1`. -/
@[simp, grind =]
theorem quadraticSimplexOp_swapCubic_single_zero :
    isCubicStochastic_swapCubic.quadraticSimplexOp (StdSimplex.single 0) = StdSimplex.single 1 := by
  ext k
  fin_cases k <;> dsimp
  · rw [weights_quadraticSimplexOp_swapCubic_zero]
    simp
  · rw [weights_quadraticSimplexOp_swapCubic_one]
    simp

/-- `swapCubic` sends vertex `StdSimplex.single 1` to `StdSimplex.single 0`. -/
@[simp, grind =]
theorem quadraticSimplexOp_swapCubic_single_one :
    isCubicStochastic_swapCubic.quadraticSimplexOp (StdSimplex.single 1) = StdSimplex.single 0 := by
  ext k
  fin_cases k <;> dsimp
  · rw [weights_quadraticSimplexOp_swapCubic_zero]
    simp
  · rw [weights_quadraticSimplexOp_swapCubic_one]
    simp

/-- The quadratic stochastic operator induced by `swapCubic` is a period-two involution on
`StdSimplex ℝ (Fin 2)`. -/
@[simp, grind =]
theorem quadraticSimplexOp_swapCubic_involutive (x : StdSimplex ℝ (Fin 2)) :
    isCubicStochastic_swapCubic.quadraticSimplexOp
      (isCubicStochastic_swapCubic.quadraticSimplexOp x) = x := by
  ext k
  fin_cases k <;> dsimp
  · rw [weights_quadraticSimplexOp_swapCubic_zero, weights_quadraticSimplexOp_swapCubic_one]
  · rw [weights_quadraticSimplexOp_swapCubic_one, weights_quadraticSimplexOp_swapCubic_zero]

end Witnesses

end Dynamics
