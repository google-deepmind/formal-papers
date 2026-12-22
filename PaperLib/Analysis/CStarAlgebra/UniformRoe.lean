/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Uniform Roe $C^*$-Algebras on Pseudometric Spaces

This module develops the canonical matrix-entry calculus and rectangular weighted Schur test for
bounded operators between $\ell^2$-spaces, controlled uniform propagation, the unital algebraic
uniform Roe $*$-algebra $\mathbb{C}_u[Y]$, and its operator-norm closure, the unital uniform Roe
$C^*$-algebra $C^*_u(Y) \subseteq \mathcal{B}(\ell^2(Y, \mathbb{C}))$, on an arbitrary pseudometric
space $(Y, d)$ under standard Lean axioms.

Acting with multiplicity one on $\ell^2(Y, \mathbb{C})$ via `PaperLib.ell2Basis Y`, the identity
operator has uniform propagation $0$, so $\mathbb{C}_u[Y]$ and $C^*_u(Y)$ are unital
$*$-subalgebras of $\mathcal{B}(\ell^2(Y, \mathbb{C}))$. Norm-closedness yields spectral and
inverse permanence and closure under continuous functional calculus, including positive and inverse
square roots of coercive self-adjoint operators, while the Schur test builds bounded
finite-propagation operators from controlled kernels.

## Main declarations

* `PaperLib.inner_ell2Basis_right`, `PaperLib.inner_ell2Basis_self`, `PaperLib.ell2MatrixEntry`,
  `PaperLib.ell2MatrixEntry_eq_apply`, `PaperLib.norm_ell2MatrixEntry_le`,
  `PaperLib.ext_ell2MatrixEntry`, `PaperLib.ell2MatrixEntry_injective`,
  `PaperLib.hasSum_ell2MatrixEntry_apply`, `PaperLib.ell2MatrixEntry_comp`,
  `PaperLib.ell2MatrixEntry_rankOne`: canonical matrix-entry calculus
  $T(x, y) = \langle \delta_x, T \delta_y \rangle_{\mathbb{C}}$ on $\ell^2$-spaces.
* `PaperLib.summable_and_tsum_norm_mul_one_le_of_ncard_le`, `PaperLib.clmOfWeightedSchurTest`,
  `PaperLib.existsUnique_clm_of_weighted_schur_test`, `PaperLib.norm_le_of_weighted_schur_test`,
  `PaperLib.existsUnique_clm_of_weighted_schur_test_self`: rectangular and square weighted Schur
  tests with norm bound $\sqrt{C_1 C_2}$.
* `ContinuousLinearMap.ext_ell2Basis`, `ContinuousLinearMap.norm_inner_ell2Basis_le`: square
  matrix-entry extensionality and uniform norm bound $|\langle \delta_u, A \delta_v \rangle| \le
  \|A\|$.
* `ContinuousLinearMap.HasUniformPropagationLE`, `ContinuousLinearMap.HasFiniteUniformPropagation`:
  uniform propagation at most $R \ge 0$ and finite uniform propagation on $\ell^2(Y, \mathbb{C})$,
  with closure under monotonicity, `0`, `id`/`1`, addition, negation, subtraction, scalar
  multiplication, Hilbert adjoint `star`, and composition/multiplication.
* `Metric.algebraicUniformRoeAlgebra`, `Metric.uniformRoeSubalgebra`, `Metric.UniformRoeAlgebra`,
  `Metric.instIsClosedUniformRoeSubalgebra`, `Metric.instStarOrderedRingUniformRoeAlgebra`:
  $\mathbb{C}_u[Y]$, $C^*_u(Y)$, and the bundled unital $C^*$-algebra `Metric.UniformRoeAlgebra Y`.
* `ContinuousLinearMap.smul_one_le_iff_isSelfAdjoint_and_re_inner_ge`,
  `ContinuousLinearMap.isPositive_and_isUnit_of_coercive`,
  `Metric.inv_mem_uniformRoeSubalgebra`, `Metric.spectrum_eq_of_mem_uniformRoeSubalgebra`,
  `Metric.cfc_complex_mem_uniformRoeSubalgebra`,
  `Metric.exists_posSqrt_and_inv_mem_uniformRoeSubalgebra`: Loewner-order characterization of
  coercivity, inverse and spectral permanence in $C^*_u(Y)$, and positive square-root and inverse
  square-root closure for coercive self-adjoint operators in $C^*_u(Y)$.
* `Metric.HasBoundedGeometryDiscrete`, `Metric.hasBoundedGeometryDiscrete_iff_ball`,
  `Metric.HasBoundedGeometryDiscrete.exists_slice_bound`,
  `ContinuousLinearMap.ofBoundedPropKernel`,
  `ContinuousLinearMap.inner_ell2Basis_ofBoundedPropKernel`,
  `ContinuousLinearMap.norm_ofBoundedPropKernel_le`,
  `ContinuousLinearMap.hasUniformPropagationLE_ofBoundedPropKernel`,
  `ContinuousLinearMap.ofBoundedPropKernel_mem_uniformRoeSubalgebra`,
  `ContinuousLinearMap.star_ofBoundedPropKernel`: discrete bounded geometry and Schur-test bounded
  kernel operators $T_K \in \mathbb{C}_u[Y] \subseteq C^*_u(Y)$ with $\|T_K\| \le N M$ and
  $(T_K)^* = T_{K^*}$.
* `Metric.not_mem_uniformRoeSubalgebra_of_forall_exists_gt_dist`, `Metric.intShift`,
  `Metric.intShift_mem_uniformRoeSubalgebra`, `Metric.intReflect`,
  `Metric.intReflect_not_mem_uniformRoeSubalgebra`, `Metric.intCoerciveLaplacian`,
  `Metric.exists_posSqrt_intCoerciveLaplacian`: off-diagonal decay obstruction and concrete
  witnesses on $\mathbb{Z}$ separating $S \in C^*_u(\mathbb{Z})$ from
  $J \notin C^*_u(\mathbb{Z})$, plus a non-diagonal coercive self-adjoint witness in
  $C^*_u(\mathbb{Z})$.

## References

* J. Roe, *Lectures on Coarse Geometry*, AMS University Lecture Series 31, 2003,
  doi:10.1090/ulect/031.
* R. Willett and G. Yu, *Higher Index Theory*, Cambridge University Press, 2020,
  doi:10.1017/9781108867351.
* N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, AMS GSM 88,
  2008, doi:10.1090/gsm/088.
* J. Špakula and R. Willett, *On rigidity of Roe algebras*, Adv. Math. 249 (2013), 289–310,
  doi:10.1016/j.aim.2013.09.006.
* B. M. Braga and I. Farah, *On the rigidity of uniform Roe algebras over uniformly locally finite
  coarse spaces*, Trans. Amer. Math. Soc. 374 (2021), 1007–1040, doi:10.1090/tran/8180.
* V. Manuilov, *A continuous field of Roe algebras*, arXiv:2312.09363 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric PaperLib Set Topology
open scoped ComplexOrder InnerProductSpace NNReal

universe u

namespace PaperLib

/-! ### Canonical $\ell^2$ Basis Helpers and Rectangular Matrix-Entry Calculus -/

section Ell2MatrixEntry

@[simp, grind =]
theorem inner_ell2Basis_right {Y : Type*} (f : lp (fun _ : Y ↦ ℂ) 2) (y : Y) :
    ⟪f, ell2Basis Y y⟫_ℂ = star (f y) := by
  rw [← inner_conj_symm, inner_ell2Basis_left, starRingEnd_apply]

/-- Self-inner product of $\delta_y \in \ell^2(Y, \mathbb{C})$ equals $1$. -/
@[grind =]
theorem inner_ell2Basis_self {Y : Type*} (y : Y) : ⟪ell2Basis Y y, ell2Basis Y y⟫_ℂ = 1 := by
  rw [inner_ell2Basis_left, ell2Basis_apply_self]

/-- Canonical $(x, y)$ matrix entry $\langle \delta_x, T \delta_y \rangle_{\mathbb{C}}$ of a
bounded linear operator $T : \ell^2(B, \mathbb{C}) \to \ell^2(A, \mathbb{C})$. -/
@[expose] noncomputable def ell2MatrixEntry {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) : ℂ :=
  ⟪ell2Basis A x, T (ell2Basis B y)⟫_ℂ

theorem ell2MatrixEntry_def {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ell2MatrixEntry T x y = ⟪ell2Basis A x, T (ell2Basis B y)⟫_ℂ := rfl

/-- Evaluation form $T(x, y) = (T \delta_y)(x)$ of the operator matrix entry. -/
@[grind =]
theorem ell2MatrixEntry_eq_apply {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ell2MatrixEntry T x y = T (ell2Basis B y) x := by
  rw [ell2MatrixEntry_def, inner_ell2Basis_left]

@[simp, grind =]
theorem ell2MatrixEntry_zero {A B : Type*} (x : A) (y : B) :
    ell2MatrixEntry (0 : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) x y = 0 := by
  simp [ell2MatrixEntry_def]

@[simp, grind =]
theorem ell2MatrixEntry_add {A B : Type*}
    (T S : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ell2MatrixEntry (T + S) x y = ell2MatrixEntry T x y + ell2MatrixEntry S x y := by
  simp [ell2MatrixEntry_def, inner_add_right]

@[simp, grind =]
theorem ell2MatrixEntry_neg {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ell2MatrixEntry (-T) x y = -ell2MatrixEntry T x y := by
  simp [ell2MatrixEntry_def]

@[simp, grind =]
theorem ell2MatrixEntry_sub {A B : Type*}
    (T S : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ell2MatrixEntry (T - S) x y = ell2MatrixEntry T x y - ell2MatrixEntry S x y := by
  simp [ell2MatrixEntry_def, inner_sub_right]

@[simp, grind =]
theorem ell2MatrixEntry_smul {A B : Type*} (c : ℂ)
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ell2MatrixEntry (c • T) x y = c * ell2MatrixEntry T x y := by
  simp [ell2MatrixEntry_def, inner_smul_right]

@[simp]
theorem ell2MatrixEntry_sum {A B ι : Type*} (s : Finset ι)
    (f : ι → lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ell2MatrixEntry (∑ i ∈ s, f i) x y = ∑ i ∈ s, ell2MatrixEntry (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ell2MatrixEntry_add, ih, Finset.sum_insert ha]

theorem ell2MatrixEntry_id {A : Type*} (x y : A) :
    ell2MatrixEntry (ContinuousLinearMap.id ℂ (lp (fun _ : A ↦ ℂ) 2)) x y = ell2Basis A y x := by
  rw [ell2MatrixEntry_eq_apply, ContinuousLinearMap.id_apply]

theorem ell2MatrixEntry_one {A : Type*} (x y : A) :
    ell2MatrixEntry (1 : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) x y = ell2Basis A y x :=
  ell2MatrixEntry_id x y

@[simp]
theorem ell2MatrixEntry_id_self {A : Type*} (x : A) :
    ell2MatrixEntry (ContinuousLinearMap.id ℂ (lp (fun _ : A ↦ ℂ) 2)) x x = 1 := by
  rw [ell2MatrixEntry_id, ell2Basis_apply_self]

@[simp]
theorem ell2MatrixEntry_id_of_ne {A : Type*} {x y : A} (h : x ≠ y) :
    ell2MatrixEntry (ContinuousLinearMap.id ℂ (lp (fun _ : A ↦ ℂ) 2)) x y = 0 := by
  rw [ell2MatrixEntry_id, ell2Basis_apply_of_ne h]

@[grind =]
theorem ell2MatrixEntry_one_self {A : Type*} (x : A) :
    ell2MatrixEntry (1 : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) x x = 1 :=
  ell2MatrixEntry_id_self x

@[simp]
theorem ell2MatrixEntry_one_of_ne {A : Type*} {x y : A} (h : x ≠ y) :
    ell2MatrixEntry (1 : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) x y = 0 :=
  ell2MatrixEntry_id_of_ne h

/-- Matrix elements of the Hilbert-space adjoint are conjugate-transposed. -/
@[simp, grind =]
theorem ell2MatrixEntry_adjoint {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : B) (y : A) :
    ell2MatrixEntry (ContinuousLinearMap.adjoint T) x y = star (ell2MatrixEntry T y x) := by
  rw [ell2MatrixEntry_def, ell2MatrixEntry_def, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm]
  rfl

/-- Matrix elements of `star T` on $\ell^2(A, \mathbb{C})$ are conjugate-transposed. -/
@[simp, grind =]
theorem ell2MatrixEntry_star {A : Type*}
    (T : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x y : A) :
    ell2MatrixEntry (star T) x y = star (ell2MatrixEntry T y x) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ell2MatrixEntry_adjoint]

/-- Every matrix entry of a bounded operator between $\ell^2$-spaces is bounded in norm by the
operator norm. -/
theorem norm_ell2MatrixEntry_le {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ‖ell2MatrixEntry T x y‖ ≤ ‖T‖ := calc
  ‖ell2MatrixEntry T x y‖
    ≤ ‖ell2Basis A x‖ * ‖T (ell2Basis B y)‖ := norm_inner_le_norm _ _
  _ ≤ 1 * (‖T‖ * ‖ell2Basis B y‖) := by
      rw [norm_ell2Basis]; gcongr; exact T.le_opNorm (ell2Basis B y)
  _ = ‖T‖ := by rw [norm_ell2Basis, mul_one, one_mul]

/-- Bounded linear operators $\ell^2(B, \mathbb{C}) \to \ell^2(A, \mathbb{C})$ are uniquely
determined by their matrix entries. -/
theorem ext_ell2MatrixEntry {A B : Type*}
    {T S : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2}
    (h : ∀ x y, ell2MatrixEntry T x y = ell2MatrixEntry S x y) : T = S := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hbasis : ∀ y : B, T (ell2Basis B y) = S (ell2Basis B y) := fun y ↦ by
    ext x; simpa only [ell2MatrixEntry_eq_apply] using h x y
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hT := (lp.hasSum_single (by norm_num) f).map T T.continuous
  have hS := (lp.hasSum_single (by norm_num) f).map S S.continuous
  have heq : (T ∘ fun y : B ↦ lp.single 2 y (f y)) = (S ∘ fun y : B ↦ lp.single 2 y (f y)) := by
    ext y x
    have hsg : lp.single 2 y (f y) = f y • ell2Basis B y := by
      ext k
      by_cases hk : k = y
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk, ell2Basis_apply_of_ne hk]
    simp only [Function.comp_apply, hsg, map_smul, hbasis y]
  rw [heq] at hT
  exact hT.unique hS

/-- Injectivity of the matrix-entry map on $\mathcal{B}(\ell^2(B, \mathbb{C}),
\ell^2(A, \mathbb{C}))$. -/
theorem ell2MatrixEntry_injective {A B : Type*} :
    Function.Injective (ell2MatrixEntry (A := A) (B := B)) :=
  fun _ _ h ↦ ext_ell2MatrixEntry fun x y ↦ congrFun (congrFun h x) y

/-- An operator vanishes if and only if its matrix representation vanishes identically. -/
theorem ell2MatrixEntry_eq_zero_iff {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    ell2MatrixEntry T = 0 ↔ T = 0 :=
  ⟨fun h ↦ ell2MatrixEntry_injective (by ext x y; simp [h]), fun h ↦ by subst h; ext x y; simp⟩

/-- Operator application expressed as an unconditionally convergent series in matrix entries:
$(T f)(x) = \sum_{y \in B} T(x, y)\, f(y)$. -/
theorem hasSum_ell2MatrixEntry_apply {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    HasSum (fun y : B ↦ ell2MatrixEntry T x y * f y) (T f x) := by
  have h1 : ⟪ContinuousLinearMap.adjoint T (ell2Basis A x), f⟫_ℂ = T f x := by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_ell2Basis_left]
  rw [← h1]
  refine (lp.hasSum_inner (𝕜 := ℂ)
    (ContinuousLinearMap.adjoint T (ell2Basis A x)) f).congr_fun fun y ↦ ?_
  rw [RCLike.inner_apply', ← ell2MatrixEntry_eq_apply, ell2MatrixEntry_adjoint,
    ← RCLike.star_def, star_star]

/-- Coordinate formula $(T f)(x) = \sum_{y \in B} T(x, y)\, f(y)$ for any bounded operator on
$\ell^2$. -/
theorem ell2MatrixEntry_apply_eq_tsum {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    T f x = ∑' y : B, ell2MatrixEntry T x y * f y :=
  (hasSum_ell2MatrixEntry_apply T f x).tsum_eq.symm

/-- Matrix multiplication for compositions of bounded operators between $\ell^2$-spaces converges
unconditionally: $(T \circ S)(x, y) = \sum_{z \in B} T(x, z)\, S(z, y)$. -/
theorem hasSum_ell2MatrixEntry_comp {A B C : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (S : lp (fun _ : C ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) (x : A) (y : C) :
    HasSum (fun z : B ↦ ell2MatrixEntry T x z * ell2MatrixEntry S z y)
      (ell2MatrixEntry (T.comp S) x y) := by
  rw [ell2MatrixEntry_eq_apply]
  exact (hasSum_ell2MatrixEntry_apply T (S (ell2Basis C y)) x).congr_fun fun z ↦ by
    rw [ell2MatrixEntry_eq_apply S]

/-- Summability of $\sum_{z \in B} T(x, z)\, S(z, y)$ for bounded operators on $\ell^2$-spaces. -/
theorem summable_ell2MatrixEntry_comp {A B C : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (S : lp (fun _ : C ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) (x : A) (y : C) :
    Summable (fun z : B ↦ ell2MatrixEntry T x z * ell2MatrixEntry S z y) :=
  (hasSum_ell2MatrixEntry_comp T S x y).summable

/-- Series formula $(T \circ S)(x, y) = \sum_{z \in B} T(x, z)\, S(z, y)$ for operator
composition. -/
theorem ell2MatrixEntry_comp {A B C : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (S : lp (fun _ : C ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) (x : A) (y : C) :
    ell2MatrixEntry (T.comp S) x y = ∑' z : B, ell2MatrixEntry T x z * ell2MatrixEntry S z y :=
  (hasSum_ell2MatrixEntry_comp T S x y).tsum_eq.symm

/-- Series formula $(T S)(x, y) = \sum_{z \in A} T(x, z)\, S(z, y)$ for operator multiplication. -/
theorem ell2MatrixEntry_mul {A : Type*}
    (T S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x y : A) :
    ell2MatrixEntry (T * S) x y = ∑' z : A, ell2MatrixEntry T x z * ell2MatrixEntry S z y :=
  ell2MatrixEntry_comp T S x y

/-- Matrix elements of `InnerProductSpace.rankOne ℂ u v` equal $u(x) \overline{v(y)}$. -/
@[simp, grind =]
theorem ell2MatrixEntry_rankOne {A B : Type*}
    (u : lp (fun _ : A ↦ ℂ) 2) (v : lp (fun _ : B ↦ ℂ) 2) (x : A) (y : B) :
    ell2MatrixEntry (InnerProductSpace.rankOne ℂ u v) x y = u x * star (v y) := by
  rw [ell2MatrixEntry_def, InnerProductSpace.inner_right_rankOne_apply, inner_ell2Basis_left,
    inner_ell2Basis_right]

end Ell2MatrixEntry

/-! ### Rectangular and Square Weighted Schur Tests -/

section WeightedSchurTest

/-- Row/column $\ell^1$-bound from finite support of cardinality at most $N$ and uniform entry
bound $M \ge 0$. -/
theorem summable_and_tsum_norm_mul_one_le_of_ncard_le {ι : Type*} (g : ι → ℂ) {N : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hfin : {i | g i ≠ 0}.Finite) (hcard : {i | g i ≠ 0}.ncard ≤ N)
    (hbdd : ∀ i, ‖g i‖ ≤ M) :
    Summable (fun i ↦ ‖g i‖ * (1 : ℝ)) ∧ ∑' i, ‖g i‖ * (1 : ℝ) ≤ ((N : ℝ) * M) * 1 := by
  let S : Finset ι := hfin.toFinset
  have hzero : ∀ i ∉ S, ‖g i‖ * (1 : ℝ) = 0 := fun i hi ↦ by
    have hg0 : g i = 0 := by_contra fun hne ↦ hi (hfin.mem_toFinset.mpr hne)
    simp [hg0]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero, mul_one]
  have hScard : (S.card : ℝ) ≤ N := by
    exact_mod_cast (Set.ncard_eq_toFinset_card _ hfin ▸ hcard : S.card ≤ N)
  calc ∑ i ∈ S, ‖g i‖ * 1
      ≤ ∑ _i ∈ S, M := Finset.sum_le_sum fun i _ ↦ by simpa using hbdd i
    _ = (S.card : ℝ) * M := by simp
    _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right hScard hM

private lemma schur_entry_div_le {A B : Type*} {K : A → B → ℂ}
    {p : A → ℝ} {q : B → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) {C₂ : ℝ}
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (x : A) (y : B) :
    ‖K x y‖ / q y ≤ C₂ / p x := by
  have hle : ‖K x y‖ * p x ≤ C₂ * q y :=
    (Summable.le_tsum (hcol y).1 x fun z _ ↦ mul_nonneg (norm_nonneg _) (hp z).le).trans
      (hcol y).2
  rwa [div_le_div_iff₀ (hq y) (hp x)]

private lemma schur_weighted_sq_summable {A B : Type*} {K : A → B → ℂ}
    {p : A → ℝ} {q : B → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) {C₂ : ℝ}
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    Summable (fun y : B ↦ (‖K x y‖ / q y) * ‖f y‖ ^ 2) := by
  have hf2 : Summable (fun y : B ↦ ‖f y‖ ^ 2) := by
    simpa [Real.rpow_two] using
      (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  refine Summable.of_nonneg_of_le (fun y ↦ by positivity [hq y]) (fun y ↦ ?_)
    (hf2.mul_left (C₂ / p x))
  exact mul_le_mul_of_nonneg_right (schur_entry_div_le hp hq hcol x y) (sq_nonneg _)

private lemma schur_row_summable_and_sq_le {A B : Type*} {K : A → B → ℂ}
    {p : A → ℝ} {q : B → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    Summable (fun y : B ↦ K x y * f y) ∧
      ‖∑' y : B, K x y * f y‖ ^ 2 ≤
        (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 := by
  have hw := schur_weighted_sq_summable hp hq hcol f x
  have hnonneg_g : ∀ y : B, 0 ≤ (‖K x y‖ / q y) * ‖f y‖ ^ 2 := fun y ↦ by positivity [hq y]
  have hfin : ∀ s : Finset B, ∑ y ∈ s, ‖K x y * f y‖ ≤
      Real.sqrt (C₁ * p x) * Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2) := by
    intro s
    have hsplit : ∑ y ∈ s, ‖K x y * f y‖ =
        ∑ y ∈ s, Real.sqrt (‖K x y‖ * q y) * Real.sqrt ((‖K x y‖ / q y) * ‖f y‖ ^ 2) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [norm_mul, ← Real.sqrt_mul (mul_nonneg (norm_nonneg _) (hq y).le)]
      have hqne : q y ≠ 0 := (hq y).ne'
      have halg : ‖K x y‖ * q y * (‖K x y‖ / q y * ‖f y‖ ^ 2) = (‖K x y‖ * ‖f y‖) ^ 2 := by
        field_simp [hqne]
      rw [halg, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hsplit]
    calc ∑ y ∈ s, Real.sqrt (‖K x y‖ * q y) * Real.sqrt ((‖K x y‖ / q y) * ‖f y‖ ^ 2)
        ≤ Real.sqrt (∑ y ∈ s, ‖K x y‖ * q y) *
            Real.sqrt (∑ y ∈ s, (‖K x y‖ / q y) * ‖f y‖ ^ 2) :=
          Real.sum_sqrt_mul_sqrt_le s (fun y ↦ mul_nonneg (norm_nonneg _) (hq y).le) hnonneg_g
      _ ≤ Real.sqrt (C₁ * p x) *
            Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2) := by
          gcongr
          · exact (Summable.sum_le_tsum s (fun y _ ↦ mul_nonneg (norm_nonneg _) (hq y).le)
              (hrow x).1).trans (hrow x).2
          · exact Summable.sum_le_tsum s (fun y _ ↦ hnonneg_g y) hw
  have hsum_norm : Summable (fun y : B ↦ ‖K x y * f y‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  refine ⟨hsum_norm.of_norm, ?_⟩
  have hnorm_le : ‖∑' y : B, K x y * f y‖ ≤
      Real.sqrt (C₁ * p x) * Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_of_sum_le hfin)
  calc ‖∑' y : B, K x y * f y‖ ^ 2
      = ‖∑' y : B, K x y * f y‖ * ‖∑' y : B, K x y * f y‖ := sq _
    _ ≤ (Real.sqrt (C₁ * p x) * Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2)) *
          (Real.sqrt (C₁ * p x) * Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2)) :=
        mul_self_le_mul_self (norm_nonneg _) hnorm_le
    _ = (Real.sqrt (C₁ * p x) * Real.sqrt (C₁ * p x)) *
          (Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2) *
            Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2)) := by ring
    _ = (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 := by
        rw [Real.mul_self_sqrt (mul_nonneg hC₁ (hp x).le),
          Real.mul_self_sqrt (tsum_nonneg hnonneg_g)]

private lemma schur_l2_bound {A B : Type*} {K : A → B → ℂ}
    {p : A → ℝ} {q : B → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (f : lp (fun _ : B ↦ ℂ) 2) :
    Summable (fun x : A ↦ ‖∑' y : B, K x y * f y‖ ^ 2) ∧
      ∑' x : A, ‖∑' y : B, K x y * f y‖ ^ 2 ≤ C₁ * C₂ * ‖f‖ ^ 2 := by
  have hf2 : Summable (fun y : B ↦ ‖f y‖ ^ 2) := by
    simpa [Real.rpow_two] using
      (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hfnorm : ∑' y : B, ‖f y‖ ^ 2 = ‖f‖ ^ 2 := by
    simpa [Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f).symm
  have hfin : ∀ t : Finset A, ∑ x ∈ t, ‖∑' y : B, K x y * f y‖ ^ 2 ≤ C₁ * C₂ * ‖f‖ ^ 2 := by
    intro t
    have hstep1 : ∑ x ∈ t, ‖∑' y : B, K x y * f y‖ ^ 2 ≤
        ∑ x ∈ t, (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 :=
      Finset.sum_le_sum fun x _ ↦ (schur_row_summable_and_sq_le hp hq hC₁ hrow hcol f x).2
    have hsumm : ∀ x ∈ t, Summable (fun y : B ↦ (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2) := fun x _ ↦
      ((schur_weighted_sq_summable hp hq hcol f x).mul_left (p x)).congr fun y ↦ by ring
    have hrew : ∑ x ∈ t, (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 =
        C₁ * ∑' y : B, ∑ x ∈ t, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 := by
      have hinner : ∀ x : A, (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 =
          C₁ * ∑' y : B, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 := fun x ↦ by
        rw [mul_assoc, ← tsum_mul_left]; congr 1; exact tsum_congr fun y ↦ by ring
      simp_rw [hinner, ← Finset.mul_sum]; rw [Summable.tsum_finsetSum hsumm]
    have hpoint : ∀ y : B, ∑ x ∈ t, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 ≤ C₂ * ‖f y‖ ^ 2 := fun y ↦ by
      have hfact : ∑ x ∈ t, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 =
          ((∑ x ∈ t, ‖K x y‖ * p x) / q y) * ‖f y‖ ^ 2 := by rw [Finset.sum_div, Finset.sum_mul]
      rw [hfact]
      have hdiv : (∑ x ∈ t, ‖K x y‖ * p x) / q y ≤ C₂ := by
        rw [div_le_iff₀ (hq y)]
        exact (Summable.sum_le_tsum t (fun x _ ↦ mul_nonneg (norm_nonneg _) (hp x).le)
          (hcol y).1).trans (hcol y).2
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    calc ∑ x ∈ t, ‖∑' y : B, K x y * f y‖ ^ 2
        ≤ C₁ * ∑' y : B, ∑ x ∈ t, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 := hrew ▸ hstep1
      _ ≤ C₁ * ∑' y : B, C₂ * ‖f y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum hpoint (summable_sum hsumm) (hf2.mul_left C₂)) hC₁
      _ = C₁ * C₂ * ‖f‖ ^ 2 := by rw [tsum_mul_left, hfnorm, mul_assoc]
  have hsum : Summable (fun x : A ↦ ‖∑' y : B, K x y * f y‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- The bounded linear operator $\ell^2(B, \mathbb{C}) \to \ell^2(A, \mathbb{C})$ constructed by
the rectangular weighted Schur test from a kernel $K : A \to B \to \mathbb{C}$, positive weights
$p : A \to (0, \infty)$ and $q : B \to (0, \infty)$, and row/column bounds $C_1, C_2 \ge 0$. -/
@[expose] noncomputable def clmOfWeightedSchurTest {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y) :
    lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ∑' y : B, K x y * f y,
        (memℓp_gen_iff (by norm_num)).mpr (by
          simpa [Real.rpow_two] using (schur_l2_bound hp hq hC₁ hrow hcol f).1)⟩
      map_add' := fun f g ↦ by
        ext x
        change ∑' y : B, K x y * (f y + g y) =
          (∑' y : B, K x y * f y) + ∑' y : B, K x y * g y
        simp_rw [mul_add]
        exact (schur_row_summable_and_sq_le hp hq hC₁ hrow hcol f x).1.tsum_add
          (schur_row_summable_and_sq_le hp hq hC₁ hrow hcol g x).1
      map_smul' := fun c f ↦ by
        ext x
        change ∑' y : B, K x y * (c * f y) = c * ∑' y : B, K x y * f y
        simp_rw [mul_left_comm]; exact tsum_mul_left }
    (Real.sqrt (C₁ * C₂))
    fun f ↦ by
      let y : lp (fun _ : A ↦ ℂ) 2 := ⟨fun x ↦ ∑' z : B, K x z * f z,
        (memℓp_gen_iff (by norm_num)).mpr (by
          simpa [Real.rpow_two] using (schur_l2_bound hp hq hC₁ hrow hcol f).1)⟩
      have hnorm : ‖y‖ ^ 2 = ∑' x : A, ‖∑' z : B, K x z * f z‖ ^ 2 := by
        simpa [Real.rpow_two, y] using
          lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
      have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (C₁ * C₂) * ‖f‖) ^ 2 := by
        rw [hnorm, mul_pow, Real.sq_sqrt (mul_nonneg hC₁ hC₂)]
        exact (schur_l2_bound hp hq hC₁ hrow hcol f).2
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

@[simp, grind =]
theorem clmOfWeightedSchurTest_apply {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    clmOfWeightedSchurTest K p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol f x =
      ∑' y : B, K x y * f y := rfl

@[simp, grind =]
theorem ell2MatrixEntry_clmOfWeightedSchurTest {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y) :
    ell2MatrixEntry (clmOfWeightedSchurTest K p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol) = K := by
  ext x y
  rw [ell2MatrixEntry_eq_apply, clmOfWeightedSchurTest_apply, tsum_eq_single y]
  · rw [ell2Basis_apply_self, mul_one]
  · intro z hz; rw [ell2Basis_apply_of_ne hz, mul_zero]

/-- Operator-norm bound $\|T\| \le \sqrt{C_1 C_2}$ for `PaperLib.clmOfWeightedSchurTest`. -/
theorem norm_clmOfWeightedSchurTest_le {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y) :
    ‖clmOfWeightedSchurTest K p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol‖ ≤ Real.sqrt (C₁ * C₂) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Rectangular weighted Schur test: given a kernel $K : A \to B \to \mathbb{C}$ and positive
weights $p : A \to (0, \infty)$ and $q : B \to (0, \infty)$ satisfying weighted row and column sum
bounds with constants $C_1, C_2 \ge 0$, there exists a unique bounded linear operator
$T : \ell^2(B, \mathbb{C}) \to \ell^2(A, \mathbb{C})$ with matrix representation $K$, and it
satisfies $\|T\| \le \sqrt{C_1 C_2}$. -/
theorem existsUnique_clm_of_weighted_schur_test {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y) :
    ∃! T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2,
      ell2MatrixEntry T = K ∧ ‖T‖ ≤ Real.sqrt (C₁ * C₂) := by
  refine ⟨clmOfWeightedSchurTest K p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol,
    ⟨ell2MatrixEntry_clmOfWeightedSchurTest .., norm_clmOfWeightedSchurTest_le ..⟩, ?_⟩
  rintro S ⟨hS, _⟩
  exact ell2MatrixEntry_injective (hS.trans (ell2MatrixEntry_clmOfWeightedSchurTest ..).symm)

/-- Operator-norm bound $\|T\| \le \sqrt{C_1 C_2}$ for an existing bounded linear operator whose
matrix satisfies the weighted Schur test. -/
theorem norm_le_of_weighted_schur_test {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖ell2MatrixEntry T x y‖ * q y) ∧
      ∑' y, ‖ell2MatrixEntry T x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖ell2MatrixEntry T x y‖ * p x) ∧
      ∑' x, ‖ell2MatrixEntry T x y‖ * p x ≤ C₂ * q y) :
    ‖T‖ ≤ Real.sqrt (C₁ * C₂) := by
  have heq : T = clmOfWeightedSchurTest (ell2MatrixEntry T) p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol :=
    ell2MatrixEntry_injective (ell2MatrixEntry_clmOfWeightedSchurTest ..).symm
  rw [heq]
  exact norm_clmOfWeightedSchurTest_le ..

/-- Square weighted Schur test on a nonempty index set $\Gamma$: given
$K : \Gamma \to \Gamma \to \mathbb{C}$, a positive weight $p : \Gamma \to (0, \infty)$, and real
constants $C_1, C_2$ with $\sum_z |K(x, z)| p(z) \le C_1 p(x)$ and
$\sum_z |K(z, y)| p(z) \le C_2 p(y)$ for all $x, y \in \Gamma$, there exists a unique bounded
linear operator $T$ on $\ell^2(\Gamma, \mathbb{C})$ with matrix $K$ and
$\|T\| \le \sqrt{C_1 C_2}$. -/
theorem existsUnique_clm_of_weighted_schur_test_self {Γ : Type*} [Nonempty Γ] (K : Γ → Γ → ℂ)
    (p : Γ → ℝ) (hp : ∀ x, 0 < p x) (C₁ C₂ : ℝ)
    (hrow : ∀ x, Summable (fun z ↦ ‖K x z‖ * p z) ∧ ∑' z, ‖K x z‖ * p z ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun z ↦ ‖K z y‖ * p z) ∧ ∑' z, ‖K z y‖ * p z ≤ C₂ * p y) :
    ∃! T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2,
      ell2MatrixEntry T = K ∧ ‖T‖ ≤ Real.sqrt (C₁ * C₂) := by
  obtain ⟨x₀⟩ := ‹Nonempty Γ›
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left
    ((tsum_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (hp z).le).trans (hrow x₀).2) (hp x₀)
  have hC₂ : 0 ≤ C₂ := nonneg_of_mul_nonneg_left
    ((tsum_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (hp z).le).trans (hcol x₀).2) (hp x₀)
  exact existsUnique_clm_of_weighted_schur_test K p p hp hp C₁ C₂ hC₁ hC₂ hrow hcol

end WeightedSchurTest

end PaperLib

namespace ContinuousLinearMap

/-! ### Matrix Determination and Controlled Uniform Propagation on $\ell^2(Y, \mathbb{C})$ -/

section BasisExt

/-- Every matrix entry $\langle \delta_u, A \delta_v \rangle_{\mathbb{C}}$ of a bounded operator
$A$ on $\ell^2(Y, \mathbb{C})$ is bounded in norm by $\|A\|$. -/
theorem norm_inner_ell2Basis_le {Y : Type u}
    (A : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) (u v : Y) :
    ‖⟪ell2Basis Y u, A (ell2Basis Y v)⟫_ℂ‖ ≤ ‖A‖ :=
  PaperLib.norm_ell2MatrixEntry_le A u v

/-- Two bounded linear operators on $\ell^2(Y, \mathbb{C})$ are equal if and only if they have the
same matrix coefficients with respect to `PaperLib.ell2Basis Y`. -/
theorem ext_ell2Basis {Y : Type u} {A B : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (h : ∀ u v : Y, ⟪ell2Basis Y u, A (ell2Basis Y v)⟫_ℂ = ⟪ell2Basis Y u, B (ell2Basis Y v)⟫_ℂ) :
    A = B :=
  PaperLib.ext_ell2MatrixEntry h

end BasisExt

section UniformPropagation

variable {Y : Type u} [PseudoMetricSpace Y]

/-- A bounded operator $T$ on $\ell^2(Y, \mathbb{C})$ has **uniform propagation at most $R$** if
$0 \le R$ and $\langle \delta_u, T \delta_v \rangle_{\mathbb{C}} = 0$ whenever $d(u, v) > R$. -/
@[expose] def HasUniformPropagationLE (R : ℝ)
    (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) : Prop :=
  0 ≤ R ∧ ∀ u v : Y, R < dist u v → ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = 0

lemma hasUniformPropagationLE_def (R : ℝ) (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    HasUniformPropagationLE R T =
      (0 ≤ R ∧ ∀ u v : Y, R < dist u v → ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = 0) := rfl

@[grind =]
theorem hasUniformPropagationLE_iff (R : ℝ) (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    HasUniformPropagationLE R T ↔
      0 ≤ R ∧ ∀ u v : Y, R < dist u v → ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = 0 := Iff.rfl

/-- The zero operator on $\ell^2(Y, \mathbb{C})$ has uniform propagation at most $0$. -/
theorem hasUniformPropagationLE_zero :
    HasUniformPropagationLE (0 : ℝ) (0 : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  ⟨le_rfl, fun _ _ _ ↦ by simp⟩

/-- The identity operator on $\ell^2(Y, \mathbb{C})$ has uniform propagation at most $0$. -/
theorem hasUniformPropagationLE_id :
    HasUniformPropagationLE (0 : ℝ) (ContinuousLinearMap.id ℂ (lp (fun _ : Y ↦ ℂ) 2)) :=
  ⟨le_rfl, fun u v huv ↦ by
    have hne : v ≠ u := fun h ↦ by subst h; simp at huv
    simp [inner_ell2Basis_of_ne hne]⟩

/-- The multiplicative unit $1$ on $\ell^2(Y, \mathbb{C})$ has uniform propagation at most $0$. -/
theorem hasUniformPropagationLE_one :
    HasUniformPropagationLE (0 : ℝ) (1 : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  hasUniformPropagationLE_id

/-- A bounded operator $T$ on $\ell^2(Y, \mathbb{C})$ has **finite uniform propagation** if there
exists $R \in \mathbb{R}$ such that `HasUniformPropagationLE R T` holds. -/
@[expose] def HasFiniteUniformPropagation (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    Prop :=
  ∃ R : ℝ, HasUniformPropagationLE R T

lemma hasFiniteUniformPropagation_def (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    HasFiniteUniformPropagation T = (∃ R : ℝ, HasUniformPropagationLE R T) := rfl

@[simp, grind =]
theorem hasFiniteUniformPropagation_iff (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    HasFiniteUniformPropagation T ↔ ∃ R : ℝ, HasUniformPropagationLE R T := Iff.rfl

/-- The zero operator on $\ell^2(Y, \mathbb{C})$ has finite uniform propagation. -/
theorem hasFiniteUniformPropagation_zero :
    HasFiniteUniformPropagation (0 : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  ⟨0, hasUniformPropagationLE_zero⟩

/-- The identity operator on $\ell^2(Y, \mathbb{C})$ has finite uniform propagation. -/
theorem hasFiniteUniformPropagation_id :
    HasFiniteUniformPropagation (ContinuousLinearMap.id ℂ (lp (fun _ : Y ↦ ℂ) 2)) :=
  ⟨0, hasUniformPropagationLE_id⟩

/-- The multiplicative unit $1$ on $\ell^2(Y, \mathbb{C})$ has finite uniform propagation. -/
theorem hasFiniteUniformPropagation_one :
    HasFiniteUniformPropagation (1 : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  ⟨0, hasUniformPropagationLE_one⟩

section Operations

variable {R R₁ R₂ : ℝ} {T S : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}

/-- Nonnegativity of any admissible uniform propagation bound $R$. -/
theorem HasUniformPropagationLE.nonneg (hT : HasUniformPropagationLE R T) : 0 ≤ R := hT.1

/-- Off-diagonal vanishing of matrix entries beyond the propagation radius $R$. -/
theorem HasUniformPropagationLE.inner_eq_zero (hT : HasUniformPropagationLE R T) {u v : Y}
    (huv : R < dist u v) : ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = 0 := hT.2 u v huv

/-- Monotonicity of uniform propagation with respect to the scale parameter $R$. -/
theorem HasUniformPropagationLE.mono (hT : HasUniformPropagationLE R₁ T) (hR : R₁ ≤ R₂) :
    HasUniformPropagationLE R₂ T :=
  ⟨hT.1.trans hR, fun u v huv ↦ hT.2 u v (lt_of_le_of_lt hR huv)⟩

/-- Sum of operators of uniform propagation $\le R_1$ and $\le R_2$ has uniform propagation at most
$\max(R_1, R_2)$. -/
theorem HasUniformPropagationLE.add (hT : HasUniformPropagationLE R₁ T)
    (hS : HasUniformPropagationLE R₂ S) : HasUniformPropagationLE (max R₁ R₂) (T + S) :=
  ⟨le_max_of_le_left hT.1, fun u v huv ↦ by
    rw [add_apply, inner_add_right, hT.2 u v (lt_of_le_of_lt (le_max_left R₁ R₂) huv),
      hS.2 u v (lt_of_le_of_lt (le_max_right R₁ R₂) huv), add_zero]⟩

/-- Scalar multiplication preserves uniform propagation bounds. -/
theorem HasUniformPropagationLE.smul (hT : HasUniformPropagationLE R T) (c : ℂ) :
    HasUniformPropagationLE R (c • T) :=
  ⟨hT.1, fun u v huv ↦ by rw [smul_apply, inner_smul_right, hT.2 u v huv, mul_zero]⟩

/-- Negation preserves uniform propagation bounds. -/
theorem HasUniformPropagationLE.neg (hT : HasUniformPropagationLE R T) :
    HasUniformPropagationLE R (-T) := by simpa using hT.smul (-1 : ℂ)

/-- Difference of operators of uniform propagation $\le R_1$ and $\le R_2$ has uniform propagation
at most $\max(R_1, R_2)$. -/
theorem HasUniformPropagationLE.sub (hT : HasUniformPropagationLE R₁ T)
    (hS : HasUniformPropagationLE R₂ S) : HasUniformPropagationLE (max R₁ R₂) (T - S) := by
  rw [sub_eq_add_neg]; exact hT.add hS.neg

/-- Taking the Hilbert-space adjoint (`star`) preserves uniform propagation bounds. -/
theorem HasUniformPropagationLE.star_op (hT : HasUniformPropagationLE R T) :
    HasUniformPropagationLE R (star T) :=
  ⟨hT.1, fun u v huv ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, hT.2 v u (by rwa [dist_comm]), map_zero]⟩

/-- Composition of operators of uniform propagation $\le R_1$ and $\le R_2$ has uniform propagation
at most $R_1 + R_2$. -/
theorem HasUniformPropagationLE.comp (hT : HasUniformPropagationLE R₁ T)
    (hS : HasUniformPropagationLE R₂ S) : HasUniformPropagationLE (R₁ + R₂) (T.comp S) := by
  refine ⟨add_nonneg hT.1 hS.1, fun u v huv ↦ ?_⟩
  change PaperLib.ell2MatrixEntry (T.comp S) u v = 0
  have h0 (y : Y) : PaperLib.ell2MatrixEntry T u y * PaperLib.ell2MatrixEntry S y v = 0 := by
    have htri := dist_triangle u y v
    by_cases h1 : R₁ < dist u y
    · rw [PaperLib.ell2MatrixEntry_def, hT.2 u y h1, zero_mul]
    · rw [PaperLib.ell2MatrixEntry_def S, hS.2 y v (by linarith), mul_zero]
  rw [PaperLib.ell2MatrixEntry_comp]; simp_rw [h0, tsum_zero]

/-- Product of operators of uniform propagation $\le R_1$ and $\le R_2$ has uniform propagation at
most $R_1 + R_2$. -/
theorem HasUniformPropagationLE.mul (hT : HasUniformPropagationLE R₁ T)
    (hS : HasUniformPropagationLE R₂ S) : HasUniformPropagationLE (R₁ + R₂) (T * S) := hT.comp hS

/-- Any operator satisfying `HasUniformPropagationLE R T` has finite uniform propagation. -/
theorem HasUniformPropagationLE.hasFiniteUniformPropagation (hT : HasUniformPropagationLE R T) :
    HasFiniteUniformPropagation T := ⟨R, hT⟩

/-- Finite uniform propagation is closed under addition. -/
theorem HasFiniteUniformPropagation.add (hT : HasFiniteUniformPropagation T)
    (hS : HasFiniteUniformPropagation S) : HasFiniteUniformPropagation (T + S) :=
  let ⟨R₁, hR₁⟩ := hT; let ⟨R₂, hR₂⟩ := hS; ⟨max R₁ R₂, hR₁.add hR₂⟩

/-- Finite uniform propagation is closed under scalar multiplication. -/
theorem HasFiniteUniformPropagation.smul (hT : HasFiniteUniformPropagation T) (c : ℂ) :
    HasFiniteUniformPropagation (c • T) := let ⟨R, hR⟩ := hT; ⟨R, hR.smul c⟩

/-- Finite uniform propagation is closed under negation. -/
theorem HasFiniteUniformPropagation.neg (hT : HasFiniteUniformPropagation T) :
    HasFiniteUniformPropagation (-T) := let ⟨R, hR⟩ := hT; ⟨R, hR.neg⟩

/-- Finite uniform propagation is closed under subtraction. -/
theorem HasFiniteUniformPropagation.sub (hT : HasFiniteUniformPropagation T)
    (hS : HasFiniteUniformPropagation S) : HasFiniteUniformPropagation (T - S) :=
  let ⟨R₁, hR₁⟩ := hT; let ⟨R₂, hR₂⟩ := hS; ⟨max R₁ R₂, hR₁.sub hR₂⟩

/-- Finite uniform propagation is closed under the Hilbert-space adjoint (`star`). -/
theorem HasFiniteUniformPropagation.star_op (hT : HasFiniteUniformPropagation T) :
    HasFiniteUniformPropagation (star T) := let ⟨R, hR⟩ := hT; ⟨R, hR.star_op⟩

/-- Finite uniform propagation is closed under composition. -/
theorem HasFiniteUniformPropagation.comp (hT : HasFiniteUniformPropagation T)
    (hS : HasFiniteUniformPropagation S) : HasFiniteUniformPropagation (T.comp S) :=
  let ⟨R₁, hR₁⟩ := hT; let ⟨R₂, hR₂⟩ := hS; ⟨R₁ + R₂, hR₁.comp hR₂⟩

/-- Finite uniform propagation is closed under operator multiplication. -/
theorem HasFiniteUniformPropagation.mul (hT : HasFiniteUniformPropagation T)
    (hS : HasFiniteUniformPropagation S) : HasFiniteUniformPropagation (T * S) := hT.comp hS

end Operations

end UniformPropagation

/-! ### Coercivity, Loewner Order, and Operator Invertibility on Hilbert Spaces -/

section Coercivity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Characterization of the Loewner lower bound `(c : ℂ) • 1 ≤ G` on a complex Hilbert space:
`(c : ℂ) • 1 ≤ G` holds if and only if `G` is self-adjoint and
`c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ` for all `ξ : H`. -/
theorem smul_one_le_iff_isSelfAdjoint_and_re_inner_ge (G : H →L[ℂ] H) (c : ℝ) :
    (c : ℂ) • (1 : H →L[ℂ] H) ≤ G ↔
      IsSelfAdjoint G ∧ ∀ ξ : H, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ := by
  have hc_sa : IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)) := by
    change star ((c : ℂ) • (1 : H →L[ℂ] H)) = (c : ℂ) • (1 : H →L[ℂ] H); simp
  have hinner_c : ∀ ξ : H, RCLike.re ⟪((c : ℂ) • (1 : H →L[ℂ] H)) ξ, ξ⟫_ℂ = c * ‖ξ‖ ^ 2 := fun ξ ↦
    by rw [smul_apply, one_apply_eq_self, inner_smul_left, Complex.conj_ofReal,
      ← RCLike.ofReal_eq_complex_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  rw [ContinuousLinearMap.le_def]
  refine ⟨fun hpos ↦ ?_, fun ⟨hG_sa, hcoer⟩ ↦ ?_⟩
  · have hsub_sa : IsSelfAdjoint (G - (c : ℂ) • (1 : H →L[ℂ] H)) :=
      isSelfAdjoint_iff_isSymmetric.mpr hpos.isSymmetric
    refine ⟨by simpa using hsub_sa.add hc_sa, fun ξ ↦ ?_⟩
    have h0 : 0 ≤ RCLike.re ⟪(G - (c : ℂ) • (1 : H →L[ℂ] H)) ξ, ξ⟫_ℂ := hpos.re_inner_nonneg_left ξ
    rwa [sub_apply, inner_sub_left, map_sub, hinner_c, sub_nonneg, inner_re_symm] at h0
  · refine ⟨isSelfAdjoint_iff_isSymmetric.mp (hG_sa.sub hc_sa), fun ξ ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪(G - (c : ℂ) • (1 : H →L[ℂ] H)) ξ, ξ⟫_ℂ
    rw [sub_apply, inner_sub_left, map_sub, hinner_c, sub_nonneg, inner_re_symm]; exact hcoer ξ

/-- Every self-adjoint coercive operator `G : H →L[ℂ] H` satisfying
`c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ` with `c > 0` is positive (`G.IsPositive`, i.e., `0 ≤ G`) and
invertible in `H →L[ℂ] H`. -/
theorem isPositive_and_isUnit_of_coercive {G : H →L[ℂ] H} (hG_sa : IsSelfAdjoint G)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ ξ : H, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ) :
    G.IsPositive ∧ IsUnit G := by
  have hpos : G.IsPositive := ⟨isSelfAdjoint_iff_isSymmetric.mp hG_sa, fun ξ ↦ by
    change 0 ≤ RCLike.re ⟪G ξ, ξ⟫_ℂ
    rw [inner_re_symm]; exact (mul_nonneg hc.le (sq_nonneg ‖ξ‖)).trans (hcoer ξ)⟩
  refine ⟨hpos, isUnit_of_forall_le_norm_inner_map G (c := ⟨c, hc.le⟩) hc fun ξ ↦ calc
    ‖ξ‖ ^ 2 * c = c * ‖ξ‖ ^ 2 := mul_comm _ _
    _ ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ := hcoer ξ
    _ = RCLike.re ⟪G ξ, ξ⟫_ℂ := inner_re_symm ξ (G ξ)
    _ ≤ ‖⟪G ξ, ξ⟫_ℂ‖ := RCLike.re_le_norm _⟩

private theorem closedSubalgebra_inv_mem (A_sub : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (A_sub : Set (H →L[ℂ] H))] (u : (H →L[ℂ] H)ˣ) (hu : u.val ∈ A_sub) :
    (u⁻¹).val ∈ A_sub := by
  let a : ↥A_sub := ⟨u.val, hu⟩
  have ha_unit : IsUnit a := (StarSubalgebra.coe_isUnit A_sub).mp u.isUnit
  let v : (↥A_sub)ˣ := ha_unit.unit
  have hv_val : v.val.val = u.val := congrArg Subtype.val ha_unit.unit_spec
  have hv_mul : u.val * (v⁻¹).val.val = 1 := by
    rw [← hv_val]; exact congrArg Subtype.val v.mul_inv
  have hinv_eq : (u⁻¹).val = (v⁻¹).val.val := calc
    (u⁻¹).val = (u⁻¹).val * 1 := (mul_one _).symm
    _ = (u⁻¹).val * (u.val * (v⁻¹).val.val) := by rw [hv_mul]
    _ = ((u⁻¹).val * u.val) * (v⁻¹).val.val := (mul_assoc _ _ _).symm
    _ = (v⁻¹).val.val := by rw [u.inv_mul, one_mul]
  rw [hinv_eq]; exact (v⁻¹).val.prop

private theorem closedSubalgebra_exists_posSqrt_and_inv_mem (A_sub : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (A_sub : Set (H →L[ℂ] H))] {G : H →L[ℂ] H} (hG : G ∈ A_sub)
    (hG_sa : IsSelfAdjoint G) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ ξ : H, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ) :
    ∃ S S_inv : H →L[ℂ] H,
      S ∈ A_sub ∧ S_inv ∈ A_sub ∧ IsSelfAdjoint S ∧ IsSelfAdjoint S_inv ∧
        S.IsPositive ∧ S_inv.IsPositive ∧ S.comp S = G ∧ S.comp S_inv = 1 ∧ S_inv.comp S = 1 := by
  obtain ⟨hG_pos, hG_unit⟩ := isPositive_and_isUnit_of_coercive hG_sa hc hcoer
  have hG_nonneg : 0 ≤ G := nonneg_iff_isPositive.mpr hG_pos
  let S : H →L[ℂ] H := CFC.sqrt G
  have hS_nonneg : 0 ≤ S := CFC.sqrt_nonneg G
  have hS_pos : S.IsPositive := nonneg_iff_isPositive.mp hS_nonneg
  have hS_sa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS_nonneg
  have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G hG_nonneg
  have hS_mem : S ∈ A_sub := by
    have hS_eq : S = cfc (fun z : ℂ ↦ (Real.sqrt z.re : ℂ)) G := by
      change CFC.sqrt G = _
      rw [CFC.sqrt_eq_real_sqrt G hG_nonneg, cfcₙ_eq_cfc, cfc_real_eq_complex Real.sqrt hG_sa]
    rw [hS_eq]; exact cfc_mem (fun z : ℂ ↦ (Real.sqrt z.re : ℂ)) hG
  let uG : (H →L[ℂ] H)ˣ := hG_unit.unit
  have huG_val : uG.val = G := hG_unit.unit_spec
  have hS_right : S * (S * (uG⁻¹).val) = 1 := by rw [← mul_assoc, hS_sq, ← huG_val, uG.mul_inv]
  have hS_left : ((uG⁻¹).val * S) * S = 1 := by rw [mul_assoc, hS_sq, ← huG_val, uG.inv_mul]
  let uS : (H →L[ℂ] H)ˣ :=
    ⟨S, S * (uG⁻¹).val, hS_right, left_inv_eq_right_inv hS_left hS_right ▸ hS_left⟩
  let S_inv : H →L[ℂ] H := (uS⁻¹).val
  have hS_inv_mem : S_inv ∈ A_sub := closedSubalgebra_inv_mem A_sub uS hS_mem
  have hmul_right : S * S_inv = 1 := uS.mul_inv
  have hmul_left : S_inv * S = 1 := uS.inv_mul
  have hS_inv_sa : IsSelfAdjoint S_inv := by
    change star S_inv = S_inv
    have hstar_left : star S_inv * S = 1 := by
      have := congrArg star hmul_right; rwa [star_mul, hS_sa.star_eq, star_one] at this
    symm
    calc S_inv = (star S_inv * S) * S_inv := by rw [hstar_left, one_mul]
      _ = star S_inv * (S * S_inv) := mul_assoc _ _ _
      _ = star S_inv := by rw [hmul_right, mul_one]
  have hS_inv_pos : S_inv.IsPositive := by
    refine ⟨isSelfAdjoint_iff_isSymmetric.mp hS_inv_sa, fun ξ ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪S_inv ξ, ξ⟫_ℂ
    have h1 : ⟪S_inv ξ, ξ⟫_ℂ = ⟪S_inv ξ, S (S_inv ξ)⟫_ℂ :=
      congrArg (⟪S_inv ξ, ·⟫_ℂ) (DFunLike.congr_fun hmul_right ξ).symm
    rw [h1, inner_re_symm]; exact hS_pos.re_inner_nonneg_left (S_inv ξ)
  exact ⟨S, S_inv, hS_mem, hS_inv_mem, hS_sa, hS_inv_sa, hS_pos, hS_inv_pos,
    hS_sq, hmul_right, hmul_left⟩

end Coercivity

end ContinuousLinearMap

namespace Metric

/-! ### Algebraic Uniform Roe $*$-Algebra and Uniform Roe $C^*$-Algebra -/

section UniformRoeAlgebra

/-- The **algebraic uniform Roe $*$-algebra** $\mathbb{C}_u[Y]$ of a pseudometric space $(Y, d)$:
the unital $*$-subalgebra of bounded operators on $\ell^2(Y, \mathbb{C})$ with finite uniform
propagation. -/
@[expose] noncomputable def algebraicUniformRoeAlgebra (Y : Type u) [PseudoMetricSpace Y] :
    StarSubalgebra ℂ (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) where
  carrier := {T | T.HasFiniteUniformPropagation}
  mul_mem' ha hb := ha.mul hb
  one_mem' := ContinuousLinearMap.hasFiniteUniformPropagation_one
  add_mem' ha hb := ha.add hb
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ContinuousLinearMap.hasFiniteUniformPropagation_one.smul c
  star_mem' ha := ha.star_op

lemma algebraicUniformRoeAlgebra_def (Y : Type u) [PseudoMetricSpace Y] :
    (algebraicUniformRoeAlgebra Y :
      Set (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2)) =
      {T | T.HasFiniteUniformPropagation} := rfl

@[simp, grind =]
theorem mem_algebraicUniformRoeAlgebra_iff {Y : Type u} [PseudoMetricSpace Y]
    {T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2} :
    T ∈ algebraicUniformRoeAlgebra Y ↔ T.HasFiniteUniformPropagation := Iff.rfl

/-- The **uniform Roe $C^*$-subalgebra** $C^*_u(Y) \subseteq \mathcal{B}(\ell^2(Y, \mathbb{C}))$:
the operator-norm closure of `Metric.algebraicUniformRoeAlgebra Y`. -/
@[expose] noncomputable def uniformRoeSubalgebra (Y : Type u) [PseudoMetricSpace Y] :
    StarSubalgebra ℂ (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  (algebraicUniformRoeAlgebra Y).topologicalClosure

lemma uniformRoeSubalgebra_def (Y : Type u) [PseudoMetricSpace Y] :
    uniformRoeSubalgebra Y = (algebraicUniformRoeAlgebra Y).topologicalClosure := rfl

@[grind =]
theorem mem_uniformRoeSubalgebra_iff {Y : Type u} [PseudoMetricSpace Y]
    {T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2} :
    T ∈ uniformRoeSubalgebra Y ↔
      T ∈ closure (algebraicUniformRoeAlgebra Y :
        Set (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2)) := Iff.rfl

/-- `Metric.uniformRoeSubalgebra Y` is closed in the operator-norm topology on
$\mathcal{B}(\ell^2(Y, \mathbb{C}))$. -/
instance instIsClosedUniformRoeSubalgebra (Y : Type u) [PseudoMetricSpace Y] :
    IsClosed (uniformRoeSubalgebra Y :
      Set (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2)) :=
  (algebraicUniformRoeAlgebra Y).isClosed_topologicalClosure

/-- Every operator in the algebraic uniform Roe $*$-algebra belongs to $C^*_u(Y)$. -/
theorem algebraicUniformRoeAlgebra_le_uniformRoeSubalgebra (Y : Type u) [PseudoMetricSpace Y] :
    algebraicUniformRoeAlgebra Y ≤ uniformRoeSubalgebra Y :=
  StarSubalgebra.le_topologicalClosure (algebraicUniformRoeAlgebra Y)

end UniformRoeAlgebra

end Metric

namespace ContinuousLinearMap

/-- Any operator of finite uniform propagation belongs to `Metric.uniformRoeSubalgebra Y`. -/
theorem HasFiniteUniformPropagation.mem_uniformRoeSubalgebra
    {Y : Type u} [PseudoMetricSpace Y] {T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (hT : T.HasFiniteUniformPropagation) : T ∈ Metric.uniformRoeSubalgebra Y :=
  Metric.algebraicUniformRoeAlgebra_le_uniformRoeSubalgebra Y hT

/-- Any operator with uniform propagation at most $R$ belongs to `Metric.uniformRoeSubalgebra Y`. -/
theorem HasUniformPropagationLE.mem_uniformRoeSubalgebra
    {Y : Type u} [PseudoMetricSpace Y] {R : ℝ}
    {T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (hT : T.HasUniformPropagationLE R) : T ∈ Metric.uniformRoeSubalgebra Y :=
  hT.hasFiniteUniformPropagation.mem_uniformRoeSubalgebra

end ContinuousLinearMap

namespace Metric

section UniformRoeAlgebra

/-- The **uniform Roe $C^*$-algebra** $C^*_u(Y)$ of a pseudometric space $(Y, d)$, inheriting
`CStarAlgebra`, `PartialOrder`, and `StarOrderedRing` from $\mathcal{B}(\ell^2(Y, \mathbb{C}))$. -/
abbrev UniformRoeAlgebra (Y : Type u) [PseudoMetricSpace Y] : Type u :=
  ↥(uniformRoeSubalgebra Y)

/-- `StarOrderedRing` instance on `Metric.UniformRoeAlgebra Y` inherited from the Loewner order on
$\mathcal{B}(\ell^2(Y, \mathbb{C}))$. -/
instance instStarOrderedRingUniformRoeAlgebra (Y : Type u) [PseudoMetricSpace Y] :
    StarOrderedRing (UniformRoeAlgebra Y) :=
  (fun {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (S : Set (H →L[ℂ] H))] ↦
    Subtype.starOrderedRing (𝕜 := ℂ) S) (uniformRoeSubalgebra Y)

end UniformRoeAlgebra

/-! ### Inverse, Spectral, and Positive Square-Root Closure in $C^*_u(Y)$ -/

section SpectralAndSqrtClosure

variable {Y : Type u} [PseudoMetricSpace Y]

/-- **Inverse closure (Wiener-type permanence) of $C^*_u(Y)$**: if a unit
$u \in \mathcal{B}(\ell^2(Y, \mathbb{C}))^\times$ lies in `Metric.uniformRoeSubalgebra Y`, then its
inverse $u^{-1}$ also lies in `Metric.uniformRoeSubalgebra Y`. -/
theorem inv_mem_uniformRoeSubalgebra
    (u : (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2)ˣ)
    (hu : (u : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) ∈ uniformRoeSubalgebra Y) :
    (↑(u⁻¹) : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) ∈ uniformRoeSubalgebra Y :=
  ContinuousLinearMap.closedSubalgebra_inv_mem (uniformRoeSubalgebra Y) u hu

/-- **Spectral permanence of $C^*_u(Y)$**: for every element $a \in C^*_u(Y)$, its complex spectrum
in `Metric.UniformRoeAlgebra Y` coincides with its operator spectrum in
$\mathcal{B}(\ell^2(Y, \mathbb{C}))$. -/
theorem spectrum_eq_of_mem_uniformRoeSubalgebra (a : UniformRoeAlgebra Y) :
    spectrum ℂ a = spectrum ℂ (a : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  StarSubalgebra.spectrum_eq (uniformRoeSubalgebra Y)

/-- Closure of `Metric.uniformRoeSubalgebra Y` under the complex continuous functional calculus. -/
theorem cfc_complex_mem_uniformRoeSubalgebra
    {G : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (hG : G ∈ uniformRoeSubalgebra Y) (f : ℂ → ℂ) : cfc f G ∈ uniformRoeSubalgebra Y :=
  cfc_mem f hG

/-- **Positive square-root and inverse square-root closure in $C^*_u(Y)$**: if
$G \in C^*_u(Y)$ is self-adjoint and coercive (`c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ` for all `ξ`
with `c > 0`), then there exist self-adjoint positive invertible operators $S, S_{\mathrm{inv}}$ in
`Metric.uniformRoeSubalgebra Y` satisfying $S \circ S = G$, $S \circ S_{\mathrm{inv}} = 1$, and
$S_{\mathrm{inv}} \circ S = 1$. -/
theorem exists_posSqrt_and_inv_mem_uniformRoeSubalgebra
    {G : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (hG : G ∈ uniformRoeSubalgebra Y) (hG_sa : IsSelfAdjoint G) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ ξ : lp (fun _ : Y ↦ ℂ) 2, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ) :
    ∃ S S_inv : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2,
      S ∈ uniformRoeSubalgebra Y ∧ S_inv ∈ uniformRoeSubalgebra Y ∧
        IsSelfAdjoint S ∧ IsSelfAdjoint S_inv ∧ S.IsPositive ∧ S_inv.IsPositive ∧
        S.comp S = G ∧ S.comp S_inv = 1 ∧ S_inv.comp S = 1 :=
  ContinuousLinearMap.closedSubalgebra_exists_posSqrt_and_inv_mem
    (uniformRoeSubalgebra Y) hG hG_sa hc hcoer

end SpectralAndSqrtClosure

/-! ### Discrete Bounded Geometry -/

section BoundedGeometryDiscrete

/-- A pseudometric space $(Y, d)$ has **discrete bounded geometry** (uniform local finiteness) if
for every radius $R > 0$ there exists $N \in \mathbb{N}$ such that every closed ball
`Metric.closedBall u R` is finite and has cardinality at most $N$. -/
@[expose] def HasBoundedGeometryDiscrete (Y : Type u) [PseudoMetricSpace Y] : Prop :=
  ∀ R > 0, ∃ N : ℕ, ∀ u : Y, (closedBall u R).Finite ∧ (closedBall u R).ncard ≤ N

lemma hasBoundedGeometryDiscrete_def (Y : Type u) [PseudoMetricSpace Y] :
    HasBoundedGeometryDiscrete Y =
      (∀ R > 0, ∃ N : ℕ, ∀ u : Y, (closedBall u R).Finite ∧ (closedBall u R).ncard ≤ N) := rfl

@[simp, grind =]
theorem hasBoundedGeometryDiscrete_iff (Y : Type u) [PseudoMetricSpace Y] :
    HasBoundedGeometryDiscrete Y ↔
      ∀ R > 0, ∃ N : ℕ, ∀ u : Y, (closedBall u R).Finite ∧ (closedBall u R).ncard ≤ N := Iff.rfl

/-- Equivalence of `Metric.HasBoundedGeometryDiscrete` with uniform open-ball finiteness and
cardinality bounds across all radii $R > 0$. -/
theorem hasBoundedGeometryDiscrete_iff_ball (Y : Type u) [PseudoMetricSpace Y] :
    HasBoundedGeometryDiscrete Y ↔
      ∀ R > 0, ∃ N : ℕ, ∀ u : Y, (ball u R).Finite ∧ (ball u R).ncard ≤ N := by
  refine ⟨fun hY R hR ↦ ?_, fun hY R _ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hY R hR
    exact ⟨N, fun u ↦ ⟨(hN u).1.subset ball_subset_closedBall,
      (Set.ncard_le_ncard ball_subset_closedBall (hN u).1).trans (hN u).2⟩⟩
  · obtain ⟨N, hN⟩ := hY (R + 1) (by linarith)
    refine ⟨N, fun u ↦ ?_⟩
    have hsub : closedBall u R ⊆ ball u (R + 1) := closedBall_subset_ball (by linarith)
    exact ⟨(hN u).1.subset hsub, (Set.ncard_le_ncard hsub (hN u).1).trans (hN u).2⟩

/-- Under `Metric.HasBoundedGeometryDiscrete Y`, for every real threshold $R \in \mathbb{R}$
(including $R \le 0$) there exists $N \in \mathbb{N}$ uniformly bounding the cardinality of all
row slices $\{v \mid d(u, v) \le R\}$ and column slices $\{u \mid d(u, v) \le R\}$. -/
theorem HasBoundedGeometryDiscrete.exists_slice_bound {Y : Type u} [PseudoMetricSpace Y]
    (hY : HasBoundedGeometryDiscrete Y) (R : ℝ) :
    ∃ N : ℕ,
      (∀ u : Y, {v : Y | dist u v ≤ R}.Finite ∧ {v : Y | dist u v ≤ R}.ncard ≤ N) ∧
      (∀ v : Y, {u : Y | dist u v ≤ R}.Finite ∧ {u : Y | dist u v ≤ R}.ncard ≤ N) := by
  obtain ⟨N, hN⟩ := hY (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  have hrow : ∀ u : Y, {v : Y | dist u v ≤ R} ⊆ closedBall u (max R 1) := fun u v hv ↦ by
    rw [mem_closedBall, dist_comm]; exact hv.trans (le_max_left R 1)
  have hcol : ∀ v : Y, {u : Y | dist u v ≤ R} ⊆ closedBall v (max R 1) := fun _ _ hu ↦
    hu.trans (le_max_left R 1)
  exact ⟨N,
    fun u ↦ ⟨(hN u).1.subset (hrow u), (Set.ncard_le_ncard (hrow u) (hN u).1).trans (hN u).2⟩,
    fun v ↦ ⟨(hN v).1.subset (hcol v), (Set.ncard_le_ncard (hcol v) (hN v).1).trans (hN v).2⟩⟩

/-- Every finite pseudometric space has discrete bounded geometry. -/
theorem hasBoundedGeometryDiscrete_of_finite (Y : Type u) [PseudoMetricSpace Y] [Finite Y] :
    HasBoundedGeometryDiscrete Y := fun _ _ ↦
  ⟨(Set.univ : Set Y).ncard, fun _ ↦
    ⟨Set.toFinite _, Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)⟩⟩

/-- The integer lattice $\mathbb{Z}$ has discrete bounded geometry. -/
theorem hasBoundedGeometryDiscrete_int : HasBoundedGeometryDiscrete ℤ := by
  intro R _
  let m : ℤ := ⌊R⌋₊
  refine ⟨2 * ⌊R⌋₊ + 1, fun u ↦ ?_⟩
  let I : Finset ℤ := Finset.Icc (u - m) (u + m)
  have hsub : closedBall u R ⊆ (I : Set ℤ) := fun v hv ↦ by
    rw [mem_closedBall, Int.dist_eq] at hv
    obtain ⟨h1, h2⟩ := abs_le.mp hv
    have hlt1 : -((⌊R⌋₊ : ℝ) + 1) < ((v - u : ℤ) : ℝ) := by
      have : -R ≤ ((v - u : ℤ) : ℝ) := by exact_mod_cast h1
      linarith [Nat.lt_floor_add_one R]
    have hlt2 : ((v - u : ℤ) : ℝ) < (⌊R⌋₊ : ℝ) + 1 := by
      have : ((v - u : ℤ) : ℝ) ≤ R := by exact_mod_cast h2
      linarith [Nat.lt_floor_add_one R]
    have hv1 : -((m : ℤ) + 1) < v - u := by exact_mod_cast hlt1
    have hv2 : v - u < m + 1 := by exact_mod_cast hlt2
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  refine ⟨I.finite_toSet.subset hsub, ?_⟩
  calc (closedBall u R).ncard ≤ (I : Set ℤ).ncard := Set.ncard_le_ncard hsub I.finite_toSet
    _ = I.card := Set.ncard_coe_finset I
    _ ≤ 2 * ⌊R⌋₊ + 1 := by rw [Int.card_Icc]; omega

/-- The Euclidean line $\mathbb{R}$ does not have discrete bounded geometry. -/
theorem not_hasBoundedGeometryDiscrete_real : ¬ HasBoundedGeometryDiscrete ℝ := by
  intro hR
  obtain ⟨_, hN⟩ := hR 1 zero_lt_one
  have hfin := (hN 0).1
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hfin
  exact Set.Icc_infinite (by norm_num) hfin

end BoundedGeometryDiscrete

end Metric

namespace ContinuousLinearMap

/-! ### Schur-Test Bounded Kernel Operators of Controlled Propagation -/

section SchurKernel

variable {Y : Type u} [PseudoMetricSpace Y]

private lemma boundedPropKernel_l2_bound {K : Y → Y → ℂ} {R M : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hbound : ∀ u v : Y, ‖K u v‖ ≤ M)
    (hrow : ∀ u : Y, {v : Y | dist u v ≤ R}.Finite ∧ {v : Y | dist u v ≤ R}.ncard ≤ N)
    (hcol : ∀ v : Y, {u : Y | dist u v ≤ R}.Finite ∧ {u : Y | dist u v ≤ R}.ncard ≤ N)
    (f : lp (fun _ : Y ↦ ℂ) 2) :
    Summable (fun u : Y ↦ ‖∑ v ∈ (hrow u).1.toFinset, K u v * f v‖ ^ 2) ∧
      ∑' u : Y, ‖∑ v ∈ (hrow u).1.toFinset, K u v * f v‖ ^ 2 ≤ ((N : ℝ) * M * ‖f‖) ^ 2 := by
  classical
  let K' : Y → Y → ℂ := fun u v ↦ if dist u v ≤ R then K u v else 0
  have hK'_bdd : ∀ u v, ‖K' u v‖ ≤ M := fun u v ↦ by
    dsimp only [K']; split_ifs
    · exact hbound u v
    · simpa using hM
  have hrow' : ∀ u, Summable (fun v ↦ ‖K' u v‖ * (1 : ℝ)) ∧
      ∑' v, ‖K' u v‖ * (1 : ℝ) ≤ ((N : ℝ) * M) * 1 := fun u ↦ by
    have hsub : {v : Y | K' u v ≠ 0} ⊆ {v : Y | dist u v ≤ R} := fun v hv ↦ by
      by_contra h; rw [Set.mem_ofPred_eq] at hv h; simp [K', h] at hv
    exact PaperLib.summable_and_tsum_norm_mul_one_le_of_ncard_le (K' u) hM
      ((hrow u).1.subset hsub) ((Set.ncard_le_ncard hsub (hrow u).1).trans (hrow u).2) (hK'_bdd u)
  have hcol' : ∀ v, Summable (fun u ↦ ‖K' u v‖ * (1 : ℝ)) ∧
      ∑' u, ‖K' u v‖ * (1 : ℝ) ≤ ((N : ℝ) * M) * 1 := fun v ↦ by
    have hsub : {u : Y | K' u v ≠ 0} ⊆ {u : Y | dist u v ≤ R} := fun u hu ↦ by
      by_contra h; rw [Set.mem_ofPred_eq] at hu h; simp [K', h] at hu
    exact PaperLib.summable_and_tsum_norm_mul_one_le_of_ncard_le (fun u ↦ K' u v) hM
      ((hcol v).1.subset hsub) ((Set.ncard_le_ncard hsub (hcol v).1).trans (hcol v).2)
      (fun u ↦ hK'_bdd u v)
  have htsum_eq : ∀ u : Y, ∑' v : Y, K' u v * f v = ∑ v ∈ (hrow u).1.toFinset, K u v * f v := by
    intro u
    rw [tsum_eq_sum (s := (hrow u).1.toFinset)]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv; simp [K', hv]
    · intro v hv
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv; simp [K', hv]
  have hschur := PaperLib.schur_l2_bound (K := K') (p := fun _ ↦ (1 : ℝ)) (q := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (mul_nonneg (Nat.cast_nonneg N) hM) hrow' hcol' f
  simp_rw [htsum_eq] at hschur
  exact ⟨hschur.1, hschur.2.trans_eq (by ring)⟩

/-- **Schur-test bounded kernel operator** $T_K \in \mathcal{B}(\ell^2(Y, \mathbb{C}))$ associated
to a kernel $K : Y \to Y \to \mathbb{C}$ truncated to $\{ (u, v) \mid d(u, v) \le R \}$ with
uniform entrywise bound $\|K(u, v)\| \le M$ ($0 \le M$) and uniform row and column $R$-slice
cardinality bounds $\le N$. -/
@[expose] noncomputable def ofBoundedPropKernel (K : Y → Y → ℂ) {R M : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hbound : ∀ u v : Y, ‖K u v‖ ≤ M)
    (hrow : ∀ u : Y, {v : Y | dist u v ≤ R}.Finite ∧ {v : Y | dist u v ≤ R}.ncard ≤ N)
    (hcol : ∀ v : Y, {u : Y | dist u v ≤ R}.Finite ∧ {u : Y | dist u v ≤ R}.ncard ≤ N) :
    lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun u ↦ ∑ v ∈ (hrow u).1.toFinset, K u v * f v,
        (memℓp_gen_iff (by norm_num)).mpr <| by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
            (boundedPropKernel_l2_bound hM hbound hrow hcol f).1⟩
      map_add' := fun f g ↦ by
        ext u
        simp only [lp.coe_mk, FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext u
        simp only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    ((N : ℝ) * M)
    fun f ↦ by
      let y : lp (fun _ : Y ↦ ℂ) 2 := ⟨fun u ↦ ∑ v ∈ (hrow u).1.toFinset, K u v * f v,
        (memℓp_gen_iff (by norm_num)).mpr <| by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
            (boundedPropKernel_l2_bound hM hbound hrow hcol f).1⟩
      have hnorm : ‖y‖ ^ 2 = ∑' u : Y, ‖∑ v ∈ (hrow u).1.toFinset, K u v * f v‖ ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, y] using
          lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
      have hC : 0 ≤ (N : ℝ) * M * ‖f‖ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hM) (norm_nonneg f)
      have hsq : ‖y‖ ^ 2 ≤ ((N : ℝ) * M * ‖f‖) ^ 2 :=
        hnorm.le.trans (boundedPropKernel_l2_bound hM hbound hrow hcol f).2
      exact nonneg_le_nonneg_of_sq_le_sq hC (by simpa [sq] using hsq)

section KernelProperties

variable (K : Y → Y → ℂ) {R M : ℝ} {N : ℕ} (hM : 0 ≤ M)
  (hbound : ∀ u v : Y, ‖K u v‖ ≤ M)
  (hrow : ∀ u : Y, {v : Y | dist u v ≤ R}.Finite ∧ {v : Y | dist u v ≤ R}.ncard ≤ N)
  (hcol : ∀ v : Y, {u : Y | dist u v ≤ R}.Finite ∧ {u : Y | dist u v ≤ R}.ncard ≤ N)

@[simp, grind =]
theorem ofBoundedPropKernel_apply (f : lp (fun _ : Y ↦ ℂ) 2) (u : Y) :
    ofBoundedPropKernel K hM hbound hrow hcol f u =
      ∑ v ∈ (hrow u).1.toFinset, K u v * f v := rfl

/-- Evaluation of `ContinuousLinearMap.ofBoundedPropKernel` as an unconditional series over `Y`. -/
theorem ofBoundedPropKernel_apply_tsum (hsupp : ∀ u v : Y, R < dist u v → K u v = 0)
    (f : lp (fun _ : Y ↦ ℂ) 2) (u : Y) :
    ofBoundedPropKernel K hM hbound hrow hcol f u = ∑' v : Y, K u v * f v := by
  rw [ofBoundedPropKernel_apply, tsum_eq_sum]; intro v hv
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hv; rw [hsupp u v hv, zero_mul]

/-- Matrix entries of `ContinuousLinearMap.ofBoundedPropKernel` on `PaperLib.ell2Basis Y` recover
the kernel $K$: $\langle \delta_u, T_K \delta_v \rangle_{\mathbb{C}} = K(u, v)$. -/
@[grind =]
theorem inner_ell2Basis_ofBoundedPropKernel (hsupp : ∀ u v : Y, R < dist u v → K u v = 0)
    (u v : Y) :
    ⟪ell2Basis Y u,
      ofBoundedPropKernel K hM hbound hrow hcol (ell2Basis Y v)⟫_ℂ = K u v := by
  rw [inner_ell2Basis_left, ofBoundedPropKernel_apply]
  by_cases hv : v ∈ (hrow u).1.toFinset
  · rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hwv; rw [ell2Basis_apply_of_ne hwv, mul_zero]
    · intro hnot; exact (hnot hv).elim
  · rw [Finset.sum_eq_zero]
    · symm; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hv; exact hsupp u v hv
    · intro w hw; rw [ell2Basis_apply_of_ne (fun h : w = v ↦ hv (h ▸ hw)), mul_zero]

/-- **Schur operator-norm bound**: $\|T_K\| \le N M$. -/
theorem norm_ofBoundedPropKernel_le :
    ‖ofBoundedPropKernel K hM hbound hrow hcol‖ ≤ (N : ℝ) * M :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (Nat.cast_nonneg N) hM) _

/-- `ContinuousLinearMap.ofBoundedPropKernel` has uniform propagation at most $R$. -/
theorem hasUniformPropagationLE_ofBoundedPropKernel (hR : 0 ≤ R)
    (hsupp : ∀ u v : Y, R < dist u v → K u v = 0) :
    HasUniformPropagationLE R (ofBoundedPropKernel K hM hbound hrow hcol) :=
  ⟨hR, fun u v huv ↦ by
    rw [inner_ell2Basis_ofBoundedPropKernel K hM hbound hrow hcol hsupp]
    exact hsupp u v huv⟩

/-- `ContinuousLinearMap.ofBoundedPropKernel` belongs to `Metric.algebraicUniformRoeAlgebra Y`. -/
theorem ofBoundedPropKernel_mem_algebraicUniformRoeAlgebra (hR : 0 ≤ R)
    (hsupp : ∀ u v : Y, R < dist u v → K u v = 0) :
    ofBoundedPropKernel K hM hbound hrow hcol ∈ Metric.algebraicUniformRoeAlgebra Y :=
  ⟨R, hasUniformPropagationLE_ofBoundedPropKernel K hM hbound hrow hcol hR hsupp⟩

/-- `ContinuousLinearMap.ofBoundedPropKernel` belongs to `Metric.uniformRoeSubalgebra Y`. -/
theorem ofBoundedPropKernel_mem_uniformRoeSubalgebra (hR : 0 ≤ R)
    (hsupp : ∀ u v : Y, R < dist u v → K u v = 0) :
    ofBoundedPropKernel K hM hbound hrow hcol ∈ Metric.uniformRoeSubalgebra Y :=
  (hasUniformPropagationLE_ofBoundedPropKernel K hM hbound hrow hcol hR hsupp
    ).mem_uniformRoeSubalgebra

/-- **Adjoint formula for Schur kernel operators**: $(T_K)^* = T_{K^*}$, where
$K^*(u, v) = \overline{K(v, u)}$. -/
theorem star_ofBoundedPropKernel (hsupp : ∀ u v : Y, R < dist u v → K u v = 0) :
    star (ofBoundedPropKernel K hM hbound hrow hcol) =
      ofBoundedPropKernel (fun u v ↦ star (K v u)) hM
        (fun u v ↦ by simpa using hbound v u) hrow hcol := by
  refine ext_ell2Basis fun u v ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_ell2Basis_ofBoundedPropKernel K hM hbound hrow hcol hsupp,
    inner_ell2Basis_ofBoundedPropKernel (fun u v ↦ star (K v u)) hM
      (fun u v ↦ by simpa using hbound v u) hrow hcol
      (fun u v huv ↦ by rw [hsupp v u (by rwa [dist_comm]), star_zero])]
  rfl

end KernelProperties

/-- On a pseudometric space with `Metric.HasBoundedGeometryDiscrete Y`, every uniformly bounded
kernel $K : Y \to Y \to \mathbb{C}$ supported within distance $R \ge 0$ defines a bounded operator
in `Metric.algebraicUniformRoeAlgebra Y` (and hence in `Metric.uniformRoeSubalgebra Y`). -/
theorem exists_ofBoundedPropKernel_of_hasBoundedGeometryDiscrete
    (hY : Metric.HasBoundedGeometryDiscrete Y) (K : Y → Y → ℂ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hsupp : ∀ u v : Y, R < dist u v → K u v = 0)
    (hbound : ∀ u v : Y, ‖K u v‖ ≤ M) :
    ∃ T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2,
      T ∈ Metric.algebraicUniformRoeAlgebra Y ∧ T ∈ Metric.uniformRoeSubalgebra Y ∧
        HasUniformPropagationLE R T ∧
        (∀ u v : Y, ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = K u v) := by
  obtain ⟨N, hrow, hcol⟩ := hY.exists_slice_bound R
  exact ⟨ofBoundedPropKernel K hM hbound hrow hcol,
    ofBoundedPropKernel_mem_algebraicUniformRoeAlgebra K hM hbound hrow hcol hR hsupp,
    ofBoundedPropKernel_mem_uniformRoeSubalgebra K hM hbound hrow hcol hR hsupp,
    hasUniformPropagationLE_ofBoundedPropKernel K hM hbound hrow hcol hR hsupp,
    inner_ell2Basis_ofBoundedPropKernel K hM hbound hrow hcol hsupp⟩

end SchurKernel

end ContinuousLinearMap

namespace Metric

/-! ### Off-Diagonal Decay Obstruction and Concrete Witnesses on $\mathbb{Z}$ -/

section Witnesses

/-- **Quantitative off-diagonal obstruction for $C^*_u(Y)$**: if there exists $c > 0$ such that for
every $R \ge 0$ one can find $u, v \in Y$ with $R < d(u, v)$ and
$c \le \|\langle \delta_u, A \delta_v \rangle_{\mathbb{C}}\|$, then
$A \notin \mathrm{uniformRoeSubalgebra}\,Y$. -/
theorem not_mem_uniformRoeSubalgebra_of_forall_exists_gt_dist {Y : Type u} [PseudoMetricSpace Y]
    {A : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2} {c : ℝ} (hc : 0 < c)
    (hfar : ∀ R ≥ 0, ∃ u v : Y, R < dist u v ∧ c ≤ ‖⟪ell2Basis Y u, A (ell2Basis Y v)⟫_ℂ‖) :
    A ∉ uniformRoeSubalgebra Y := by
  intro hA
  rw [mem_uniformRoeSubalgebra_iff, Metric.mem_closure_iff] at hA
  obtain ⟨T, ⟨R, hR⟩, hdist⟩ := hA (c / 2) (half_pos hc)
  rw [dist_eq_norm] at hdist
  obtain ⟨u, v, huv, hc_le⟩ := hfar R hR.nonneg
  have hle : c ≤ ‖A - T‖ := calc
    c ≤ ‖⟪ell2Basis Y u, A (ell2Basis Y v)⟫_ℂ‖ := hc_le
    _ = ‖⟪ell2Basis Y u, (A - T) (ell2Basis Y v)⟫_ℂ‖ := by
          rw [sub_apply, inner_sub_right, hR.inner_eq_zero huv, sub_zero]
    _ ≤ ‖A - T‖ := ContinuousLinearMap.norm_inner_ell2Basis_le (A - T) u v
  linarith

/-- Unitary bilateral shift $S$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ given by
$(S f)(k) = f(k - 1)$. -/
@[expose] noncomputable def intShift : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  lpPermCLM (Equiv.subRight (1 : ℤ))

@[simp, grind =]
theorem intShift_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) : intShift f k = f (k - 1) := rfl

@[simp, grind =]
theorem intShift_ell2Basis (k : ℤ) : intShift (ell2Basis ℤ k) = ell2Basis ℤ (k + 1) := by
  ext m; rw [intShift_apply]
  by_cases hm : m = k + 1
  · subst hm; simp
  · rw [ell2Basis_apply_of_ne (by omega : m - 1 ≠ k), ell2Basis_apply_of_ne hm]

/-- `Metric.intShift` has uniform propagation at most $1$ on $\mathbb{Z}$. -/
theorem hasUniformPropagationLE_one_intShift : intShift.HasUniformPropagationLE (1 : ℝ) := by
  refine ⟨zero_le_one, fun u v huv ↦ ?_⟩
  rw [intShift_ell2Basis, inner_ell2Basis_left]
  refine ell2Basis_apply_of_ne fun h ↦ ?_
  subst h; rw [Int.dist_eq] at huv; push_cast at huv; norm_num at huv

/-- Sharpness of the propagation bound on `Metric.intShift`: `intShift` does not have uniform
propagation at most $0$. -/
theorem not_hasUniformPropagationLE_zero_intShift :
    ¬ intShift.HasUniformPropagationLE (0 : ℝ) := fun h0 ↦ by
  have h := h0.inner_eq_zero (u := 1) (v := 0) (by rw [Int.dist_eq]; norm_num)
  rw [intShift_ell2Basis, zero_add, inner_ell2Basis_left, ell2Basis_apply_self] at h
  exact one_ne_zero h

/-- `Metric.intShift` belongs to the algebraic uniform Roe $*$-algebra
$\mathbb{C}_u[\mathbb{Z}]$. -/
theorem intShift_mem_algebraicUniformRoeAlgebra : intShift ∈ algebraicUniformRoeAlgebra ℤ :=
  ⟨1, hasUniformPropagationLE_one_intShift⟩

/-- Positive membership witness on $\mathbb{Z}$:
`Metric.intShift ∈ Metric.uniformRoeSubalgebra ℤ`. -/
theorem intShift_mem_uniformRoeSubalgebra : intShift ∈ uniformRoeSubalgebra ℤ :=
  hasUniformPropagationLE_one_intShift.mem_uniformRoeSubalgebra

/-- Unitary coordinate reflection $J$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ given by
$(J f)(k) = f(-k)$. -/
@[expose] noncomputable def intReflect : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  lpPermCLM (Equiv.neg ℤ)

@[simp, grind =]
theorem intReflect_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) : intReflect f k = f (-k) := rfl

@[simp, grind =]
theorem intReflect_ell2Basis (k : ℤ) : intReflect (ell2Basis ℤ k) = ell2Basis ℤ (-k) := by
  ext m; rw [intReflect_apply]
  by_cases hm : m = -k
  · subst hm; simp
  · rw [ell2Basis_apply_of_ne (by omega : -m ≠ k), ell2Basis_apply_of_ne hm]

/-- Separation witness on $\mathbb{Z}$: the coordinate reflection `Metric.intReflect` does not
belong to `Metric.uniformRoeSubalgebra ℤ` (not even in the operator-norm closure
$C^*_u(\mathbb{Z})$). -/
theorem intReflect_not_mem_uniformRoeSubalgebra : intReflect ∉ uniformRoeSubalgebra ℤ := by
  refine not_mem_uniformRoeSubalgebra_of_forall_exists_gt_dist zero_lt_one fun R _ ↦ ?_
  let k : ℤ := (⌊R⌋₊ : ℤ) + 1
  refine ⟨-k, k, ?_, ?_⟩
  · rw [Int.dist_eq, Int.cast_neg, show -(k : ℝ) - (k : ℝ) = -(2 * (k : ℝ)) by ring, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
    have hk : (k : ℝ) = (⌊R⌋₊ : ℝ) + 1 := by push_cast [k]; rfl
    linarith [Nat.lt_floor_add_one R]
  · rw [intReflect_ell2Basis, inner_ell2Basis_left, ell2Basis_apply_self, norm_one]

/-- Consequently, `Metric.intReflect` does not have finite uniform propagation and lies outside
`Metric.algebraicUniformRoeAlgebra ℤ`. -/
theorem intReflect_not_mem_algebraicUniformRoeAlgebra :
    intReflect ∉ algebraicUniformRoeAlgebra ℤ := fun h ↦
  intReflect_not_mem_uniformRoeSubalgebra (algebraicUniformRoeAlgebra_le_uniformRoeSubalgebra ℤ h)

/-- Concrete non-diagonal coercive self-adjoint operator $G = 3 \cdot 1 + S + S^*$ on
$\ell^2(\mathbb{Z}, \mathbb{C})$ in $\mathbb{C}_u[\mathbb{Z}] \subseteq C^*_u(\mathbb{Z})$. -/
@[expose] noncomputable def intCoerciveLaplacian :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (3 : ℂ) • 1 + intShift + star intShift

private lemma opNorm_intShift_le_one : ‖intShift‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  exact le_of_eq (congrArg (· ^ (1 / (2 : ENNReal).toReal))
    ((Equiv.subRight (1 : ℤ)).tsum_eq fun k ↦ ‖f k‖ ^ (2 : ENNReal).toReal))

/-- Non-vacuity witness on $\mathbb{Z}$: `Metric.intCoerciveLaplacian` lies in
`Metric.uniformRoeSubalgebra ℤ`, is self-adjoint and non-diagonal
($\langle \delta_1, G \delta_0 \rangle_{\mathbb{C}} = 1$), satisfies
`1 * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, intCoerciveLaplacian ξ⟫_ℂ` for all `ξ`, and admits self-adjoint
positive square root and inverse square root inside `Metric.uniformRoeSubalgebra ℤ`. -/
theorem exists_posSqrt_intCoerciveLaplacian :
    intCoerciveLaplacian ∈ uniformRoeSubalgebra ℤ ∧
      IsSelfAdjoint intCoerciveLaplacian ∧
      ⟪ell2Basis ℤ 1, intCoerciveLaplacian (ell2Basis ℤ 0)⟫_ℂ = 1 ∧
      (∀ ξ : lp (fun _ : ℤ ↦ ℂ) 2, 1 * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, intCoerciveLaplacian ξ⟫_ℂ) ∧
      ∃ S S_inv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2,
        S ∈ uniformRoeSubalgebra ℤ ∧ S_inv ∈ uniformRoeSubalgebra ℤ ∧
          IsSelfAdjoint S ∧ IsSelfAdjoint S_inv ∧ S.IsPositive ∧ S_inv.IsPositive ∧
          S.comp S = intCoerciveLaplacian ∧ S.comp S_inv = 1 ∧ S_inv.comp S = 1 := by
  let threeId : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := (3 : ℂ) • 1
  have hdef : intCoerciveLaplacian = threeId + intShift + star intShift := rfl
  have hmem : intCoerciveLaplacian ∈ uniformRoeSubalgebra ℤ :=
    (uniformRoeSubalgebra ℤ).add_mem
      ((uniformRoeSubalgebra ℤ).add_mem
        ((uniformRoeSubalgebra ℤ).smul_mem (uniformRoeSubalgebra ℤ).one_mem (3 : ℂ))
        intShift_mem_uniformRoeSubalgebra)
      ((uniformRoeSubalgebra ℤ).star_mem' intShift_mem_uniformRoeSubalgebra)
  have hsa : IsSelfAdjoint intCoerciveLaplacian := by
    change star (threeId + intShift + star intShift) = threeId + intShift + star intShift
    simp [threeId, star_add, add_assoc, add_comm intShift (star intShift)]
  have hoff : ⟪ell2Basis ℤ 1, intCoerciveLaplacian (ell2Basis ℤ 0)⟫_ℂ = 1 := by
    rw [hdef, add_apply, add_apply, inner_add_right, inner_add_right]
    have h0 : ⟪ell2Basis ℤ 1, threeId (ell2Basis ℤ 0)⟫_ℂ = 0 := by simp [threeId]
    have h1 : ⟪ell2Basis ℤ 1, intShift (ell2Basis ℤ 0)⟫_ℂ = 1 := by simp
    have h2 : ⟪ell2Basis ℤ 1, (star intShift) (ell2Basis ℤ 0)⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        intShift_ell2Basis, ← inner_conj_symm,
        inner_ell2Basis_of_ne (by decide : (1 : ℤ) + 1 ≠ 0), map_zero]
    rw [h0, h1, h2]; ring
  have hcoer : ∀ ξ : lp (fun _ : ℤ ↦ ℂ) 2,
      1 * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, intCoerciveLaplacian ξ⟫_ℂ := fun ξ ↦ by
    have hnorm (A : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (hA : ‖A‖ ≤ 1) :
        -(‖ξ‖ ^ 2) ≤ RCLike.re ⟪ξ, A ξ⟫_ℂ := by
      have hb : ‖⟪ξ, A ξ⟫_ℂ‖ ≤ ‖ξ‖ ^ 2 := calc
        ‖⟪ξ, A ξ⟫_ℂ‖ ≤ ‖ξ‖ * (‖A‖ * ‖ξ‖) :=
          (norm_inner_le_norm _ _).trans (by gcongr; exact A.le_opNorm ξ)
        _ ≤ ‖ξ‖ * (1 * ‖ξ‖) := by gcongr
        _ = ‖ξ‖ ^ 2 := by ring
      exact (neg_le_neg hb).trans (abs_le.mp (RCLike.abs_re_le_norm _)).1
    have hre1 := hnorm intShift opNorm_intShift_le_one
    have hre2 := hnorm (star intShift) (by simpa using opNorm_intShift_le_one)
    have h3 : RCLike.re ⟪ξ, threeId ξ⟫_ℂ = 3 * ‖ξ‖ ^ 2 := by
      have hc : (3 : ℂ) = RCLike.ofReal (3 : ℝ) := by norm_num
      simp only [threeId, smul_apply, one_apply_eq_self, inner_smul_right, hc,
        RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    rw [hdef, add_apply, add_apply, inner_add_right, inner_add_right, map_add, map_add, h3]
    linarith
  exact ⟨hmem, hsa, hoff, hcoer,
    exists_posSqrt_and_inv_mem_uniformRoeSubalgebra hmem hsa zero_lt_one hcoer⟩

end Witnesses

end Metric
