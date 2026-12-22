/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.OrderedWeightedNorm
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Coordinate Extrema, Group Partitions, $\ell_{2,1}$ Norms, and OWL Penalties

Reusable finite-dimensional sparse and structured-sparse regularization primitives on
`EuclideanSpace ℝ ι`:

1. **Coordinate extrema and minimum absolute value**: `Optimization.maxVec`,
   `Optimization.minVec`, and `Optimization.minAbs` on `EuclideanSpace ℝ ι` for nonempty finite
   index types `ι`, together with attainment, duality $\min(x) = -\max(-x)$, vanishing
   characterization, and two-dimensional specialization.
2. **Regularized composite objectives and least-squares data fidelity**:
   `Optimization.regularizedCost` on general spaces and `Optimization.leastSquaresFidelity`
   $g_s(x) = \frac{1}{2}\|A x - s\|_2^2$ on `EuclideanSpace ℝ κ`, with $C^\infty$ smoothness and
   closed-form Euclidean gradients.
3. **Coordinate $\ell_1$ convexity and element-wise signum**: `Optimization.convexOn_l1Norm` on
   the canonical `EuclideanSpace.l1Norm`, `Optimization.signVec`, the scalar derivative
   `Optimization.hasDerivAt_abs_sign`, inner-product duality
   $\langle \mathrm{sign}(x), x \rangle = \|x\|_1$, and the Euclidean gradient of `l1Norm` on
   nowhere-vanishing vectors.
4. **Disjoint group partitions, block restrictions, and $\ell_{2,1}$ norms**:
   `Optimization.GroupPartition`, unique group membership `Optimization.GroupPartition.groupOf`,
   block coordinate restrictions `Optimization.restrictGroup` and `Optimization.restrictGroupCLM`,
   the restriction chain rule `Optimization.hasGradientAt_comp_restrictGroup`, the structured
   $\ell_{2,1}$ norm `Optimization.groupL21Norm`, squared-norm block decomposition, and
   contiguous equal-size block partitions `Optimization.blockPartition`.
5. **Ordered weighted $\ell_1$ (OWL) penalty**: `Optimization.owlPenalty` built on the canonical
   decreasing rearrangement `Optimization.sortedAbs`, relating its sum to `EuclideanSpace.l1Norm`,
   its last entry to `Optimization.minAbs`, and its two-dimensional `[0, 1]` specialization to
   `min |x 0| |x 1|`.

## Main declarations

- `Optimization.maxVec`, `Optimization.minVec`, `Optimization.minAbs`,
  `Optimization.minVec_eq_neg_maxVec_neg`, `Optimization.minAbs_eq_zero_iff`,
  `Optimization.minAbs_fin_two`.
- `Optimization.regularizedCost`, `Optimization.leastSquaresFidelity`,
  `Optimization.contDiff_leastSquaresFidelity`, `Optimization.hasGradientAt_leastSquaresFidelity`,
  `Optimization.gradient_leastSquaresFidelity`, `Optimization.hasGradientAt_regularizedCost`,
  `Optimization.gradient_regularizedCost`.
- `Optimization.convexOn_l1Norm`, `Optimization.signVec`, `Optimization.hasDerivAt_abs_sign`,
  `Optimization.inner_signVec_eq_l1Norm`, `Optimization.hasGradientAt_l1Norm_signVec`,
  `Optimization.gradient_l1Norm_eq_signVec`.
- `Optimization.GroupPartition`, `Optimization.GroupPartition.groupOf`,
  `Optimization.restrictGroup`, `Optimization.restrictGroupCLM`,
  `Optimization.hasGradientAt_comp_restrictGroup`, `Optimization.groupL21Norm`,
  `Optimization.norm_sq_eq_sum_restrictGroup_sq`, `Optimization.blockPartition`,
  `Optimization.card_blockPartition_groups`.
- `Optimization.sum_sortedAbs_eq_l1Norm`, `Optimization.sortedAbs_last_eq_minAbs`,
  `Optimization.owlPenalty`, `Optimization.owlPenalty_const_one_eq_l1Norm`,
  `Optimization.owlPenalty_fin_two_eq_minAbs`, `Optimization.owlPenalty_fin_two_zero_one`,
  `Optimization.exists_groupPartition_nondegenerate_witness`.

## Formalization notes

None.

## References

* Natsuki Akaishi, Koki Yamada, Kohei Yatabe, *Sparse Regularization by Smooth Non-separable
  Non-convex Penalty Function Based on Ultra-discretization Formula*, arXiv:2509.19886 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix InnerProductSpace
open scoped Gradient RealInnerProductSpace Topology

namespace Optimization

/-! ### 1. Coordinate Extrema and Minimum Absolute Value -/

section CoordinateExtrema

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum coordinate $\max_{i \in \iota} x_i$ of a vector in `EuclideanSpace ℝ ι` for nonempty
finite `ι`. -/
def maxVec (x : EuclideanSpace ℝ ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i

/-- Minimum coordinate $\min_{i \in \iota} x_i$ of a vector in `EuclideanSpace ℝ ι` for nonempty
finite `ι`. -/
def minVec (x : EuclideanSpace ℝ ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i

/-- Minimum coordinate magnitude $\min_{i \in \iota} |x_i|$ of a vector in `EuclideanSpace ℝ ι`
for nonempty finite `ι`. -/
def minAbs (x : EuclideanSpace ℝ ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ |x i|

/-- Definitional formula for `maxVec`. -/
lemma maxVec_def (x : EuclideanSpace ℝ ι) :
    maxVec x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i := by rfl

/-- Definitional formula for `minVec`. -/
lemma minVec_def (x : EuclideanSpace ℝ ι) :
    minVec x = Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i := by rfl

/-- Definitional formula for `minAbs`. -/
lemma minAbs_def (x : EuclideanSpace ℝ ι) :
    minAbs x = Finset.univ.inf' Finset.univ_nonempty fun i ↦ |x i| := by rfl

/-- Every coordinate of `x` is bounded above by `maxVec x`. -/
lemma le_maxVec (x : EuclideanSpace ℝ ι) (i : ι) : x i ≤ maxVec x :=
  Finset.le_sup' (fun k : ι ↦ x k) (Finset.mem_univ i)

/-- `maxVec x` is bounded above by `c` if and only if every coordinate of `x` is at most `c`. -/
@[simp, grind =]
lemma maxVec_le_iff {x : EuclideanSpace ℝ ι} {c : ℝ} :
    maxVec x ≤ c ↔ ∀ i : ι, x i ≤ c := by
  simp [maxVec_def]

/-- Some coordinate of `x` attains `maxVec x`. -/
lemma exists_eq_maxVec (x : EuclideanSpace ℝ ι) : ∃ i : ι, x i = maxVec x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : ι ↦ x k)
  exact ⟨i, hi.symm⟩

/-- Every coordinate of `x` is bounded below by `minVec x`. -/
lemma minVec_le (x : EuclideanSpace ℝ ι) (i : ι) : minVec x ≤ x i :=
  Finset.inf'_le (fun k : ι ↦ x k) (Finset.mem_univ i)

/-- `c` is at most `minVec x` if and only if `c` is at most every coordinate of `x`. -/
@[simp, grind =]
lemma le_minVec_iff {x : EuclideanSpace ℝ ι} {c : ℝ} :
    c ≤ minVec x ↔ ∀ i : ι, c ≤ x i := by
  simp [minVec_def]

/-- Some coordinate of `x` attains `minVec x`. -/
lemma exists_eq_minVec (x : EuclideanSpace ℝ ι) : ∃ i : ι, x i = minVec x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : ι ↦ x k)
  exact ⟨i, hi.symm⟩

/-- Coordinatewise minimum is the negated maximum of the negated vector:
$\min(x) = -\max(-x)$. -/
theorem minVec_eq_neg_maxVec_neg (x : EuclideanSpace ℝ ι) :
    minVec x = -maxVec (-x) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := exists_eq_maxVec (-x)
    have hix : -x i = maxVec (-x) := by simpa using hi
    linarith [minVec_le x i]
  · rw [le_minVec_iff]
    intro i
    have hix : -x i ≤ maxVec (-x) := by simpa using le_maxVec (-x) i
    linarith

/-- `minAbs x` is bounded above by the absolute value of each coordinate. -/
lemma minAbs_le_abs (x : EuclideanSpace ℝ ι) (i : ι) : minAbs x ≤ |x i| :=
  Finset.inf'_le (fun k : ι ↦ |x k|) (Finset.mem_univ i)

/-- `c` is at most `minAbs x` if and only if `c ≤ |x i|` for all `i`. -/
@[simp, grind =]
lemma le_minAbs_iff {x : EuclideanSpace ℝ ι} {c : ℝ} :
    c ≤ minAbs x ↔ ∀ i : ι, c ≤ |x i| := by
  simp [minAbs_def]

/-- `minAbs x` is nonnegative. -/
lemma minAbs_nonneg (x : EuclideanSpace ℝ ι) : 0 ≤ minAbs x :=
  le_minAbs_iff.mpr fun i ↦ abs_nonneg (x i)

/-- Some coordinate magnitude `|x i|` attains `minAbs x`. -/
lemma exists_eq_minAbs (x : EuclideanSpace ℝ ι) : ∃ i : ι, |x i| = minAbs x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : ι ↦ |x k|)
  exact ⟨i, hi.symm⟩

/-- Evaluating `minAbs` at the zero vector gives `0`. -/
@[simp, grind =]
lemma minAbs_zero : minAbs (0 : EuclideanSpace ℝ ι) = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_antisymm (by simpa using minAbs_le_abs (0 : EuclideanSpace ℝ ι) i₀) (minAbs_nonneg 0)

/-- `minAbs` is even under negation. -/
@[simp, grind =]
lemma minAbs_neg (x : EuclideanSpace ℝ ι) : minAbs (-x) = minAbs x := by
  simp [minAbs_def]

/-- `minAbs x` vanishes if and only if at least one coordinate of `x` vanishes. -/
theorem minAbs_eq_zero_iff {x : EuclideanSpace ℝ ι} :
    minAbs x = 0 ↔ ∃ i : ι, x i = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_minAbs x
    exact ⟨i, abs_eq_zero.mp (hi.trans h)⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (by simpa [hi] using minAbs_le_abs x i) (minAbs_nonneg x)

end CoordinateExtrema

/-- On `EuclideanSpace ℝ (Fin 2)`, `minAbs x` equals `min |x 0| |x 1|`. -/
theorem minAbs_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    minAbs x = min |x 0| |x 1| :=
  le_antisymm (le_min (minAbs_le_abs x 0) (minAbs_le_abs x 1))
    (le_minAbs_iff.mpr fun n ↦ by fin_cases n <;> simp)

/-! ### 2. Regularized Cost and Least-Squares Data Fidelity -/

section RegularizedCost

/-- Regularized optimization cost $f(x) = g(x) + \gamma\,r(x)$ combining a data fidelity term `gs`
and a penalty `r` weighted by `gamma`. -/
def regularizedCost {E : Type*} (gs r : E → ℝ) (gamma : ℝ) (x : E) : ℝ :=
  gs x + gamma * r x

/-- Definitional function-level formula for `regularizedCost`. -/
lemma regularizedCost_def {E : Type*} (gs r : E → ℝ) (gamma : ℝ) :
    regularizedCost gs r gamma = fun x ↦ gs x + gamma * r x := by rfl

/-- Pointwise evaluation formula for `regularizedCost`. -/
@[simp, grind =]
lemma regularizedCost_apply {E : Type*} (gs r : E → ℝ) (gamma : ℝ) (x : E) :
    regularizedCost gs r gamma x = gs x + gamma * r x := by rfl

/-- Least-squares linear observation fidelity
$g_s(x) = \frac{1}{2}\|A x - s\|_2^2$ on `EuclideanSpace ℝ κ`. -/
def leastSquaresFidelity {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ)
    (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin x - s‖ ^ 2

/-- Definitional formula for `leastSquaresFidelity`. -/
lemma leastSquaresFidelity_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) :
    leastSquaresFidelity A s x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - s‖ ^ 2 := by rfl

/-- The least-squares data fidelity is everywhere nonnegative. -/
lemma leastSquaresFidelity_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) :
    0 ≤ leastSquaresFidelity A s x := by
  rw [leastSquaresFidelity_def]
  positivity

/-- The least-squares data fidelity $g_s(x) = \frac{1}{2}\|A x - s\|_2^2$ is infinitely
differentiable ($C^\infty$). -/
theorem contDiff_leastSquaresFidelity {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (s : EuclideanSpace ℝ ι) :
    ContDiff ℝ ⊤ (leastSquaresFidelity A s) := by
  let L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
    A.toEuclideanLin.toContinuousLinearMap
  have hAff : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ κ ↦ L x - s) :=
    L.contDiff.sub contDiff_const
  exact contDiff_const.mul (hAff.norm_sq ℝ)

/-- At every `x`, the least-squares data fidelity has Euclidean gradient
$A^{\mathsf{T}}(A x - s)$. -/
theorem hasGradientAt_leastSquaresFidelity {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (s : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ κ) :
    HasGradientAt (leastSquaresFidelity A s)
      (Aᵀ.toEuclideanLin (A.toEuclideanLin x - s)) x := by
  let L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
    A.toEuclideanLin.toContinuousLinearMap
  rw [hasGradientAt_iff_hasFDerivAt]
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ‖y - s‖ ^ 2)
      (toDual ℝ (EuclideanSpace ℝ ι) ((2 : ℝ) • (L x - s))) (L x) :=
    (TauCeti.hasGradientAt_norm_sq_sub s (L x)).hasFDerivAt
  have hcomp : HasFDerivAt (leastSquaresFidelity A s)
      ((1 / 2 : ℝ) • ((toDual ℝ (EuclideanSpace ℝ ι) ((2 : ℝ) • (L x - s))).comp L)) x :=
    (hquad.comp x L.hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine hcomp.congr_fderiv ?_
  ext v
  have hadj : ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x - s), v⟫_ℝ =
      ⟪A.toEuclideanLin x - s, A.toEuclideanLin v⟫_ℝ := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply,
    L, LinearMap.coe_toContinuousLinearMap', real_inner_smul_left, smul_eq_mul, hadj]
  ring

/-- Closed-form Euclidean gradient of the least-squares data fidelity:
$\nabla g_s(x) = A^{\mathsf{T}}(A x - s)$. -/
theorem gradient_leastSquaresFidelity {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (s : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ κ) :
    ∇ (leastSquaresFidelity A s) x = Aᵀ.toEuclideanLin (A.toEuclideanLin x - s) :=
  (hasGradientAt_leastSquaresFidelity A s x).gradient

/-- If `gs` has gradient `ggs` at `x` and `r` has gradient `gr` at `x`, then
`regularizedCost gs r gamma` has gradient `ggs + gamma • gr` at `x`. -/
theorem hasGradientAt_regularizedCost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {gs r : E → ℝ} {ggs gr x : E} {gamma : ℝ}
    (hgs : HasGradientAt gs ggs x) (hr : HasGradientAt r gr x) :
    HasGradientAt (regularizedCost gs r gamma) (ggs + gamma • gr) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hgs hr ⊢
  refine (hgs.add (hr.const_mul gamma)).congr_fderiv ?_
  ext v
  simp [map_add, map_smul, smul_eq_mul]

/-- Additivity and homogeneity of the gradient on `regularizedCost`: wherever `gs` and `r` are
differentiable at `x`, $\nabla(g + \gamma r)(x) = \nabla g(x) + \gamma \nabla r(x)$. -/
theorem gradient_regularizedCost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {gs r : E → ℝ} {gamma : ℝ} {x : E}
    (hgs : DifferentiableAt ℝ gs x) (hr : DifferentiableAt ℝ r x) :
    ∇ (regularizedCost gs r gamma) x = ∇ gs x + gamma • ∇ r x :=
  (hasGradientAt_regularizedCost hgs.hasGradientAt hr.hasGradientAt).gradient

end RegularizedCost

/-! ### 3. Coordinate $\ell_1$ Convexity and Element-wise Signum -/

section L1NormAndSign

/-- The canonical coordinate $\ell_1$ norm `EuclideanSpace.l1Norm` is convex on
`EuclideanSpace ℝ ι`. -/
theorem convexOn_l1Norm {ι : Type*} [Fintype ι] :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ ι)) EuclideanSpace.l1Norm := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [EuclideanSpace.l1Norm_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
    abs_of_nonneg hb] using htri

/-- Element-wise signum vector $\mathrm{sign}(x) \in \mathbb{R}^\iota$ on `EuclideanSpace ℝ ι`,
mapping $0 \mapsto 0$, positive coordinates to $1$, and negative coordinates to $-1$. -/
def signVec {ι : Type*} (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm fun i ↦ Real.sign (x i)

/-- Definitional formula for `signVec`. -/
lemma signVec_def {ι : Type*} (x : EuclideanSpace ℝ ι) :
    signVec x = (WithLp.equiv 2 (ι → ℝ)).symm fun i ↦ Real.sign (x i) := by rfl

/-- Coordinate evaluation of `signVec`. -/
@[simp, grind =]
lemma signVec_apply {ι : Type*} (x : EuclideanSpace ℝ ι) (i : ι) :
    signVec x i = Real.sign (x i) := by rfl

/-- Evaluating `signVec` at `0` gives `0`. -/
@[simp, grind =]
lemma signVec_zero {ι : Type*} : signVec (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i
  simp

/-- Away from the origin, the real absolute value function has derivative `Real.sign t` at `t`. -/
theorem hasDerivAt_abs_sign {t : ℝ} (ht : t ≠ 0) : HasDerivAt abs (Real.sign t) t := by
  rcases ht.lt_or_gt with hneg | hpos
  · rw [Real.sign_of_neg hneg]
    have heq : (abs : ℝ → ℝ) =ᶠ[𝓝 t] fun y ↦ -y :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun y hy ↦ abs_of_neg hy
    exact ((hasDerivAt_id t).neg).congr_of_eventuallyEq heq
  · rw [Real.sign_of_pos hpos]
    have heq : (abs : ℝ → ℝ) =ᶠ[𝓝 t] fun y ↦ y :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun y hy ↦ abs_of_pos hy
    exact (hasDerivAt_id t).congr_of_eventuallyEq heq

private lemma sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]
    ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]

/-- Inner-product duality identity $\langle \mathrm{sign}(x), x \rangle = \|x\|_1$, valid for all
$x \in \mathbb{R}^\iota$ including vectors with zero entries. -/
theorem inner_signVec_eq_l1Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ⟪signVec x, x⟫_ℝ = EuclideanSpace.l1Norm x := by
  rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [RCLike.inner_apply, mul_comm] using sign_mul_self_eq_abs (x i)

private def coordCLM {ι : Type*} [Fintype ι] (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ y i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma coordCLM_apply {ι : Type*} [Fintype ι] (i : ι) (y : EuclideanSpace ℝ ι) :
    coordCLM i y = y i := rfl

/-- At any vector `x` whose coordinates are all nonzero, `EuclideanSpace.l1Norm` has Euclidean
gradient `signVec x`. -/
theorem hasGradientAt_l1Norm_signVec {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι}
    (hx : ∀ i : ι, x i ≠ 0) :
    HasGradientAt EuclideanSpace.l1Norm (signVec x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ |y i|)
        (Real.sign (x i) • coordCLM i) x := by
    intro i _
    have habs : HasDerivAt abs (Real.sign (x i)) (coordCLM i x) := hasDerivAt_abs_sign (hx i)
    exact habs.comp_hasFDerivAt x (coordCLM i).hasFDerivAt
  have hfun : (EuclideanSpace.l1Norm : EuclideanSpace ℝ ι → ℝ) =
      fun y ↦ ∑ i ∈ (Finset.univ : Finset ι), |y i| :=
    funext EuclideanSpace.l1Norm_def
  rw [hfun]
  refine (HasFDerivAt.fun_sum hcoord).congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, mul_comm]

/-- At any vector `x` whose coordinates are all nonzero, $\nabla \|x\|_1 = \mathrm{sign}(x)$. -/
theorem gradient_l1Norm_eq_signVec {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι}
    (hx : ∀ i : ι, x i ≠ 0) :
    ∇ EuclideanSpace.l1Norm x = signVec x :=
  (hasGradientAt_l1Norm_signVec hx).gradient

end L1NormAndSign

/-! ### 4. Group Partitions and the $\ell_{2,1}$ Norm -/

section GroupL21

/-- A partition $\mathcal{G} = \{\mathcal{G}_m\}_{m \in \kappa}$ of a finite index type `ι` into
pairwise disjoint index subsets covering all coordinates. -/
@[ext]
structure GroupPartition (ι : Type*) (κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] where
  /-- The index subsets $\mathcal{G}_m \subseteq \iota$. -/
  groups : κ → Finset ι
  /-- Distinct groups are disjoint: $\mathcal{G}_k \cap \mathcal{G}_l = \emptyset$ for
  $k \neq l$. -/
  pairwiseDisjoint : Pairwise fun k l ↦ Disjoint (groups k) (groups l)
  /-- The union of all groups covers `ι`. -/
  biUnion_univ : Finset.univ.biUnion groups = Finset.univ

/-- Every coordinate `i : ι` belongs to at least one group of `𝒢`. -/
lemma GroupPartition.exists_mem_groups {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) (i : ι) :
    ∃ m : κ, i ∈ 𝒢.groups m := by
  have hi : i ∈ Finset.univ.biUnion 𝒢.groups := by
    rw [𝒢.biUnion_univ]
    exact Finset.mem_univ i
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp hi
  exact ⟨m, hm⟩

/-- The unique group index $m(i) \in \kappa$ such that $i \in \mathcal{G}_{m(i)}$. -/
def GroupPartition.groupOf {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) (i : ι) : κ :=
  (𝒢.exists_mem_groups i).choose

/-- Every coordinate `i` belongs to its assigned group `𝒢.groups (𝒢.groupOf i)`. -/
@[simp]
lemma GroupPartition.mem_groups_groupOf {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) (i : ι) :
    i ∈ 𝒢.groups (𝒢.groupOf i) :=
  (𝒢.exists_mem_groups i).choose_spec

/-- If `i ∈ 𝒢.groups m`, then `m` equals `𝒢.groupOf i`. -/
lemma GroupPartition.eq_groupOf_of_mem {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {𝒢 : GroupPartition ι κ} {i : ι} {m : κ} (hm : i ∈ 𝒢.groups m) :
    m = 𝒢.groupOf i := by
  by_contra hne
  exact Finset.disjoint_left.mp (𝒢.pairwiseDisjoint hne) hm (𝒢.mem_groups_groupOf i)

/-- `𝒢.groupOf i = m` if and only if `i ∈ 𝒢.groups m`. -/
@[simp, grind =_]
lemma GroupPartition.groupOf_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {𝒢 : GroupPartition ι κ} {i : ι} {m : κ} :
    𝒢.groupOf i = m ↔ i ∈ 𝒢.groups m :=
  ⟨fun h ↦ h ▸ 𝒢.mem_groups_groupOf i, fun hm ↦ (𝒢.eq_groupOf_of_mem hm).symm⟩

/-- Subvector restriction $x_S \in \mathbb{R}^{|S|}$ of `x : EuclideanSpace ℝ ι` to an index subset
`S : Finset ι`. -/
def restrictGroup {ι : Type*} (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    EuclideanSpace ℝ ↥S :=
  (WithLp.equiv 2 (↥S → ℝ)).symm fun i ↦ x i.val

/-- Definitional formula for `restrictGroup`. -/
lemma restrictGroup_def {ι : Type*} (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    restrictGroup x S = (WithLp.equiv 2 (↥S → ℝ)).symm fun i ↦ x i.val := by rfl

/-- Coordinate evaluation of `restrictGroup`. -/
@[simp, grind =]
lemma restrictGroup_apply {ι : Type*} (x : EuclideanSpace ℝ ι) (S : Finset ι) (i : ↥S) :
    restrictGroup x S i = x i.val := by rfl

/-- Restricting the zero vector to any subset `S` yields `0`. -/
@[simp, grind =]
lemma restrictGroup_zero {ι : Type*} (S : Finset ι) :
    restrictGroup (0 : EuclideanSpace ℝ ι) S = 0 := by
  ext i
  simp

/-- Restricting `-x` to `S` negates `restrictGroup x S`. -/
@[simp, grind =]
lemma restrictGroup_neg {ι : Type*} (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    restrictGroup (-x) S = -restrictGroup x S := by
  ext i
  simp

/-- Continuous linear map bundling coordinate restriction `x ↦ restrictGroup x S` onto
`EuclideanSpace ℝ ↥S`. -/
@[expose]
def restrictGroupCLM {ι : Type*} [Fintype ι] (S : Finset ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ↥S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ restrictGroup x S
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

/-- Evaluating `restrictGroupCLM S` at `x` gives `restrictGroup x S`. -/
@[simp, grind =]
lemma restrictGroupCLM_apply {ι : Type*} [Fintype ι] (S : Finset ι) (x : EuclideanSpace ℝ ι) :
    restrictGroupCLM S x = restrictGroup x S := by rfl

/-- The squared $\ell_2$ norm of `restrictGroup x S` equals $\sum_{i \in S} x_i^2$. -/
theorem norm_restrictGroup_sq {ι : Type*} (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    ‖restrictGroup x S‖ ^ 2 = ∑ i ∈ S, (x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [restrictGroup_apply]
  exact Finset.sum_coe_sort S fun i ↦ (x i) ^ 2

/-- Chain rule for the gradient of a function composed with coordinate restriction `restrictGroup`:
if `f` has gradient `g` at `restrictGroup x S`, then `y ↦ f (restrictGroup y S)` has gradient
supported on `S` agreeing with `g` on `S` and vanishing off `S`. -/
theorem hasGradientAt_comp_restrictGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ι}
    {f : EuclideanSpace ℝ ↥S → ℝ} {g : EuclideanSpace ℝ ↥S} {x : EuclideanSpace ℝ ι}
    (hf : HasGradientAt f g (restrictGroup x S)) :
    HasGradientAt (fun y ↦ f (restrictGroup y S))
      ((WithLp.equiv 2 (ι → ℝ)).symm fun i : ι ↦
        if hi : i ∈ S then g ⟨i, hi⟩ else 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have hcomp : HasFDerivAt (fun y ↦ f (restrictGroup y S))
      ((toDual ℝ (EuclideanSpace ℝ ↥S) g).comp (restrictGroupCLM S)) x :=
    hf.comp x (restrictGroupCLM S).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply, restrictGroupCLM_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrictGroup_apply,
    WithLp.equiv_symm_apply]
  let F : ι → ℝ := fun i ↦ if hi : i ∈ S then v i * g ⟨i, hi⟩ else 0
  have hsumS : ∑ i : ↥S, v i.val * g i = ∑ i ∈ S, F i := by
    rw [← Finset.attach_eq_univ, ← Finset.sum_attach S F]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [F, i.property]
  have hsumUniv : ∑ i ∈ S, F i = ∑ i : ι, F i :=
    Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [F, hiS]
  rw [hsumS, hsumUniv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [F]
  split_ifs <;> ring

/-- Structured-sparsity $\ell_{2,1}$ norm
$\|x\|_{2,1}^{\mathcal{G}} = \sum_{m \in \kappa} \|x_{\mathcal{G}_m}\|_2$
associated with a group partition `𝒢`, defined via `EuclideanSpace.l1Norm` of the vector of group
$\ell_2$ norms. -/
def groupL21Norm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (𝒢 : GroupPartition ι κ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  EuclideanSpace.l1Norm
    ((WithLp.equiv 2 (κ → ℝ)).symm fun m ↦ ‖restrictGroup x (𝒢.groups m)‖)

/-- Definitional formula for `groupL21Norm`. -/
lemma groupL21Norm_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) (x : EuclideanSpace ℝ ι) :
    groupL21Norm 𝒢 x =
      EuclideanSpace.l1Norm
        ((WithLp.equiv 2 (κ → ℝ)).symm fun m ↦ ‖restrictGroup x (𝒢.groups m)‖) := by rfl

/-- `groupL21Norm 𝒢 x` equals the sum of the Euclidean group norms
$\sum_{m \in \kappa} \|x_{\mathcal{G}_m}\|_2$. -/
theorem groupL21Norm_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) (x : EuclideanSpace ℝ ι) :
    groupL21Norm 𝒢 x = ∑ m : κ, ‖restrictGroup x (𝒢.groups m)‖ := by
  rw [groupL21Norm_def, EuclideanSpace.l1Norm_def]
  exact Finset.sum_congr rfl fun m _ ↦ abs_of_nonneg (norm_nonneg _)

/-- Evaluating `groupL21Norm 𝒢` at `0` gives `0`. -/
@[simp, grind =]
lemma groupL21Norm_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) :
    groupL21Norm 𝒢 (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [groupL21Norm_eq_sum]

/-- `groupL21Norm 𝒢` is even under negation. -/
@[simp, grind =]
lemma groupL21Norm_neg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) (x : EuclideanSpace ℝ ι) :
    groupL21Norm 𝒢 (-x) = groupL21Norm 𝒢 x := by
  simp [groupL21Norm_eq_sum]

/-- `groupL21Norm 𝒢 x` is nonnegative. -/
lemma groupL21Norm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) (x : EuclideanSpace ℝ ι) :
    0 ≤ groupL21Norm 𝒢 x :=
  EuclideanSpace.l1Norm_nonneg _

/-- Squared Euclidean norm decomposition across a group partition:
$\|x\|_2^2 = \sum_{m \in \kappa} \|x_{\mathcal{G}_m}\|_2^2$. -/
theorem norm_sq_eq_sum_restrictGroup_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ m : κ, ‖restrictGroup x (𝒢.groups m)‖ ^ 2 := by
  simp_rw [norm_restrictGroup_sq]
  rw [← Finset.sum_biUnion (fun k _ l _ hkl ↦ 𝒢.pairwiseDisjoint hkl), 𝒢.biUnion_univ,
    EuclideanSpace.real_norm_sq_eq]

/-- `groupL21Norm 𝒢 x = 0` if and only if `x = 0`. -/
@[simp, grind =]
lemma groupL21Norm_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (𝒢 : GroupPartition ι κ) {x : EuclideanSpace ℝ ι} :
    groupL21Norm 𝒢 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [groupL21Norm_eq_sum] at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ norm_nonneg _).mp h
    have hsq : ‖x‖ ^ 2 = 0 := by
      rw [norm_sq_eq_sum_restrictGroup_sq 𝒢 x]
      exact Finset.sum_eq_zero fun m _ ↦ by simp [h0 m (Finset.mem_univ m)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    exact groupL21Norm_zero 𝒢

/-- Contiguous equal-sized block partition of `Fin (M * k)` into `M` blocks of size `k`, where
block `m` consists of all indices `n` with `n / k = m`. -/
def blockPartition (M k : ℕ) : GroupPartition (Fin (M * k)) (Fin M) where
  groups m := Finset.univ.filter fun n : Fin (M * k) ↦ n.val / k = m.val
  pairwiseDisjoint := by
    intro m₁ m₂ hm
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
    exact hm (Fin.ext (hn₁.symm.trans hn₂))
  biUnion_univ := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    have hlt : n.val / k < M := Nat.div_lt_of_lt_mul (n.isLt.trans_eq (mul_comm M k))
    exact ⟨⟨n.val / k, hlt⟩, rfl⟩

/-- Membership characterization for `(blockPartition M k).groups m`. -/
@[simp, grind =]
lemma mem_blockPartition_groups {M k : ℕ} {m : Fin M} {n : Fin (M * k)} :
    n ∈ (blockPartition M k).groups m ↔ n.val / k = m.val := by
  simp [blockPartition]

private lemma blockIndex_lt {M k : ℕ} (m : Fin M) (i : Fin k) : m.val * k + i.val < M * k := by
  calc m.val * k + i.val < m.val * k + k := Nat.add_lt_add_left i.isLt (m.val * k)
    _ = (m.val + 1) * k := by ring
    _ ≤ M * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt m.isLt)

private def blockIndexEmb {M k : ℕ} (m : Fin M) : Fin k ↪ Fin (M * k) where
  toFun i := ⟨m.val * k + i.val, blockIndex_lt m i⟩
  inj' i j hij := by
    apply Fin.ext
    have hval : m.val * k + i.val = m.val * k + j.val := congrArg Fin.val hij
    omega

/-- Each contiguous block in `blockPartition M k` has cardinality `k`. -/
theorem card_blockPartition_groups (M k : ℕ) [NeZero k] (m : Fin M) :
    ((blockPartition M k).groups m).card = k := by
  have hk : 0 < k := NeZero.pos k
  have hgroup : (blockPartition M k).groups m = Finset.univ.map (blockIndexEmb (k := k) m) := by
    ext n
    simp only [mem_blockPartition_groups, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hdiv
      refine ⟨⟨n.val % k, Nat.mod_lt n.val hk⟩, Fin.ext ?_⟩
      change m.val * k + n.val % k = n.val
      have hmod := Nat.div_add_mod n.val k
      rw [hdiv, mul_comm] at hmod
      exact hmod
    · rintro ⟨i, rfl⟩
      change (m.val * k + i.val) / k = m.val
      rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_zero_iff.mpr (Or.inr i.isLt), add_zero]
  rw [hgroup, Finset.card_map, Finset.card_fin]

end GroupL21

/-! ### 5. Ordered Weighted $\ell_1$ (OWL) Penalty -/

section OWLPenalty

/-- Summing all decreasingly sorted coordinate magnitudes `Optimization.sortedAbs x` recovers
`EuclideanSpace.l1Norm x`. -/
theorem sum_sortedAbs_eq_l1Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ∑ n : Fin (Fintype.card ι), sortedAbs x n = EuclideanSpace.l1Norm x := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun j ↦ |x ((Fintype.equivFin ι).symm j)|)
  rw [sortedAbs_def, hσ, EuclideanSpace.l1Norm_def]
  dsimp only [Function.comp_apply]
  rw [Equiv.sum_comp σ fun j ↦ |x ((Fintype.equivFin ι).symm j)|]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm fun i ↦ |x i|

/-- The last entry of `Optimization.sortedAbs x` on any nonempty finite index type `ι` equals
`minAbs x`. -/
theorem sortedAbs_last_eq_minAbs {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : EuclideanSpace ℝ ι) :
    sortedAbs x ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = minAbs x := by
  let lastIdx : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun j ↦ |x ((Fintype.equivFin ι).symm j)|)
  refine le_antisymm ?_ ?_
  · rw [le_minAbs_iff]
    intro i
    let k : Fin (Fintype.card ι) := σ.symm (Fintype.equivFin ι i)
    have hle : sortedAbs x lastIdx ≤ sortedAbs x k :=
      sortedAbs_antitone x (show k ≤ lastIdx by change k.val ≤ Fintype.card ι - 1; omega)
    simpa [sortedAbs_def, hσ, k] using hle
  · have hlast : sortedAbs x lastIdx = |x ((Fintype.equivFin ι).symm (σ lastIdx))| := by
      simp [sortedAbs_def, hσ]
    rw [hlast]
    exact minAbs_le_abs x _

/-- Ordered weighted $\ell_1$ (OWL) penalty
$s_w(x) = \sum_{n=1}^{|\iota|} w_n |x|_{[n]}$ on `EuclideanSpace ℝ ι` with weight tuple
`w : Fin (Fintype.card ι) → ℝ`, built on `Optimization.sortedAbs`. -/
def owlPenalty {ι : Type*} [Fintype ι] (w : Fin (Fintype.card ι) → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ n : Fin (Fintype.card ι), w n * sortedAbs x n

/-- Definitional formula for `owlPenalty`. -/
lemma owlPenalty_def {ι : Type*} [Fintype ι] (w : Fin (Fintype.card ι) → ℝ)
    (x : EuclideanSpace ℝ ι) :
    owlPenalty w x = ∑ n : Fin (Fintype.card ι), w n * sortedAbs x n := by rfl

/-- Evaluating `owlPenalty w` at `0` gives `0`. -/
@[simp, grind =]
lemma owlPenalty_zero {ι : Type*} [Fintype ι] (w : Fin (Fintype.card ι) → ℝ) :
    owlPenalty w (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [owlPenalty_def]

/-- `owlPenalty w` is even under negation. -/
@[simp, grind =]
lemma owlPenalty_neg {ι : Type*} [Fintype ι] (w : Fin (Fintype.card ι) → ℝ)
    (x : EuclideanSpace ℝ ι) :
    owlPenalty w (-x) = owlPenalty w x := by
  simp [owlPenalty_def]

/-- For nonnegative weights `w n ≥ 0`, `owlPenalty w x` is nonnegative. -/
lemma owlPenalty_nonneg {ι : Type*} [Fintype ι] {w : Fin (Fintype.card ι) → ℝ}
    (hw : ∀ n : Fin (Fintype.card ι), 0 ≤ w n) (x : EuclideanSpace ℝ ι) :
    0 ≤ owlPenalty w x :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (hw n) (sortedAbs_nonneg x n)

/-- With constant unit weights `w = 1`, `owlPenalty` coincides with `EuclideanSpace.l1Norm`. -/
theorem owlPenalty_const_one_eq_l1Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    owlPenalty (fun _ ↦ 1) x = EuclideanSpace.l1Norm x := by
  simp [owlPenalty_def, sum_sortedAbs_eq_l1Norm]

/-- On `EuclideanSpace ℝ (Fin 2)` with weights `![0, 1]`, the OWL penalty equals `minAbs x`. -/
theorem owlPenalty_fin_two_eq_minAbs (x : EuclideanSpace ℝ (Fin 2)) :
    owlPenalty (![0, 1] ∘ Fin.cast (Fintype.card_fin 2)) x = minAbs x := by
  rw [owlPenalty_def]
  have hsum :
      ∑ n : Fin (Fintype.card (Fin 2)),
          (![0, 1] ∘ Fin.cast (Fintype.card_fin 2)) n * sortedAbs x n =
        ∑ k : Fin 2, (![0, 1] : Fin 2 → ℝ) k *
          sortedAbs x (Fin.cast (Fintype.card_fin 2).symm k) := by
    refine (Equiv.sum_comp (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv
      (fun n ↦ (![0, 1] ∘ Fin.cast (Fintype.card_fin 2)) n * sortedAbs x n)).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hsum, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul, zero_add]
  have hidx : Fin.cast (Fintype.card_fin 2).symm (1 : Fin 2) =
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :=
    Fin.ext (by simp)
  rw [hidx]
  exact sortedAbs_last_eq_minAbs x

/-- On `EuclideanSpace ℝ (Fin 2)` with weights `![0, 1]`, the OWL penalty equals
`min |x 0| |x 1|`. -/
theorem owlPenalty_fin_two_zero_one (x : EuclideanSpace ℝ (Fin 2)) :
    owlPenalty (![0, 1] ∘ Fin.cast (Fintype.card_fin 2)) x = min |x 0| |x 1| :=
  (owlPenalty_fin_two_eq_minAbs x).trans (minAbs_fin_two x)

end OWLPenalty

/-! ### 6. Non-Degenerate Witness -/

/-- Non-degenerate witness confirming nontriviality of `GroupPartition`, `blockPartition`,
`groupL21Norm`, `minAbs`, and `owlPenalty` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem exists_groupPartition_nondegenerate_witness :
    ∃ (𝒢 : GroupPartition (Fin 4) (Fin 2)) (x : EuclideanSpace ℝ (Fin 4)),
      (∀ m : Fin 2, (𝒢.groups m).card = 2) ∧
      0 < minAbs x ∧ 0 < groupL21Norm 𝒢 x ∧ 0 < owlPenalty (fun _ ↦ 1) x := by
  refine ⟨blockPartition 2 2, (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![2, -1, 3, -4],
    fun m ↦ card_blockPartition_groups 2 2 m, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ minAbs ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![2, -1, 3, -4]) := by
      rw [le_minAbs_iff]
      intro i
      fin_cases i <;> norm_num
    linarith
  · have hpos : 0 ≤ groupL21Norm (blockPartition 2 2)
        ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![2, -1, 3, -4]) :=
      groupL21Norm_nonneg _ _
    have hne : groupL21Norm (blockPartition 2 2)
        ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![2, -1, 3, -4]) ≠ 0 := by
      intro h0
      have hx0 := (groupL21Norm_eq_zero_iff (blockPartition 2 2)).mp h0
      have hcoord :
          ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![2, -1, 3, -4] : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        rw [hx0]; rfl
      norm_num at hcoord
    exact lt_of_le_of_ne hpos hne.symm
  · rw [owlPenalty_const_one_eq_l1Norm, EuclideanSpace.l1Norm_def, Fin.sum_univ_four]
    norm_num

end Optimization
