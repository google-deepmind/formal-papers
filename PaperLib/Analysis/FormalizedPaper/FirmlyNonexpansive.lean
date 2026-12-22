module

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone

import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Monotone, Cocoercive, Firmly Nonexpansive, and Averaged Operators

This module develops single-valued monotone, strongly monotone, cocoercive, firmly nonexpansive,
and $\alpha$-averaged operators on a real inner product space, together with monotone operator
resolvents, Browder's demiclosedness principle for nonexpansive maps, the affine norm-square
identity, and Groetsch's asymptotic regularity theorem for Krasnoselskii–Mann iterations:

- Monotone (`IsMonotoneOperator`), $m$-strongly monotone (`IsStronglyMonotoneOperator`),
  $\beta$-cocoercive (`IsCocoercive`), firmly nonexpansive (`IsFirmlyNonexpansive`), and
  $\alpha$-averaged (`IsAveraged`) operators, together with Krasnoselskii–Mann iterates
  (`krasnoselskiiMann`).
- Basic algebraic and metric properties of strongly monotone and cocoercive operators:
  scalar-shift characterization (`isStronglyMonotoneOperator_iff_sub_smul_id`), linear lower bound
  and injectivity (`IsStronglyMonotoneOperator.mul_norm_sub_le`,
  `IsStronglyMonotoneOperator.injective`), Lipschitz continuity (`IsCocoercive.norm_sub_le`,
  `IsCocoercive.lipschitzWith`), and conic closure under addition and nonnegative scalar
  multiplication.
- Four-way characterization (`isFirmlyNonexpansive_tfae`) equating firm nonexpansiveness of $T$,
  $1$-cocoercivity of $T$, firm nonexpansiveness of $I - T$, and $1$-Lipschitz continuity of the
  reflected operator $2T - I$, plus equivalence with $(1/2)$-averagedness
  (`isFirmlyNonexpansive_iff_isAveraged_one_half`).
- Firm nonexpansiveness and fixed-point-to-zero-set identification for monotone operator resolvents
  satisfying $x = J(x) + \gamma A(J(x))$ (`IsMonotoneOperator.isFirmlyNonexpansive_of_resolvent`,
  `IsMonotoneOperator.fixedPoints_eq_ker_of_resolvent`).
- Browder's demiclosedness principle (`browder_demiclosed`,
  `isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero`) on arbitrary real inner product spaces
  (without completeness or separability assumptions).
- The affine norm-square identity (`norm_one_sub_smul_add_smul_sq`), the quantitative contraction
  bound for $\alpha$-averaged maps (`IsAveraged.norm_sub_sq_add_div_le`), residual antitonicity,
  Fejér monotonicity toward fixed points (`isFejerMonotone_fixedPoints_krasnoselskiiMann`),
  dissipation summability, and Groetsch's asymptotic regularity theorem
  (`tendsto_norm_sub_krasnoselskiiMann_zero`, `tendsto_sub_krasnoselskiiMann_zero`) for
  Krasnoselskii–Mann sequences.
- Nontrivial separation witnesses (`isFirmlyNonexpansive_half_smul_id`,
  `lipschitzWith_one_neg_id`, `not_isFirmlyNonexpansive_neg_id`) separating $1$-Lipschitz maps from
  firmly nonexpansive maps on any nontrivial real inner product space.

## Main declarations

- `IsMonotoneOperator`, `isMonotoneOperator_def`, `isMonotoneOperator_iff`
- `IsStronglyMonotoneOperator`, `isStronglyMonotoneOperator_def`, `isStronglyMonotoneOperator_iff`
- `IsCocoercive`, `isCocoercive_def`, `isCocoercive_iff`
- `IsFirmlyNonexpansive`, `isFirmlyNonexpansive_def`, `isFirmlyNonexpansive_iff`
- `IsAveraged`, `isAveraged_def`, `isAveraged_iff`
- `krasnoselskiiMann`, `krasnoselskiiMann_def`, `krasnoselskiiMann_zero`, `krasnoselskiiMann_succ`
- `isStronglyMonotoneOperator_iff_sub_smul_id`, `isStronglyMonotoneOperator_zero`,
  `IsStronglyMonotoneOperator.isMonotoneOperator`, `IsStronglyMonotoneOperator.mul_norm_sub_le`,
  `IsStronglyMonotoneOperator.injective`, `IsCocoercive.isMonotoneOperator`,
  `IsCocoercive.norm_sub_le`, `IsCocoercive.lipschitzWith`, `IsStronglyMonotoneOperator.add`,
  `IsStronglyMonotoneOperator.smul`, `IsMonotoneOperator.add`, `IsMonotoneOperator.smul`
- `isFirmlyNonexpansive_iff_isCocoercive_one`, `isFirmlyNonexpansive_sub_id_iff`,
  `isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id`, `isFirmlyNonexpansive_tfae`,
  `isFirmlyNonexpansive_iff_isAveraged_one_half`, `IsFirmlyNonexpansive.lipschitzWith_one`,
  `IsFirmlyNonexpansive.isMonotoneOperator`
- `IsMonotoneOperator.isFirmlyNonexpansive_of_resolvent`,
  `IsMonotoneOperator.isFixedPt_iff_eq_zero_of_resolvent`,
  `IsMonotoneOperator.fixedPoints_eq_ker_of_resolvent`
- `browder_demiclosed`, `isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero`
- `norm_one_sub_smul_add_smul_sq`, `IsAveraged.norm_sub_sq_add_div_le`,
  `IsAveraged.lipschitzWith_one`, `antitone_norm_sub_krasnoselskiiMann`,
  `norm_krasnoselskiiMann_succ_sub_sq_le`, `dist_krasnoselskiiMann_succ_le`,
  `isFejerMonotone_fixedPoints_krasnoselskiiMann`,
  `summable_mul_norm_sub_krasnoselskiiMann_sq`, `tendsto_norm_sub_krasnoselskiiMann_zero`,
  `tendsto_sub_krasnoselskiiMann_zero`
- `isFirmlyNonexpansive_half_smul_id`, `lipschitzWith_one_neg_id`,
  `not_isFirmlyNonexpansive_neg_id`, `exists_nontrivial_isFirmlyNonexpansive`,
  `exists_nontrivial_lipschitzWith_one_and_not_isFirmlyNonexpansive`

## References

* Hui Ouyang, *Weak and Strong Convergence of Generalized Proximal Point Algorithms with Relaxed
  Parameters*, arXiv:2110.07015 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology Bornology
open scoped InnerProductSpace NNReal

/-! ### Definitions of Operator Classes and Krasnoselskii–Mann Iteration -/

section OperatorDefs

/-- A map $T : E \to E$ on a real inner product space is a *monotone operator* if
$\langle T(x) - T(y), x - y \rangle \ge 0$ for all $x, y \in E$. -/
def IsMonotoneOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) : Prop :=
  ∀ x y : E, 0 ≤ ⟪T x - T y, x - y⟫_ℝ

/-- Definitional equality for `IsMonotoneOperator`. -/
theorem isMonotoneOperator_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) :
    IsMonotoneOperator T = (∀ x y : E, 0 ≤ ⟪T x - T y, x - y⟫_ℝ) :=
  rfl

/-- Characterization of `IsMonotoneOperator` by nonnegativity of
$\langle T(x) - T(y), x - y \rangle$. -/
@[simp, grind =]
theorem isMonotoneOperator_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E → E} :
    IsMonotoneOperator T ↔ ∀ x y : E, 0 ≤ ⟪T x - T y, x - y⟫_ℝ :=
  Iff.rfl

/-- Given $m \in \mathbb{R}$, a map $T : E \to E$ on a real inner product space is
*$m$-strongly monotone* if $m \|x - y\|^2 \le \langle T(x) - T(y), x - y \rangle$ for all
$x, y \in E$. -/
def IsStronglyMonotoneOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℝ) (T : E → E) : Prop :=
  ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ

/-- Definitional equality for `IsStronglyMonotoneOperator`. -/
theorem isStronglyMonotoneOperator_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℝ) (T : E → E) :
    IsStronglyMonotoneOperator m T = (∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ) :=
  rfl

/-- Characterization of `IsStronglyMonotoneOperator` by the quadratic lower bound
$m \|x - y\|^2 \le \langle T(x) - T(y), x - y \rangle$. -/
@[simp, grind =]
theorem isStronglyMonotoneOperator_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℝ} {T : E → E} :
    IsStronglyMonotoneOperator m T ↔ ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ :=
  Iff.rfl

/-- Given $\beta \in \mathbb{R}$, a map $T : E \to E$ on a real inner product space is
*$\beta$-cocoercive* (or $\beta$-inverse-strongly monotone) if
$\beta \|T(x) - T(y)\|^2 \le \langle T(x) - T(y), x - y \rangle$ for all $x, y \in E$. -/
def IsCocoercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (T : E → E) : Prop :=
  ∀ x y : E, β * ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ

/-- Definitional equality for `IsCocoercive`. -/
theorem isCocoercive_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (T : E → E) :
    IsCocoercive β T = (∀ x y : E, β * ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ) :=
  rfl

/-- Characterization of `IsCocoercive` by the inequality
$\beta \|T(x) - T(y)\|^2 \le \langle T(x) - T(y), x - y \rangle$. -/
@[simp, grind =]
theorem isCocoercive_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} {T : E → E} :
    IsCocoercive β T ↔ ∀ x y : E, β * ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ :=
  Iff.rfl

/-- A map $T : E \to E$ on a seminormed additive commutative group is *firmly nonexpansive* if
$\|T(x) - T(y)\|^2 + \|(x - T(x)) - (y - T(y))\|^2 \le \|x - y\|^2$ for all $x, y \in E$. -/
def IsFirmlyNonexpansive {E : Type*} [SeminormedAddCommGroup E]
    (T : E → E) : Prop :=
  ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2

/-- Definitional equality for `IsFirmlyNonexpansive`. -/
theorem isFirmlyNonexpansive_def {E : Type*} [SeminormedAddCommGroup E]
    (T : E → E) :
    IsFirmlyNonexpansive T =
      (∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :=
  rfl

/-- Characterization of `IsFirmlyNonexpansive` by
$\|T(x) - T(y)\|^2 + \|(x - T(x)) - (y - T(y))\|^2 \le \|x - y\|^2$. -/
@[simp, grind =]
theorem isFirmlyNonexpansive_iff {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} :
    IsFirmlyNonexpansive T ↔
      ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- Given $\alpha \in \mathbb{R}$, a map $T : E \to E$ on a real inner product space is
*$\alpha$-averaged* if $\alpha \in (0, 1)$ and there exists a $1$-Lipschitz map $N : E \to E$
such that $T(x) = (1 - \alpha) x + \alpha N(x)$ for all $x \in E$. -/
def IsAveraged {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (T : E → E) : Prop :=
  α ∈ Set.Ioo 0 1 ∧ ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 - α) • x + α • N x

/-- Definitional equality for `IsAveraged`. -/
theorem isAveraged_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (T : E → E) :
    IsAveraged α T =
      (α ∈ Set.Ioo 0 1 ∧ ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 - α) • x + α • N x) :=
  rfl

/-- Characterization of `IsAveraged` by $\alpha \in (0, 1)$ and representation as a convex
combination $(1 - \alpha) I + \alpha N$ with a $1$-Lipschitz operator $N$. -/
@[simp, grind =]
theorem isAveraged_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} {T : E → E} :
    IsAveraged α T ↔
      α ∈ Set.Ioo 0 1 ∧ ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 - α) • x + α • N x :=
  Iff.rfl

end OperatorDefs

section KrasnoselskiiMannDef

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The *Krasnoselskii–Mann iteration* generated by a map $N : F \to F$, a relaxation schedule
$\mu : \mathbb{N} \to \mathbb{R}$, and an initial point $x_0 \in F$, defined recursively by
$x_0$ at $0$ and $x_{n+1} = (1 - \mu_n) x_n + \mu_n N(x_n)$. -/
def krasnoselskiiMann (N : F → F) (μ : ℕ → ℝ) (x₀ : F) : ℕ → F
  | 0 => x₀
  | n + 1 => (1 - μ n) • krasnoselskiiMann N μ x₀ n + μ n • N (krasnoselskiiMann N μ x₀ n)

/-- Stepwise definitional equation for `krasnoselskiiMann`. -/
theorem krasnoselskiiMann_def (N : F → F) (μ : ℕ → ℝ) (x₀ : F) :
    ∀ n : ℕ,
      krasnoselskiiMann N μ x₀ n =
        match n with
        | 0 => x₀
        | m + 1 => (1 - μ m) • krasnoselskiiMann N μ x₀ m + μ m • N (krasnoselskiiMann N μ x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of the Krasnoselskii–Mann sequence at index `0`. -/
@[simp, grind =]
theorem krasnoselskiiMann_zero (N : F → F) (μ : ℕ → ℝ) (x₀ : F) :
    krasnoselskiiMann N μ x₀ 0 = x₀ :=
  rfl

/-- Recursive step of the Krasnoselskii–Mann sequence at index `n + 1`. -/
@[simp, grind =]
theorem krasnoselskiiMann_succ (N : F → F) (μ : ℕ → ℝ) (x₀ : F) (n : ℕ) :
    krasnoselskiiMann N μ x₀ (n + 1) =
      (1 - μ n) • krasnoselskiiMann N μ x₀ n + μ n • N (krasnoselskiiMann N μ x₀ n) :=
  rfl

end KrasnoselskiiMannDef

/-! ### Norm Helper -/

section NormHelper

private lemma norm_le_of_sq_le_sq {G : Type*} [SeminormedAddCommGroup G] {u v : G}
    (h : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)] at habs

end NormHelper

/-! ### Strongly Monotone and Cocoercive Operators -/

section StronglyMonotoneAndCocoercive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map $T : E \to E$ is $m$-strongly monotone if and only if the shifted operator
$x \mapsto T(x) - m x$ is a monotone operator. -/
theorem isStronglyMonotoneOperator_iff_sub_smul_id {m : ℝ} {T : E → E} :
    IsStronglyMonotoneOperator m T ↔ IsMonotoneOperator (fun x ↦ T x - m • x) := by
  simp only [isStronglyMonotoneOperator_iff, isMonotoneOperator_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : (T x - m • x) - (T y - m • y) = (T x - T y) - m • (x - y) := by
    rw [smul_sub]
    abel
  have hin : ⟪(T x - T y) - m • (x - y), x - y⟫_ℝ =
      ⟪T x - T y, x - y⟫_ℝ - m * ‖x - y‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hsub, hin, sub_nonneg]

/-- $0$-strong monotonicity coincides with monotonicity. -/
@[simp high]
theorem isStronglyMonotoneOperator_zero {T : E → E} :
    IsStronglyMonotoneOperator 0 T ↔ IsMonotoneOperator T := by
  simp [isStronglyMonotoneOperator_iff, isMonotoneOperator_iff]

/-- Every $m$-strongly monotone operator with $m \ge 0$ is a monotone operator. -/
theorem IsStronglyMonotoneOperator.isMonotoneOperator {m : ℝ} {T : E → E}
    (hT : IsStronglyMonotoneOperator m T) (hm : 0 ≤ m) : IsMonotoneOperator T :=
  fun x y ↦ (mul_nonneg hm (sq_nonneg ‖x - y‖)).trans (hT x y)

/-- Every $m$-strongly monotone operator satisfies the linear lower bound
$m \|x - y\| \le \|T(x) - T(y)\|$ for all $x, y \in E$. -/
theorem IsStronglyMonotoneOperator.mul_norm_sub_le {m : ℝ} {T : E → E}
    (hT : IsStronglyMonotoneOperator m T) (x y : E) :
    m * ‖x - y‖ ≤ ‖T x - T y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have hcs : m * ‖x - y‖ ^ 2 ≤ ‖T x - T y‖ * ‖x - y‖ :=
      (hT x y).trans (real_inner_le_norm (T x - T y) (x - y))
    exact le_of_mul_le_mul_right (by linarith [hcs]) hpos

/-- Every $m$-strongly monotone operator with $m > 0$ is injective. -/
theorem IsStronglyMonotoneOperator.injective {m : ℝ} {T : E → E}
    (hT : IsStronglyMonotoneOperator m T) (hm : 0 < m) : Function.Injective T := by
  intro x y hxy
  have h := hT.mul_norm_sub_le x y
  rw [hxy, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hm))

/-- Every $\beta$-cocoercive operator with $\beta \ge 0$ is a monotone operator. -/
theorem IsCocoercive.isMonotoneOperator {β : ℝ} {T : E → E}
    (hT : IsCocoercive β T) (hβ : 0 ≤ β) : IsMonotoneOperator T :=
  fun x y ↦ (mul_nonneg hβ (sq_nonneg ‖T x - T y‖)).trans (hT x y)

/-- If $T : E \to E$ is $\beta$-cocoercive with $\beta > 0$, then
$\|T(x) - T(y)\| \le \beta^{-1} \|x - y\|$ for all $x, y \in E$. -/
theorem IsCocoercive.norm_sub_le {β : ℝ} {T : E → E}
    (hT : IsCocoercive β T) (hβ : 0 < β) (x y : E) :
    ‖T x - T y‖ ≤ β⁻¹ * ‖x - y‖ := by
  rcases eq_or_ne (T x) (T y) with hTx | hTx
  · rw [hTx, sub_self, norm_zero]
    positivity
  · have hpos : 0 < ‖T x - T y‖ := norm_sub_pos_iff.mpr hTx
    have hcs : β * ‖T x - T y‖ ^ 2 ≤ ‖T x - T y‖ * ‖x - y‖ :=
      (hT x y).trans (real_inner_le_norm (T x - T y) (x - y))
    have hmul : β * ‖T x - T y‖ ≤ ‖x - y‖ :=
      le_of_mul_le_mul_right (by linarith [hcs]) hpos
    exact (le_inv_mul_iff₀ hβ).mpr hmul

/-- Every $\beta$-cocoercive operator with $\beta > 0$ is $\beta^{-1}$-Lipschitz. -/
theorem IsCocoercive.lipschitzWith {β : ℝ} {T : E → E}
    (hT : IsCocoercive β T) (hβ : 0 < β) : LipschitzWith (Real.toNNReal β⁻¹) T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal β⁻¹ (inv_nonneg.mpr hβ.le), dist_eq_norm, dist_eq_norm]
  exact hT.norm_sub_le hβ x y

/-- The sum of an $m_1$-strongly monotone operator and an $m_2$-strongly monotone operator is
$(m_1 + m_2)$-strongly monotone. -/
theorem IsStronglyMonotoneOperator.add {m₁ m₂ : ℝ} {T S : E → E}
    (hT : IsStronglyMonotoneOperator m₁ T) (hS : IsStronglyMonotoneOperator m₂ S) :
    IsStronglyMonotoneOperator (m₁ + m₂) (T + S) := by
  intro x y
  have hsub : (T + S) x - (T + S) y = (T x - T y) + (S x - S y) := by
    simp only [Pi.add_apply]
    abel
  rw [hsub, inner_add_left, add_mul]
  exact add_le_add (hT x y) (hS x y)

/-- Scaling an $m$-strongly monotone operator by $c \ge 0$ yields a $(c m)$-strongly monotone
operator. -/
theorem IsStronglyMonotoneOperator.smul {c m : ℝ} {T : E → E}
    (hT : IsStronglyMonotoneOperator m T) (hc : 0 ≤ c) :
    IsStronglyMonotoneOperator (c * m) (c • T) := by
  intro x y
  have hsub : (c • T) x - (c • T) y = c • (T x - T y) := by
    simp only [Pi.smul_apply, smul_sub]
  rw [hsub, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT x y) hc

/-- Monotone operators are closed under pointwise addition. -/
theorem IsMonotoneOperator.add {T S : E → E}
    (hT : IsMonotoneOperator T) (hS : IsMonotoneOperator S) :
    IsMonotoneOperator (T + S) := by
  rw [← isStronglyMonotoneOperator_zero] at hT hS ⊢
  simpa using hT.add hS

/-- Monotone operators are closed under nonnegative scalar multiplication. -/
theorem IsMonotoneOperator.smul {c : ℝ} {T : E → E}
    (hT : IsMonotoneOperator T) (hc : 0 ≤ c) :
    IsMonotoneOperator (c • T) := by
  rw [← isStronglyMonotoneOperator_zero] at hT ⊢
  simpa using hT.smul hc

end StronglyMonotoneAndCocoercive

/-! ### Four-Way Characterization of Firmly Nonexpansive Operators -/

section FirmlyNonexpansiveEquivalences

/-- The complement $I - T$ is firmly nonexpansive if and only if $T$ is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_sub_id_iff {E : Type*} [SeminormedAddCommGroup E] {T : E → E} :
    IsFirmlyNonexpansive (fun x ↦ x - T x) ↔ IsFirmlyNonexpansive T := by
  simp only [isFirmlyNonexpansive_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [sub_sub_cancel x (T x), sub_sub_cancel y (T y), add_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator $T : E \to E$ is firmly nonexpansive if and only if $T$ is $1$-cocoercive. -/
theorem isFirmlyNonexpansive_iff_isCocoercive_one {T : E → E} :
    IsFirmlyNonexpansive T ↔ IsCocoercive 1 T := by
  simp only [isFirmlyNonexpansive_iff, isCocoercive_iff, one_mul]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by abel
  have hexp : ‖(x - y) - (T x - T y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪T x - T y, x - y⟫_ℝ + ‖T x - T y‖ ^ 2 := by
    rw [norm_sub_sq_real (x - y) (T x - T y), real_inner_comm]
  rw [hsub, hexp]
  constructor <;> intro h <;> linarith

/-- An operator $T : E \to E$ is firmly nonexpansive if and only if the reflected operator
$2T - I$ is $1$-Lipschitz. -/
theorem isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id {T : E → E} :
    IsFirmlyNonexpansive T ↔ LipschitzWith 1 (fun x ↦ (2 : ℝ) • T x - x) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff, lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : ((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y) = (2 : ℝ) • (T x - T y) - (x - y) := by
    rw [smul_sub]
    abel
  have hexp : ‖(2 : ℝ) • (T x - T y) - (x - y)‖ ^ 2 =
      4 * ‖T x - T y‖ ^ 2 - 4 * ⟪T x - T y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real ((2 : ℝ) • (T x - T y)) (x - y), norm_smul, Real.norm_ofNat,
      real_inner_smul_left]
    ring
  have hsq_iff : ‖(2 : ℝ) • (T x - T y) - (x - y)‖ ≤ ‖x - y‖ ↔
      ‖(2 : ℝ) • (T x - T y) - (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, norm_le_of_sq_le_sq⟩
  rw [hsub, hsq_iff, hexp]
  constructor <;> intro h <;> linarith

/-- **Four-way characterization of firmly nonexpansive operators**: for $T : E \to E$ on a real
inner product space, firm nonexpansiveness of $T$, $1$-cocoercivity of $T$, firm nonexpansiveness
of $I - T$, and $1$-Lipschitz continuity of $2T - I$ are equivalent. -/
theorem isFirmlyNonexpansive_tfae (T : E → E) :
    List.TFAE [
      IsFirmlyNonexpansive T,
      IsCocoercive 1 T,
      IsFirmlyNonexpansive (fun x ↦ x - T x),
      LipschitzWith 1 (fun x ↦ (2 : ℝ) • T x - x)] := by
  refine List.tfae_of_forall (b := IsFirmlyNonexpansive T) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isFirmlyNonexpansive_iff_isCocoercive_one.symm
  · exact isFirmlyNonexpansive_sub_id_iff
  · exact isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.symm

/-- An operator $T : E \to E$ is firmly nonexpansive if and only if $T$ is $(1/2)$-averaged. -/
theorem isFirmlyNonexpansive_iff_isAveraged_one_half {T : E → E} :
    IsFirmlyNonexpansive T ↔ IsAveraged (1 / 2 : ℝ) T := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id, isAveraged_iff]
  constructor
  · intro hL
    refine ⟨by norm_num, fun x ↦ (2 : ℝ) • T x - x, hL, fun x ↦ ?_⟩
    symm
    calc (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • ((2 : ℝ) • T x - x)
        = (1 / 2 : ℝ) • x + ((1 / 2 : ℝ) * 2) • T x - (1 / 2 : ℝ) • x := by
            rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_sub, smul_smul, add_sub_assoc]
      _ = T x := by
            rw [add_sub_cancel_left]
            norm_num
  · rintro ⟨-, N, hN, hT⟩
    have heq : (fun x ↦ (2 : ℝ) • T x - x) = N := by
      ext x
      calc (2 : ℝ) • T x - x = (2 : ℝ) • ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • N x) - x := by
            rw [hT x]
        _ = ((2 : ℝ) * (1 - (1 / 2 : ℝ)) - 1) • x + ((2 : ℝ) * (1 / 2 : ℝ)) • N x := by
            rw [smul_add, smul_smul, smul_smul, sub_smul, one_smul]
            abel
        _ = N x := by norm_num
    rwa [heq]

/-- Every firmly nonexpansive operator is $1$-Lipschitz. -/
theorem IsFirmlyNonexpansive.lipschitzWith_one {T : E → E} (hT : IsFirmlyNonexpansive T) :
    LipschitzWith 1 T := by
  have hc : IsCocoercive 1 T := isFirmlyNonexpansive_iff_isCocoercive_one.mp hT
  simpa using IsCocoercive.lipschitzWith hc zero_lt_one

/-- Every firmly nonexpansive operator is a monotone operator. -/
theorem IsFirmlyNonexpansive.isMonotoneOperator {T : E → E} (hT : IsFirmlyNonexpansive T) :
    IsMonotoneOperator T :=
  (isFirmlyNonexpansive_iff_isCocoercive_one.mp hT).isMonotoneOperator zero_le_one

end FirmlyNonexpansiveEquivalences

/-! ### Monotone Operator Resolvents -/

section MonotoneResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If $A : E \to E$ is a monotone operator, $\gamma > 0$, and $J : E \to E$ satisfies the
resolvent identity $x = J(x) + \gamma A(J(x))$ for all $x \in E$, then $J$ is firmly
nonexpansive. -/
theorem IsMonotoneOperator.isFirmlyNonexpansive_of_resolvent {A J : E → E} {γ : ℝ}
    (hA : IsMonotoneOperator A) (hγ : 0 < γ) (hJ : ∀ x : E, x = J x + γ • A (J x)) :
    IsFirmlyNonexpansive J := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y
  have hsub : (x - J x) - (y - J y) = γ • (A (J x) - A (J y)) := by
    have hx : x - J x = γ • A (J x) := (eq_sub_iff_add_eq'.mpr (hJ x).symm).symm
    have hy : y - J y = γ • A (J y) := (eq_sub_iff_add_eq'.mpr (hJ y).symm).symm
    rw [hx, hy, smul_sub]
  have hnonneg : 0 ≤ ⟪(x - J x) - (y - J y), J x - J y⟫_ℝ := by
    rw [hsub, real_inner_smul_left]
    exact mul_nonneg hγ.le (hA (J x) (J y))
  have hexp : ⟪(x - J x) - (y - J y), J x - J y⟫_ℝ =
      ⟪J x - J y, x - y⟫_ℝ - ‖J x - J y‖ ^ 2 := by
    have hlin : (x - J x) - (y - J y) = (x - y) - (J x - J y) := by abel
    rw [hlin, inner_sub_left, real_inner_comm (x - y) (J x - J y), real_inner_self_eq_norm_sq]
  linarith

/-- If $A : E \to E$ is a monotone operator, $\gamma > 0$, and $J : E \to E$ satisfies
$x = J(x) + \gamma A(J(x))$ for all $x \in E$, then $J(x) = x$ if and only if $A(x) = 0$. -/
theorem IsMonotoneOperator.isFixedPt_iff_eq_zero_of_resolvent {A J : E → E} {γ : ℝ}
    (hA : IsMonotoneOperator A) (hγ : 0 < γ) (hJ : ∀ x : E, x = J x + γ • A (J x)) (x : E) :
    Function.IsFixedPt J x ↔ A x = 0 := by
  constructor
  · intro hx
    have hsmul : γ • A x = 0 := by
      have h := congrArg (fun z ↦ z - x) (hJ x)
      rw [hx.eq, sub_self, add_sub_cancel_left] at h
      exact h.symm
    exact (smul_eq_zero.mp hsmul).resolve_left hγ.ne'
  · intro hx
    change J x = x
    have hdiff : J x - x = -(γ • (A (J x) - A x)) := by
      calc J x - x = J x - (J x + γ • A (J x)) := by rw [← hJ x]
        _ = -(γ • A (J x)) := by abel
        _ = -(γ • (A (J x) - A x)) := by rw [hx, sub_zero]
    have hsq : ‖J x - x‖ ^ 2 ≤ 0 := by
      calc ‖J x - x‖ ^ 2 = ⟪J x - x, J x - x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪-(γ • (A (J x) - A x)), J x - x⟫_ℝ := by rw [← hdiff]
        _ = -(γ * ⟪A (J x) - A x, J x - x⟫_ℝ) := by rw [inner_neg_left, real_inner_smul_left]
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hγ.le (hA (J x) x))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (J x - x)]))

/-- If $A : E \to E$ is a monotone operator, $\gamma > 0$, and $J : E \to E$ satisfies
$x = J(x) + \gamma A(J(x))$ for all $x \in E$, then the fixed-point set of $J$ coincides with the
zero set of $A$. -/
theorem IsMonotoneOperator.fixedPoints_eq_ker_of_resolvent {A J : E → E} {γ : ℝ}
    (hA : IsMonotoneOperator A) (hγ : 0 < γ) (hJ : ∀ x : E, x = J x + γ • A (J x)) :
    Function.fixedPoints J = {x : E | A x = 0} :=
  Set.ext (hA.isFixedPt_iff_eq_zero_of_resolvent hγ hJ)

end MonotoneResolvent

/-! ### Browder's Demiclosedness Principle -/

section BrowderDemiclosedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Browder's demiclosedness principle**: if $S : E \to E$ is $1$-Lipschitz on a real inner
product space $E$, $x_n$ converges weakly to $x^* \in E$, and the residual sequence
$x_n - S(x_n)$ converges in norm to $y \in E$, then $x^* - S(x^*) = y$. -/
theorem browder_demiclosed {S : E → E} (hS : LipschitzWith 1 S)
    {x : ℕ → E} {x_star y : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x_star)))
    (hy : Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 y)) :
    x_star - S x_star = y := by
  let S' : E → E := fun u ↦ S u + y
  have hS' : ∀ u v : E, ‖S' u - S' v‖ ≤ ‖u - v‖ := by
    intro u v
    have hsub : S' u - S' v = S u - S v := by
      dsimp only [S']
      abel
    rw [hsub, ← dist_eq_norm, ← dist_eq_norm]
    simpa using hS.dist_le_mul u v
  let r : ℕ → E := fun n ↦ x n - S' (x n)
  have hr : Tendsto (fun n ↦ ‖r n‖) atTop (𝓝 0) := by
    have hr_sub : ∀ n, r n = (x n - S (x n)) - y := fun n ↦ by
      dsimp only [r, S']
      abel
    simp_rw [hr_sub]
    simpa using (hy.sub (tendsto_const_nhds (x := y))).norm
  have hstep : ∀ n : ℕ,
      ‖x_star - S' x_star‖ ^ 2 ≤
        ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - x_star‖ -
          2 * ⟪x n - x_star, x_star - S' x_star⟫_ℝ := by
    intro n
    have h1 : x n - S' x_star = r n + (S' (x n) - S' x_star) := by
      dsimp only [r]
      abel
    have hupper : ‖x n - S' x_star‖ ^ 2 ≤
        ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - x_star‖ + ‖x n - x_star‖ ^ 2 := by
      rw [h1, norm_add_sq_real]
      have hcs : ⟪r n, S' (x n) - S' x_star⟫_ℝ ≤ ‖r n‖ * ‖x n - x_star‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hS' (x n) x_star) (norm_nonneg _))
      have hnsq : ‖S' (x n) - S' x_star‖ ^ 2 ≤ ‖x n - x_star‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hS' (x n) x_star) 2
      linarith
    have h2 : x n - S' x_star = (x n - x_star) + (x_star - S' x_star) := by abel
    have hlower : ‖x n - S' x_star‖ ^ 2 =
        ‖x n - x_star‖ ^ 2 + 2 * ⟪x n - x_star, x_star - S' x_star⟫_ℝ +
          ‖x_star - S' x_star‖ ^ 2 := by
      rw [h2, norm_add_sq_real]
    linarith
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  let M : ℝ := max 0 C + ‖x_star‖
  have hbound : ∀ n : ℕ, ‖x n - x_star‖ ≤ M := fun n ↦ by
    calc ‖x n - x_star‖ ≤ ‖x n‖ + ‖x_star‖ := norm_sub_le (x n) x_star
      _ ≤ C + ‖x_star‖ := add_le_add_left (hC (x n) (Set.mem_range_self n)) _
      _ ≤ M := add_le_add_left (le_max_right 0 C) _
  have hinner : Tendsto (fun n ↦ ⟪x n - x_star, x_star - S' x_star⟫_ℝ) atTop (𝓝 0) := by
    let f : StrongDual ℝ E := innerSL ℝ (x_star - S' x_star)
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) f
    have hsub : Tendsto (fun n ↦ f (x n) - f x_star) atTop (𝓝 0) := by
      simpa using hf.sub (tendsto_const_nhds (x := f x_star))
    refine hsub.congr fun n ↦ ?_
    change ⟪x_star - S' x_star, x n⟫_ℝ - ⟪x_star - S' x_star, x_star⟫_ℝ =
      ⟪x n - x_star, x_star - S' x_star⟫_ℝ
    rw [← inner_sub_right, real_inner_comm]
  have hprod : Tendsto (fun n ↦ 2 * ‖r n‖ * ‖x n - x_star‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun n ↦ 2 * ‖r n‖ * M) (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (hbound n) (by positivity))
      (by simpa using (hr.const_mul 2).mul_const M)
  have hrhs : Tendsto
      (fun n ↦ ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - x_star‖ -
        2 * ⟪x n - x_star, x_star - S' x_star⟫_ℝ)
      atTop (𝓝 0) := by
    simpa using ((hr.pow 2).add hprod).sub (hinner.const_mul 2)
  have hsq_le : ‖x_star - S' x_star‖ ^ 2 ≤ 0 :=
    ge_of_tendsto hrhs (Eventually.of_forall hstep)
  have hzero : x_star - S' x_star = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x_star - S' x_star)])
  dsimp only [S'] at hzero
  exact eq_of_sub_eq_zero (by rw [← sub_sub] at hzero; exact hzero)

/-- Fixed-point specialization of Browder's demiclosedness principle: if $S : E \to E$ is
$1$-Lipschitz, $x_n$ converges weakly to $x^* \in E$, and $\|x_n - S(x_n)\| \to 0$, then $x^*$ is
a fixed point of $S$. -/
theorem isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero {S : E → E}
    (hS : LipschitzWith 1 S) {x : ℕ → E} {x_star : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x_star)))
    (hy : Tendsto (fun n ↦ ‖x n - S (x n)‖) atTop (𝓝 0)) :
    Function.IsFixedPt S x_star := by
  have hy0 : Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hy
  exact (sub_eq_zero.mp (browder_demiclosed hS hx hy0)).symm

end BrowderDemiclosedness

/-! ### Averaged Contraction Identity and Krasnoselskii–Mann Asymptotic Regularity -/

section AveragedAndKrasnoselskiiMann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Affine norm-square identity**: for all $\alpha \in \mathbb{R}$ and $u, v \in E$,
$\|(1 - \alpha) u + \alpha v\|^2 = (1 - \alpha) \|u\|^2 + \alpha \|v\|^2 - \alpha(1 - \alpha)
\|u - v\|^2$. -/
theorem norm_one_sub_smul_add_smul_sq (α : ℝ) (u v : E) :
    ‖(1 - α) • u + α • v‖ ^ 2 =
      (1 - α) * ‖u‖ ^ 2 + α * ‖v‖ ^ 2 - α * (1 - α) * ‖u - v‖ ^ 2 := by
  have hlin : (1 - α) • u + α • v = u + α • (v - u) := by
    rw [sub_smul, smul_sub, one_smul]
    abel
  rw [hlin, norm_add_sq_real u (α • (v - u)), real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_sub_rev v u]
  have huv : 2 * ⟪u, v - u⟫_ℝ = ‖v‖ ^ 2 - ‖u‖ ^ 2 - ‖u - v‖ ^ 2 := by
    have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
    have h2 : ⟪u, v - u⟫_ℝ = ⟪u, v⟫_ℝ - ‖u‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  calc ‖u‖ ^ 2 + 2 * (α * ⟪u, v - u⟫_ℝ) + α ^ 2 * ‖u - v‖ ^ 2
      = ‖u‖ ^ 2 + α * (2 * ⟪u, v - u⟫_ℝ) + α ^ 2 * ‖u - v‖ ^ 2 := by ring
    _ = ‖u‖ ^ 2 + α * (‖v‖ ^ 2 - ‖u‖ ^ 2 - ‖u - v‖ ^ 2) + α ^ 2 * ‖u - v‖ ^ 2 := by rw [huv]
    _ = (1 - α) * ‖u‖ ^ 2 + α * ‖v‖ ^ 2 - α * (1 - α) * ‖u - v‖ ^ 2 := by ring

/-- Quantitative contraction inequality for $\alpha$-averaged operators: if $T : E \to E$ is
$\alpha$-averaged, then
$\|T(x) - T(y)\|^2 + \frac{1 - \alpha}{\alpha} \|(x - T(x)) - (y - T(y))\|^2 \le \|x - y\|^2$
for all $x, y \in E$. -/
theorem IsAveraged.norm_sub_sq_add_div_le {α : ℝ} {T : E → E} (hT : IsAveraged α T) (x y : E) :
    ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  obtain ⟨⟨hα0, hα1⟩, N, hN, hTN⟩ := isAveraged_iff.mp hT
  have hsubT : T x - T y = (1 - α) • (x - y) + α • (N x - N y) := by
    rw [hTN x, hTN y, smul_sub, smul_sub]
    abel
  have hsubI : (x - T x) - (y - T y) = α • ((x - N x) - (y - N y)) := by
    rw [hTN x, hTN y, sub_smul, sub_smul, one_smul, one_smul, smul_sub, smul_sub, smul_sub]
    abel
  have hdiff : (x - y) - (N x - N y) = (x - N x) - (y - N y) := by abel
  have hN_le : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hd : ‖N x - N y‖ ≤ ‖x - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      simpa using hN.dist_le_mul x y
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hIsq : (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 =
      α * (1 - α) * ‖(x - N x) - (y - N y)‖ ^ 2 := by
    rw [hsubI, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hα0.ne']
  rw [hsubT, norm_one_sub_smul_add_smul_sq, hdiff, hIsq]
  nlinarith

/-- Every $\alpha$-averaged operator is $1$-Lipschitz. -/
theorem IsAveraged.lipschitzWith_one {α : ℝ} {T : E → E} (hT : IsAveraged α T) :
    LipschitzWith 1 T := by
  have hα := hT.1
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h := hT.norm_sub_sq_add_div_le x y
  have hnonneg : 0 ≤ (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hα.2.le) hα.1.le) (sq_nonneg _)
  exact norm_le_of_sq_le_sq (by linarith)

/-- Residual norms $\|x_n - N(x_n)\|$ along a Krasnoselskii–Mann sequence of a $1$-Lipschitz map
$N$ with relaxation parameters $\mu_n \in [0, 1]$ form an antitone sequence. -/
theorem antitone_norm_sub_krasnoselskiiMann {N : E → E} (hN : LipschitzWith 1 N)
    {μ : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μ n) (hμ1 : ∀ n, μ n ≤ 1) (x₀ : E) :
    Antitone (fun n ↦ ‖krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n)‖) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  set xn := krasnoselskiiMann N μ x₀ n
  set xn1 := krasnoselskiiMann N μ x₀ (n + 1)
  have hstep1 : xn1 - xn = -(μ n • (xn - N xn)) := by
    calc xn1 - xn = ((1 - μ n) • xn + μ n • N xn) - xn := rfl
      _ = xn - μ n • xn + μ n • N xn - xn := by rw [sub_smul, one_smul]
      _ = -(μ n • xn - μ n • N xn) := by abel
      _ = -(μ n • (xn - N xn)) := by rw [smul_sub]
  have hstep2 : xn1 - N xn = (1 - μ n) • (xn - N xn) := by
    calc xn1 - N xn = ((1 - μ n) • xn + μ n • N xn) - N xn := rfl
      _ = (1 - μ n) • xn - (1 - μ n) • N xn := by
          rw [sub_smul, one_smul, sub_smul, one_smul]
          abel
      _ = (1 - μ n) • (xn - N xn) := (smul_sub (1 - μ n) xn (N xn)).symm
  have hN_lip : ‖N xn - N xn1‖ ≤ ‖xn - xn1‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa using hN.dist_le_mul xn xn1
  calc ‖xn1 - N xn1‖ = ‖(xn1 - N xn) + (N xn - N xn1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖xn1 - N xn‖ + ‖N xn - N xn1‖ := norm_add_le _ _
    _ ≤ ‖(1 - μ n) • (xn - N xn)‖ + ‖xn - xn1‖ := by
        rw [← hstep2]
        exact add_le_add_right hN_lip _
    _ = (1 - μ n) * ‖xn - N xn‖ + μ n * ‖xn - N xn‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hμ1 n)),
          norm_sub_rev xn xn1, hstep1, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hμ0 n)]
    _ = ‖xn - N xn‖ := by ring

/-- One-step squared-distance inequality toward any fixed point $z \in \mathrm{Fix}(N)$ along a
Krasnoselskii–Mann sequence with $\mu_n \ge 0$. -/
theorem norm_krasnoselskiiMann_succ_sub_sq_le {N : E → E} (hN : LipschitzWith 1 N)
    {μ : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μ n) (x₀ : E) {z : E} (hz : Function.IsFixedPt N z) (n : ℕ) :
    ‖krasnoselskiiMann N μ x₀ (n + 1) - z‖ ^ 2 ≤
      ‖krasnoselskiiMann N μ x₀ n - z‖ ^ 2 -
        μ n * (1 - μ n) * ‖krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n)‖ ^ 2 := by
  set xn := krasnoselskiiMann N μ x₀ n
  have hsub : krasnoselskiiMann N μ x₀ (n + 1) - z =
      (1 - μ n) • (xn - z) + μ n • (N xn - z) := by
    simp only [xn, krasnoselskiiMann_succ, smul_sub, sub_smul, one_smul]
    abel
  have hdiff : (xn - z) - (N xn - z) = xn - N xn := by abel
  have hN_le : ‖N xn - z‖ ^ 2 ≤ ‖xn - z‖ ^ 2 := by
    have hd : ‖N xn - N z‖ ≤ ‖xn - z‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      simpa using hN.dist_le_mul xn z
    rw [hz.eq] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff]
  have hmul : μ n * ‖N xn - z‖ ^ 2 ≤ μ n * ‖xn - z‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hN_le (hμ0 n)
  linarith

/-- Anchor-wise distance non-expansion (Fejér monotonicity step) toward any fixed point
$z \in \mathrm{Fix}(N)$ along a Krasnoselskii–Mann sequence with $\mu_n \in [0, 1]$. -/
theorem dist_krasnoselskiiMann_succ_le {N : E → E} (hN : LipschitzWith 1 N)
    {μ : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μ n) (hμ1 : ∀ n, μ n ≤ 1) (x₀ : E)
    {z : E} (hz : Function.IsFixedPt N z) (n : ℕ) :
    dist (krasnoselskiiMann N μ x₀ (n + 1)) z ≤ dist (krasnoselskiiMann N μ x₀ n) z := by
  rw [dist_eq_norm, dist_eq_norm]
  have h := norm_krasnoselskiiMann_succ_sub_sq_le hN hμ0 x₀ hz n
  have hnonneg : 0 ≤ μ n * (1 - μ n) *
      ‖krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hμ0 n) (sub_nonneg.mpr (hμ1 n))) (sq_nonneg _)
  exact norm_le_of_sq_le_sq (by linarith)

/-- Every Krasnoselskii–Mann sequence of a $1$-Lipschitz map $N$ on a real inner product space
with relaxation weights $\mu_n \in [0, 1]$ is Fejér monotone with respect to $\mathrm{Fix}(N)$. -/
theorem isFejerMonotone_fixedPoints_krasnoselskiiMann {N : E → E} (hN : LipschitzWith 1 N)
    {μ : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μ n) (hμ1 : ∀ n, μ n ≤ 1) (x₀ : E) :
    Metric.IsFejerMonotone (Function.fixedPoints N) (krasnoselskiiMann N μ x₀) :=
  Metric.isFejerMonotone_iff.mpr fun _ hz n ↦
    dist_krasnoselskiiMann_succ_le hN hμ0 hμ1 x₀ hz n

/-- Summability of the weighted squared residuals
$\sum_{n=0}^\infty \mu_n (1 - \mu_n) \|x_n - N(x_n)\|^2$ along a Krasnoselskii–Mann sequence
whenever $\mathrm{Fix}(N)$ is nonempty and $\mu_n \in [0, 1]$. -/
theorem summable_mul_norm_sub_krasnoselskiiMann_sq {N : E → E} (hN : LipschitzWith 1 N)
    {μ : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μ n) (hμ1 : ∀ n, μ n ≤ 1) (x₀ : E)
    (hfix : (Function.fixedPoints N).Nonempty) :
    Summable (fun n ↦ μ n * (1 - μ n) *
      ‖krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n)‖ ^ 2) := by
  obtain ⟨z, hz⟩ := hfix
  refine summable_of_sum_range_le (fun n ↦ ?_) (c := ‖x₀ - z‖ ^ 2) (fun K ↦ ?_)
  · exact mul_nonneg (mul_nonneg (hμ0 n) (sub_nonneg.mpr (hμ1 n))) (sq_nonneg _)
  · have hstep : ∀ n : ℕ,
        μ n * (1 - μ n) * ‖krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n)‖ ^ 2 ≤
          ‖krasnoselskiiMann N μ x₀ n - z‖ ^ 2 - ‖krasnoselskiiMann N μ x₀ (n + 1) - z‖ ^ 2 :=
      fun n ↦ by linarith [norm_krasnoselskiiMann_succ_sub_sq_le hN hμ0 x₀ hz n]
    calc ∑ n ∈ Finset.range K,
          μ n * (1 - μ n) * ‖krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n)‖ ^ 2
        ≤ ∑ n ∈ Finset.range K,
            (‖krasnoselskiiMann N μ x₀ n - z‖ ^ 2 -
              ‖krasnoselskiiMann N μ x₀ (n + 1) - z‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ = ‖krasnoselskiiMann N μ x₀ 0 - z‖ ^ 2 - ‖krasnoselskiiMann N μ x₀ K - z‖ ^ 2 :=
          Finset.sum_range_sub' (fun n ↦ ‖krasnoselskiiMann N μ x₀ n - z‖ ^ 2) K
      _ ≤ ‖x₀ - z‖ ^ 2 := by
          rw [krasnoselskiiMann_zero]
          linarith [sq_nonneg ‖krasnoselskiiMann N μ x₀ K - z‖]

/-- **Groetsch's asymptotic regularity theorem** (norm form): if $N : E \to E$ is $1$-Lipschitz
with $\mathrm{Fix}(N) \ne \emptyset$ and $\mu_n \in [0, 1]$ satisfies
$\sum_{n=0}^\infty \mu_n (1 - \mu_n) = \infty$, then $\lim_{n \to \infty} \|x_n - N(x_n)\| = 0$
along the Krasnoselskii–Mann sequence. -/
theorem tendsto_norm_sub_krasnoselskiiMann_zero {N : E → E} (hN : LipschitzWith 1 N)
    {μ : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μ n) (hμ1 : ∀ n, μ n ≤ 1)
    (hdiv : ¬ Summable (fun n ↦ μ n * (1 - μ n))) (x₀ : E)
    (hfix : (Function.fixedPoints N).Nonempty) :
    Tendsto (fun n ↦ ‖krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n)‖)
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun n ↦ ‖krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n)‖
  have hanti : Antitone r := antitone_norm_sub_krasnoselskiiMann hN hμ0 hμ1 x₀
  have hbdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have htend : Tendsto r atTop (𝓝 (⨅ n, r n)) := tendsto_atTop_ciInf hanti hbdd
  have hinf_nonneg : 0 ≤ ⨅ n, r n := le_ciInf fun n ↦ norm_nonneg _
  have hle_r : ∀ n, (⨅ k, r k) ≤ r n := fun n ↦ ciInf_le hbdd n
  have hinf_eq : (⨅ n, r n) = 0 := by
    by_contra hne
    have hpos : 0 < ⨅ n, r n := lt_of_le_of_ne hinf_nonneg (Ne.symm hne)
    have hsum := summable_mul_norm_sub_krasnoselskiiMann_sq hN hμ0 hμ1 x₀ hfix
    have hcomp : Summable (fun n ↦ μ n * (1 - μ n) * (⨅ k, r k) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum
      · exact mul_nonneg (mul_nonneg (hμ0 n) (sub_nonneg.mpr (hμ1 n))) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinf_nonneg (hle_r n) 2)
          (mul_nonneg (hμ0 n) (sub_nonneg.mpr (hμ1 n)))
    have hμ_sum : Summable (fun n ↦ μ n * (1 - μ n)) := by
      have hmul := hcomp.mul_right ((⨅ k, r k) ^ 2)⁻¹
      refine hmul.congr fun n ↦ ?_
      field_simp [hpos.ne']
    exact hdiv hμ_sum
  rwa [hinf_eq] at htend

/-- **Groetsch's asymptotic regularity theorem** (vector residual form): under the hypotheses of
`tendsto_norm_sub_krasnoselskiiMann_zero`, the residual sequence $x_n - N(x_n)$ converges to $0$
in $E$. -/
theorem tendsto_sub_krasnoselskiiMann_zero {N : E → E} (hN : LipschitzWith 1 N)
    {μ : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μ n) (hμ1 : ∀ n, μ n ≤ 1)
    (hdiv : ¬ Summable (fun n ↦ μ n * (1 - μ n))) (x₀ : E)
    (hfix : (Function.fixedPoints N).Nonempty) :
    Tendsto (fun n ↦ krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n))
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_norm_sub_krasnoselskiiMann_zero hN hμ0 hμ1 hdiv x₀ hfix)

end AveragedAndKrasnoselskiiMann

/-! ### Nontrivial Separation Witnesses -/

section SeparationWitnesses

/-- The half-identity map $x \mapsto \frac{1}{2} x$ is firmly nonexpansive on any real inner
product space. -/
theorem isFirmlyNonexpansive_half_smul_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsFirmlyNonexpansive (fun x : E ↦ (1 / 2 : ℝ) • x) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
  have hzero : (fun x : E ↦ (2 : ℝ) • ((1 / 2 : ℝ) • x) - x) = fun _ ↦ 0 := by
    ext x
    rw [smul_smul]
    norm_num
  rw [hzero]
  exact LipschitzWith.const' 0

/-- The negation map $x \mapsto -x$ is $1$-Lipschitz on any seminormed additive commutative
group. -/
theorem lipschitzWith_one_neg_id {E : Type*} [SeminormedAddCommGroup E] :
    LipschitzWith 1 (fun x : E ↦ -x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← norm_neg (-x - -y)]
  have hneg : -(-x - -y) = x - y := by abel
  rw [hneg]

/-- On any nontrivial real inner product space, the reflection $x \mapsto -x$ is not firmly
nonexpansive. -/
theorem not_isFirmlyNonexpansive_neg_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ IsFirmlyNonexpansive (fun x : E ↦ -x) := by
  rw [isFirmlyNonexpansive_iff]
  push Not
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, 0, ?_⟩
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have htwo : v - -v = (2 : ℝ) • v := by
    rw [sub_neg_eq_add, ← two_smul ℝ v]
  simp only [neg_zero, sub_zero, norm_neg, htwo, norm_smul, Real.norm_ofNat]
  linarith

/-- Every nontrivial real inner product space admits a firmly nonexpansive operator distinct from
both the zero map and the identity map. -/
theorem exists_nontrivial_isFirmlyNonexpansive (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ T : E → E, IsFirmlyNonexpansive T ∧ T ≠ 0 ∧ T ≠ id := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ (1 / 2 : ℝ) • x, isFirmlyNonexpansive_half_smul_id, ?_, ?_⟩
  · intro h0
    have hv0 : (1 / 2 : ℝ) • v = 0 := congrFun h0 v
    exact hv ((smul_eq_zero.mp hv0).resolve_left (by norm_num))
  · intro hid
    have hvid : (1 / 2 : ℝ) • v = v := congrFun hid v
    have hv0 : ((1 / 2 : ℝ) - 1) • v = 0 := by
      rw [sub_smul, one_smul, hvid, sub_self]
    exact hv ((smul_eq_zero.mp hv0).resolve_left (by norm_num))

/-- Every nontrivial real inner product space admits a $1$-Lipschitz operator that is not firmly
nonexpansive. -/
theorem exists_nontrivial_lipschitzWith_one_and_not_isFirmlyNonexpansive (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ T : E → E, LipschitzWith 1 T ∧ ¬ IsFirmlyNonexpansive T :=
  ⟨fun x ↦ -x, lipschitzWith_one_neg_id, not_isFirmlyNonexpansive_neg_id⟩

end SeparationWitnesses
