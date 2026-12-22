module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Quasi-Nonexpansive Operators, Strongly Quasi-Nonexpansive Iterations, and Causal Systems

This module extends the firmly nonexpansive, averaged, and Fejér-monotone framework of
`PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive` and
`PaperLib.Analysis.FormalizedPaper.FejerMonotone` with three reusable building blocks for
monotone-operator splitting methods:

1. **Quasi-nonexpansive, $\alpha$-strongly quasi-nonexpansive, and weakly demiclosed operators**:
   `MonotoneOperator.IsQuasiNonexpansive`, `MonotoneOperator.IsStronglyQuasiNonexpansive`, and
   `MonotoneOperator.IsWeaklyDemiclosedAtZero`, together with implication bridges from
   $1$-Lipschitz, firmly nonexpansive, and $\alpha$-averaged operators as well as Browder's
   demiclosedness principle.
2. **Krasnosel'skii–Mann iteration for strongly quasi-nonexpansive operators**:
   the one-step squared-norm descent inequality with relaxation range $[0, 1 + \alpha]$, Fejér
   monotonicity toward $\mathrm{Fix}(T)$, summability and quantitative `tsum` upper bounds for
   weighted squared residuals, asymptotic regularity ($z_k - T(z_k) \to 0$ and
   $z_{k+1} - z_k \to 0$) and ergodic $O(1 / \sqrt{k})$ residual convergence rate under uniform,
   closed-subinterval, or positive-`liminf` relaxation bounds, and weak convergence to a unique
   fixed point via Opial's principle.
3. **Causal (strictly lower-triangular) systems and recursive evaluation**:
   `MonotoneOperator.IsStrictlyLowerTriangular`, well-founded strong recursion
   `MonotoneOperator.causalEval`, and coordinatewise fixed-point evaluation
   `MonotoneOperator.causalFixedPt` for implicit lower-triangular resolvent sweeps.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `MonotoneOperator`:

- `IsQuasiNonexpansive`, `isQuasiNonexpansive_def`, `isQuasiNonexpansive_iff`,
  `IsQuasiNonexpansive.dist_le`, `isQuasiNonexpansive_id`,
  `LipschitzWith.isQuasiNonexpansive`, `IsFirmlyNonexpansive.isQuasiNonexpansive`
- `IsStronglyQuasiNonexpansive`, `isStronglyQuasiNonexpansive_def`,
  `isStronglyQuasiNonexpansive_iff`, `isStronglyQuasiNonexpansive_zero_iff`,
  `IsStronglyQuasiNonexpansive.mono`, `IsStronglyQuasiNonexpansive.isQuasiNonexpansive`,
  `IsFirmlyNonexpansive.isStronglyQuasiNonexpansive_one`,
  `IsAveraged.isStronglyQuasiNonexpansive`
- `IsWeaklyDemiclosedAtZero`, `isWeaklyDemiclosedAtZero_def`,
  `isWeaklyDemiclosedAtZero_iff`, `LipschitzWith.isWeaklyDemiclosedAtZero`,
  `isWeaklyDemiclosedAtZero_id`, `IsFirmlyNonexpansive.isWeaklyDemiclosedAtZero`,
  `IsAveraged.isWeaklyDemiclosedAtZero`
- `norm_krasnoselskiiMann_succ_sub_sq_le_of_isStronglyQuasiNonexpansive`,
  `isFejerMonotone_krasnoselskiiMann_of_isStronglyQuasiNonexpansive`,
  `summable_mul_norm_sub_krasnoselskiiMann_sq_of_isStronglyQuasiNonexpansive`,
  `tsum_mul_norm_sub_krasnoselskiiMann_sq_le_of_isStronglyQuasiNonexpansive`,
  `summable_norm_sub_krasnoselskiiMann_sq_of_isStronglyQuasiNonexpansive`,
  `tendsto_sub_krasnoselskiiMann_zero_of_eventually_le`,
  `tendsto_sub_krasnoselskiiMann_zero_of_isStronglyQuasiNonexpansive`,
  `tendsto_sub_krasnoselskiiMann_zero_of_mem_Icc`,
  `tendsto_sub_krasnoselskiiMann_zero_of_pos_of_le_one`,
  `tendsto_sub_krasnoselskiiMann_zero_of_liminf_pos`,
  `tendsto_succ_sub_krasnoselskiiMann_zero_of_isStronglyQuasiNonexpansive`,
  `isBigO_ergodic_sub_krasnoselskiiMann_of_eventually_le`,
  `isBigO_ergodic_sub_krasnoselskiiMann_of_isStronglyQuasiNonexpansive`,
  `isBigO_ergodic_sub_krasnoselskiiMann_of_liminf_pos`,
  `existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_eventually_le`,
  `existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive`,
  `existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_liminf_pos`
- `IsStrictlyLowerTriangular`, `isStrictlyLowerTriangular_def`,
  `isStrictlyLowerTriangular_iff`, `isStrictlyLowerTriangular_zero`,
  `IsStrictlyLowerTriangular.apply_of_le`, `IsStrictlyLowerTriangular.diag_eq_zero`,
  `IsStrictlyLowerTriangular.sum_eq_sum_lt`, `IsStrictlyLowerTriangular.sum_congr_lt`
- `causalEval`, `causalEval_def`, `causalEval_eq`, `causalEval_unique`, `eq_causalEval_iff`,
  `causalFixedPt`, `causalFixedPt_def`, `causalFixedPt_eq`, `causalFixedPt_unique`,
  `eq_causalFixedPt_iff`, `existsUnique_causalFixedPt`
- Non-vacuity and sharpness witnesses: `isStronglyQuasiNonexpansive_half_smul_id`,
  `isQuasiNonexpansive_neg_id`, `not_isQuasiNonexpansive_two_smul_id`,
  `not_isStronglyQuasiNonexpansive_neg_id`, `isWeaklyDemiclosedAtZero_half_smul_id`,
  `not_isWeaklyDemiclosedAtZero_of_eq_id_ne_zero`, `isStrictlyLowerTriangular_strictUnit_fin2`,
  `not_isStrictlyLowerTriangular_one_fin2`,
  `exists_isQuasiNonexpansive_and_not_isQuasiNonexpansive`,
  `exists_isQuasiNonexpansive_and_not_isStronglyQuasiNonexpansive`,
  `exists_isWeaklyDemiclosedAtZero_and_not_isWeaklyDemiclosedAtZero`,
  `exists_isStrictlyLowerTriangular_and_not_isStrictlyLowerTriangular`

## References

* Ali Gholami, Silvia Gazzola, *Automatic balancing parameter selection for Tikhonov-TV
  regularization*, arXiv:2206.14446 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace MonotoneOperator

/-! ### Quasi-Nonexpansive and Strongly Quasi-Nonexpansive Operators -/

section QuasiNonexpansive

variable {H : Type*} [SeminormedAddCommGroup H]

/-- An operator $T : H \to H$ on a seminormed additive commutative group is *quasi-nonexpansive* if
$\|T(x) - y\| \le \|x - y\|$ for every $x \in H$ and every fixed point $y \in \mathrm{Fix}(T)$. -/
def IsQuasiNonexpansive (T : H → H) : Prop :=
  ∀ x, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖

/-- Definitional equality for `IsQuasiNonexpansive`. -/
theorem isQuasiNonexpansive_def (T : H → H) :
    IsQuasiNonexpansive T = (∀ x, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖) :=
  rfl

/-- Pointwise norm characterization of `IsQuasiNonexpansive`. -/
@[simp, grind =]
theorem isQuasiNonexpansive_iff {T : H → H} :
    IsQuasiNonexpansive T ↔ ∀ x, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖ :=
  Iff.rfl

/-- Distance form of quasi-nonexpansiveness: if $T$ is quasi-nonexpansive and
$y \in \mathrm{Fix}(T)$, then $\mathrm{dist}(T(x), y) \le \mathrm{dist}(x, y)$. -/
theorem IsQuasiNonexpansive.dist_le {T : H → H} (hT : IsQuasiNonexpansive T) (x : H) {y : H}
    (hy : y ∈ Function.fixedPoints T) :
    dist (T x) y ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact hT x y hy

/-- The identity operator on a seminormed additive commutative group is quasi-nonexpansive. -/
theorem isQuasiNonexpansive_id : IsQuasiNonexpansive (id : H → H) :=
  fun _ _ _ ↦ le_rfl

/-- Every $1$-Lipschitz operator on a seminormed additive commutative group is
quasi-nonexpansive. -/
theorem _root_.LipschitzWith.isQuasiNonexpansive {T : H → H} (hT : LipschitzWith 1 T) :
    IsQuasiNonexpansive T := by
  intro x y hy
  have hdist := hT.dist_le_mul x y
  rw [Function.mem_fixedPoints_iff.mp hy, NNReal.coe_one, one_mul, dist_eq_norm,
    dist_eq_norm] at hdist
  exact hdist

/-- Given $\alpha \in \mathbb{R}$, an operator $T : H \to H$ on a seminormed additive commutative
group is *$\alpha$-strongly quasi-nonexpansive* if
$\|T(x) - y\|^2 + \alpha \|x - T(x)\|^2 \le \|x - y\|^2$ for every $x \in H$ and every fixed point
$y \in \mathrm{Fix}(T)$. -/
def IsStronglyQuasiNonexpansive (α : ℝ) (T : H → H) : Prop :=
  ∀ x, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ^ 2 + α * ‖x - T x‖ ^ 2 ≤ ‖x - y‖ ^ 2

/-- Definitional equality for `IsStronglyQuasiNonexpansive`. -/
theorem isStronglyQuasiNonexpansive_def (α : ℝ) (T : H → H) :
    IsStronglyQuasiNonexpansive α T =
      (∀ x, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ^ 2 + α * ‖x - T x‖ ^ 2 ≤ ‖x - y‖ ^ 2) :=
  rfl

/-- Pointwise squared-norm characterization of `IsStronglyQuasiNonexpansive`. -/
@[simp, grind =]
theorem isStronglyQuasiNonexpansive_iff {α : ℝ} {T : H → H} :
    IsStronglyQuasiNonexpansive α T ↔
      ∀ x, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ^ 2 + α * ‖x - T x‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- $0$-strong quasi-nonexpansiveness is equivalent to quasi-nonexpansiveness. -/
theorem isStronglyQuasiNonexpansive_zero_iff {T : H → H} :
    IsStronglyQuasiNonexpansive 0 T ↔ IsQuasiNonexpansive T := by
  simp only [isStronglyQuasiNonexpansive_iff, isQuasiNonexpansive_iff, zero_mul, add_zero]
  refine forall_congr' fun x ↦ forall₂_congr fun y _ ↦ ?_
  constructor
  · intro h
    have habs := sq_le_sq.mp h
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  · intro h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Antitonicity of strong quasi-nonexpansiveness in the parameter $\alpha$: if $T$ is
$\alpha$-strongly quasi-nonexpansive and $\alpha' \le \alpha$, then $T$ is $\alpha'$-strongly
quasi-nonexpansive. -/
theorem IsStronglyQuasiNonexpansive.mono {α α' : ℝ} {T : H → H}
    (hT : IsStronglyQuasiNonexpansive α T) (hα : α' ≤ α) :
    IsStronglyQuasiNonexpansive α' T := by
  intro x y hy
  have hmul : α' * ‖x - T x‖ ^ 2 ≤ α * ‖x - T x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hα (sq_nonneg _)
  linarith [hT x y hy]

/-- Every $\alpha$-strongly quasi-nonexpansive operator with $\alpha \ge 0$ is
quasi-nonexpansive. -/
theorem IsStronglyQuasiNonexpansive.isQuasiNonexpansive {α : ℝ} {T : H → H}
    (hT : IsStronglyQuasiNonexpansive α T) (hα : 0 ≤ α) :
    IsQuasiNonexpansive T :=
  isStronglyQuasiNonexpansive_zero_iff.mp (hT.mono hα)

/-- Every firmly nonexpansive operator on a seminormed additive commutative group is
$1$-strongly quasi-nonexpansive. -/
theorem _root_.IsFirmlyNonexpansive.isStronglyQuasiNonexpansive_one {T : H → H}
    (hT : IsFirmlyNonexpansive T) :
    IsStronglyQuasiNonexpansive 1 T := by
  intro x y hy
  have h := hT x y
  rw [Function.mem_fixedPoints_iff.mp hy, sub_self, sub_zero] at h
  simpa only [one_mul] using h

/-- Every firmly nonexpansive operator on a seminormed additive commutative group is
quasi-nonexpansive. -/
theorem _root_.IsFirmlyNonexpansive.isQuasiNonexpansive {T : H → H}
    (hT : IsFirmlyNonexpansive T) :
    IsQuasiNonexpansive T :=
  hT.isStronglyQuasiNonexpansive_one.isQuasiNonexpansive zero_le_one

end QuasiNonexpansive

section AveragedAndDemiclosed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every $\alpha$-averaged operator on a real inner product space is
$\frac{1 - \alpha}{\alpha}$-strongly quasi-nonexpansive. -/
theorem _root_.IsAveraged.isStronglyQuasiNonexpansive {α : ℝ} {T : H → H}
    (hT : IsAveraged α T) :
    IsStronglyQuasiNonexpansive ((1 - α) / α) T := by
  intro x y hy
  have h := hT.norm_sub_sq_add_div_le x y
  rwa [Function.mem_fixedPoints_iff.mp hy, sub_self, sub_zero] at h

/-- An operator $T : H \to H$ on a real inner product space is *weakly demiclosed at zero*
(meaning $\mathrm{Id} - T$ is demiclosed at $0$) if whenever $x_k \rightharpoonup x^*$ weakly and
$x_k - T(x_k) \to 0$ strongly, the weak limit $x^*$ is a fixed point of $T$. -/
def IsWeaklyDemiclosedAtZero (T : H → H) : Prop :=
  ∀ (x : ℕ → H) (xStar : H),
    Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) →
    Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) →
    xStar ∈ Function.fixedPoints T

/-- Definitional equality for `IsWeaklyDemiclosedAtZero`. -/
theorem isWeaklyDemiclosedAtZero_def (T : H → H) :
    IsWeaklyDemiclosedAtZero T =
      (∀ (x : ℕ → H) (xStar : H),
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) →
        Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) →
        xStar ∈ Function.fixedPoints T) :=
  rfl

/-- Sequential characterization of `IsWeaklyDemiclosedAtZero`. -/
@[simp, grind =]
theorem isWeaklyDemiclosedAtZero_iff {T : H → H} :
    IsWeaklyDemiclosedAtZero T ↔
      ∀ (x : ℕ → H) (xStar : H),
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) →
        Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) →
        xStar ∈ Function.fixedPoints T :=
  Iff.rfl

/-- By Browder's demiclosedness principle, every $1$-Lipschitz operator on a real inner product
space is weakly demiclosed at zero. -/
theorem _root_.LipschitzWith.isWeaklyDemiclosedAtZero {T : H → H} (hT : LipschitzWith 1 T) :
    IsWeaklyDemiclosedAtZero T :=
  fun _ _ hx hres ↦ (sub_eq_zero.mp (browder_demiclosed hT hx hres)).symm

/-- The identity operator on a real inner product space is weakly demiclosed at zero. -/
theorem isWeaklyDemiclosedAtZero_id : IsWeaklyDemiclosedAtZero (id : H → H) :=
  fun _ _ _ _ ↦ rfl

/-- Every firmly nonexpansive operator on a real inner product space is weakly demiclosed at
zero. -/
theorem _root_.IsFirmlyNonexpansive.isWeaklyDemiclosedAtZero {T : H → H}
    (hT : IsFirmlyNonexpansive T) :
    IsWeaklyDemiclosedAtZero T :=
  hT.lipschitzWith_one.isWeaklyDemiclosedAtZero

/-- Every $\alpha$-averaged operator on a real inner product space is weakly demiclosed at zero. -/
theorem _root_.IsAveraged.isWeaklyDemiclosedAtZero {α : ℝ} {T : H → H} (hT : IsAveraged α T) :
    IsWeaklyDemiclosedAtZero T :=
  hT.lipschitzWith_one.isWeaklyDemiclosedAtZero

end AveragedAndDemiclosed

/-! ### Krasnosel'skii–Mann Iteration for Strongly Quasi-Nonexpansive Operators -/

section KrasnoselskiiMannSQNE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One-step squared-norm descent inequality for Krasnosel'skii–Mann iterations of an
$\alpha$-strongly quasi-nonexpansive operator $T$: whenever $y \in \mathrm{Fix}(T)$ and
$\gamma_k \ge 0$,
$$\|z_{k+1} - y\|^2 + \gamma_k (1 - \gamma_k + \alpha) \|z_k - T(z_k)\|^2 \le \|z_k - y\|^2.$$ -/
theorem norm_krasnoselskiiMann_succ_sub_sq_le_of_isStronglyQuasiNonexpansive
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    {γ : ℕ → ℝ} (z₀ : H) {y : H} (hy : y ∈ Function.fixedPoints T)
    {k : ℕ} (hγ : 0 ≤ γ k) :
    ‖krasnoselskiiMann T γ z₀ (k + 1) - y‖ ^ 2 +
        γ k * (1 - γ k + α) *
          ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2 ≤
      ‖krasnoselskiiMann T γ z₀ k - y‖ ^ 2 := by
  set zk := krasnoselskiiMann T γ z₀ k
  have hsub : krasnoselskiiMann T γ z₀ (k + 1) - y =
      (1 - γ k) • (zk - y) + γ k • (T zk - y) := by
    simp only [zk, krasnoselskiiMann_succ, smul_sub, sub_smul, one_smul]
    abel
  have hdiff : (zk - y) - (T zk - y) = zk - T zk := by abel
  have hsqne := hT zk y hy
  have hmul : γ k * (‖T zk - y‖ ^ 2 + α * ‖zk - T zk‖ ^ 2) ≤ γ k * ‖zk - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsqne hγ
  rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff]
  linarith

/-- Fejér monotonicity of Krasnosel'skii–Mann iterations for an $\alpha$-strongly
quasi-nonexpansive operator $T$ with relaxation parameters $\gamma_k \in [0, 1 + \alpha]$. -/
theorem isFejerMonotone_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α) (z₀ : H) :
    Metric.IsFejerMonotone (Function.fixedPoints T) (krasnoselskiiMann T γ z₀) := by
  rw [Metric.isFejerMonotone_iff]
  intro y hy k
  rw [dist_eq_norm, dist_eq_norm]
  have hstep := norm_krasnoselskiiMann_succ_sub_sq_le_of_isStronglyQuasiNonexpansive
    hT z₀ hy (hγ k).1
  have hwt : 0 ≤ γ k * (1 - γ k + α) :=
    mul_nonneg (hγ k).1 (by linarith [(hγ k).2])
  have hsq : ‖krasnoselskiiMann T γ z₀ (k + 1) - y‖ ^ 2 ≤ ‖krasnoselskiiMann T γ z₀ k - y‖ ^ 2 :=
    by linarith [mul_nonneg hwt (sq_nonneg ‖krasnoselskiiMann T γ z₀ k -
      T (krasnoselskiiMann T γ z₀ k)‖)]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma sum_range_mul_norm_sub_krasnoselskiiMann_sq_le
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k) (z₀ : H) {y : H} (hy : y ∈ Function.fixedPoints T) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        γ k * (1 - γ k + α) *
          ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2 ≤
      ‖z₀ - y‖ ^ 2 := by
  have hstep : ∀ k : ℕ,
      γ k * (1 - γ k + α) *
          ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2 ≤
        ‖krasnoselskiiMann T γ z₀ k - y‖ ^ 2 - ‖krasnoselskiiMann T γ z₀ (k + 1) - y‖ ^ 2 :=
    fun k ↦ by
      linarith [norm_krasnoselskiiMann_succ_sub_sq_le_of_isStronglyQuasiNonexpansive
        hT z₀ hy (hγ0 k)]
  calc ∑ k ∈ Finset.range K,
        γ k * (1 - γ k + α) *
          ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2
      ≤ ∑ k ∈ Finset.range K,
          (‖krasnoselskiiMann T γ z₀ k - y‖ ^ 2 - ‖krasnoselskiiMann T γ z₀ (k + 1) - y‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ‖krasnoselskiiMann T γ z₀ 0 - y‖ ^ 2 - ‖krasnoselskiiMann T γ z₀ K - y‖ ^ 2 :=
        Finset.sum_range_sub' (fun k ↦ ‖krasnoselskiiMann T γ z₀ k - y‖ ^ 2) K
    _ ≤ ‖z₀ - y‖ ^ 2 := by
        rw [krasnoselskiiMann_zero]
        linarith [sq_nonneg ‖krasnoselskiiMann T γ z₀ K - y‖]

/-- Summability of the weighted squared residuals
$\sum_{k=0}^\infty \gamma_k (1 - \gamma_k + \alpha) \|z_k - T(z_k)\|^2$ along a
Krasnosel'skii–Mann sequence of an $\alpha$-strongly quasi-nonexpansive operator $T$ with
$\mathrm{Fix}(T) \ne \emptyset$ and $\gamma_k \in [0, 1 + \alpha]$. -/
theorem summable_mul_norm_sub_krasnoselskiiMann_sq_of_isStronglyQuasiNonexpansive
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α) (z₀ : H) :
    Summable (fun k ↦ γ k * (1 - γ k + α) *
      ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2) := by
  obtain ⟨y, hy⟩ := hfix
  refine summable_of_sum_range_le (fun k ↦ ?_) (c := ‖z₀ - y‖ ^ 2)
    (sum_range_mul_norm_sub_krasnoselskiiMann_sq_le hT (fun k ↦ (hγ k).1) z₀ hy)
  exact mul_nonneg (mul_nonneg (hγ k).1 (by linarith [(hγ k).2])) (sq_nonneg _)

/-- Quantitative total-sum bound for the weighted squared residuals along a Krasnosel'skii–Mann
sequence of an $\alpha$-strongly quasi-nonexpansive operator $T$: for every fixed point
$y \in \mathrm{Fix}(T)$,
$\sum_{k=0}^\infty \gamma_k (1 - \gamma_k + \alpha) \|z_k - T(z_k)\|^2 \le \|z_0 - y\|^2$. -/
theorem tsum_mul_norm_sub_krasnoselskiiMann_sq_le_of_isStronglyQuasiNonexpansive
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α) (z₀ : H)
    {y : H} (hy : y ∈ Function.fixedPoints T) :
    ∑' k, γ k * (1 - γ k + α) *
        ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2 ≤
      ‖z₀ - y‖ ^ 2 := by
  have hsum := summable_mul_norm_sub_krasnoselskiiMann_sq_of_isStronglyQuasiNonexpansive
    hT ⟨y, hy⟩ hγ z₀
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall (sum_range_mul_norm_sub_krasnoselskiiMann_sq_le hT
      (fun k ↦ (hγ k).1) z₀ hy))

/-- Summability of the unweighted squared residuals $\|z_k - T(z_k)\|^2$ when the relaxation
weights satisfy a uniform positive lower bound $c \le \gamma_k (1 - \gamma_k + \alpha)$. -/
theorem summable_norm_sub_krasnoselskiiMann_sq_of_isStronglyQuasiNonexpansive
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hc : ∃ c > 0, ∀ k, c ≤ γ k * (1 - γ k + α)) (z₀ : H) :
    Summable (fun k ↦ ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2) := by
  obtain ⟨c, hc0, hcle⟩ := hc
  have hsum := summable_mul_norm_sub_krasnoselskiiMann_sq_of_isStronglyQuasiNonexpansive
    hT hfix hγ z₀
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hsum.mul_left c⁻¹)
  have h1 : c * ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2 ≤
      γ k * (1 - γ k + α) * ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hcle k) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc0.le)
  rwa [inv_mul_cancel_left₀ hc0.ne'] at h2

/-- Asymptotic regularity ($z_k - T(z_k) \to 0$) of Krasnosel'skii–Mann iterations for an
$\alpha$-strongly quasi-nonexpansive operator when $\gamma_k (1 - \gamma_k + \alpha)$ is
eventually bounded below by a positive constant $c > 0$. -/
theorem tendsto_sub_krasnoselskiiMann_zero_of_eventually_le
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hc : ∃ c > 0, ∀ᶠ k in atTop, c ≤ γ k * (1 - γ k + α)) (z₀ : H) :
    Tendsto (fun k ↦ krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k))
      atTop (𝓝 0) := by
  obtain ⟨c, hc0, hcev⟩ := hc
  have hterm : Tendsto (fun k ↦ γ k * (1 - γ k + α) *
      ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2) atTop (𝓝 0) :=
    (summable_mul_norm_sub_krasnoselskiiMann_sq_of_isStronglyQuasiNonexpansive
      hT hfix hγ z₀).tendsto_atTop_zero
  have hcsq : Tendsto (fun k ↦ c *
      ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg hc0.le (sq_nonneg _)) ?_ hterm
    filter_upwards [hcev] with k hk
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have hsq : Tendsto (fun k ↦
      ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ ^ 2) atTop (𝓝 0) := by
    have hmul := hcsq.const_mul c⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [inv_mul_cancel_left₀ hc0.ne']
  have hnorm : Tendsto (fun k ↦
      ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Asymptotic regularity ($z_k - T(z_k) \to 0$) of Krasnosel'skii–Mann iterations for an
$\alpha$-strongly quasi-nonexpansive operator when $\gamma_k \in [0, 1 + \alpha]$ and
$\gamma_k (1 - \gamma_k + \alpha) \ge c > 0$ uniformly for all $k$. -/
theorem tendsto_sub_krasnoselskiiMann_zero_of_isStronglyQuasiNonexpansive
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hc : ∃ c > 0, ∀ k, c ≤ γ k * (1 - γ k + α)) (z₀ : H) :
    Tendsto (fun k ↦ krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k))
      atTop (𝓝 0) := by
  obtain ⟨c, hc0, hcle⟩ := hc
  exact tendsto_sub_krasnoselskiiMann_zero_of_eventually_le hT hfix hγ
    ⟨c, hc0, Eventually.of_forall hcle⟩ z₀

/-- Asymptotic regularity ($z_k - T(z_k) \to 0$) when the relaxation parameters stay inside a
compact interior subinterval $[\varepsilon, 1 + \alpha - \varepsilon]$ for some
$\varepsilon > 0$. -/
theorem tendsto_sub_krasnoselskiiMann_zero_of_mem_Icc
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∃ ε > 0, ∀ k, ε ≤ γ k ∧ γ k ≤ 1 + α - ε) (z₀ : H) :
    Tendsto (fun k ↦ krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k))
      atTop (𝓝 0) := by
  obtain ⟨ε, hε, hεle⟩ := hγ
  refine tendsto_sub_krasnoselskiiMann_zero_of_isStronglyQuasiNonexpansive hT hfix
    (fun k ↦ ⟨le_trans hε.le (hεle k).1, by linarith [(hεle k).2]⟩)
    ⟨ε * ε, mul_pos hε hε, fun k ↦ ?_⟩ z₀
  have h1 : ε ≤ γ k := (hεle k).1
  have h2 : ε ≤ 1 - γ k + α := by linarith [(hεle k).2]
  exact mul_le_mul h1 h2 hε.le (le_trans hε.le h1)

/-- Asymptotic regularity ($z_k - T(z_k) \to 0$) when $\alpha > 0$ and the relaxation parameters
satisfy $\varepsilon \le \gamma_k \le 1$ for some $\varepsilon > 0$. -/
theorem tendsto_sub_krasnoselskiiMann_zero_of_pos_of_le_one
    {α : ℝ} (hα : 0 < α) {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∃ ε > 0, ∀ k, ε ≤ γ k ∧ γ k ≤ 1) (z₀ : H) :
    Tendsto (fun k ↦ krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k))
      atTop (𝓝 0) := by
  obtain ⟨ε, hε, hεle⟩ := hγ
  refine tendsto_sub_krasnoselskiiMann_zero_of_isStronglyQuasiNonexpansive hT hfix
    (fun k ↦ ⟨le_trans hε.le (hεle k).1, by linarith [(hεle k).2]⟩)
    ⟨ε * α, mul_pos hε hα, fun k ↦ ?_⟩ z₀
  have h1 : ε ≤ γ k := (hεle k).1
  have h2 : α ≤ 1 - γ k + α := by linarith [(hεle k).2]
  exact mul_le_mul h1 h2 hα.le (le_trans hε.le h1)

private lemma eventually_le_of_liminf_pos {α : ℝ} {γ : ℕ → ℝ}
    (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hlim : 0 < liminf (fun k ↦ γ k * (1 - γ k + α)) atTop) :
    ∃ c > 0, ∀ᶠ k in atTop, c ≤ γ k * (1 - γ k + α) := by
  set L := liminf (fun k ↦ γ k * (1 - γ k + α)) atTop
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ γ k * (1 - γ k + α)) :=
    isBoundedUnder_of ⟨0, fun k ↦ mul_nonneg (hγ k).1 (by linarith [(hγ k).2])⟩
  have hev : ∀ᶠ k in atTop, L / 2 < γ k * (1 - γ k + α) :=
    eventually_lt_of_lt_liminf (half_lt_self hlim) hbdd
  exact ⟨L / 2, half_pos hlim, hev.mono fun _ hk ↦ hk.le⟩

/-- Asymptotic regularity ($z_k - T(z_k) \to 0$) under the sharp `liminf` relaxation condition
$\gamma_k \in [0, 1 + \alpha]$ and $\liminf_{k \to \infty} \gamma_k (1 - \gamma_k + \alpha) > 0$. -/
theorem tendsto_sub_krasnoselskiiMann_zero_of_liminf_pos
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hlim : 0 < liminf (fun k ↦ γ k * (1 - γ k + α)) atTop) (z₀ : H) :
    Tendsto (fun k ↦ krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k))
      atTop (𝓝 0) :=
  tendsto_sub_krasnoselskiiMann_zero_of_eventually_le hT hfix hγ
    (eventually_le_of_liminf_pos hγ hlim) z₀

/-- Successive iterate differences $z_{k+1} - z_k$ vanish for Krasnosel'skii–Mann iterations of an
$\alpha$-strongly quasi-nonexpansive operator with $\gamma_k \in [0, 1 + \alpha]$ and
$\gamma_k (1 - \gamma_k + \alpha) \ge c > 0$. -/
theorem tendsto_succ_sub_krasnoselskiiMann_zero_of_isStronglyQuasiNonexpansive
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hc : ∃ c > 0, ∀ k, c ≤ γ k * (1 - γ k + α)) (z₀ : H) :
    Tendsto (fun k ↦ krasnoselskiiMann T γ z₀ (k + 1) - krasnoselskiiMann T γ z₀ k)
      atTop (𝓝 0) := by
  have hres := tendsto_sub_krasnoselskiiMann_zero_of_isStronglyQuasiNonexpansive hT hfix hγ hc z₀
  have hnorm_res : Tendsto (fun k ↦
      ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hres
  have hstep : ∀ k : ℕ,
      ‖krasnoselskiiMann T γ z₀ (k + 1) - krasnoselskiiMann T γ z₀ k‖ ≤
        (1 + α) * ‖krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k)‖ := by
    intro k
    have hdiff : krasnoselskiiMann T γ z₀ (k + 1) - krasnoselskiiMann T γ z₀ k =
        -(γ k • (krasnoselskiiMann T γ z₀ k - T (krasnoselskiiMann T γ z₀ k))) := by
      simp only [krasnoselskiiMann_succ, sub_smul, one_smul, smul_sub]
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (hγ k).1]
    exact mul_le_mul_of_nonneg_right (hγ k).2 (norm_nonneg _)
  have hnorm_succ : Tendsto (fun k ↦
      ‖krasnoselskiiMann T γ z₀ (k + 1) - krasnoselskiiMann T γ z₀ k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hstep (by simpa using hnorm_res.const_mul (1 + α))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_succ

/-- Weak convergence of Krasnosel'skii–Mann iterations for an $\alpha$-strongly quasi-nonexpansive,
weakly demiclosed operator in a Hilbert space when $\gamma_k \in [0, 1 + \alpha]$ and
$\gamma_k (1 - \gamma_k + \alpha)$ is eventually bounded below by a positive constant. -/
theorem existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_eventually_le [CompleteSpace H]
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    (hdemi : IsWeaklyDemiclosedAtZero T)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hc : ∃ c > 0, ∀ᶠ k in atTop, c ≤ γ k * (1 - γ k + α)) (z₀ : H) :
    ∃! zStar : H, zStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (krasnoselskiiMann T γ z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
  have hfejer := isFejerMonotone_krasnoselskiiMann_of_isStronglyQuasiNonexpansive hT hγ z₀
  have hres := tendsto_sub_krasnoselskiiMann_zero_of_eventually_le hT hfix hγ hc z₀
  refine hfejer.existsUnique_mem_and_tendsto_toWeakSpace hfix fun φ hφ z hz ↦ ?_
  exact hdemi (fun k ↦ krasnoselskiiMann T γ z₀ (φ k)) z hz (hres.comp hφ.tendsto_atTop)

/-- Weak convergence of Krasnosel'skii–Mann iterations for an $\alpha$-strongly quasi-nonexpansive,
weakly demiclosed operator in a Hilbert space with $\gamma_k \in [0, 1 + \alpha]$ and uniform
lower bound $\gamma_k (1 - \gamma_k + \alpha) \ge c > 0$: the iterates converge weakly to a unique
fixed point $z^* \in \mathrm{Fix}(T)$. -/
theorem existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
    [CompleteSpace H] {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    (hdemi : IsWeaklyDemiclosedAtZero T)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hc : ∃ c > 0, ∀ k, c ≤ γ k * (1 - γ k + α)) (z₀ : H) :
    ∃! zStar : H, zStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (krasnoselskiiMann T γ z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
  obtain ⟨c, hc0, hcle⟩ := hc
  exact existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_eventually_le
    hT hfix hdemi hγ ⟨c, hc0, Eventually.of_forall hcle⟩ z₀

/-- Weak convergence of Krasnosel'skii–Mann iterations for an $\alpha$-strongly quasi-nonexpansive,
weakly demiclosed operator in a Hilbert space under the sharp `liminf` relaxation condition
$\gamma_k \in [0, 1 + \alpha]$ and $\liminf_{k \to \infty} \gamma_k (1 - \gamma_k + \alpha) > 0$. -/
theorem existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_liminf_pos
    [CompleteSpace H] {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    (hdemi : IsWeaklyDemiclosedAtZero T)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hlim : 0 < liminf (fun k ↦ γ k * (1 - γ k + α)) atTop) (z₀ : H) :
    ∃! zStar : H, zStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (krasnoselskiiMann T γ z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H zStar)) :=
  existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_eventually_le
    hT hfix hdemi hγ (eventually_le_of_liminf_pos hγ hlim) z₀

/-- Ergodic $O(1 / \sqrt{k})$ residual convergence rate for Krasnosel'skii–Mann iterations of an
$\alpha$-strongly quasi-nonexpansive operator when $\gamma_k \in [0, 1 + \alpha]$ and
$\gamma_k (1 - \gamma_k + \alpha)$ is eventually bounded below by a positive constant. -/
theorem isBigO_ergodic_sub_krasnoselskiiMann_of_eventually_le
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hc : ∃ c > 0, ∀ᶠ k in atTop, c ≤ γ k * (1 - γ k + α)) (z₀ : H) :
    Asymptotics.IsBigO atTop
      (fun k : ℕ ↦ ‖((k : ℝ) + 1)⁻¹ • ∑ s ∈ Finset.range (k + 1),
        (krasnoselskiiMann T γ z₀ s - T (krasnoselskiiMann T γ z₀ s))‖)
      (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) := by
  obtain ⟨c, hc0, hev⟩ := hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hsum_w :=
    summable_mul_norm_sub_krasnoselskiiMann_sq_of_isStronglyQuasiNonexpansive hT hfix hγ z₀
  let r : ℕ → H := fun s ↦ krasnoselskiiMann T γ z₀ s - T (krasnoselskiiMann T γ z₀ s)
  have hsum_tail : Summable (fun s ↦ ‖r (s + N)‖ ^ 2) := by
    have hshift : Summable (fun s ↦ c⁻¹ * (γ (s + N) * (1 - γ (s + N) + α) * ‖r (s + N)‖ ^ 2)) :=
      (hsum_w.comp_injective (add_left_injective N)).mul_left c⁻¹
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun s ↦ ?_) hshift
    have hle := hN (s + N) (Nat.le_add_left N s)
    calc ‖r (s + N)‖ ^ 2 = c⁻¹ * (c * ‖r (s + N)‖ ^ 2) := by field_simp [hc0.ne']
      _ ≤ c⁻¹ * (γ (s + N) * (1 - γ (s + N) + α) * ‖r (s + N)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
          (inv_nonneg.mpr hc0.le)
  have hsum : Summable (fun s ↦ ‖r s‖ ^ 2) := (summable_nat_add_iff N).mp hsum_tail
  let S : ℝ := ∑' s, ‖r s‖ ^ 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt S, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)),
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk1_pos]
  have hnorm_le : ‖∑ s ∈ Finset.range (k + 1), r s‖ ≤ Real.sqrt (((k : ℝ) + 1) * S) :=
    (norm_sum_le ..).trans <| Real.le_sqrt_of_sq_le <| by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1)) (f := fun s ↦ ‖r s‖)
      simp only [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum (Finset.range (k + 1)) fun _ _ ↦ sq_nonneg _) hk1_pos.le)
  have hinv : ((k : ℝ) + 1)⁻¹ * Real.sqrt ((k : ℝ) + 1) = (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    have hsq := Real.mul_self_sqrt hk1_pos.le
    have hne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk1_pos).ne'
    field_simp [hne]; linarith
  have hle_sqrt : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 1 / Real.sqrt (k : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hk_pos) (Real.sqrt_le_sqrt (by linarith))
  calc ((k : ℝ) + 1)⁻¹ * ‖∑ s ∈ Finset.range (k + 1), r s‖
      ≤ ((k : ℝ) + 1)⁻¹ * (Real.sqrt ((k : ℝ) + 1) * Real.sqrt S) := by
        rw [← Real.sqrt_mul hk1_pos.le]
        exact mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hk1_pos.le)
    _ = Real.sqrt S * (Real.sqrt ((k : ℝ) + 1))⁻¹ := by rw [← hinv]; ring
    _ ≤ Real.sqrt S * (1 / Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_sqrt (Real.sqrt_nonneg _)

/-- Ergodic $O(1 / \sqrt{k})$ residual convergence rate for Krasnosel'skii–Mann iterations of an
$\alpha$-strongly quasi-nonexpansive operator with uniform lower bound
$\gamma_k (1 - \gamma_k + \alpha) \ge c > 0$. -/
theorem isBigO_ergodic_sub_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hc : ∃ c > 0, ∀ k, c ≤ γ k * (1 - γ k + α)) (z₀ : H) :
    Asymptotics.IsBigO atTop
      (fun k : ℕ ↦ ‖((k : ℝ) + 1)⁻¹ • ∑ s ∈ Finset.range (k + 1),
        (krasnoselskiiMann T γ z₀ s - T (krasnoselskiiMann T γ z₀ s))‖)
      (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) := by
  obtain ⟨c, hc0, hcle⟩ := hc
  exact isBigO_ergodic_sub_krasnoselskiiMann_of_eventually_le
    hT hfix hγ ⟨c, hc0, Eventually.of_forall hcle⟩ z₀

/-- Ergodic $O(1 / \sqrt{k})$ residual convergence rate for Krasnosel'skii–Mann iterations of an
$\alpha$-strongly quasi-nonexpansive operator under the sharp `liminf` relaxation condition
$\gamma_k \in [0, 1 + \alpha]$ and $\liminf_{k \to \infty} \gamma_k (1 - \gamma_k + \alpha) > 0$. -/
theorem isBigO_ergodic_sub_krasnoselskiiMann_of_liminf_pos
    {α : ℝ} {T : H → H} (hT : IsStronglyQuasiNonexpansive α T)
    (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 + α)
    (hlim : 0 < liminf (fun k ↦ γ k * (1 - γ k + α)) atTop) (z₀ : H) :
    Asymptotics.IsBigO atTop
      (fun k : ℕ ↦ ‖((k : ℝ) + 1)⁻¹ • ∑ s ∈ Finset.range (k + 1),
        (krasnoselskiiMann T γ z₀ s - T (krasnoselskiiMann T γ z₀ s))‖)
      (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) :=
  isBigO_ergodic_sub_krasnoselskiiMann_of_eventually_le
    hT hfix hγ (eventually_le_of_liminf_pos hγ hlim) z₀

end KrasnoselskiiMannSQNE

/-! ### Causal (Strictly Lower-Triangular) Systems and Recursive Evaluation -/

section CausalSystems

/-- A square matrix $L \in R^{n \times n}$ is *strictly lower-triangular* if $L_{ij} = 0$ whenever
$i \le j$. -/
def IsStrictlyLowerTriangular {n : ℕ} {R : Type*} [Zero R]
    (L : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, i ≤ j → L i j = 0

/-- Definitional equality for `IsStrictlyLowerTriangular`. -/
theorem isStrictlyLowerTriangular_def {n : ℕ} {R : Type*} [Zero R]
    (L : Matrix (Fin n) (Fin n) R) :
    IsStrictlyLowerTriangular L = (∀ i j, i ≤ j → L i j = 0) :=
  rfl

/-- Entrywise characterization of `IsStrictlyLowerTriangular`. -/
@[simp, grind =]
theorem isStrictlyLowerTriangular_iff {n : ℕ} {R : Type*} [Zero R]
    {L : Matrix (Fin n) (Fin n) R} :
    IsStrictlyLowerTriangular L ↔ ∀ i j, i ≤ j → L i j = 0 :=
  Iff.rfl

/-- The zero matrix is strictly lower-triangular. -/
theorem isStrictlyLowerTriangular_zero {n : ℕ} {R : Type*} [Zero R] :
    IsStrictlyLowerTriangular (0 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ _ ↦ rfl

/-- If $L$ is strictly lower-triangular and $i \le j$, then $L_{ij} = 0$. -/
theorem IsStrictlyLowerTriangular.apply_of_le {n : ℕ} {R : Type*} [Zero R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsStrictlyLowerTriangular L)
    {i j : Fin n} (hij : i ≤ j) : L i j = 0 :=
  hL i j hij

/-- Every diagonal entry of a strictly lower-triangular matrix vanishes. -/
theorem IsStrictlyLowerTriangular.diag_eq_zero {n : ℕ} {R : Type*} [Zero R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsStrictlyLowerTriangular L) (i : Fin n) :
    L i i = 0 :=
  hL i i le_rfl

/-- For a strictly lower-triangular matrix $L$, the $i$-th matrix-vector linear combination
$\sum_j L_{ij} v_j$ reduces to the strictly preceding indices $j < i$. -/
theorem IsStrictlyLowerTriangular.sum_eq_sum_lt {n : ℕ} {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {L : Matrix (Fin n) (Fin n) R}
    (hL : IsStrictlyLowerTriangular L) (v : Fin n → M) (i : Fin n) :
    ∑ j : Fin n, L i j • v j = ∑ j ∈ Finset.Iio i, L i j • v j := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [Finset.mem_Iio, not_lt] at hj
  rw [hL i j hj, zero_smul]

/-- Congruence of strictly lower-triangular linear combinations: if $u_j = v_j$ for all $j < i$,
then $\sum_j L_{ij} u_j = \sum_j L_{ij} v_j$. -/
theorem IsStrictlyLowerTriangular.sum_congr_lt {n : ℕ} {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {L : Matrix (Fin n) (Fin n) R}
    (hL : IsStrictlyLowerTriangular L) {u v : Fin n → M} {i : Fin n}
    (huv : ∀ j < i, u j = v j) :
    ∑ j : Fin n, L i j • u j = ∑ j : Fin n, L i j • v j := by
  rw [hL.sum_eq_sum_lt u i, hL.sum_eq_sum_lt v i]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [huv j (Finset.mem_Iio.mp hj)]

/-- Strong recursive evaluation of a causal finite-index system
$x_i = \mathrm{step}(i, (x_j)_{j < i})$ on `Fin n`. -/
def causalEval {n : ℕ} {α : Type*}
    (step : (i : Fin n) → ((j : Fin n) → j < i → α) → α) : Fin n → α :=
  WellFounded.fix wellFounded_lt step

/-- Definitional equality for `causalEval`. -/
theorem causalEval_def {n : ℕ} {α : Type*}
    (step : (i : Fin n) → ((j : Fin n) → j < i → α) → α) :
    causalEval step = WellFounded.fix wellFounded_lt step :=
  rfl

/-- Unfolding equation for `causalEval`: coordinate $i$ is given by applying `step i` to the
strictly preceding coordinates $j < i$. -/
theorem causalEval_eq {n : ℕ} {α : Type*}
    (step : (i : Fin n) → ((j : Fin n) → j < i → α) → α) (i : Fin n) :
    causalEval step i = step i (fun j _ ↦ causalEval step j) :=
  WellFounded.fix_eq wellFounded_lt step i

/-- Uniqueness of solutions to a causal finite-index recursion on `Fin n`. -/
theorem causalEval_unique {n : ℕ} {α : Type*}
    {step : (i : Fin n) → ((j : Fin n) → j < i → α) → α} {x : Fin n → α}
    (hx : ∀ i, x i = step i (fun j _ ↦ x j)) :
    x = causalEval step := by
  funext i
  refine (wellFounded_lt (α := Fin n)).induction (C := fun i ↦ x i = causalEval step i) i
    fun k ih ↦ ?_
  rw [hx k, causalEval_eq]
  congr 1
  funext j hj
  exact ih j hj

/-- Equivalence between equality with `causalEval step` and satisfying the causal recursion
coordinatewise. -/
theorem eq_causalEval_iff {n : ℕ} {α : Type*}
    {step : (i : Fin n) → ((j : Fin n) → j < i → α) → α} {x : Fin n → α} :
    x = causalEval step ↔ ∀ i, x i = step i (fun j _ ↦ x j) :=
  ⟨fun h i ↦ by rw [h]; exact causalEval_eq step i, causalEval_unique⟩

/-- Fixed-point evaluation of an unbundled causal map `step : Fin n → (Fin n → α) → α` on a
nonempty codomain `α`, filling coordinates $j \ge i$ with an arbitrary value before passing to
`causalEval`. When `step i` depends only on coordinates $j < i$, this produces the unique fixed
point satisfying $x_i = \mathrm{step}(i, x)$ for all $i$. -/
noncomputable def causalFixedPt {n : ℕ} {α : Type*} [Nonempty α]
    (step : Fin n → (Fin n → α) → α) : Fin n → α :=
  causalEval fun i prev ↦ step i fun j ↦ if h : j < i then prev j h else Classical.arbitrary α

/-- Definitional equality for `causalFixedPt`. -/
theorem causalFixedPt_def {n : ℕ} {α : Type*} [Nonempty α]
    (step : Fin n → (Fin n → α) → α) :
    causalFixedPt step =
      causalEval fun i prev ↦
        step i fun j ↦ if h : j < i then prev j h else Classical.arbitrary α :=
  rfl

/-- Fixed-point equation for `causalFixedPt`: if `step i` depends only on coordinates $j < i$,
then `causalFixedPt step i = step i (causalFixedPt step)`. -/
theorem causalFixedPt_eq {n : ℕ} {α : Type*} [Nonempty α]
    {step : Fin n → (Fin n → α) → α}
    (hstep : ∀ i x y, (∀ j < i, x j = y j) → step i x = step i y) (i : Fin n) :
    causalFixedPt step i = step i (causalFixedPt step) := by
  rw [causalFixedPt_def, causalEval_eq]
  exact hstep i _ _ fun j hj ↦ by simp only [hj, ↓reduceDIte, ← causalFixedPt_def]

/-- Uniqueness of fixed points of a causal map `step : Fin n → (Fin n → α) → α`. -/
theorem causalFixedPt_unique {n : ℕ} {α : Type*} [Nonempty α]
    {step : Fin n → (Fin n → α) → α}
    (hstep : ∀ i x y, (∀ j < i, x j = y j) → step i x = step i y)
    {x : Fin n → α} (hx : ∀ i, x i = step i x) :
    x = causalFixedPt step := by
  rw [causalFixedPt_def]
  refine causalEval_unique fun i ↦ ?_
  rw [hx i]
  exact hstep i _ _ fun j hj ↦ by simp only [hj, ↓reduceDIte]

/-- Characterization of equality with `causalFixedPt step` for a causal map `step`. -/
theorem eq_causalFixedPt_iff {n : ℕ} {α : Type*} [Nonempty α]
    {step : Fin n → (Fin n → α) → α}
    (hstep : ∀ i x y, (∀ j < i, x j = y j) → step i x = step i y)
    {x : Fin n → α} :
    x = causalFixedPt step ↔ ∀ i, x i = step i x :=
  ⟨fun h i ↦ by rw [h]; exact causalFixedPt_eq hstep i, causalFixedPt_unique hstep⟩

/-- Existence and uniqueness of a fixed point for any causal map `step : Fin n → (Fin n → α) → α`
on a nonempty codomain `α`. -/
theorem existsUnique_causalFixedPt {n : ℕ} {α : Type*} [Nonempty α]
    {step : Fin n → (Fin n → α) → α}
    (hstep : ∀ i x y, (∀ j < i, x j = y j) → step i x = step i y) :
    ∃! x : Fin n → α, ∀ i, x i = step i x :=
  ⟨causalFixedPt step, causalFixedPt_eq hstep, fun _ hx ↦ causalFixedPt_unique hstep hx⟩

end CausalSystems

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The half-identity map $x \mapsto \frac{1}{2} x$ is $1$-strongly quasi-nonexpansive on any
real inner product space. -/
theorem isStronglyQuasiNonexpansive_half_smul_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsStronglyQuasiNonexpansive 1 (fun x : H ↦ (1 / 2 : ℝ) • x) :=
  isFirmlyNonexpansive_half_smul_id.isStronglyQuasiNonexpansive_one

/-- The negation map $x \mapsto -x$ is quasi-nonexpansive on any seminormed additive commutative
group. -/
theorem isQuasiNonexpansive_neg_id {H : Type*} [SeminormedAddCommGroup H] :
    IsQuasiNonexpansive (fun x : H ↦ -x) :=
  lipschitzWith_one_neg_id.isQuasiNonexpansive

/-- On any nontrivial real normed space, the dilation $x \mapsto 2 x$ is not quasi-nonexpansive. -/
theorem not_isQuasiNonexpansive_two_smul_id {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Nontrivial H] :
    ¬ IsQuasiNonexpansive (fun x : H ↦ (2 : ℝ) • x) := by
  rw [isQuasiNonexpansive_iff]
  push Not
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨v, 0, ?_, ?_⟩
  · change (2 : ℝ) • (0 : H) = 0
    exact smul_zero 2
  · simp only [sub_zero, norm_smul, Real.norm_ofNat]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    linarith

/-- On any nontrivial real normed space, the reflection $x \mapsto -x$ is quasi-nonexpansive
($0$-strongly quasi-nonexpansive) yet fails to be $\alpha$-strongly quasi-nonexpansive for every
$\alpha > 0$. -/
theorem not_isStronglyQuasiNonexpansive_neg_id {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Nontrivial H] {α : ℝ} (hα : 0 < α) :
    ¬ IsStronglyQuasiNonexpansive α (fun x : H ↦ -x) := by
  rw [isStronglyQuasiNonexpansive_iff]
  push Not
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨v, 0, neg_zero, ?_⟩
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have htwo : v - -v = (2 : ℝ) • v := by
    rw [sub_neg_eq_add, ← two_smul ℝ v]
  simp only [sub_zero, norm_neg, htwo, norm_smul, Real.norm_ofNat, mul_pow]
  nlinarith

/-- The half-identity map $x \mapsto \frac{1}{2} x$ is weakly demiclosed at zero on any real inner
product space. -/
theorem isWeaklyDemiclosedAtZero_half_smul_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsWeaklyDemiclosedAtZero (fun x : H ↦ (1 / 2 : ℝ) • x) :=
  isFirmlyNonexpansive_half_smul_id.isWeaklyDemiclosedAtZero

/-- Any operator on a nontrivial real inner product space that agrees with the identity away from
$0$ yet satisfies $T(0) \ne 0$ fails to be weakly demiclosed at zero. -/
theorem not_isWeaklyDemiclosedAtZero_of_eq_id_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {T : H → H} (h0 : T 0 ≠ 0) (hne : ∀ x ≠ 0, T x = x) :
    ¬ IsWeaklyDemiclosedAtZero T := by
  intro hdemi
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x : ℕ → H := fun k ↦ ((k : ℝ) + 1)⁻¹ • v
  have hx_ne : ∀ k, x k ≠ 0 := fun k hk ↦ by
    have hcoeff : ((k : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact hv ((smul_eq_zero.mp hk).resolve_left hcoeff)
  have hx_tendsto : Tendsto x atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_smul] using hinv.smul_const v
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hx_tendsto
  have hres : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) := by
    have hzero : (fun k ↦ x k - T (x k)) = fun _ ↦ 0 := by
      ext k
      rw [hne (x k) (hx_ne k), sub_self]
    rw [hzero]
    exact tendsto_const_nhds
  exact h0 (hdemi x 0 hx_weak hres)

/-- The $2 \times 2$ lower-triangular elementary matrix with $(1, 0)$ entry equal to $1$ is
strictly lower-triangular and nonzero. -/
theorem isStrictlyLowerTriangular_strictUnit_fin2 :
    IsStrictlyLowerTriangular (Matrix.of fun i j : Fin 2 ↦ if j < i then (1 : ℝ) else 0) := by
  intro i j hij
  simp only [Matrix.of_apply, not_lt.mpr hij, ↓reduceIte]

/-- The $2 \times 2$ identity matrix is not strictly lower-triangular. -/
theorem not_isStrictlyLowerTriangular_one_fin2 :
    ¬ IsStrictlyLowerTriangular (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h00 := h 0 0 le_rfl
  simp only [Matrix.one_apply_eq, one_ne_zero] at h00

variable (H : Type*) in
/-- Every nontrivial real inner product space admits both a $1$-strongly quasi-nonexpansive
operator (distinct from `id` and `0`) and an operator that is not quasi-nonexpansive. -/
theorem exists_isQuasiNonexpansive_and_not_isQuasiNonexpansive [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ T₁ T₂ : H → H, IsStronglyQuasiNonexpansive 1 T₁ ∧ IsQuasiNonexpansive T₁ ∧
      ¬ IsQuasiNonexpansive T₂ :=
  ⟨fun x ↦ (1 / 2 : ℝ) • x, fun x ↦ (2 : ℝ) • x,
    isStronglyQuasiNonexpansive_half_smul_id,
    isStronglyQuasiNonexpansive_half_smul_id.isQuasiNonexpansive zero_le_one,
    not_isQuasiNonexpansive_two_smul_id⟩

variable (H : Type*) in
/-- Every nontrivial real normed space admits a quasi-nonexpansive operator that fails to be
$\alpha$-strongly quasi-nonexpansive for every $\alpha > 0$. -/
theorem exists_isQuasiNonexpansive_and_not_isStronglyQuasiNonexpansive [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Nontrivial H] :
    ∃ T : H → H, IsQuasiNonexpansive T ∧ ∀ α > 0, ¬ IsStronglyQuasiNonexpansive α T :=
  ⟨fun x ↦ -x, isQuasiNonexpansive_neg_id, fun _ hα ↦ not_isStronglyQuasiNonexpansive_neg_id hα⟩

variable (H : Type*) in
/-- Every nontrivial real inner product space admits both a weakly demiclosed operator and an
operator that is not weakly demiclosed at zero. -/
theorem exists_isWeaklyDemiclosedAtZero_and_not_isWeaklyDemiclosedAtZero [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ T₁ T₂ : H → H, IsWeaklyDemiclosedAtZero T₁ ∧ ¬ IsWeaklyDemiclosedAtZero T₂ := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨fun x ↦ (1 / 2 : ℝ) • x, fun x ↦ if x = 0 then v else x,
    isWeaklyDemiclosedAtZero_half_smul_id,
    not_isWeaklyDemiclosedAtZero_of_eq_id_ne_zero ?_ ?_⟩
  · simpa only [↓reduceIte] using hv
  · intro x hx
    simp only [hx, ↓reduceIte]

/-- In $2 \times 2$ real matrices, there exist a nonzero strictly lower-triangular matrix and a
matrix that is not strictly lower-triangular. -/
theorem exists_isStrictlyLowerTriangular_and_not_isStrictlyLowerTriangular :
    ∃ L₁ L₂ : Matrix (Fin 2) (Fin 2) ℝ,
      L₁ ≠ 0 ∧ IsStrictlyLowerTriangular L₁ ∧ ¬ IsStrictlyLowerTriangular L₂ := by
  refine ⟨Matrix.of fun i j : Fin 2 ↦ if j < i then (1 : ℝ) else 0, 1, ?_,
    isStrictlyLowerTriangular_strictUnit_fin2, not_isStrictlyLowerTriangular_one_fin2⟩
  intro h
  have h10 : (Matrix.of fun i j : Fin 2 ↦ if j < i then (1 : ℝ) else 0) 1 0 = 0 := by
    rw [h]
    rfl
  simp only [Matrix.of_apply, Fin.zero_lt_one, ↓reduceIte, one_ne_zero] at h10

end Witnesses

end MonotoneOperator
