module

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Cutters, Strongly Quasi-Nonexpansive Closure, and Maingé's Maximum-Index Sequence

This module develops four reusable pillars for fixed-point and monotone-operator splitting
iterations in Hilbert and normed spaces:

1. **Cutters, $\rho$-firmly nonexpansive operators, and Hilbert metric projections**:
   `MonotoneOperator.IsCutter`, its equivalence with $1$-strong quasi-nonexpansiveness,
   `MonotoneOperator.IsRhoFirmlyNonexpansive` and its parameter hierarchy, and bridges from
   `Optimization.metricProj` identifying fixed-point sets, ranges, firm nonexpansiveness, cutter
   structure, and $1$-strong quasi-nonexpansiveness.
2. **Convexity of fixed-point sets and strong demiclosedness at zero**:
   convexity of $\mathrm{Fix}(T)$ for arbitrary quasi-nonexpansive operators on real inner product
   spaces (`MonotoneOperator.IsQuasiNonexpansive.convex_fixedPoints`), strong sequential
   demiclosedness at zero (`MonotoneOperator.IsDemiclosedAtZero`), closedness of $\mathrm{Fix}(T)$,
   bridges from continuous, Lipschitz, and weakly demiclosed maps, and equivalence with weak
   demiclosedness on finite-dimensional spaces.
3. **Composition and convex-combination closure of strongly quasi-nonexpansive operators**:
   exact fixed-point intersection identities and quantitative SQNE constants for binary compositions
   (`MonotoneOperator.IsStronglyQuasiNonexpansive.comp`), finite nonempty operator lists
   (`L.foldr Function.comp id`), and strictly positive convex combinations
   (`fun x ↦ ∑ i, ω i • T i x`), together with $1$-Lipschitz preservation.
4. **Maingé's maximum-index sequence for non-monotone real sequences**:
   `MonotoneOperator.maingeIndex` selecting the largest active ascent index $k \in [n_0, n]$ with
   $a_k < a_{k+1}$, proving step-up bounds, dominant tail bounds $a_n \le a_{\tau(n)+1}$,
   monotonicity on $[n_0, \infty)$, and divergence $\tau(n) \to \infty$ along sequences admitting
   arbitrarily late strict ascents or strictly increasing subsequences.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `MonotoneOperator`:

- `IsCutter`, `isCutter_def`, `isCutter_iff`, `isCutter_iff_isStronglyQuasiNonexpansive_one`,
  `IsCutter.isStronglyQuasiNonexpansive_one`, `IsCutter.isQuasiNonexpansive`, `isCutter_id`,
  `IsFirmlyNonexpansive.isCutter`
- `IsRhoFirmlyNonexpansive`, `isRhoFirmlyNonexpansive_def`, `isRhoFirmlyNonexpansive_iff`,
  `isRhoFirmlyNonexpansive_one_iff_isFirmlyNonexpansive`, `IsRhoFirmlyNonexpansive.mono`,
  `IsRhoFirmlyNonexpansive.lipschitzWith_one`,
  `IsRhoFirmlyNonexpansive.isStronglyQuasiNonexpansive`, `IsAveraged.isRhoFirmlyNonexpansive`
- `fixedPoints_metricProj_eq`, `range_metricProj_eq`, `isFirmlyNonexpansive_metricProj`,
  `isCutter_metricProj`, `isStronglyQuasiNonexpansive_one_metricProj`
- `IsQuasiNonexpansive.convex_fixedPoints`, `IsStronglyQuasiNonexpansive.convex_fixedPoints`,
  `IsCutter.convex_fixedPoints`
- `IsDemiclosedAtZero`, `isDemiclosedAtZero_def`, `isDemiclosedAtZero_iff`,
  `isDemiclosedAtZero_iff_sub_tendsto_zero`, `IsDemiclosedAtZero.isClosed_fixedPoints`,
  `Continuous.isDemiclosedAtZero`, `LipschitzWith.isDemiclosedAtZero`,
  `IsWeaklyDemiclosedAtZero.isDemiclosedAtZero`, `isDemiclosedAtZero_iff_isWeaklyDemiclosedAtZero`
- `fixedPoints_comp_of_isStronglyQuasiNonexpansive_of_isQuasiNonexpansive`,
  `fixedPoints_comp_of_isQuasiNonexpansive_of_isStronglyQuasiNonexpansive`,
  `fixedPoints_comp_of_isStronglyQuasiNonexpansive`, `IsStronglyQuasiNonexpansive.comp`,
  `exists_pos_isStronglyQuasiNonexpansive_comp`, `fixedPoints_comp_metricProj_eq`,
  `isStronglyQuasiNonexpansive_half_comp_metricProj`, `lipschitzWith_one_foldr_comp`,
  `fixedPoints_foldr_comp_of_isStronglyQuasiNonexpansive`,
  `exists_pos_isStronglyQuasiNonexpansive_foldr_comp`
- `norm_sum_smul_sq_add_sum_mul_norm_sub_sq`, `lipschitzWith_one_univ_sum_smul`,
  `fixedPoints_sum_smul_of_isQuasiNonexpansive`,
  `fixedPoints_sum_smul_of_isStronglyQuasiNonexpansive`,
  `isStronglyQuasiNonexpansive_sum_smul`, `exists_pos_isStronglyQuasiNonexpansive_sum_smul`
- `maingeIndex`, `maingeIndex_def`, `le_maingeIndex`, `maingeIndex_le`, `lt_succ_maingeIndex`,
  `le_succ_maingeIndex`, `le_apply_succ_maingeIndex`, `monotone_maingeIndex`,
  `monotoneOn_maingeIndex`, `exists_lt_succ_of_strictMono`,
  `exists_le_and_lt_succ_of_strictMono`, `tendsto_maingeIndex_atTop`,
  `tendsto_maingeIndex_atTop_of_strictMono`
- Non-vacuity and sharpness witnesses: `not_isCutter_neg_id`,
  `exists_lipschitzWith_one_isDemiclosedAtZero_and_not_isCutter`,
  `exists_isCutter_disjoint_fixedPoints_comp_and_sum_smul_ne`,
  `exists_not_monotone_and_maingeIndex_tendsto_atTop`

## References

* Mootta Prangprakhon, Nimit Nimana, *Subgradient Splitting Methods for Nonsmooth Fractional
  Programming with Fixed-Point Constraints*, arXiv:2509.01151 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Cutters, $\rho$-Firmly Nonexpansive Operators, and Metric Projections -/

section Cutters
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $T : H \to H$ on a real inner product space is a *cutter* (or *firmly
quasi-nonexpansive*) if $\langle z - T(x), x - T(x) \rangle \le 0$ for every $x \in H$ and every
fixed point $z \in \mathrm{Fix}(T)$. -/
def IsCutter (T : H → H) : Prop :=
  ∀ x, ∀ z ∈ Function.fixedPoints T, ⟪z - T x, x - T x⟫_ℝ ≤ 0

/-- Definitional equality for `IsCutter`. -/
theorem isCutter_def (T : H → H) :
    IsCutter T = (∀ x, ∀ z ∈ Function.fixedPoints T, ⟪z - T x, x - T x⟫_ℝ ≤ 0) := rfl

/-- Pointwise inner-product characterization of `IsCutter`. -/
@[simp, grind =] theorem isCutter_iff {T : H → H} :
    IsCutter T ↔ ∀ x, ∀ z ∈ Function.fixedPoints T, ⟪z - T x, x - T x⟫_ℝ ≤ 0 := Iff.rfl

/-- An operator $T : H \to H$ on a real inner product space is a cutter if and only if $T$ is
$1$-strongly quasi-nonexpansive. -/
theorem isCutter_iff_isStronglyQuasiNonexpansive_one {T : H → H} :
    IsCutter T ↔ IsStronglyQuasiNonexpansive 1 T := by
  simp only [isCutter_iff, isStronglyQuasiNonexpansive_iff, one_mul]
  refine forall_congr' fun x ↦ forall₂_congr fun z _ ↦ ?_
  have hexp : ‖x - z‖ ^ 2 = ‖x - T x‖ ^ 2 - 2 * ⟪z - T x, x - T x⟫_ℝ + ‖T x - z‖ ^ 2 := by
    rw [show x - z = (x - T x) - (z - T x) by abel, norm_sub_sq_real (x - T x) (z - T x),
      real_inner_comm, norm_sub_rev z (T x)]
  rw [hexp]; constructor <;> intro h <;> linarith

/-- Every cutter on a real inner product space is $1$-strongly quasi-nonexpansive. -/
theorem IsCutter.isStronglyQuasiNonexpansive_one {T : H → H} (hT : IsCutter T) :
    IsStronglyQuasiNonexpansive 1 T :=
  isCutter_iff_isStronglyQuasiNonexpansive_one.mp hT

/-- Every cutter on a real inner product space is quasi-nonexpansive. -/
theorem IsCutter.isQuasiNonexpansive {T : H → H} (hT : IsCutter T) : IsQuasiNonexpansive T :=
  hT.isStronglyQuasiNonexpansive_one.isQuasiNonexpansive zero_le_one

/-- The identity operator on a real inner product space is a cutter. -/
theorem isCutter_id : IsCutter (id : H → H) :=
  fun _ _ _ ↦ by simp only [id_eq, sub_self, inner_zero_right, le_rfl]

/-- Every firmly nonexpansive operator on a real inner product space is a cutter. -/
theorem _root_.IsFirmlyNonexpansive.isCutter {T : H → H} (hT : IsFirmlyNonexpansive T) :
    IsCutter T :=
  isCutter_iff_isStronglyQuasiNonexpansive_one.mpr hT.isStronglyQuasiNonexpansive_one

end Cutters

section RhoFirmlyNonexpansive
variable {H : Type*} [SeminormedAddCommGroup H]

/-- Given $\rho \in \mathbb{R}$, an operator $T : H \to H$ on a seminormed additive commutative
group is *$\rho$-firmly nonexpansive* if
$\|T(x) - T(y)\|^2 + \rho \|(T(x) - x) - (T(y) - y)\|^2 \le \|x - y\|^2$ for all $x, y \in H$. -/
def IsRhoFirmlyNonexpansive (ρ : ℝ) (T : H → H) : Prop :=
  ∀ x y : H, ‖T x - T y‖ ^ 2 + ρ * ‖(T x - x) - (T y - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2

/-- Definitional equality for `IsRhoFirmlyNonexpansive`. -/
theorem isRhoFirmlyNonexpansive_def (ρ : ℝ) (T : H → H) :
    IsRhoFirmlyNonexpansive ρ T =
      (∀ x y : H, ‖T x - T y‖ ^ 2 + ρ * ‖(T x - x) - (T y - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) := rfl

/-- Pointwise squared-norm characterization of `IsRhoFirmlyNonexpansive`. -/
@[simp, grind =] theorem isRhoFirmlyNonexpansive_iff {ρ : ℝ} {T : H → H} :
    IsRhoFirmlyNonexpansive ρ T ↔
      ∀ x y : H, ‖T x - T y‖ ^ 2 + ρ * ‖(T x - x) - (T y - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := Iff.rfl

/-- $1$-firm nonexpansiveness coincides with firm nonexpansiveness. -/
theorem isRhoFirmlyNonexpansive_one_iff_isFirmlyNonexpansive {T : H → H} :
    IsRhoFirmlyNonexpansive 1 T ↔ IsFirmlyNonexpansive T := by
  simp only [isRhoFirmlyNonexpansive_iff, isFirmlyNonexpansive_iff, one_mul]
  exact forall₂_congr fun x y ↦ by
    rw [show (T x - x) - (T y - y) = -((x - T x) - (y - T y)) by abel, norm_neg]

/-- Antitonicity of $\rho$-firm nonexpansiveness in $\rho$: if $T$ is $\rho$-firmly nonexpansive and
$\rho' \le \rho$, then $T$ is $\rho'$-firmly nonexpansive. -/
theorem IsRhoFirmlyNonexpansive.mono {ρ ρ' : ℝ} {T : H → H}
    (hT : IsRhoFirmlyNonexpansive ρ T) (hρ : ρ' ≤ ρ) : IsRhoFirmlyNonexpansive ρ' T :=
  fun x y ↦ by linarith [hT x y, mul_le_mul_of_nonneg_right hρ (sq_nonneg ‖(T x - x) - (T y - y)‖)]

/-- Every $\rho$-firmly nonexpansive operator with $\rho \ge 0$ is $1$-Lipschitz. -/
theorem IsRhoFirmlyNonexpansive.lipschitzWith_one {ρ : ℝ} {T : H → H}
    (hT : IsRhoFirmlyNonexpansive ρ T) (hρ : 0 ≤ ρ) : LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have habs := sq_le_sq.mp (show ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 by
    linarith [hT x y, mul_nonneg hρ (sq_nonneg ‖(T x - x) - (T y - y)‖)])
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- Every $\rho$-firmly nonexpansive operator is $\rho$-strongly quasi-nonexpansive. -/
theorem IsRhoFirmlyNonexpansive.isStronglyQuasiNonexpansive {ρ : ℝ} {T : H → H}
    (hT : IsRhoFirmlyNonexpansive ρ T) : IsStronglyQuasiNonexpansive ρ T := by
  rw [isStronglyQuasiNonexpansive_iff]; intro x y hy; have h := hT x y
  rwa [Function.mem_fixedPoints_iff.mp hy, sub_self, sub_zero, norm_sub_rev (T x) x] at h

end RhoFirmlyNonexpansive

/-- Every $\alpha$-averaged operator on a real inner product space is
$\frac{1 - \alpha}{\alpha}$-firmly nonexpansive. -/
theorem _root_.IsAveraged.isRhoFirmlyNonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : ℝ} {T : H → H} (hT : IsAveraged α T) :
    IsRhoFirmlyNonexpansive ((1 - α) / α) T := by
  rw [isRhoFirmlyNonexpansive_iff]; intro x y
  rw [show (T x - x) - (T y - y) = -((x - T x) - (y - T y)) by abel, norm_neg]
  exact hT.norm_sub_sq_add_div_le x y

section MetricProjBridges
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For any nonempty closed convex subset $\Omega \subseteq H$ of a real Hilbert space, the
fixed-point set of `Optimization.metricProj Ω` equals $\Omega$. -/
theorem fixedPoints_metricProj_eq {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) : Function.fixedPoints (Optimization.metricProj Ω) = Ω :=
  Set.ext fun _ ↦ Optimization.metricProj_eq_self_iff hne hclosed hconv

/-- For any nonempty closed convex subset $\Omega \subseteq H$ of a real Hilbert space, the range of
`Optimization.metricProj Ω` equals $\Omega$. -/
theorem range_metricProj_eq {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) : Set.range (Optimization.metricProj Ω) = Ω :=
  Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ Optimization.metricProj_mem hne hclosed hconv y,
    fun hx ↦ ⟨x, Optimization.metricProj_eq_self hx⟩⟩

/-- In a real Hilbert space, `Optimization.metricProj Ω` is firmly nonexpansive for every set
$\Omega \subseteq H$. -/
theorem isFirmlyNonexpansive_metricProj (Ω : Set H) :
    IsFirmlyNonexpansive (Optimization.metricProj Ω) :=
  isFirmlyNonexpansive_iff_isCocoercive_one.mpr <| isCocoercive_iff.mpr fun x y ↦ by
    simpa only [one_mul, real_inner_comm] using Optimization.norm_metricProj_sub_sq_le_inner Ω x y

/-- In a real Hilbert space, `Optimization.metricProj Ω` is a cutter for every set
$\Omega \subseteq H$. -/
theorem isCutter_metricProj (Ω : Set H) : IsCutter (Optimization.metricProj Ω) :=
  (isFirmlyNonexpansive_metricProj Ω).isCutter

/-- In a real Hilbert space, `Optimization.metricProj Ω` is $1$-strongly quasi-nonexpansive for
every set $\Omega \subseteq H$. -/
theorem isStronglyQuasiNonexpansive_one_metricProj (Ω : Set H) :
    IsStronglyQuasiNonexpansive 1 (Optimization.metricProj Ω) :=
  (isFirmlyNonexpansive_metricProj Ω).isStronglyQuasiNonexpansive_one

end MetricProjBridges

/-! ### Convexity of Fixed-Point Sets and Strong Demiclosedness at Zero -/

section ConvexFixedPoints
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On any real inner product space, the fixed-point set of a quasi-nonexpansive operator is
convex. -/
theorem IsQuasiNonexpansive.convex_fixedPoints {T : H → H} (hT : IsQuasiNonexpansive T) :
    Convex ℝ (Function.fixedPoints T) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change T (a • z₁ + b • z₂) = a • z₁ + b • z₂
  set w : H := a • z₁ + b • z₂
  have hw₁ : w - z₁ = b • (z₂ - z₁) := by
    calc w - z₁ = (1 - b) • z₁ + b • z₂ - z₁ := by dsimp only [w]; rw [show a = 1 - b by linarith]
      _ = b • (z₂ - z₁) := by rw [sub_smul, one_smul, smul_sub]; abel
  have hw₂ : w - z₂ = -(a • (z₂ - z₁)) := by
    calc w - z₂ = a • z₁ + (1 - a) • z₂ - z₂ := by dsimp only [w]; rw [show b = 1 - a by linarith]
      _ = -(a • (z₂ - z₁)) := by rw [sub_smul, one_smul, smul_sub]; abel
  have hTw₁ : ‖T w - z₁‖ ^ 2 ≤ b ^ 2 * ‖z₂ - z₁‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (isQuasiNonexpansive_iff.mp hT w z₁ hz₁) 2
    rwa [hw₁, norm_smul, Real.norm_of_nonneg hb, mul_pow] at h
  have hTw₂ : ‖T w - z₂‖ ^ 2 ≤ a ^ 2 * ‖z₂ - z₁‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (isQuasiNonexpansive_iff.mp hT w z₂ hz₂) 2
    rwa [hw₂, norm_neg, norm_smul, Real.norm_of_nonneg ha, mul_pow] at h
  have hcomb : T w - w = a • (T w - z₁) + b • (T w - z₂) := by
    calc T w - w = (a + b) • T w - (a • z₁ + b • z₂) := by rw [hab, one_smul]
      _ = a • (T w - z₁) + b • (T w - z₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  have haff := norm_one_sub_smul_add_smul_sq b (T w - z₁) (T w - z₂)
  rw [show 1 - b = a by linarith, ← hcomb, show (T w - z₁) - (T w - z₂) = z₂ - z₁ by abel] at haff
  have hle : ‖T w - w‖ ^ 2 ≤ 0 := by
    have h3 : a * ‖T w - z₁‖ ^ 2 + b * ‖T w - z₂‖ ^ 2 - b * a * ‖z₂ - z₁‖ ^ 2 ≤
        (a * b ^ 2 + b * a ^ 2 - b * a) * ‖z₂ - z₁‖ ^ 2 := by nlinarith
    have hcoef : a * b ^ 2 + b * a ^ 2 - b * a = 0 := by
      rw [show a * b ^ 2 + b * a ^ 2 - b * a = a * b * (a + b - 1) by ring, hab, sub_self, mul_zero]
    rw [hcoef, zero_mul] at h3; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (T w - w)]))

/-- On any real inner product space, the fixed-point set of an $\alpha$-strongly quasi-nonexpansive
operator with $\alpha \ge 0$ is convex. -/
theorem IsStronglyQuasiNonexpansive.convex_fixedPoints {α : ℝ} {T : H → H}
    (hT : IsStronglyQuasiNonexpansive α T) (hα : 0 ≤ α) : Convex ℝ (Function.fixedPoints T) :=
  (hT.isQuasiNonexpansive hα).convex_fixedPoints

/-- On any real inner product space, the fixed-point set of a cutter is convex. -/
theorem IsCutter.convex_fixedPoints {T : H → H} (hT : IsCutter T) :
    Convex ℝ (Function.fixedPoints T) :=
  hT.isQuasiNonexpansive.convex_fixedPoints

end ConvexFixedPoints

section DemiclosedAtZero

/-- An operator $T : H \to H$ on a seminormed additive commutative group is *strongly demiclosed at
zero* (or *demiclosed at zero* in norm) if whenever $x_k \to x^*$ strongly and
$T(x_k) - x_k \to 0$ strongly, the limit $x^*$ belongs to $\mathrm{Fix}(T)$. -/
def IsDemiclosedAtZero {H : Type*} [SeminormedAddCommGroup H] (T : H → H) : Prop :=
  ∀ (x : ℕ → H) (xStar : H),
    Tendsto x atTop (𝓝 xStar) → Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) →
      xStar ∈ Function.fixedPoints T

/-- Definitional equality for `IsDemiclosedAtZero`. -/
theorem isDemiclosedAtZero_def {H : Type*} [SeminormedAddCommGroup H] (T : H → H) :
    IsDemiclosedAtZero T =
      (∀ (x : ℕ → H) (xStar : H),
        Tendsto x atTop (𝓝 xStar) → Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) →
          xStar ∈ Function.fixedPoints T) := rfl

/-- Sequential norm characterization of `IsDemiclosedAtZero`. -/
@[simp, grind =] theorem isDemiclosedAtZero_iff {H : Type*} [SeminormedAddCommGroup H] {T : H → H} :
    IsDemiclosedAtZero T ↔
      ∀ (x : ℕ → H) (xStar : H),
        Tendsto x atTop (𝓝 xStar) → Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) →
          xStar ∈ Function.fixedPoints T := Iff.rfl

/-- Equivalent formulation of `IsDemiclosedAtZero` in terms of residuals $x_k - T(x_k) \to 0$. -/
theorem isDemiclosedAtZero_iff_sub_tendsto_zero {H : Type*} [SeminormedAddCommGroup H] {T : H → H} :
    IsDemiclosedAtZero T ↔
      ∀ (x : ℕ → H) (xStar : H),
        Tendsto x atTop (𝓝 xStar) → Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) →
          xStar ∈ Function.fixedPoints T := by
  rw [isDemiclosedAtZero_iff]
  refine forall₂_congr fun x xStar ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h hres <;> exact h (by simpa only [neg_sub, neg_zero] using hres.neg)

/-- The fixed-point set of an operator that is strongly demiclosed at zero on a seminormed additive
commutative group is closed. -/
theorem IsDemiclosedAtZero.isClosed_fixedPoints {H : Type*} [SeminormedAddCommGroup H]
    {T : H → H} (hT : IsDemiclosedAtZero T) : IsClosed (Function.fixedPoints T) := by
  refine IsSeqClosed.isClosed fun x xStar hx_mem hx_lim ↦
    isDemiclosedAtZero_iff.mp hT x xStar hx_lim ?_
  rw [show (fun k ↦ T (x k) - x k) = fun _ ↦ 0 from
    funext fun k ↦ by rw [Function.mem_fixedPoints_iff.mp (hx_mem k), sub_self]]
  exact tendsto_const_nhds

/-- Every continuous operator on a normed additive commutative group is strongly demiclosed at
zero. -/
theorem _root_.Continuous.isDemiclosedAtZero {H : Type*} [NormedAddCommGroup H]
    {T : H → H} (hT : Continuous T) : IsDemiclosedAtZero T := by
  rw [isDemiclosedAtZero_iff]; intro x xStar hx hres
  exact sub_eq_zero.mp (tendsto_nhds_unique (((hT.tendsto xStar).comp hx).sub hx) hres)

/-- Every Lipschitz operator on a normed additive commutative group is strongly demiclosed at
zero. -/
theorem _root_.LipschitzWith.isDemiclosedAtZero {H : Type*} [NormedAddCommGroup H]
    {K : ℝ≥0} {T : H → H} (hT : LipschitzWith K T) : IsDemiclosedAtZero T :=
  hT.continuous.isDemiclosedAtZero

/-- Every weakly demiclosed operator at zero on a real inner product space is strongly demiclosed at
zero. -/
theorem IsWeaklyDemiclosedAtZero.isDemiclosedAtZero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} (hT : IsWeaklyDemiclosedAtZero T) :
    IsDemiclosedAtZero T := by
  rw [isDemiclosedAtZero_iff_sub_tendsto_zero]; intro x xStar hx hres
  exact isWeaklyDemiclosedAtZero_iff.mp hT x xStar
    (((toWeakSpaceCLM ℝ H).continuous.tendsto xStar).comp hx) hres

/-- On a finite-dimensional real inner product space, strong demiclosedness at zero and weak
demiclosedness at zero are equivalent. -/
theorem isDemiclosedAtZero_iff_isWeaklyDemiclosedAtZero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {T : H → H} :
    IsDemiclosedAtZero T ↔ IsWeaklyDemiclosedAtZero T := by
  refine ⟨fun hT ↦ isWeaklyDemiclosedAtZero_iff.mpr fun x xStar hx_weak hres ↦ ?_,
    IsWeaklyDemiclosedAtZero.isDemiclosedAtZero⟩
  let b := Module.Basis.ofVectorSpace ℝ H
  let e : H ≃L[ℝ] (Module.Basis.ofVectorSpaceIndex ℝ H → ℝ) :=
    b.equivFun.toContinuousLinearEquiv
  have hcoord : Tendsto (fun k ↦ e (x k)) atTop (𝓝 (e xStar)) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      let f : StrongDual ℝ H :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp e.toContinuousLinearMap
      exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) f
  have hx_strong : Tendsto x atTop (𝓝 xStar) := by
    have hlim := (e.symm.continuous.tendsto (e xStar)).comp hcoord
    rw [e.symm_apply_apply] at hlim
    exact hlim.congr fun k ↦ e.symm_apply_apply (x k)
  exact isDemiclosedAtZero_iff_sub_tendsto_zero.mp hT x xStar hx_strong hres

end DemiclosedAtZero

/-! ### Composition and Convex-Combination Closure of SQNE Operators -/

section CompositionClosure

/-- Finite composition `L.foldr Function.comp id` preserves $1$-Lipschitz continuity on any
seminormed additive commutative group. -/
theorem lipschitzWith_one_foldr_comp {H : Type*} [SeminormedAddCommGroup H]
    {L : List (H → H)} (hL : ∀ T ∈ L, LipschitzWith 1 T) :
    LipschitzWith 1 (L.foldr Function.comp id) := by
  induction L with
  | nil => exact LipschitzWith.id
  | cons T Ts ih =>
    simpa only [List.foldr_cons, one_mul] using
      (hL T List.mem_cons_self).comp (ih fun S hS ↦ hL S (List.mem_cons_of_mem T hS))

variable {H : Type*} [NormedAddCommGroup H]

/-- Asymmetric fixed-point intersection identity for binary composition: if $T_1$ is
$\rho_1$-strongly quasi-nonexpansive with $\rho_1 > 0$, $T_2$ is quasi-nonexpansive, and
$\mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2) \ne \emptyset$, then
$\mathrm{Fix}(T_2 \circ T_1) = \mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2)$. -/
theorem fixedPoints_comp_of_isStronglyQuasiNonexpansive_of_isQuasiNonexpansive
    {ρ₁ : ℝ} {T₁ T₂ : H → H} (hT₁ : IsStronglyQuasiNonexpansive ρ₁ T₁) (hρ₁ : 0 < ρ₁)
    (hT₂ : IsQuasiNonexpansive T₂)
    (hfix : (Function.fixedPoints T₁ ∩ Function.fixedPoints T₂).Nonempty) :
    Function.fixedPoints (T₂ ∘ T₁) = Function.fixedPoints T₁ ∩ Function.fixedPoints T₂ := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, Function.comp_apply, Set.mem_inter_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨hx₁, hx₂⟩ ↦ by rw [hx₁, hx₂]⟩
  obtain ⟨z, hz₁, hz₂⟩ := hfix
  have h2 : ‖x - z‖ ≤ ‖T₁ x - z‖ := by
    simpa only [hx] using isQuasiNonexpansive_iff.mp hT₂ (T₁ x) z hz₂
  have h2sq : ‖x - z‖ ^ 2 ≤ ‖T₁ x - z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h1 := isStronglyQuasiNonexpansive_iff.mp hT₁ x z hz₁
  have hsq0 : ‖x - T₁ x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hρ₁
  have hx₁ : T₁ x = x :=
    (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - T₁ x)]))).symm
  exact ⟨hx₁, by rwa [hx₁] at hx⟩

/-- Dual asymmetric fixed-point intersection identity for binary composition: if $T_1$ is
quasi-nonexpansive, $T_2$ is $\rho_2$-strongly quasi-nonexpansive with $\rho_2 > 0$, and
$\mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2) \ne \emptyset$, then
$\mathrm{Fix}(T_2 \circ T_1) = \mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2)$. -/
theorem fixedPoints_comp_of_isQuasiNonexpansive_of_isStronglyQuasiNonexpansive
    {ρ₂ : ℝ} {T₁ T₂ : H → H} (hT₁ : IsQuasiNonexpansive T₁)
    (hT₂ : IsStronglyQuasiNonexpansive ρ₂ T₂) (hρ₂ : 0 < ρ₂)
    (hfix : (Function.fixedPoints T₁ ∩ Function.fixedPoints T₂).Nonempty) :
    Function.fixedPoints (T₂ ∘ T₁) = Function.fixedPoints T₁ ∩ Function.fixedPoints T₂ := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, Function.comp_apply, Set.mem_inter_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨hx₁, hx₂⟩ ↦ by rw [hx₁, hx₂]⟩
  obtain ⟨z, hz₁, hz₂⟩ := hfix
  have h1sq : ‖T₁ x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (isQuasiNonexpansive_iff.mp hT₁ x z hz₁) 2
  have h2 := isStronglyQuasiNonexpansive_iff.mp hT₂ (T₁ x) z hz₂
  rw [hx] at h2
  have hsq0 : ‖T₁ x - x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hρ₂
  have hx₁ : T₁ x = x :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (T₁ x - x)]))
  exact ⟨hx₁, by rwa [hx₁] at hx⟩

/-- Fixed-point intersection identity for the composition of two strongly quasi-nonexpansive
operators with positive parameters and nonempty common fixed-point set. -/
theorem fixedPoints_comp_of_isStronglyQuasiNonexpansive {ρ₁ ρ₂ : ℝ} {T₁ T₂ : H → H}
    (hT₁ : IsStronglyQuasiNonexpansive ρ₁ T₁) (hT₂ : IsStronglyQuasiNonexpansive ρ₂ T₂)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hfix : (Function.fixedPoints T₁ ∩ Function.fixedPoints T₂).Nonempty) :
    Function.fixedPoints (T₂ ∘ T₁) = Function.fixedPoints T₁ ∩ Function.fixedPoints T₂ :=
  fixedPoints_comp_of_isStronglyQuasiNonexpansive_of_isQuasiNonexpansive hT₁ hρ₁
    (hT₂.isQuasiNonexpansive hρ₂.le) hfix

/-- **Composition closure of strongly quasi-nonexpansive operators**: if $T_1$ is $\rho_1$-strongly
quasi-nonexpansive, $T_2$ is $\rho_2$-strongly quasi-nonexpansive with $\rho_1, \rho_2 > 0$, and
$\mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2) \ne \emptyset$, then $T_2 \circ T_1$ is
$\frac{\rho_1 \rho_2}{\rho_1 + \rho_2}$-strongly quasi-nonexpansive. -/
theorem IsStronglyQuasiNonexpansive.comp {ρ₁ ρ₂ : ℝ} {T₁ T₂ : H → H}
    (hT₂ : IsStronglyQuasiNonexpansive ρ₂ T₂) (hT₁ : IsStronglyQuasiNonexpansive ρ₁ T₁)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hfix : (Function.fixedPoints T₁ ∩ Function.fixedPoints T₂).Nonempty) :
    IsStronglyQuasiNonexpansive (ρ₁ * ρ₂ / (ρ₁ + ρ₂)) (T₂ ∘ T₁) := by
  have hfp := fixedPoints_comp_of_isStronglyQuasiNonexpansive hT₁ hT₂ hρ₁ hρ₂ hfix
  rw [isStronglyQuasiNonexpansive_iff, hfp]
  rintro x z ⟨hz₁, hz₂⟩
  have h1 := isStronglyQuasiNonexpansive_iff.mp hT₁ x z hz₁
  have h2 := isStronglyQuasiNonexpansive_iff.mp hT₂ (T₁ x) z hz₂
  set a : ℝ := ‖x - T₁ x‖; set b : ℝ := ‖T₁ x - T₂ (T₁ x)‖
  have htri_sq : ‖x - (T₂ ∘ T₁) x‖ ^ 2 ≤ (a + b) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [Function.comp_apply, sub_add_sub_cancel] using
        norm_add_le (x - T₁ x) (T₁ x - T₂ (T₁ x))) 2
  have hsum_pos : 0 < ρ₁ + ρ₂ := add_pos hρ₁ hρ₂
  have hcs : ρ₁ * ρ₂ * (a + b) ^ 2 ≤ (ρ₁ + ρ₂) * (ρ₁ * a ^ 2 + ρ₂ * b ^ 2) := by
    linarith [sq_nonneg (ρ₁ * a - ρ₂ * b)]
  have hdiv : ρ₁ * ρ₂ / (ρ₁ + ρ₂) * ‖x - (T₂ ∘ T₁) x‖ ^ 2 ≤ ρ₁ * a ^ 2 + ρ₂ * b ^ 2 := by
    calc ρ₁ * ρ₂ / (ρ₁ + ρ₂) * ‖x - (T₂ ∘ T₁) x‖ ^ 2
        ≤ ρ₁ * ρ₂ / (ρ₁ + ρ₂) * (a + b) ^ 2 :=
          mul_le_mul_of_nonneg_left htri_sq (div_nonneg (mul_pos hρ₁ hρ₂).le hsum_pos.le)
      _ = (ρ₁ * ρ₂ * (a + b) ^ 2) / (ρ₁ + ρ₂) := by ring
      _ ≤ ρ₁ * a ^ 2 + ρ₂ * b ^ 2 := (div_le_iff₀ hsum_pos).mpr (by linarith)
  simp only [Function.comp_apply] at hdiv ⊢; linarith

/-- Existential positivity form of composition closure for two strongly quasi-nonexpansive
operators with nonempty common fixed-point set. -/
theorem exists_pos_isStronglyQuasiNonexpansive_comp {ρ₁ ρ₂ : ℝ} {T₁ T₂ : H → H}
    (hT₁ : IsStronglyQuasiNonexpansive ρ₁ T₁) (hT₂ : IsStronglyQuasiNonexpansive ρ₂ T₂)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hfix : (Function.fixedPoints T₁ ∩ Function.fixedPoints T₂).Nonempty) :
    ∃ ρ > 0, IsStronglyQuasiNonexpansive ρ (T₂ ∘ T₁) :=
  ⟨ρ₁ * ρ₂ / (ρ₁ + ρ₂), div_pos (mul_pos hρ₁ hρ₂) (add_pos hρ₁ hρ₂), hT₂.comp hT₁ hρ₁ hρ₂ hfix⟩

private lemma fixedPoints_and_sqne_foldr_comp {L : List (H → H)} (hL : L ≠ [])
    (hSQNE : ∀ T ∈ L, ∃ ρ > 0, IsStronglyQuasiNonexpansive ρ T)
    (hfix : (⋂ T ∈ L, Function.fixedPoints T).Nonempty) :
    Function.fixedPoints (L.foldr Function.comp id) = (⋂ T ∈ L, Function.fixedPoints T) ∧
      ∃ ρ > 0, IsStronglyQuasiNonexpansive ρ (L.foldr Function.comp id) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons T Ts ih =>
    rcases Ts with _ | ⟨S, Ss⟩
    · simp only [List.foldr_cons, List.foldr_nil, Function.comp_id, List.mem_singleton,
        Set.iInter_iInter_eq_left]
      exact ⟨trivial, hSQNE T List.mem_cons_self⟩
    · have hTs_ne : S :: Ss ≠ [] := List.cons_ne_nil S Ss
      have hSQNE_Ts : ∀ U ∈ S :: Ss, ∃ ρ > 0, IsStronglyQuasiNonexpansive ρ U :=
        fun U hU ↦ hSQNE U (List.mem_cons_of_mem T hU)
      obtain ⟨z, hz⟩ := hfix
      have hz_T : z ∈ Function.fixedPoints T := (Set.mem_iInter₂.mp hz) T List.mem_cons_self
      have hz_Ts : z ∈ ⋂ U ∈ S :: Ss, Function.fixedPoints U :=
        Set.mem_iInter₂.mpr fun U hU ↦ (Set.mem_iInter₂.mp hz) U (List.mem_cons_of_mem T hU)
      obtain ⟨ih_fp, ρ₁, hρ₁, hTs_s⟩ := ih hTs_ne hSQNE_Ts ⟨z, hz_Ts⟩
      obtain ⟨ρ₂, hρ₂, hT_s⟩ := hSQNE T List.mem_cons_self
      have hcommon : (Function.fixedPoints ((S :: Ss).foldr Function.comp id) ∩
          Function.fixedPoints T).Nonempty := ⟨z, ih_fp.symm ▸ hz_Ts, hz_T⟩
      refine ⟨?_, exists_pos_isStronglyQuasiNonexpansive_comp hTs_s hT_s hρ₁ hρ₂ hcommon⟩
      rw [List.foldr_cons,
        fixedPoints_comp_of_isStronglyQuasiNonexpansive hTs_s hT_s hρ₁ hρ₂ hcommon, ih_fp]
      ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, List.mem_cons]
      exact ⟨fun ⟨h1, h2⟩ U hU ↦ hU.elim (fun hUT ↦ hUT ▸ h2) (h1 U),
        fun h ↦ ⟨fun U hU ↦ h U (Or.inr hU), h T (Or.inl rfl)⟩⟩

/-- Fixed-point set of a finite nonempty list composition `L.foldr Function.comp id` of strongly
quasi-nonexpansive operators with positive parameters and nonempty common fixed-point set. -/
theorem fixedPoints_foldr_comp_of_isStronglyQuasiNonexpansive {L : List (H → H)} (hL : L ≠ [])
    (hSQNE : ∀ T ∈ L, ∃ ρ > 0, IsStronglyQuasiNonexpansive ρ T)
    (hfix : (⋂ T ∈ L, Function.fixedPoints T).Nonempty) :
    Function.fixedPoints (L.foldr Function.comp id) = ⋂ T ∈ L, Function.fixedPoints T :=
  (fixedPoints_and_sqne_foldr_comp hL hSQNE hfix).1

/-- Finite nonempty list composition `L.foldr Function.comp id` of strongly quasi-nonexpansive
operators with positive parameters and nonempty common fixed-point set is itself $\rho$-strongly
quasi-nonexpansive for some $\rho > 0$. -/
theorem exists_pos_isStronglyQuasiNonexpansive_foldr_comp {L : List (H → H)} (hL : L ≠ [])
    (hSQNE : ∀ T ∈ L, ∃ ρ > 0, IsStronglyQuasiNonexpansive ρ T)
    (hfix : (⋂ T ∈ L, Function.fixedPoints T).Nonempty) :
    ∃ ρ > 0, IsStronglyQuasiNonexpansive ρ (L.foldr Function.comp id) :=
  (fixedPoints_and_sqne_foldr_comp hL hSQNE hfix).2

end CompositionClosure

section AlternatingProjections
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For two nonempty closed convex subsets $\Omega_1, \Omega_2 \subseteq H$ of a real Hilbert space
with $\Omega_1 \cap \Omega_2 \ne \emptyset$, the alternating-projection operator
$P_{\Omega_2} \circ P_{\Omega_1}$ has fixed-point set $\Omega_1 \cap \Omega_2$. -/
theorem fixedPoints_comp_metricProj_eq {Ω₁ Ω₂ : Set H}
    (hne₁ : Ω₁.Nonempty) (hclosed₁ : IsClosed Ω₁) (hconv₁ : Convex ℝ Ω₁)
    (hne₂ : Ω₂.Nonempty) (hclosed₂ : IsClosed Ω₂) (hconv₂ : Convex ℝ Ω₂)
    (hinter : (Ω₁ ∩ Ω₂).Nonempty) :
    Function.fixedPoints (Optimization.metricProj Ω₂ ∘ Optimization.metricProj Ω₁) = Ω₁ ∩ Ω₂ := by
  have hfp₁ := fixedPoints_metricProj_eq hne₁ hclosed₁ hconv₁
  have hfp₂ := fixedPoints_metricProj_eq hne₂ hclosed₂ hconv₂
  rw [fixedPoints_comp_of_isStronglyQuasiNonexpansive
    (isStronglyQuasiNonexpansive_one_metricProj Ω₁)
    (isStronglyQuasiNonexpansive_one_metricProj Ω₂)
    zero_lt_one zero_lt_one (by rwa [hfp₁, hfp₂]), hfp₁, hfp₂]

/-- For two nonempty closed convex subsets $\Omega_1, \Omega_2 \subseteq H$ of a real Hilbert space
with $\Omega_1 \cap \Omega_2 \ne \emptyset$, the alternating-projection operator
$P_{\Omega_2} \circ P_{\Omega_1}$ is $(1/2)$-strongly quasi-nonexpansive. -/
theorem isStronglyQuasiNonexpansive_half_comp_metricProj {Ω₁ Ω₂ : Set H}
    (hne₁ : Ω₁.Nonempty) (hclosed₁ : IsClosed Ω₁) (hconv₁ : Convex ℝ Ω₁)
    (hne₂ : Ω₂.Nonempty) (hclosed₂ : IsClosed Ω₂) (hconv₂ : Convex ℝ Ω₂)
    (hinter : (Ω₁ ∩ Ω₂).Nonempty) :
    IsStronglyQuasiNonexpansive (1 / 2)
      (Optimization.metricProj Ω₂ ∘ Optimization.metricProj Ω₁) := by
  have hfp₁ := fixedPoints_metricProj_eq hne₁ hclosed₁ hconv₁
  have hfp₂ := fixedPoints_metricProj_eq hne₂ hclosed₂ hconv₂
  simpa only [mul_one, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using
    (isStronglyQuasiNonexpansive_one_metricProj Ω₂).comp
      (isStronglyQuasiNonexpansive_one_metricProj Ω₁) zero_lt_one zero_lt_one
      (by rwa [hfp₁, hfp₂])

end AlternatingProjections

section ConvexCombinationClosure

/-- Convex combinations $\sum_i \omega_i T_i$ with $\omega_i \ge 0$ and $\sum_i \omega_i = 1$
preserve $1$-Lipschitz continuity on any real seminormed space. -/
theorem lipschitzWith_one_univ_sum_smul {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} [Fintype ι] {ω : ι → ℝ} {T : ι → H → H}
    (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i, ω i = 1) (hT : ∀ i, LipschitzWith 1 (T i)) :
    LipschitzWith 1 (fun x ↦ ∑ i, ω i • T i x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : ι, ‖ω i • T i x - ω i • T i y‖ ≤ ω i * ‖x - y‖ := fun i ↦ by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hω0 i)]
    refine mul_le_mul_of_nonneg_left ?_ (hω0 i)
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa only [NNReal.coe_one, one_mul] using (hT i).dist_le_mul x y
  calc ‖∑ i : ι, (ω i • T i x - ω i • T i y)‖
      ≤ ∑ i : ι, ‖ω i • T i x - ω i • T i y‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ω i * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ‖x - y‖ := by rw [← Finset.sum_mul, hω1, one_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Affine squared-norm variance identity** on a real inner product space: whenever
$\sum_{i \in \iota} \omega_i = 1$,
$\|\sum_i \omega_i v_i\|^2 + \sum_i \omega_i \|v_i - \sum_j \omega_j v_j\|^2 =
\sum_i \omega_i \|v_i\|^2$. -/
theorem norm_sum_smul_sq_add_sum_mul_norm_sub_sq {ι : Type*} [Fintype ι]
    {ω : ι → ℝ} (hω1 : ∑ i, ω i = 1) (v : ι → H) :
    ‖∑ i, ω i • v i‖ ^ 2 + ∑ i, ω i * ‖v i - ∑ j, ω j • v j‖ ^ 2 = ∑ i, ω i * ‖v i‖ ^ 2 := by
  set m : H := ∑ j, ω j • v j
  have hexp : ∀ i : ι,
      ω i * ‖v i - m‖ ^ 2 = ω i * ‖v i‖ ^ 2 - 2 * ⟪ω i • v i, m⟫_ℝ + ω i * ‖m‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real (v i) m, real_inner_smul_left]; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
    show ∑ i : ι, ω i • v i = m from rfl, real_inner_self_eq_norm_sq, ← Finset.sum_mul, hω1,
    one_mul]
  ring

private lemma norm_sum_smul_sq_le_sum_mul_norm_sq {ι : Type*} [Fintype ι]
    {ω : ι → ℝ} (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i, ω i = 1) (v : ι → H) :
    ‖∑ i, ω i • v i‖ ^ 2 ≤ ∑ i, ω i * ‖v i‖ ^ 2 := by
  have hvar : 0 ≤ ∑ i, ω i * ‖v i - ∑ j, ω j • v j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω0 i) (sq_nonneg _)
  linarith [norm_sum_smul_sq_add_sum_mul_norm_sub_sq hω1 v]

/-- Fixed-point intersection identity for strictly positive convex combinations of
quasi-nonexpansive operators on a real inner product space with nonempty common fixed-point set. -/
theorem fixedPoints_sum_smul_of_isQuasiNonexpansive {ι : Type*} [Fintype ι]
    {ω : ι → ℝ} {T : ι → H → H} (hω : ∀ i, 0 < ω i) (hω1 : ∑ i, ω i = 1)
    (hT : ∀ i, IsQuasiNonexpansive (T i)) (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    Function.fixedPoints (fun x ↦ ∑ i, ω i • T i x) = ⋂ i, Function.fixedPoints (T i) := by
  ext x; simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_iInter]
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := hfix
    have hz_i : ∀ i, z ∈ Function.fixedPoints (T i) := Set.mem_iInter.mp hz
    have hsum_sub : ∑ i, ω i • (T i x - z) = x - z := by
      simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, hx, ← Finset.sum_smul, hω1, one_smul]
    have hvar := norm_sum_smul_sq_add_sum_mul_norm_sub_sq hω1 (fun i ↦ T i x - z)
    rw [hsum_sub] at hvar
    have hle : ∑ i, ω i * ‖T i x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
      calc ∑ i, ω i * ‖T i x - z‖ ^ 2
          ≤ ∑ i, ω i * ‖x - z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (isQuasiNonexpansive_iff.mp (hT i) x z (hz_i i)) 2)
            (hω i).le
        _ = ‖x - z‖ ^ 2 := by rw [← Finset.sum_mul, hω1, one_mul]
    have hzero_sum : ∑ i, ω i * ‖(T i x - z) - (x - z)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i).le (sq_nonneg _))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hω i).le (sq_nonneg _))).mp hzero_sum
    intro i
    have hi := hall i (Finset.mem_univ i)
    rw [show (T i x - z) - (x - z) = T i x - x by abel] at hi
    exact sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hω i).ne')))
  · intro hx
    calc ∑ i, ω i • T i x = ∑ i, ω i • x := Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
      _ = x := by rw [← Finset.sum_smul, hω1, one_smul]

/-- Fixed-point intersection identity for strictly positive convex combinations of strongly
quasi-nonexpansive operators with positive parameters and nonempty common fixed-point set. -/
theorem fixedPoints_sum_smul_of_isStronglyQuasiNonexpansive {ι : Type*} [Fintype ι]
    {ω ρ : ι → ℝ} {T : ι → H → H} (hω : ∀ i, 0 < ω i) (hω1 : ∑ i, ω i = 1)
    (hρ : ∀ i, 0 < ρ i) (hT : ∀ i, IsStronglyQuasiNonexpansive (ρ i) (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    Function.fixedPoints (fun x ↦ ∑ i, ω i • T i x) = ⋂ i, Function.fixedPoints (T i) :=
  fixedPoints_sum_smul_of_isQuasiNonexpansive hω hω1
    (fun i ↦ (hT i).isQuasiNonexpansive (hρ i).le) hfix

/-- **Convex-combination closure of strongly quasi-nonexpansive operators**: for a finite nonempty
family of $\rho_i$-strongly quasi-nonexpansive operators ($\rho_i > 0$) on a real inner product
space with common fixed points and strictly positive weights $\omega_i > 0$ summing to $1$, the
convex combination $\sum_i \omega_i T_i$ is $\bigl(\min_i \rho_i\bigr)$-strongly
quasi-nonexpansive. -/
theorem isStronglyQuasiNonexpansive_sum_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {ω ρ : ι → ℝ} {T : ι → H → H} (hω : ∀ i, 0 < ω i) (hω1 : ∑ i, ω i = 1)
    (hρ : ∀ i, 0 < ρ i) (hT : ∀ i, IsStronglyQuasiNonexpansive (ρ i) (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    IsStronglyQuasiNonexpansive (Finset.univ.inf' Finset.univ_nonempty ρ)
      (fun x ↦ ∑ i, ω i • T i x) := by
  set ρMin : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ
  have hρMin_pos : 0 < ρMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hρ i
  rw [isStronglyQuasiNonexpansive_iff,
    fixedPoints_sum_smul_of_isStronglyQuasiNonexpansive hω hω1 hρ hT hfix]
  intro x z hz
  have hz_i : ∀ i, z ∈ Function.fixedPoints (T i) := Set.mem_iInter.mp hz
  have hj₁ : ‖(∑ i, ω i • T i x) - z‖ ^ 2 ≤ ∑ i, ω i * ‖T i x - z‖ ^ 2 := by
    rw [show (∑ i, ω i • T i x) - z = ∑ i, ω i • (T i x - z) by
      simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hω1, one_smul]]
    exact norm_sum_smul_sq_le_sum_mul_norm_sq (fun i ↦ (hω i).le) hω1 _
  have hj₂ : ρMin * ‖x - ∑ i, ω i • T i x‖ ^ 2 ≤ ∑ i, ω i * (ρ i * ‖x - T i x‖ ^ 2) := by
    calc ρMin * ‖x - ∑ i, ω i • T i x‖ ^ 2
        ≤ ρMin * ∑ i, ω i * ‖x - T i x‖ ^ 2 := by
          rw [show x - ∑ i, ω i • T i x = ∑ i, ω i • (x - T i x) by
            simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hω1, one_smul]]
          exact mul_le_mul_of_nonneg_left
            (norm_sum_smul_sq_le_sum_mul_norm_sq (fun i ↦ (hω i).le) hω1 _) hρMin_pos.le
      _ = ∑ i, ω i * (ρMin * ‖x - T i x‖ ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, ω i * (ρ i * ‖x - T i x‖ ^ 2) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Finset.inf'_le ρ (Finset.mem_univ i)) (sq_nonneg _))
            (hω i).le
  have hsum_sqne : ∑ i, ω i * (‖T i x - z‖ ^ 2 + ρ i * ‖x - T i x‖ ^ 2) ≤ ‖x - z‖ ^ 2 := by
    calc ∑ i, ω i * (‖T i x - z‖ ^ 2 + ρ i * ‖x - T i x‖ ^ 2)
        ≤ ∑ i, ω i * ‖x - z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (isStronglyQuasiNonexpansive_iff.mp (hT i) x z (hz_i i)) (hω i).le
      _ = ‖x - z‖ ^ 2 := by rw [← Finset.sum_mul, hω1, one_mul]
  have hsplit : ∑ i, ω i * (‖T i x - z‖ ^ 2 + ρ i * ‖x - T i x‖ ^ 2) =
      (∑ i, ω i * ‖T i x - z‖ ^ 2) + ∑ i, ω i * (ρ i * ‖x - T i x‖ ^ 2) := by
    simp_rw [mul_add]; exact Finset.sum_add_distrib
  linarith

/-- Existential positivity form of convex-combination closure for strongly quasi-nonexpansive
operators with nonempty common fixed-point set. -/
theorem exists_pos_isStronglyQuasiNonexpansive_sum_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {ω ρ : ι → ℝ} {T : ι → H → H} (hω : ∀ i, 0 < ω i) (hω1 : ∑ i, ω i = 1)
    (hρ : ∀ i, 0 < ρ i) (hT : ∀ i, IsStronglyQuasiNonexpansive (ρ i) (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    ∃ ρComb > 0, IsStronglyQuasiNonexpansive ρComb (fun x ↦ ∑ i, ω i • T i x) :=
  ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hρ i,
    isStronglyQuasiNonexpansive_sum_smul hω hω1 hρ hT hfix⟩

end ConvexCombinationClosure

/-! ### Maingé's Maximum-Index Sequence for Non-Monotone Real Sequences -/

section MaingeIndex

/-- **Maingé's maximum-index sequence**: for a real sequence $a : \mathbb{N} \to \mathbb{R}$, a base
index $n_0 \in \mathbb{N}$, and $n \in \mathbb{N}$, `maingeIndex a n₀ n` selects the largest index
$k \in [n_0, n]$ satisfying $a_k < a_{k+1}$, and defaults to $n_0$ when no such index exists. -/
noncomputable def maingeIndex (a : ℕ → ℝ) (n₀ n : ℕ) : ℕ :=
  if h : ((Finset.Icc n₀ n).filter (fun k ↦ a k < a (k + 1))).Nonempty then
    ((Finset.Icc n₀ n).filter (fun k ↦ a k < a (k + 1))).max' h
  else
    n₀

/-- Definitional unfolding of `maingeIndex`. -/
theorem maingeIndex_def (a : ℕ → ℝ) (n₀ n : ℕ) :
    maingeIndex a n₀ n =
      if h : ((Finset.Icc n₀ n).filter (fun k ↦ a k < a (k + 1))).Nonempty then
        ((Finset.Icc n₀ n).filter (fun k ↦ a k < a (k + 1))).max' h
      else
        n₀ := rfl

private lemma maingeFilter_nonempty {a : ℕ → ℝ} {n₀ n : ℕ}
    (h₀ : a n₀ < a (n₀ + 1)) (hn : n₀ ≤ n) :
    ((Finset.Icc n₀ n).filter (fun k ↦ a k < a (k + 1))).Nonempty :=
  ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, h₀⟩⟩

private lemma maingeIndex_mem_filter {a : ℕ → ℝ} {n₀ n : ℕ}
    (h₀ : a n₀ < a (n₀ + 1)) (hn : n₀ ≤ n) :
    maingeIndex a n₀ n ∈ (Finset.Icc n₀ n).filter (fun k ↦ a k < a (k + 1)) := by
  have hne := maingeFilter_nonempty h₀ hn
  rw [maingeIndex_def, dite_eq_left hne]
  exact Finset.max'_mem _ hne

/-- If $a_{n_0} < a_{n_0 + 1}$ and $n_0 \le n$, then $n_0 \le \mathrm{maingeIndex}(a, n_0, n)$. -/
theorem le_maingeIndex {a : ℕ → ℝ} {n₀ n : ℕ} (h₀ : a n₀ < a (n₀ + 1)) (hn : n₀ ≤ n) :
    n₀ ≤ maingeIndex a n₀ n :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (maingeIndex_mem_filter h₀ hn)).1).1

/-- If $a_{n_0} < a_{n_0 + 1}$ and $n_0 \le n$, then $\mathrm{maingeIndex}(a, n_0, n) \le n$. -/
theorem maingeIndex_le {a : ℕ → ℝ} {n₀ n : ℕ} (h₀ : a n₀ < a (n₀ + 1)) (hn : n₀ ≤ n) :
    maingeIndex a n₀ n ≤ n :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (maingeIndex_mem_filter h₀ hn)).1).2

/-- If $a_{n_0} < a_{n_0 + 1}$ and $n_0 \le n$, then $\tau = \mathrm{maingeIndex}(a, n_0, n)$
satisfies the strict ascent step $a_\tau < a_{\tau + 1}$. -/
theorem lt_succ_maingeIndex {a : ℕ → ℝ} {n₀ n : ℕ} (h₀ : a n₀ < a (n₀ + 1)) (hn : n₀ ≤ n) :
    a (maingeIndex a n₀ n) < a (maingeIndex a n₀ n + 1) :=
  (Finset.mem_filter.mp (maingeIndex_mem_filter h₀ hn)).2

/-- Non-strict ascent bound $a_\tau \le a_{\tau + 1}$ at $\tau = \mathrm{maingeIndex}(a, n_0, n)$
for $n \ge n_0$ when $a_{n_0} < a_{n_0 + 1}$. -/
theorem le_succ_maingeIndex {a : ℕ → ℝ} {n₀ n : ℕ} (h₀ : a n₀ < a (n₀ + 1)) (hn : n₀ ≤ n) :
    a (maingeIndex a n₀ n) ≤ a (maingeIndex a n₀ n + 1) :=
  (lt_succ_maingeIndex h₀ hn).le

/-- Dominant tail bound of Maingé's index sequence: if $a_{n_0} < a_{n_0 + 1}$ and $n_0 \le n$,
then $a_n \le a_{\tau + 1}$ where $\tau = \mathrm{maingeIndex}(a, n_0, n)$. -/
theorem le_apply_succ_maingeIndex {a : ℕ → ℝ} {n₀ n : ℕ} (h₀ : a n₀ < a (n₀ + 1))
    (hn : n₀ ≤ n) : a n ≤ a (maingeIndex a n₀ n + 1) := by
  set τ := maingeIndex a n₀ n
  rcases eq_or_lt_of_le (maingeIndex_le h₀ hn) with hτeq | hτlt
  · rw [← hτeq]; exact le_succ_maingeIndex h₀ hn
  · have hdesc : ∀ k, τ + 1 ≤ k → k < n → a (k + 1) ≤ a k := by
      intro k hk₁ hk₂; by_contra hnot; push Not at hnot
      have hne := maingeFilter_nonempty h₀ hn
      have hk_mem : k ∈ (Finset.Icc n₀ n).filter (fun m ↦ a m < a (m + 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans (le_maingeIndex h₀ hn) (by omega),
          hk₂.le⟩, hnot⟩
      have hk_le : k ≤ τ := by
        dsimp only [τ]; rw [maingeIndex_def, dite_eq_left hne]; exact Finset.le_max' _ k hk_mem
      omega
    have hind : ∀ m, τ + 1 ≤ m → m ≤ n → a m ≤ a (τ + 1) := by
      intro m hm₁; induction m, hm₁ using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hm ih =>
        intro hmn; exact (hdesc m hm (Nat.lt_of_succ_le hmn)).trans (ih (Nat.lt_of_succ_le hmn).le)
    exact hind n hτlt le_rfl

/-- Global monotonicity of `maingeIndex a n₀` on $\mathbb{N}$ when $a_{n_0} < a_{n_0 + 1}$. -/
theorem monotone_maingeIndex {a : ℕ → ℝ} {n₀ : ℕ} (h₀ : a n₀ < a (n₀ + 1)) :
    Monotone (maingeIndex a n₀) := by
  intro m n hmn
  by_cases hm : n₀ ≤ m
  · have hn : n₀ ≤ n := hm.trans hmn
    have hsub : (Finset.Icc n₀ m).filter (fun k ↦ a k < a (k + 1)) ⊆
        (Finset.Icc n₀ n).filter (fun k ↦ a k < a (k + 1)) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn)
    have hne_n := maingeFilter_nonempty h₀ hn
    rw [maingeIndex_def a n₀ n, dite_eq_left hne_n]
    exact Finset.le_max' _ _ (hsub (maingeIndex_mem_filter h₀ hm))
  · have hemp : ¬ ((Finset.Icc n₀ m).filter (fun k ↦ a k < a (k + 1))).Nonempty := by
      rintro ⟨k, hk⟩; have := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1; omega
    rw [maingeIndex_def a n₀ m, dite_eq_right hemp]
    by_cases hn : n₀ ≤ n
    · exact le_maingeIndex h₀ hn
    · have hemp_n : ¬ ((Finset.Icc n₀ n).filter (fun k ↦ a k < a (k + 1))).Nonempty := by
        rintro ⟨k, hk⟩; have := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1; omega
      rw [maingeIndex_def a n₀ n, dite_eq_right hemp_n]

/-- Monotonicity of `maingeIndex a n₀` on $[n_0, \infty)$ when $a_{n_0} < a_{n_0 + 1}$. -/
theorem monotoneOn_maingeIndex {a : ℕ → ℝ} {n₀ : ℕ} (h₀ : a n₀ < a (n₀ + 1)) :
    MonotoneOn (maingeIndex a n₀) (Set.Ici n₀) :=
  (monotone_maingeIndex h₀).monotoneOn (Set.Ici n₀)

private lemma exists_lt_succ_of_lt {a : ℕ → ℝ} {p q : ℕ} (hpq : p < q) (hlt : a p < a q) :
    ∃ k, p ≤ k ∧ k < q ∧ a k < a (k + 1) := by
  by_contra hno; push Not at hno
  have hle : ∀ m, p ≤ m → m ≤ q → a m ≤ a p := by
    intro m hpm; induction m, hpm using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m hpm ih =>
      intro hmq; exact (hno m hpm (Nat.lt_of_succ_le hmq)).trans (ih (Nat.lt_of_succ_le hmq).le)
  exact not_le_of_gt hlt (hle q hpq.le le_rfl)

/-- If $a$ admits a strictly increasing index map $\varphi : \mathbb{N} \to \mathbb{N}$ with
$a_{\varphi(j)} < a_{\varphi(j+1)}$ for all $j$, then for every $N \in \mathbb{N}$ there exists
$k \ge N$ with $a_k < a_{k+1}$. -/
theorem exists_lt_succ_of_strictMono {a : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hsub : ∀ j, a (φ j) < a (φ (j + 1))) (N : ℕ) :
    ∃ k ≥ N, a k < a (k + 1) := by
  obtain ⟨k, hφk, -, hk⟩ := exists_lt_succ_of_lt (hφ (Nat.lt_succ_self N)) (hsub N)
  exact ⟨k, (hφ.id_le N).trans hφk, hk⟩

/-- If $a$ admits a strictly increasing index map $\varphi : \mathbb{N} \to \mathbb{N}$ with
$a_{\varphi(j)} < a_{\varphi(j+1)}$ for all $j$, then there exists a base index
$n_0 \ge \varphi(0)$ satisfying $a_{n_0} < a_{n_0 + 1}$. -/
theorem exists_le_and_lt_succ_of_strictMono {a : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hsub : ∀ j, a (φ j) < a (φ (j + 1))) :
    ∃ n₀, φ 0 ≤ n₀ ∧ a n₀ < a (n₀ + 1) := by
  obtain ⟨n₀, hn₀, -, hlt⟩ := exists_lt_succ_of_lt (hφ Nat.zero_lt_one) (hsub 0)
  exact ⟨n₀, hn₀, hlt⟩

/-- Whenever a real sequence $a$ satisfies $a_k < a_{k+1}$ for arbitrarily large indices $k$,
Maingé's maximum-index sequence `maingeIndex a n₀` diverges to $+\infty$. -/
theorem tendsto_maingeIndex_atTop {a : ℕ → ℝ} (n₀ : ℕ)
    (hinf : ∀ N, ∃ k ≥ N, a k < a (k + 1)) : Tendsto (maingeIndex a n₀) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨k, hk_ge, hk_lt⟩ := hinf (max n₀ M)
  refine ⟨k, fun n hn ↦ ?_⟩
  have hk_mem : k ∈ (Finset.Icc n₀ n).filter (fun m ↦ a m < a (m + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(le_max_left n₀ M).trans hk_ge, hn⟩, hk_lt⟩
  rw [maingeIndex_def, dite_eq_left ⟨k, hk_mem⟩]
  exact (le_max_right n₀ M).trans (hk_ge.trans (Finset.le_max' _ k hk_mem))

/-- Whenever $a$ increases strictly along a strictly increasing index subsequence $\varphi$,
`maingeIndex a n₀` diverges to $+\infty$ for every base index $n_0 \in \mathbb{N}$. -/
theorem tendsto_maingeIndex_atTop_of_strictMono {a : ℕ → ℝ} {φ : ℕ → ℕ} (n₀ : ℕ)
    (hφ : StrictMono φ) (hsub : ∀ j, a (φ j) < a (φ (j + 1))) :
    Tendsto (maingeIndex a n₀) atTop atTop :=
  tendsto_maingeIndex_atTop n₀ (exists_lt_succ_of_strictMono hφ hsub)

end MaingeIndex

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On any nontrivial real inner product space, the reflection $x \mapsto -x$ is not a cutter. -/
theorem not_isCutter_neg_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] : ¬ IsCutter (fun x : H ↦ -x) := by
  rw [isCutter_iff_isStronglyQuasiNonexpansive_one]
  exact not_isStronglyQuasiNonexpansive_neg_id zero_lt_one

variable (H : Type*) in
/-- Strict separation witness: on every nontrivial real inner product space, the reflection
$x \mapsto -x$ is $1$-Lipschitz, quasi-nonexpansive, strongly demiclosed at zero, and weakly
demiclosed at zero, yet fails to be a cutter. -/
theorem exists_lipschitzWith_one_isDemiclosedAtZero_and_not_isCutter
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ T : H → H, LipschitzWith 1 T ∧ IsQuasiNonexpansive T ∧
      IsDemiclosedAtZero T ∧ IsWeaklyDemiclosedAtZero T ∧ ¬ IsCutter T :=
  ⟨fun x ↦ -x, lipschitzWith_one_neg_id, isQuasiNonexpansive_neg_id,
    lipschitzWith_one_neg_id.isDemiclosedAtZero,
    lipschitzWith_one_neg_id.isWeaklyDemiclosedAtZero, not_isCutter_neg_id⟩

variable (H : Type*) in
/-- Sharpness of the common fixed-point hypothesis $\mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2) \ne
\emptyset$: on any nontrivial real Hilbert space, metric projections onto $\{0\}$ and $\{v\}$
($v \ne 0$) are cutters and $1$-strongly quasi-nonexpansive with disjoint fixed-point sets, yet
both their composition and their equal-weight convex combination admit nonempty fixed-point sets
and therefore violate the fixed-point intersection formulas. -/
theorem exists_isCutter_disjoint_fixedPoints_comp_and_sum_smul_ne
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ T₁ T₂ : H → H,
      IsCutter T₁ ∧ IsCutter T₂ ∧
      IsStronglyQuasiNonexpansive 1 T₁ ∧ IsStronglyQuasiNonexpansive 1 T₂ ∧
      Function.fixedPoints T₁ ∩ Function.fixedPoints T₂ = ∅ ∧
      (Function.fixedPoints (T₂ ∘ T₁)).Nonempty ∧
      Function.fixedPoints (T₂ ∘ T₁) ≠ Function.fixedPoints T₁ ∩ Function.fixedPoints T₂ ∧
      (Function.fixedPoints (fun x ↦ (1 / 2 : ℝ) • T₁ x + (1 / 2 : ℝ) • T₂ x)).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let T₁ : H → H := Optimization.metricProj ({0} : Set H)
  let T₂ : H → H := Optimization.metricProj ({v} : Set H)
  have hT₁_eq : ∀ x : H, T₁ x = 0 := fun x ↦
    Set.mem_singleton_iff.mp (Optimization.metricProj_mem (Set.singleton_nonempty 0)
      isClosed_singleton (convex_singleton 0) x)
  have hT₂_eq : ∀ x : H, T₂ x = v := fun x ↦
    Set.mem_singleton_iff.mp (Optimization.metricProj_mem (Set.singleton_nonempty v)
      isClosed_singleton (convex_singleton v) x)
  have hdisj : Function.fixedPoints T₁ ∩ Function.fixedPoints T₂ = ∅ := by
    rw [fixedPoints_metricProj_eq (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0), fixedPoints_metricProj_eq (Set.singleton_nonempty v) isClosed_singleton
      (convex_singleton v)]
    ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hxv⟩; exact hv hxv.symm
  have hv_comp : v ∈ Function.fixedPoints (T₂ ∘ T₁) := hT₂_eq (T₁ v)
  have hhalf_fp : (1 / 2 : ℝ) • v ∈
      Function.fixedPoints (fun x ↦ (1 / 2 : ℝ) • T₁ x + (1 / 2 : ℝ) • T₂ x) := by
    change (1 / 2 : ℝ) • T₁ ((1 / 2 : ℝ) • v) + (1 / 2 : ℝ) • T₂ ((1 / 2 : ℝ) • v) =
      (1 / 2 : ℝ) • v
    rw [hT₁_eq, hT₂_eq, smul_zero, zero_add]
  exact ⟨T₁, T₂, isCutter_metricProj _, isCutter_metricProj _,
    isStronglyQuasiNonexpansive_one_metricProj _, isStronglyQuasiNonexpansive_one_metricProj _,
    hdisj, ⟨v, hv_comp⟩, hdisj ▸ Set.Nonempty.ne_empty ⟨v, hv_comp⟩, ⟨(1 / 2 : ℝ) • v, hhalf_fp⟩⟩

/-- Non-vacuity witness for Maingé's maximum-index sequence: there exists a non-monotone real
sequence $a : \mathbb{N} \to \mathbb{R}$ and a strictly increasing map
$\varphi : \mathbb{N} \to \mathbb{N}$ such that $a_0 < a_1$, $a_{\varphi(j)} < a_{\varphi(j+1)}$
for all $j$, and `maingeIndex a 0` diverges monotonically to $+\infty$. -/
theorem exists_not_monotone_and_maingeIndex_tendsto_atTop :
    ∃ (a : ℕ → ℝ) (φ : ℕ → ℕ),
      ¬ Monotone a ∧ a 0 < a 1 ∧ StrictMono φ ∧ (∀ j, a (φ j) < a (φ (j + 1))) ∧
      Monotone (maingeIndex a 0) ∧ Tendsto (maingeIndex a 0) atTop atTop := by
  let a : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 0 else (k : ℝ)
  let φ : ℕ → ℕ := fun j ↦ 2 * j + 1
  have ha01 : a 0 < a 1 := by norm_num [a]
  have hnot_mono : ¬ Monotone a := fun hm ↦ by
    have h12 : a 1 ≤ a 2 := hm (by decide : 1 ≤ 2); norm_num [a] at h12
  have hφ : StrictMono φ := fun i j hij ↦ by dsimp only [φ]; omega
  have hsub : ∀ j, a (φ j) < a (φ (j + 1)) := fun j ↦ by
    dsimp only [a, φ]
    rw [ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0),
      ite_eq_right (by omega : ¬ (2 * (j + 1) + 1) % 2 = 0)]
    exact_mod_cast (by omega : 2 * j + 1 < 2 * (j + 1) + 1)
  exact ⟨a, φ, hnot_mono, ha01, hφ, hsub, monotone_maingeIndex ha01,
    tendsto_maingeIndex_atTop_of_strictMono 0 hφ hsub⟩

end Witnesses

end MonotoneOperator
