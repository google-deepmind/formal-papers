module

public import PaperLib.Topology.MetricSpace.NegativeType.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Topology.MetricSpace.NegativeType.GeneralizedRoundness
import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadratic $M$-Constants, Square-Root Embeddings, and $\ell^1$ Negative Type

This module develops the theory of the quadratic $M$-constant (maximal energy on the unit-sum
hyperplane $F_1(X)$), square-root embeddings into inner-product spaces, the Doust–Wolf spectral and
range criteria for finite $M$-constants, the $1$-negative type and Nickolas–Wolf diameter bound for
$\ell^1$ spaces together with the Kelleher–Miller–Osborne–Weston affine-independence theorem, and
the Nickolas–Wolf circumsphere formula. All results hold under standard Lean axioms.

## Main declarations

* `EuclideanSpace.unitSumSet`, `EuclideanSpace.unitSumSet_def`,
  `EuclideanSpace.mem_unitSumSet_iff`, `EuclideanSpace.mem_unitSumSet_iff_sum`,
  `EuclideanSpace.unitSumSet_nonempty`.
* `Metric.IsSqrtEmbedding`, `Metric.isSqrtEmbedding_def`, `Metric.isSqrtEmbedding_iff`,
  `Metric.isSqrtEmbedding_iff_sqrt`, `Metric.isSqrtEmbedding_iff_norm_sub_sq`,
  `Metric.IsSqrtEmbedding.norm_sub`, `Metric.IsSqrtEmbedding.norm_sub_sq`,
  `Metric.IsSqrtEmbedding.injective`, `Metric.IsSqrtEmbedding.comp_isometry`,
  `Metric.IsSqrtEmbedding.isPNegativeType_one`,
  `Metric.IsSqrtEmbedding.isPNegativeType_one_of_rclike`.
* `Metric.quadMConstant`, `Metric.finiteQuadMConstant`, `Metric.quadMConstant_def`,
  `Metric.finiteQuadMConstant_def`, `Metric.zero_le_quadMConstant`, `Metric.quadMConstant_pos`,
  `Metric.quadMConstant_lt_top_iff_bddAbove`,
  `Metric.quadMConstant_eq_coe_finiteQuadMConstant`, `Metric.le_finiteQuadMConstant_of_mem`,
  `IsometryEquiv.quadMConstant_eq`, `IsometryEquiv.finiteQuadMConstant_eq`.
* `Metric.ker_pDistLin_one_le_zeroSumSubmodule`, `Metric.exists_pDistLin_one_eq_allOnes`,
  `Metric.inner_allOnes_eq_of_pDistLin_one_eq_allOnes`,
  `Metric.quadMConstant_lt_top_iff_inner_allOnes_pos`,
  `Metric.finiteQuadMConstant_eq_inv_inner_allOnes`,
  `Metric.quadMConstant_eq_coe_inv_inner_allOnes`,
  `Metric.IsStrictPNegativeType.quadMConstant_lt_top`,
  `Metric.IsStrictPNegativeType.finiteQuadMConstant_eq_inv_inner_inv_distMatrix`.
* `Metric.isPNegativeType_one_piLp`, `Metric.isPNegativeType_one_piLp_real`,
  `Metric.quadMConstant_lt_top_of_isometry_piLp`,
  `Metric.finiteQuadMConstant_le_card_div_four_mul_diam`,
  `Metric.isStrictPNegativeType_one_of_affineIndependent_piLp`.
* `Metric.inner_pDistLin_one_eq_two_mul_sq_sub_norm_sq`,
  `Metric.quadMConstant_lt_top_of_isSqrtEmbedding_sphere`,
  `Metric.finiteQuadMConstant_eq_two_mul_sq_sub_infDist_sq`,
  `Metric.finiteQuadMConstant_eq_two_mul_radius_sq`.
* `Metric.finiteQuadMConstant_pair_zero_one`, `Metric.finiteQuadMConstant_collinear_three`.

## References

* Ian Doust, Anthony Weston, *Beyond trees: the metric geometry of subsets of weighted Hamming
  cubes*, arXiv:2404.06684 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

/-! ### Unit-Sum Hyperplane $F_1$ -/

namespace EuclideanSpace

/-- The unit-sum affine hyperplane $F_1(\iota) = \{\xi \in \mathbb{R}^\iota :
\langle \xi, \mathbf{1} \rangle = 1\}$ in finite-dimensional Euclidean space. -/
def unitSumSet (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {ξ | ⟪ξ, EuclideanSpace.allOnes ι⟫_ℝ = 1}

theorem unitSumSet_def (ι : Type*) [Fintype ι] :
    unitSumSet ι = {ξ | ⟪ξ, EuclideanSpace.allOnes ι⟫_ℝ = 1} := by
  rfl

@[simp, grind =]
theorem mem_unitSumSet_iff {ι : Type*} [Fintype ι] {ξ : EuclideanSpace ℝ ι} :
    ξ ∈ unitSumSet ι ↔ ⟪ξ, EuclideanSpace.allOnes ι⟫_ℝ = 1 :=
  Iff.rfl

/-- Coordinate-sum characterization of membership in the unit-sum hyperplane $F_1(\iota)$. -/
theorem mem_unitSumSet_iff_sum {ι : Type*} [Fintype ι] {ξ : EuclideanSpace ℝ ι} :
    ξ ∈ unitSumSet ι ↔ ∑ i : ι, ξ.ofLp i = 1 := by
  rw [mem_unitSumSet_iff, inner_allOnes_right]

/-- The unit-sum hyperplane $F_1(\iota)$ is nonempty whenever $\iota$ is nonempty. -/
theorem unitSumSet_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] :
    (unitSumSet ι).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨WithLp.toLp 2 (fun i : ι ↦ if i = i₀ then (1 : ℝ) else 0), ?_⟩
  rw [mem_unitSumSet_iff_sum]
  simp

end EuclideanSpace

/-! ### Square-Root Embeddings and $1$-Negative Type -/

namespace Metric

section SqrtEmbedding

/-- A map $\iota : X \to Y$ from a pseudometric space into a seminormed additive commutative
group is a **square-root embedding** if $\lVert \iota(x) - \iota(y)\rVert = d(x, y)^{1/2}$ for
all $x, y \in X$. -/
def IsSqrtEmbedding {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    (ι : X → Y) : Prop :=
  ∀ x y : X, ‖ι x - ι y‖ = dist x y ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `Metric.IsSqrtEmbedding`. -/
theorem isSqrtEmbedding_def {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    (ι : X → Y) :
    IsSqrtEmbedding ι = ∀ x y : X, ‖ι x - ι y‖ = dist x y ^ (1 / 2 : ℝ) := by
  rfl

/-- Characterization of `Metric.IsSqrtEmbedding`. -/
@[simp, grind =]
theorem isSqrtEmbedding_iff {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {ι : X → Y} :
    IsSqrtEmbedding ι ↔ ∀ x y : X, ‖ι x - ι y‖ = dist x y ^ (1 / 2 : ℝ) := by
  rfl

/-- Characterization of `Metric.IsSqrtEmbedding` via `Real.sqrt`. -/
theorem isSqrtEmbedding_iff_sqrt {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {ι : X → Y} :
    IsSqrtEmbedding ι ↔ ∀ x y : X, ‖ι x - ι y‖ = Real.sqrt (dist x y) := by
  simp only [isSqrtEmbedding_iff, Real.sqrt_eq_rpow]

/-- Characterization of `Metric.IsSqrtEmbedding` via squared norms:
$\lVert \iota(x) - \iota(y)\rVert^2 = d(x, y)$ for all $x, y \in X$. -/
theorem isSqrtEmbedding_iff_norm_sub_sq {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] {ι : X → Y} :
    IsSqrtEmbedding ι ↔ ∀ x y : X, ‖ι x - ι y‖ ^ 2 = dist x y := by
  rw [isSqrtEmbedding_iff_sqrt]
  refine forall₂_congr fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, Real.sq_sqrt dist_nonneg]
  · rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- Norm identity $\lVert \iota(x) - \iota(y)\rVert = d(x, y)^{1/2}$ for a square-root
embedding. -/
theorem IsSqrtEmbedding.norm_sub {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {ι : X → Y} (hι : IsSqrtEmbedding ι) (x y : X) :
    ‖ι x - ι y‖ = dist x y ^ (1 / 2 : ℝ) :=
  (isSqrtEmbedding_iff.mp hι) x y

/-- Squared-norm identity $\lVert \iota(x) - \iota(y)\rVert^2 = d(x, y)$ for a square-root
embedding. -/
theorem IsSqrtEmbedding.norm_sub_sq {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {ι : X → Y} (hι : IsSqrtEmbedding ι) (x y : X) :
    ‖ι x - ι y‖ ^ 2 = dist x y :=
  (isSqrtEmbedding_iff_norm_sub_sq.mp hι) x y

/-- Every square-root embedding out of a metric space is injective. -/
theorem IsSqrtEmbedding.injective {X Y : Type*} [MetricSpace X] [SeminormedAddCommGroup Y]
    {ι : X → Y} (hι : IsSqrtEmbedding ι) : Function.Injective ι := fun x y hxy ↦ by
  have hd : dist x y = 0 := by simpa [hxy] using (hι.norm_sub_sq x y).symm
  exact dist_eq_zero.mp hd

/-- Precomposing a square-root embedding with an isometry yields a square-root embedding. -/
theorem IsSqrtEmbedding.comp_isometry {X Y Z : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] [PseudoMetricSpace Z] {ι : X → Y} {f : Z → X}
    (hf : Isometry f) (hι : IsSqrtEmbedding ι) : IsSqrtEmbedding (ι ∘ f) := by
  rw [isSqrtEmbedding_iff]
  intro z₁ z₂
  simpa only [Function.comp_apply, hf.dist_eq] using hι.norm_sub (f z₁) (f z₂)

/-- Every pseudometric space admitting a square-root embedding into a real inner-product space has
$1$-negative type. -/
theorem IsSqrtEmbedding.isPNegativeType_one {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y] {ι : X → Y}
    (hι : IsSqrtEmbedding ι) : IsPNegativeType 1 X := by
  rw [isPNegativeType_iff]
  intro s ξ hξ
  have hsum : ∑ x : s, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  have hquad : ⟪pDistLin 1 s ξ, ξ⟫_ℝ = -2 * ‖∑ x : s, ξ.ofLp x • ι x.val‖ ^ 2 := by
    rw [inner_pDistLin_self]
    have hterm : ∀ x y : s, distPow 1 x y * ξ.ofLp x * ξ.ofLp y =
        (‖ι x.val‖ ^ 2 * ξ.ofLp x * ξ.ofLp y + ‖ι y.val‖ ^ 2 * ξ.ofLp x * ξ.ofLp y) -
          2 * ⟪ξ.ofLp x • ι x.val, ξ.ofLp y • ι y.val⟫_ℝ := fun x y ↦ by
      rw [distPow_one, Subtype.dist_eq, ← hι.norm_sub_sq x.val y.val, norm_sub_sq_real,
        inner_smul_left, inner_smul_right, conj_trivial]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ x : s, ∑ y : s, ‖ι x.val‖ ^ 2 * ξ.ofLp x * ξ.ofLp y) = 0 := by
      have hfac : (∑ x : s, ∑ y : s, ‖ι x.val‖ ^ 2 * ξ.ofLp x * ξ.ofLp y) =
          ∑ x : s, (‖ι x.val‖ ^ 2 * ξ.ofLp x) * ∑ y : s, ξ.ofLp y :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hfac]
      simp_rw [hsum, mul_zero, Finset.sum_const_zero]
    have h2 : (∑ x : s, ∑ y : s, ‖ι y.val‖ ^ 2 * ξ.ofLp x * ξ.ofLp y) = 0 := by
      rw [Finset.sum_comm]
      have hfac : (∑ y : s, ∑ x : s, ‖ι y.val‖ ^ 2 * ξ.ofLp x * ξ.ofLp y) =
          ∑ y : s, (‖ι y.val‖ ^ 2 * ξ.ofLp y) * ∑ x : s, ξ.ofLp x :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hfac]
      simp_rw [hsum, mul_zero, Finset.sum_const_zero]
    have h3 : (∑ x : s, ∑ y : s, 2 * ⟪ξ.ofLp x • ι x.val, ξ.ofLp y • ι y.val⟫_ℝ) =
        2 * ‖∑ x : s, ξ.ofLp x • ι x.val‖ ^ 2 := by
      have hpull : (∑ x : s, ∑ y : s, 2 * ⟪ξ.ofLp x • ι x.val, ξ.ofLp y • ι y.val⟫_ℝ) =
          2 * ∑ x : s, ∑ y : s, ⟪ξ.ofLp x • ι x.val, ξ.ofLp y • ι y.val⟫_ℝ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hpull, ← real_inner_self_eq_norm_sq, sum_inner]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ (inner_sum _ _ _).symm
    rw [h1, h2, h3]
    ring
  rw [hquad]
  nlinarith [sq_nonneg ‖∑ x : s, ξ.ofLp x • ι x.val‖]

/-- Every pseudometric space admitting a square-root embedding into a real or complex
inner-product space (via restriction of scalars to the real inner product) has $1$-negative type.
-/
theorem IsSqrtEmbedding.isPNegativeType_one_of_rclike (𝕜 : Type*) {X Y : Type*} [RCLike 𝕜]
    [PseudoMetricSpace X] [SeminormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    {ι : X → Y} (hι : IsSqrtEmbedding ι) : IsPNegativeType 1 X := by
  let _ : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal 𝕜 Y
  exact hι.isPNegativeType_one

end SqrtEmbedding

/-! ### Quadratic $M$-Constant -/

section QuadMConstant

/-- The extended quadratic $M$-constant
$M(X) = \sup_{\xi \in F_1(X)} \langle D_1 \xi, \xi \rangle$
in $[-\infty, +\infty]$ of a finite pseudometric space $X$. -/
noncomputable def quadMConstant (X : Type*) [PseudoMetricSpace X] [Fintype X] : EReal :=
  sSup ((fun ξ : EuclideanSpace ℝ X ↦ (⟪pDistLin 1 X ξ, ξ⟫_ℝ : EReal)) ''
    EuclideanSpace.unitSumSet X)

/-- The real-valued quadratic $M$-constant
$M_{\mathrm{fin}}(X) = \sup\{\langle D_1 \xi, \xi \rangle : \xi \in F_1(X)\} \in \mathbb{R}$
of a finite pseudometric space $X$. -/
noncomputable def finiteQuadMConstant (X : Type*) [PseudoMetricSpace X] [Fintype X] : ℝ :=
  sSup ((fun ξ : EuclideanSpace ℝ X ↦ ⟪pDistLin 1 X ξ, ξ⟫_ℝ) ''
    EuclideanSpace.unitSumSet X)

/-- Definitional unfolding of `Metric.quadMConstant`. -/
theorem quadMConstant_def (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    quadMConstant X =
      sSup ((fun ξ : EuclideanSpace ℝ X ↦ (⟪pDistLin 1 X ξ, ξ⟫_ℝ : EReal)) ''
        EuclideanSpace.unitSumSet X) := by
  rfl

/-- Definitional unfolding of `Metric.finiteQuadMConstant`. -/
theorem finiteQuadMConstant_def (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    finiteQuadMConstant X =
      sSup ((fun ξ : EuclideanSpace ℝ X ↦ ⟪pDistLin 1 X ξ, ξ⟫_ℝ) ''
        EuclideanSpace.unitSumSet X) := by
  rfl

private noncomputable def basisVec {ι : Type*} (w : ι) : EuclideanSpace ℝ ι := by
  classical
  exact WithLp.toLp 2 fun z ↦ if z = w then (1 : ℝ) else 0

private lemma basisVec_mem_unitSumSet {ι : Type*} [Fintype ι] (w : ι) :
    basisVec w ∈ EuclideanSpace.unitSumSet ι := by
  rw [EuclideanSpace.mem_unitSumSet_iff_sum]
  unfold basisVec
  classical
  simp

private lemma inner_pDistLin_basisVec {X : Type*} [PseudoMetricSpace X] [Fintype X] (p : ℝ)
    (u v : X) : ⟪pDistLin p X (basisVec u), basisVec v⟫_ℝ = distPow p v u := by
  unfold basisVec
  classical
  rw [inner_pDistLin_eq_sum]
  have h1 : ∀ x : X, (∑ y : X, distPow p x y * (if y = u then (1 : ℝ) else 0) *
      (if x = v then (1 : ℝ) else 0)) = if x = v then distPow p x u else 0 := fun x ↦ by
    by_cases hx : x = v <;> simp [hx]
  simp_rw [h1]
  simp

private noncomputable def midpointVec {X : Type*} (x₀ x₁ : X) : EuclideanSpace ℝ X :=
  (2⁻¹ : ℝ) • (basisVec x₀ + basisVec x₁)

private lemma midpointVec_mem_unitSumSet {X : Type*} [Fintype X] (x₀ x₁ : X) :
    midpointVec x₀ x₁ ∈ EuclideanSpace.unitSumSet X := by
  rw [EuclideanSpace.mem_unitSumSet_iff]
  have h0 : ⟪basisVec x₀, EuclideanSpace.allOnes X⟫_ℝ = 1 :=
    EuclideanSpace.mem_unitSumSet_iff.mp (basisVec_mem_unitSumSet x₀)
  have h1 : ⟪basisVec x₁, EuclideanSpace.allOnes X⟫_ℝ = 1 :=
    EuclideanSpace.mem_unitSumSet_iff.mp (basisVec_mem_unitSumSet x₁)
  simp only [midpointVec, inner_smul_left, inner_add_left, h0, h1, conj_trivial]
  norm_num

private lemma inner_pDistLin_midpointVec {X : Type*} [PseudoMetricSpace X] [Fintype X] (p : ℝ)
    (x₀ x₁ : X) :
    ⟪pDistLin p X (midpointVec x₀ x₁), midpointVec x₀ x₁⟫_ℝ = (1 / 2 : ℝ) * distPow p x₀ x₁ := by
  simp only [midpointVec, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, inner_pDistLin_basisVec, conj_trivial, distPow_self, distPow_comm p x₁ x₀]
  ring

/-- On any nonempty finite pseudometric space $X$, the quadratic $M$-constant is nonnegative:
$0 \le M(X)$. -/
theorem zero_le_quadMConstant (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X] :
    0 ≤ quadMConstant X := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [quadMConstant_def]
  have hmem : basisVec x₀ ∈ EuclideanSpace.unitSumSet X := basisVec_mem_unitSumSet x₀
  have hval : ⟪pDistLin 1 X (basisVec x₀), basisVec x₀⟫_ℝ = 0 := by
    rw [inner_pDistLin_basisVec, distPow_self]
  exact le_sSup ⟨basisVec x₀, hmem, by simp [hval]⟩

/-- On any nontrivial finite metric space $X$, the quadratic $M$-constant is strictly positive:
$0 < M(X)$. -/
theorem quadMConstant_pos (X : Type*) [MetricSpace X] [Fintype X] [Nontrivial X] :
    0 < quadMConstant X := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hmem : midpointVec x₀ x₁ ∈ EuclideanSpace.unitSumSet X := midpointVec_mem_unitSumSet x₀ x₁
  have hval : ⟪pDistLin 1 X (midpointVec x₀ x₁), midpointVec x₀ x₁⟫_ℝ =
      (1 / 2 : ℝ) * dist x₀ x₁ := by
    rw [inner_pDistLin_midpointVec, distPow_one]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * dist x₀ x₁ := mul_pos (by norm_num) (dist_pos.mpr hne)
  have hle : ((⟪pDistLin 1 X (midpointVec x₀ x₁), midpointVec x₀ x₁⟫_ℝ : ℝ) : EReal) ≤
      quadMConstant X := by
    rw [quadMConstant_def]
    exact le_sSup ⟨midpointVec x₀ x₁, hmem, rfl⟩
  rw [hval] at hle
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hpos) hle

/-- On a nonempty finite pseudometric space $X$, $M(X) < +\infty$ holds if and only if
$\{\langle D_1 \xi, \xi \rangle : \xi \in F_1(X)\}$ is bounded above in $\mathbb{R}$. -/
theorem quadMConstant_lt_top_iff_bddAbove (X : Type*) [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] :
    quadMConstant X < ⊤ ↔
      BddAbove ((fun ξ : EuclideanSpace ℝ X ↦ ⟪pDistLin 1 X ξ, ξ⟫_ℝ) ''
        EuclideanSpace.unitSumSet X) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · have hne_bot : quadMConstant X ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) (zero_le_quadMConstant X))
    refine ⟨(quadMConstant X).toReal, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hlt.ne hne_bot, quadMConstant_def]
    exact le_sSup ⟨ξ, hξ, rfl⟩
  · rw [quadMConstant_def]
    refine lt_of_le_of_lt (sSup_le ?_) (EReal.coe_lt_top M)
    rintro _ ⟨ξ, hξ, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hM ⟨ξ, hξ, rfl⟩)

/-- When $X$ is nonempty and $M(X) < +\infty$, the extended and real-valued quadratic
$M$-constants coincide: $M(X) = M_{\mathrm{fin}}(X)$. -/
theorem quadMConstant_eq_coe_finiteQuadMConstant {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] (h : quadMConstant X < ⊤) :
    quadMConstant X = (finiteQuadMConstant X : EReal) := by
  have hbdd := (quadMConstant_lt_top_iff_bddAbove X).mp h
  obtain ⟨ξ₀, hξ₀⟩ := EuclideanSpace.unitSumSet_nonempty X
  have hne : ((fun ξ : EuclideanSpace ℝ X ↦ ⟪pDistLin 1 X ξ, ξ⟫_ℝ) ''
      EuclideanSpace.unitSumSet X).Nonempty := ⟨_, ⟨ξ₀, hξ₀, rfl⟩⟩
  have hne_bot : quadMConstant X ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) (zero_le_quadMConstant X))
  refine le_antisymm ?_ ?_
  · rw [quadMConstant_def]
    refine sSup_le ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨ξ, hξ, rfl⟩)
  · rw [← EReal.coe_toReal h.ne hne_bot, EReal.coe_le_coe_iff, finiteQuadMConstant_def]
    refine csSup_le hne ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal h.ne hne_bot, quadMConstant_def]
    exact le_sSup ⟨ξ, hξ, rfl⟩

/-- When $M(X) < +\infty$, every vector $\xi \in F_1(X)$ satisfies
$\langle D_1 \xi, \xi \rangle \le M_{\mathrm{fin}}(X)$. -/
theorem le_finiteQuadMConstant_of_mem {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (h : quadMConstant X < ⊤) {ξ : EuclideanSpace ℝ X} (hξ : ξ ∈ EuclideanSpace.unitSumSet X) :
    ⟪pDistLin 1 X ξ, ξ⟫_ℝ ≤ finiteQuadMConstant X := by
  have hne : Nonempty X := by
    by_contra hemp
    have : IsEmpty X := not_nonempty_iff.mp hemp
    have hsum := EuclideanSpace.mem_unitSumSet_iff_sum.mp hξ
    simp at hsum
  have hbdd := (quadMConstant_lt_top_iff_bddAbove X).mp h
  rw [finiteQuadMConstant_def]
  exact le_csSup hbdd ⟨ξ, hξ, rfl⟩

private lemma quadMConstant_image_map {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    [Fintype A] [Fintype B] (f : A ≃ᵢ B) (ξ : EuclideanSpace ℝ A)
    (hξ : ξ ∈ EuclideanSpace.unitSumSet A) :
    ∃ η ∈ EuclideanSpace.unitSumSet B, ⟪pDistLin 1 B η, η⟫_ℝ = ⟪pDistLin 1 A ξ, ξ⟫_ℝ := by
  let η : EuclideanSpace ℝ B := WithLp.toLp 2 (ξ.ofLp ∘ f.symm)
  refine ⟨η, ?_, ?_⟩
  · rw [EuclideanSpace.mem_unitSumSet_iff_sum] at hξ ⊢
    exact (f.symm.toEquiv.sum_comp ξ.ofLp).trans hξ
  · rw [inner_pDistLin_self, inner_pDistLin_self]
    refine Fintype.sum_equiv f.symm.toEquiv
      (fun y₁ ↦ ∑ y₂ : B, distPow 1 y₁ y₂ * η.ofLp y₁ * η.ofLp y₂)
      (fun x₁ ↦ ∑ x₂ : A, distPow 1 x₁ x₂ * ξ.ofLp x₁ * ξ.ofLp x₂) fun y₁ ↦ ?_
    refine Fintype.sum_equiv f.symm.toEquiv
      (fun y₂ ↦ distPow 1 y₁ y₂ * η.ofLp y₁ * η.ofLp y₂)
      (fun x₂ ↦ distPow 1 (f.symm y₁) x₂ * ξ.ofLp (f.symm y₁) * ξ.ofLp x₂) fun y₂ ↦ ?_
    simp [η, f.symm.isometry.distPow_comp]

private lemma quadMConstant_image_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] (e : X ≃ᵢ Y) :
    (fun ξ : EuclideanSpace ℝ X ↦ ⟪pDistLin 1 X ξ, ξ⟫_ℝ) '' EuclideanSpace.unitSumSet X =
      (fun η : EuclideanSpace ℝ Y ↦ ⟪pDistLin 1 Y η, η⟫_ℝ) '' EuclideanSpace.unitSumSet Y := by
  ext r
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    obtain ⟨η, hη, hr⟩ := quadMConstant_image_map e ξ hξ
    exact ⟨η, hη, hr⟩
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨ξ, hξ, hr⟩ := quadMConstant_image_map e.symm η hη
    exact ⟨ξ, hξ, hr⟩

end QuadMConstant

end Metric

namespace IsometryEquiv

/-- Isometric equivalences preserve the extended quadratic $M$-constant $M(X)$. -/
theorem quadMConstant_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] (e : X ≃ᵢ Y) :
    Metric.quadMConstant X = Metric.quadMConstant Y := by
  rw [Metric.quadMConstant_def, Metric.quadMConstant_def]
  have h1 : (fun ξ : EuclideanSpace ℝ X ↦ (⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ : EReal)) ''
      EuclideanSpace.unitSumSet X = (fun r : ℝ ↦ (r : EReal)) ''
      ((fun ξ : EuclideanSpace ℝ X ↦ ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ) ''
        EuclideanSpace.unitSumSet X) := (Set.image_image _ _ _).symm
  have h2 : (fun η : EuclideanSpace ℝ Y ↦ (⟪Metric.pDistLin 1 Y η, η⟫_ℝ : EReal)) ''
      EuclideanSpace.unitSumSet Y = (fun r : ℝ ↦ (r : EReal)) ''
      ((fun η : EuclideanSpace ℝ Y ↦ ⟪Metric.pDistLin 1 Y η, η⟫_ℝ) ''
        EuclideanSpace.unitSumSet Y) := (Set.image_image _ _ _).symm
  rw [h1, h2, Metric.quadMConstant_image_eq e]

/-- Isometric equivalences preserve the real-valued quadratic $M$-constant
$M_{\mathrm{fin}}(X)$. -/
theorem finiteQuadMConstant_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] (e : X ≃ᵢ Y) :
    Metric.finiteQuadMConstant X = Metric.finiteQuadMConstant Y := by
  rw [Metric.finiteQuadMConstant_def, Metric.finiteQuadMConstant_def,
    Metric.quadMConstant_image_eq e]

end IsometryEquiv

/-! ### Doust–Wolf Range and Inverse-All-Ones Formulas -/

namespace Metric

section DoustWolf

/-- **Doust–Wolf kernel containment**: on a nontrivial finite metric space $X$ of $1$-negative
type, $\ker(D_1) \subseteq F_0(X)$. -/
theorem ker_pDistLin_one_le_zeroSumSubmodule {X : Type*} [MetricSpace X] [Fintype X]
    [Nontrivial X] (h : IsPNegativeType 1 X) :
    LinearMap.ker (pDistLin 1 X) ≤ EuclideanSpace.zeroSumSubmodule X := by
  intro u hu
  rw [LinearMap.mem_ker] at hu
  by_contra hu_not
  have hs_ne : ⟪u, EuclideanSpace.allOnes X⟫_ℝ ≠ 0 := by
    rwa [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes] at hu_not
  set s : ℝ := ⟪u, EuclideanSpace.allOnes X⟫_ℝ
  let u' : EuclideanSpace ℝ X := s⁻¹ • u
  have hu'_ker : pDistLin 1 X u' = 0 := by simp [u', hu]
  have hu'_one : ⟪u', EuclideanSpace.allOnes X⟫_ℝ = 1 := by
    simp [u', inner_smul_left, s, inv_mul_cancel₀ hs_ne]
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let w : EuclideanSpace ℝ X := midpointVec x₀ x₁
  have hw_one : ⟪w, EuclideanSpace.allOnes X⟫_ℝ = 1 :=
    EuclideanSpace.mem_unitSumSet_iff.mp (midpointVec_mem_unitSumSet x₀ x₁)
  have hw_quad : ⟪pDistLin 1 X w, w⟫_ℝ = (1 / 2 : ℝ) * dist x₀ x₁ := by
    rw [inner_pDistLin_midpointVec, distPow_one]
  have hmem : u' - w ∈ EuclideanSpace.zeroSumSubmodule X := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes, inner_sub_left, hu'_one, hw_one,
      sub_self]
  have hle : ⟪pDistLin 1 X (u' - w), u' - w⟫_ℝ ≤ 0 :=
    (isPNegativeType_fintype_iff.mp h) (u' - w) hmem
  have hwu' : ⟪pDistLin 1 X w, u'⟫_ℝ = 0 := by
    rw [inner_pDistLin_left_eq_right, hu'_ker, inner_zero_right]
  have hquad : ⟪pDistLin 1 X (u' - w), u' - w⟫_ℝ = (1 / 2 : ℝ) * dist x₀ x₁ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hu'_ker, inner_zero_left, hwu', hw_quad]
    ring
  have hpos : 0 < (1 / 2 : ℝ) * dist x₀ x₁ := mul_pos (by norm_num) (dist_pos.mpr hne)
  linarith

/-- **Doust–Wolf all-ones solvability**: on a nontrivial finite metric space $X$ of $1$-negative
type, there exists $b \in \mathbb{R}^X$ such that $D_1 b = \mathbf{1}$ and
$\langle b, \mathbf{1}\rangle \ge 0$. -/
theorem exists_pDistLin_one_eq_allOnes {X : Type*} [MetricSpace X] [Fintype X] [Nontrivial X]
    (h : IsPNegativeType 1 X) :
    ∃ b : EuclideanSpace ℝ X,
      pDistLin 1 X b = EuclideanSpace.allOnes X ∧ 0 ≤ ⟪b, EuclideanSpace.allOnes X⟫_ℝ := by
  have horth : (LinearMap.range (pDistLin 1 X))ᗮ ≤
      (Submodule.span ℝ {EuclideanSpace.allOnes X})ᗮ := by
    rw [(isSymmetric_pDistLin 1).orthogonal_range,
      ← EuclideanSpace.zeroSumSubmodule_eq_span_allOnes_orthogonal]
    exact ker_pDistLin_one_le_zeroSumSubmodule h
  have hspan : Submodule.span ℝ {EuclideanSpace.allOnes X} ≤ LinearMap.range (pDistLin 1 X) := by
    have hle := Submodule.orthogonal_le horth
    rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at hle
  have hall_mem : EuclideanSpace.allOnes X ∈ LinearMap.range (pDistLin 1 X) :=
    hspan (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨b, hb⟩ := hall_mem
  refine ⟨b, hb, ?_⟩
  by_contra! hlt
  set s : ℝ := ⟪b, EuclideanSpace.allOnes X⟫_ℝ
  let b' : EuclideanSpace ℝ X := s⁻¹ • b
  have hb'_eq : pDistLin 1 X b' = s⁻¹ • EuclideanSpace.allOnes X := by simp [b', hb]
  have hb'_one : ⟪b', EuclideanSpace.allOnes X⟫_ℝ = 1 := by
    simp [b', inner_smul_left, s, inv_mul_cancel₀ hlt.ne]
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let w : EuclideanSpace ℝ X := midpointVec x₀ x₁
  have hw_one : ⟪w, EuclideanSpace.allOnes X⟫_ℝ = 1 :=
    EuclideanSpace.mem_unitSumSet_iff.mp (midpointVec_mem_unitSumSet x₀ x₁)
  have hw_quad : ⟪pDistLin 1 X w, w⟫_ℝ = (1 / 2 : ℝ) * dist x₀ x₁ := by
    rw [inner_pDistLin_midpointVec, distPow_one]
  have hmem : b' - w ∈ EuclideanSpace.zeroSumSubmodule X := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes, inner_sub_left, hb'_one, hw_one,
      sub_self]
  have hle : ⟪pDistLin 1 X (b' - w), b' - w⟫_ℝ ≤ 0 :=
    (isPNegativeType_fintype_iff.mp h) (b' - w) hmem
  have hbb : ⟪pDistLin 1 X b', b'⟫_ℝ = s⁻¹ := by
    rw [hb'_eq, inner_smul_left, real_inner_comm, hb'_one]; simp
  have hbw : ⟪pDistLin 1 X b', w⟫_ℝ = s⁻¹ := by
    rw [hb'_eq, inner_smul_left, real_inner_comm, hw_one]; simp
  have hwb : ⟪pDistLin 1 X w, b'⟫_ℝ = s⁻¹ := by
    rw [inner_pDistLin_left_eq_right, real_inner_comm, hbw]
  have hquad : ⟪pDistLin 1 X (b' - w), b' - w⟫_ℝ = -s⁻¹ + (1 / 2 : ℝ) * dist x₀ x₁ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hbb, hbw, hwb, hw_quad]
    ring
  have hneg_sinv : 0 < -s⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hlt)
  have hd_pos : 0 < (1 / 2 : ℝ) * dist x₀ x₁ := mul_pos (by norm_num) (dist_pos.mpr hne)
  linarith

/-- On a nontrivial finite metric space $X$ of $1$-negative type, the quantity
$\langle b, \mathbf{1}\rangle$ is independent of the choice of solution $b$ to
$D_1 b = \mathbf{1}$. -/
theorem inner_allOnes_eq_of_pDistLin_one_eq_allOnes {X : Type*} [MetricSpace X] [Fintype X]
    [Nontrivial X] (h : IsPNegativeType 1 X) {b₁ b₂ : EuclideanSpace ℝ X}
    (hb₁ : pDistLin 1 X b₁ = EuclideanSpace.allOnes X)
    (hb₂ : pDistLin 1 X b₂ = EuclideanSpace.allOnes X) :
    ⟪b₁, EuclideanSpace.allOnes X⟫_ℝ = ⟪b₂, EuclideanSpace.allOnes X⟫_ℝ := by
  have hker : b₁ - b₂ ∈ LinearMap.ker (pDistLin 1 X) := by
    rw [LinearMap.mem_ker, map_sub, hb₁, hb₂, sub_self]
  have hmem : b₁ - b₂ ∈ EuclideanSpace.zeroSumSubmodule X :=
    ker_pDistLin_one_le_zeroSumSubmodule h hker
  rw [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes, inner_sub_left, sub_eq_zero] at hmem
  exact hmem

private lemma doust_wolf_mconstant_of_pos {X : Type*} [MetricSpace X] [Fintype X] [Nontrivial X]
    (h : IsPNegativeType 1 X) {b : EuclideanSpace ℝ X}
    (hb : pDistLin 1 X b = EuclideanSpace.allOnes X)
    (hs : 0 < ⟪b, EuclideanSpace.allOnes X⟫_ℝ) :
    quadMConstant X < ⊤ ∧ finiteQuadMConstant X = (⟪b, EuclideanSpace.allOnes X⟫_ℝ)⁻¹ := by
  set s : ℝ := ⟪b, EuclideanSpace.allOnes X⟫_ℝ
  let b₀ : EuclideanSpace ℝ X := s⁻¹ • b
  have hb₀_mem : b₀ ∈ EuclideanSpace.unitSumSet X := by
    rw [EuclideanSpace.mem_unitSumSet_iff]
    simp [b₀, inner_smul_left, s, inv_mul_cancel₀ hs.ne']
  have hb₀_eq : pDistLin 1 X b₀ = s⁻¹ • EuclideanSpace.allOnes X := by simp [b₀, hb]
  have hquad_le : ∀ ξ ∈ EuclideanSpace.unitSumSet X, ⟪pDistLin 1 X ξ, ξ⟫_ℝ ≤ s⁻¹ := by
    intro ξ hξ
    let η : EuclideanSpace ℝ X := ξ - b₀
    have hη_mem : η ∈ EuclideanSpace.zeroSumSubmodule X := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes, inner_sub_left,
        EuclideanSpace.mem_unitSumSet_iff.mp hξ,
        EuclideanSpace.mem_unitSumSet_iff.mp hb₀_mem, sub_self]
    have hξ_eq : ξ = b₀ + η := (add_sub_cancel b₀ ξ).symm
    have hbb : ⟪pDistLin 1 X b₀, b₀⟫_ℝ = s⁻¹ := by
      rw [hb₀_eq, inner_smul_left, real_inner_comm,
        EuclideanSpace.mem_unitSumSet_iff.mp hb₀_mem]
      simp
    have hbη : ⟪pDistLin 1 X b₀, η⟫_ℝ = 0 := by
      rw [hb₀_eq, inner_smul_left, real_inner_comm,
        EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes.mp hη_mem, mul_zero]
    have hηb : ⟪pDistLin 1 X η, b₀⟫_ℝ = 0 := by
      rw [inner_pDistLin_left_eq_right, real_inner_comm, hbη]
    have hηη : ⟪pDistLin 1 X η, η⟫_ℝ ≤ 0 := (isPNegativeType_fintype_iff.mp h) η hη_mem
    have hexp : ⟪pDistLin 1 X ξ, ξ⟫_ℝ = s⁻¹ + ⟪pDistLin 1 X η, η⟫_ℝ := by
      rw [hξ_eq, map_add, inner_add_left, inner_add_right, inner_add_right, hbb, hbη, hηb]
      ring
    linarith
  have hbdd : BddAbove ((fun ξ : EuclideanSpace ℝ X ↦ ⟪pDistLin 1 X ξ, ξ⟫_ℝ) ''
      EuclideanSpace.unitSumSet X) :=
    ⟨s⁻¹, by rintro _ ⟨ξ, hξ, rfl⟩; exact hquad_le ξ hξ⟩
  have hlt : quadMConstant X < ⊤ := (quadMConstant_lt_top_iff_bddAbove X).mpr hbdd
  have hb₀_val : ⟪pDistLin 1 X b₀, b₀⟫_ℝ = s⁻¹ := by
    rw [hb₀_eq, inner_smul_left, real_inner_comm, EuclideanSpace.mem_unitSumSet_iff.mp hb₀_mem]
    simp
  have hfin : finiteQuadMConstant X = s⁻¹ := by
    refine le_antisymm ?_ ?_
    · rw [finiteQuadMConstant_def]
      refine csSup_le ⟨_, ⟨b₀, hb₀_mem, rfl⟩⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hquad_le ξ hξ
    · rw [← hb₀_val]
      exact le_finiteQuadMConstant_of_mem hlt hb₀_mem
  exact ⟨hlt, hfin⟩

/-- **Doust–Wolf finiteness criterion**: on a nontrivial finite metric space $X$ of $1$-negative
type, for any $b \in \mathbb{R}^X$ with $D_1 b = \mathbf{1}$, one has $M(X) < +\infty$ if and
only if $\langle b, \mathbf{1}\rangle > 0$. -/
theorem quadMConstant_lt_top_iff_inner_allOnes_pos {X : Type*} [MetricSpace X] [Fintype X]
    [Nontrivial X] (h : IsPNegativeType 1 X) {b : EuclideanSpace ℝ X}
    (hb : pDistLin 1 X b = EuclideanSpace.allOnes X) :
    quadMConstant X < ⊤ ↔ 0 < ⟪b, EuclideanSpace.allOnes X⟫_ℝ := by
  refine ⟨fun hlt ↦ ?_, fun hs ↦ (doust_wolf_mconstant_of_pos h hb hs).1⟩
  obtain ⟨b₀, hb₀, hb₀_nonneg⟩ := exists_pDistLin_one_eq_allOnes h
  have hs_nonneg : 0 ≤ ⟪b, EuclideanSpace.allOnes X⟫_ℝ :=
    (inner_allOnes_eq_of_pDistLin_one_eq_allOnes h hb hb₀).symm ▸ hb₀_nonneg
  by_contra! hs_le
  have hs_zero : ⟪b, EuclideanSpace.allOnes X⟫_ℝ = 0 := le_antisymm hs_le hs_nonneg
  have hb_quad : ⟪pDistLin 1 X b, b⟫_ℝ = 0 := by
    rw [hb, real_inner_comm, hs_zero]
  obtain ⟨ξ₀, hξ₀⟩ := EuclideanSpace.unitSumSet_nonempty X
  have hbdd := (quadMConstant_lt_top_iff_bddAbove X).mp hlt
  obtain ⟨M, hM⟩ := hbdd
  let t : ℝ := (|M - ⟪pDistLin 1 X ξ₀, ξ₀⟫_ℝ| + 1) / 2
  let ξt : EuclideanSpace ℝ X := ξ₀ + t • b
  have hξt_mem : ξt ∈ EuclideanSpace.unitSumSet X := by
    rw [EuclideanSpace.mem_unitSumSet_iff]
    simp only [ξt, inner_add_left, inner_smul_left,
      EuclideanSpace.mem_unitSumSet_iff.mp hξ₀, hs_zero, mul_zero, add_zero]
  have hξt_quad : ⟪pDistLin 1 X ξt, ξt⟫_ℝ = ⟪pDistLin 1 X ξ₀, ξ₀⟫_ℝ + 2 * t := by
    have hξ₀b : ⟪pDistLin 1 X ξ₀, b⟫_ℝ = 1 := by
      rw [inner_pDistLin_left_eq_right, hb, EuclideanSpace.mem_unitSumSet_iff.mp hξ₀]
    have hbξ₀ : ⟪pDistLin 1 X b, ξ₀⟫_ℝ = 1 := by
      rw [hb, real_inner_comm, EuclideanSpace.mem_unitSumSet_iff.mp hξ₀]
    simp only [ξt, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hξ₀b, hbξ₀, hb_quad]
    ring
  have hle_M : ⟪pDistLin 1 X ξt, ξt⟫_ℝ ≤ M := hM ⟨ξt, hξt_mem, rfl⟩
  have hgt_M : M < ⟪pDistLin 1 X ξ₀, ξ₀⟫_ℝ + 2 * t := by
    have h2t : 2 * t = |M - ⟪pDistLin 1 X ξ₀, ξ₀⟫_ℝ| + 1 := by dsimp [t]; ring
    rw [h2t]
    linarith [le_abs_self (M - ⟪pDistLin 1 X ξ₀, ξ₀⟫_ℝ)]
  linarith

/-- **Doust–Wolf real-valued $M$-constant formula**: on a nontrivial finite metric space $X$ of
$1$-negative type, if $D_1 b = \mathbf{1}$ and $\langle b, \mathbf{1}\rangle > 0$, then
$M_{\mathrm{fin}}(X) = \langle b, \mathbf{1}\rangle^{-1}$. -/
theorem finiteQuadMConstant_eq_inv_inner_allOnes {X : Type*} [MetricSpace X] [Fintype X]
    [Nontrivial X] (h : IsPNegativeType 1 X) {b : EuclideanSpace ℝ X}
    (hb : pDistLin 1 X b = EuclideanSpace.allOnes X)
    (hs : 0 < ⟪b, EuclideanSpace.allOnes X⟫_ℝ) :
    finiteQuadMConstant X = (⟪b, EuclideanSpace.allOnes X⟫_ℝ)⁻¹ :=
  (doust_wolf_mconstant_of_pos h hb hs).2

/-- **Doust–Wolf extended $M$-constant formula**: on a nontrivial finite metric space $X$ of
$1$-negative type, if $D_1 b = \mathbf{1}$ and $\langle b, \mathbf{1}\rangle > 0$, then
$M(X) = \langle b, \mathbf{1}\rangle^{-1}$. -/
theorem quadMConstant_eq_coe_inv_inner_allOnes {X : Type*} [MetricSpace X] [Fintype X]
    [Nontrivial X] (h : IsPNegativeType 1 X) {b : EuclideanSpace ℝ X}
    (hb : pDistLin 1 X b = EuclideanSpace.allOnes X)
    (hs : 0 < ⟪b, EuclideanSpace.allOnes X⟫_ℝ) :
    quadMConstant X = (((⟪b, EuclideanSpace.allOnes X⟫_ℝ)⁻¹ : ℝ) : EReal) := by
  have hpair := doust_wolf_mconstant_of_pos h hb hs
  rw [quadMConstant_eq_coe_finiteQuadMConstant hpair.1, hpair.2]

/-- Every nontrivial finite metric space of strict $1$-negative type has finite quadratic
$M$-constant $M(X) < +\infty$. -/
theorem IsStrictPNegativeType.quadMConstant_lt_top {X : Type*} [MetricSpace X] [Fintype X]
    [Nontrivial X] (h : IsStrictPNegativeType 1 X) : quadMConstant X < ⊤ := by
  obtain ⟨b, hb, hs_nonneg⟩ := exists_pDistLin_one_eq_allOnes h.isPNegativeType
  have hs_pos : 0 < ⟪b, EuclideanSpace.allOnes X⟫_ℝ := by
    by_contra! hs_le
    have hs_zero : ⟪b, EuclideanSpace.allOnes X⟫_ℝ = 0 := le_antisymm hs_le hs_nonneg
    have hb_mem : b ∈ EuclideanSpace.zeroSumSubmodule X :=
      EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes.mpr hs_zero
    obtain ⟨x₀, _, _⟩ := exists_pair_ne X
    have hb_ne : b ≠ 0 := fun hb0 ↦ by
      have h1 : (pDistLin 1 X b).ofLp x₀ = 1 := by rw [hb]; simp
      rw [hb0, map_zero, WithLp.ofLp_zero, Pi.zero_apply] at h1
      norm_num at h1
    have hlt := (isStrictPNegativeType_fintype_iff.mp h) b hb_mem hb_ne
    rw [hb, real_inner_comm, hs_zero] at hlt
    exact lt_irrefl 0 hlt
  exact (quadMConstant_lt_top_iff_inner_allOnes_pos h.isPNegativeType hb).mpr hs_pos

/-- **Doust–Wolf inverse distance-matrix formula**: on a nontrivial finite metric space $X$ of
strict $1$-negative type,
$M_{\mathrm{fin}}(X) = \langle D^{-1}\mathbf{1}, \mathbf{1}\rangle^{-1}$. -/
theorem IsStrictPNegativeType.finiteQuadMConstant_eq_inv_inner_inv_distMatrix {X : Type*}
    [MetricSpace X] [Fintype X] [DecidableEq X] [Nontrivial X] (h : IsStrictPNegativeType 1 X) :
    finiteQuadMConstant X =
      (⟪Matrix.toEuclideanLin (distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ)⁻¹ := by
  have hdet : IsUnit (distMatrix X).det := by
    simpa only [pDistMatrix_one] using h.isUnit_det_pDistMatrix
  set b : EuclideanSpace ℝ X := Matrix.toEuclideanLin (distMatrix X)⁻¹ (EuclideanSpace.allOnes X)
  have hb_eq : pDistLin 1 X b = EuclideanSpace.allOnes X := by
    rw [pDistLin_eq_toEuclideanLin, pDistMatrix_one]
    ext x
    change ((distMatrix X).mulVec ((distMatrix X)⁻¹.mulVec (EuclideanSpace.allOnes X).ofLp)) x =
      (EuclideanSpace.allOnes X).ofLp x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (distMatrix X) hdet, Matrix.one_mulVec]
  have hs_pos : 0 < ⟪b, EuclideanSpace.allOnes X⟫_ℝ := by
    simpa only [pDistMatrix_one] using h.inner_inv_pDistMatrix_allOnes_pos
  exact finiteQuadMConstant_eq_inv_inner_allOnes h.isPNegativeType hb_eq hs_pos

end DoustWolf

/-! ### $\ell^1$ Negative Type, Nickolas–Wolf Diameter Bound, and Affine Independence -/

section L1AndKMOW

private lemma sum_swap_outer {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, F a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, F a b c := by
  have h1 : (∑ a : α, ∑ b : β, ∑ c : γ, F a b c) = ∑ a : α, ∑ c : γ, ∑ b : β, F a b c :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact h1.trans Finset.sum_comm

private lemma mul_sum_mul_sum {α β : Type*} [Fintype α] [Fintype β] (c : ℝ)
    (a : α → ℝ) (b : β → ℝ) :
    c * (∑ i : α, a i) * (∑ j : β, b j) = ∑ i : α, ∑ j : β, c * (a i * b j) := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _

private lemma equiv_double_sum {α β : Type*} [Fintype α] [Fintype β] (e : β ≃ α)
    (F : α → α → ℝ) :
    (∑ a : α, ∑ b : α, F a b) = ∑ i : β, ∑ j : β, F (e i) (e j) := by
  rw [← e.sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ (e.sum_comp _).symm

private lemma sub_eq_sum_Ico_diff (f : ℕ → ℝ) :
    ∀ a b : ℕ, a ≤ b → f b - f a = ∑ r ∈ Finset.Ico a b, (f (r + 1) - f r) := by
  intro a b hab
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ← ih (Nat.lt_succ_iff.mp hlt)]
      ring

private lemma sub_eq_sum_indicator_diff {m : ℕ} (t : Fin (m + 1) → ℝ) (a b : Fin (m + 1))
    (hab : a ≤ b) :
    t b - t a =
      ∑ r : Fin m, if (a : ℕ) ≤ r ∧ (r : ℕ) < b then t r.succ - t r.castSucc else 0 := by
  let f : ℕ → ℝ := fun k ↦ t ⟨k % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  have hf : ∀ x : Fin (m + 1), f x = t x :=
    fun x ↦ congrArg t (Fin.ext (Nat.mod_eq_of_lt x.isLt))
  rw [← hf b, ← hf a, sub_eq_sum_Ico_diff f a b hab]
  have hIco : Finset.Ico (a : ℕ) b =
      (Finset.range m).filter (fun r ↦ (a : ℕ) ≤ r ∧ r < b) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    have hb : (b : ℕ) ≤ m := Nat.lt_succ_iff.mp b.isLt
    omega
  rw [hIco, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h0 : f r = t r.castSucc := hf r.castSucc
  have h1 : f ((r : ℕ) + 1) = t r.succ := hf r.succ
  simp only [h0, h1]

private lemma last_sub_eq_sum_indicator_diff {m : ℕ} (t : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    t (Fin.last m) - t i =
      ∑ r : Fin m, if (i : ℕ) ≤ r then t r.succ - t r.castSucc else 0 := by
  rw [sub_eq_sum_indicator_diff t i (Fin.last m) (Fin.le_last i)]
  exact Finset.sum_congr rfl fun r _ ↦ by simp

private lemma last_sub_zero_eq_sum_diff {m : ℕ} (t : Fin (m + 1) → ℝ) :
    t (Fin.last m) - t 0 = ∑ r : Fin m, (t r.succ - t r.castSucc) := by
  rw [last_sub_eq_sum_indicator_diff t 0]; simp

private lemma abs_sub_eq_sum_sort_diff {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : Monotone t)
    (i j : Fin (m + 1)) :
    |t i - t j| =
      ∑ r : Fin m, (t r.succ - t r.castSucc) *
        ((if (i : ℕ) ≤ r ∧ (r : ℕ) < j then (1 : ℝ) else 0) +
         (if (j : ℕ) ≤ r ∧ (r : ℕ) < i then (1 : ℝ) else 0)) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [abs_of_nonpos (sub_nonpos.mpr (ht hij.le)), neg_sub,
      sub_eq_sum_indicator_diff t i j hij.le]
    have hz : ∀ r : Fin m, ¬ ((j : ℕ) ≤ r ∧ (r : ℕ) < i) := fun r h ↦ by
      have : (i : ℕ) < j := hij; omega
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [hz r, ↓reduceIte, add_zero]; split_ifs <;> ring
  · have hz : ∀ r : Fin m, ¬ ((i : ℕ) ≤ r ∧ (r : ℕ) < i) := fun _ h ↦ by omega
    simp [hz]
  · rw [abs_of_nonneg (sub_nonneg.mpr (ht hji.le)), sub_eq_sum_indicator_diff t j i hji.le]
    have hz : ∀ r : Fin m, ¬ ((i : ℕ) ≤ r ∧ (r : ℕ) < j) := fun r h ↦ by
      have : (j : ℕ) < i := hji; omega
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [hz r, ↓reduceIte, zero_add]; split_ifs <;> ring

private lemma sum_abs_sub_mul_eq_sorted {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : Monotone t)
    (η : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |t i - t j| * η i * η j) =
      2 * ∑ r : Fin m, (t r.succ - t r.castSucc) *
        (∑ i : Fin (m + 1), if (i : ℕ) ≤ r then η i else 0) *
        (∑ j : Fin (m + 1), if (r : ℕ) < j then η j else 0) := by
  let A (r : Fin m) (i : Fin (m + 1)) : ℝ := if (i : ℕ) ≤ r then η i else 0
  let B (r : Fin m) (j : Fin (m + 1)) : ℝ := if (r : ℕ) < j then η j else 0
  let F (i j : Fin (m + 1)) (r : Fin m) : ℝ :=
    (t r.succ - t r.castSucc) * (A r i * B r j + A r j * B r i)
  have hterm : ∀ i j : Fin (m + 1), |t i - t j| * η i * η j = ∑ r : Fin m, F i j r := by
    intro i j
    rw [abs_sub_eq_sum_sort_diff ht i j, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [F, A, B]
    by_cases h1 : (i : ℕ) ≤ r <;> by_cases h2 : (r : ℕ) < j <;>
      by_cases h3 : (j : ℕ) ≤ r <;> by_cases h4 : (r : ℕ) < i <;>
      simp [h1, h2, h3, h4] <;> ring
  simp_rw [hterm]
  rw [sum_swap_outer F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsep : ∀ i j : Fin (m + 1), F i j r =
      (t r.succ - t r.castSucc) * (A r i * B r j) +
        (t r.succ - t r.castSucc) * (A r j * B r i) := fun _ _ ↦ by dsimp only [F]; ring
  simp_rw [hsep, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (t r.succ - t r.castSucc) *
      (A r i * B r j)) = (t r.succ - t r.castSucc) * (∑ i, A r i) * ∑ j, B r j :=
    (mul_sum_mul_sum (t r.succ - t r.castSucc) (A r) (B r)).symm
  have h2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (t r.succ - t r.castSucc) *
      (A r j * B r i)) = (t r.succ - t r.castSucc) * (∑ i, A r i) * ∑ j, B r j :=
    Finset.sum_comm.trans (mul_sum_mul_sum (t r.succ - t r.castSucc) (A r) (B r)).symm
  rw [h1, h2]; ring

private lemma sum_split_partial {m : ℕ} (η : Fin (m + 1) → ℝ) (r : Fin m) :
    (∑ i : Fin (m + 1), if (i : ℕ) ≤ r then η i else 0) +
      (∑ j : Fin (m + 1), if (r : ℕ) < j then η j else 0) = ∑ i : Fin (m + 1), η i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) ≤ r
  · have hnot : ¬ ((r : ℕ) < i) := by omega
    simp [hi, hnot]
  · have hlt : (r : ℕ) < i := by omega
    simp [hi, hlt]

private lemma sum_abs_sub_mul_eq_sorted_zeroSum {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : Monotone t)
    {η : Fin (m + 1) → ℝ} (hη : ∑ i : Fin (m + 1), η i = 0) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |t i - t j| * η i * η j) =
      -2 * ∑ r : Fin m, (t r.succ - t r.castSucc) *
        (∑ i : Fin (m + 1), if (i : ℕ) ≤ r then η i else 0) ^ 2 := by
  rw [sum_abs_sub_mul_eq_sorted ht η, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsplit := sum_split_partial η r
  rw [hη] at hsplit
  rw [eq_neg_of_add_eq_zero_right hsplit]
  ring

private lemma sum_abs_sub_mul_nonpos_fintype {α : Type*} [Fintype α] (g η₀ : α → ℝ)
    (hη₀ : ∑ a : α, η₀ a = 0) :
    ∑ a : α, ∑ b : α, |g a - g b| * η₀ a * η₀ b ≤ 0 := by
  rcases isEmpty_or_nonempty α with hemp | hne
  · simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := α))
    let e0 : Fin (m + 1) ≃ α := (Fintype.equivFinOfCardEq hm).symm
    let e : Fin (m + 1) ≃ α := (Tuple.sort (g ∘ e0)).trans e0
    have ht : Monotone (g ∘ e) := Tuple.monotone_sort (g ∘ e0)
    have hη : ∑ i : Fin (m + 1), η₀ (e i) = 0 := (e.sum_comp η₀).trans hη₀
    rw [equiv_double_sum e (fun a b ↦ |g a - g b| * η₀ a * η₀ b)]
    change (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      |(g ∘ e) i - (g ∘ e) j| * η₀ (e i) * η₀ (e j)) ≤ 0
    rw [sum_abs_sub_mul_eq_sorted_zeroSum ht hη]
    have hnonneg : 0 ≤ ∑ r : Fin m, ((g ∘ e) r.succ - (g ∘ e) r.castSucc) *
        (∑ i : Fin (m + 1), if (i : ℕ) ≤ r then η₀ (e i) else 0) ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (sub_nonneg.mpr (ht (Fin.castSucc_le_succ r)))
        (sq_nonneg _)
    linarith

private lemma sum_mul_eq_zero_of_sum_abs_sub_mul_eq_zero_fintype {α : Type*} [Fintype α]
    [Nonempty α] (g η₀ : α → ℝ) (hη₀ : ∑ a : α, η₀ a = 0)
    (hquad : ∑ a : α, ∑ b : α, |g a - g b| * η₀ a * η₀ b = 0) :
    ∑ a : α, η₀ a * g a = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := α))
  let e0 : Fin (m + 1) ≃ α := (Fintype.equivFinOfCardEq hm).symm
  let e : Fin (m + 1) ≃ α := (Tuple.sort (g ∘ e0)).trans e0
  let t : Fin (m + 1) → ℝ := g ∘ e
  have ht : Monotone t := Tuple.monotone_sort (g ∘ e0)
  let η : Fin (m + 1) → ℝ := η₀ ∘ e
  have hη : ∑ i : Fin (m + 1), η i = 0 := (e.sum_comp η₀).trans hη₀
  have hrew : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |t i - t j| * η i * η j) = 0 :=
    (equiv_double_sum e (fun a b ↦ |g a - g b| * η₀ a * η₀ b)).symm.trans hquad
  rw [sum_abs_sub_mul_eq_sorted_zeroSum ht hη] at hrew
  have hsum_zero : ∑ r : Fin m, (t r.succ - t r.castSucc) *
      (∑ i : Fin (m + 1), if (i : ℕ) ≤ r then η i else 0) ^ 2 = 0 := by linarith
  have hterm_zero : ∀ r : Fin m, (t r.succ - t r.castSucc) *
      (∑ i : Fin (m + 1), if (i : ℕ) ≤ r then η i else 0) = 0 := fun r ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_nonneg
      (sub_nonneg.mpr (ht (Fin.castSucc_le_succ q))) (sq_nonneg _)).mp hsum_zero r
      (Finset.mem_univ r)
    rcases mul_eq_zero.mp hsq with hd | hs
    · rw [hd, zero_mul]
    · rw [sq_eq_zero_iff.mp hs, mul_zero]
  rw [← e.sum_comp (fun a ↦ η₀ a * g a)]
  have hid : ∀ i : Fin (m + 1), η i * t i =
      η i * t (Fin.last m) - η i * (t (Fin.last m) - t i) := fun i ↦ by ring
  change ∑ i : Fin (m + 1), η i * t i = 0
  simp_rw [hid, Finset.sum_sub_distrib, ← Finset.sum_mul, hη, zero_mul, zero_sub, neg_eq_zero]
  have hparts : (∑ i : Fin (m + 1), η i * (t (Fin.last m) - t i)) =
      ∑ r : Fin m, (t r.succ - t r.castSucc) *
        (∑ i : Fin (m + 1), if (i : ℕ) ≤ r then η i else 0) := by
    have hstep : ∀ i : Fin (m + 1), η i * (t (Fin.last m) - t i) =
        ∑ r : Fin m, (t r.succ - t r.castSucc) * (if (i : ℕ) ≤ r then η i else 0) := fun i ↦ by
      rw [last_sub_eq_sum_indicator_diff t i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hparts]
  exact Finset.sum_eq_zero fun r _ ↦ hterm_zero r

private lemma card_filter_le_nat {m : ℕ} (r : Fin m) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) ≤ r).card = (r : ℕ) + 1 := by
  have h : (Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) ≤ r) = Finset.Iic r.castSucc := by
    ext i; simp [Fin.le_def]
  rw [h, Fin.card_Iic, Fin.val_castSucc]

private lemma four_mul_pred_mul_sum_abs_sub_mul_le_fintype {α : Type*} [Fintype α] {m : ℕ}
    (hm : Fintype.card α = m + 1) (g η₀ : α → ℝ) (hη₀ : ∑ a : α, η₀ a = 1) :
    4 * (m : ℝ) * (∑ a : α, ∑ b : α, |g a - g b| * η₀ a * η₀ b) ≤
      ∑ a : α, ∑ b : α, |g a - g b| := by
  let e0 : Fin (m + 1) ≃ α := (Fintype.equivFinOfCardEq hm).symm
  let e : Fin (m + 1) ≃ α := (Tuple.sort (g ∘ e0)).trans e0
  let t : Fin (m + 1) → ℝ := g ∘ e
  have ht : Monotone t := Tuple.monotone_sort (g ∘ e0)
  let η : Fin (m + 1) → ℝ := η₀ ∘ e
  have hη : ∑ i : Fin (m + 1), η i = 1 := (e.sum_comp η₀).trans hη₀
  have hrew1 : (∑ a : α, ∑ b : α, |g a - g b| * η₀ a * η₀ b) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |t i - t j| * η i * η j :=
    equiv_double_sum e (fun a b ↦ |g a - g b| * η₀ a * η₀ b)
  have hrew2 : (∑ a : α, ∑ b : α, |g a - g b|) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |t i - t j| * 1 * 1 :=
    (equiv_double_sum e (fun a b ↦ |g a - g b|)).trans (by simp only [mul_one]; rfl)
  have hup : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |t i - t j| * η i * η j) ≤
      (1 / 2 : ℝ) * (t (Fin.last m) - t 0) := by
    rw [sum_abs_sub_mul_eq_sorted ht η, last_sub_zero_eq_sum_diff t,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hsplit := sum_split_partial η r
    rw [hη] at hsplit
    set S : ℝ := ∑ i : Fin (m + 1), if (i : ℕ) ≤ r then η i else 0
    rw [eq_sub_of_add_eq' hsplit]
    have hd : 0 ≤ t r.succ - t r.castSucc := sub_nonneg.mpr (ht (Fin.castSucc_le_succ r))
    have hquad_le : 2 * (S * (1 - S)) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * S - 1)]
    nlinarith
  have hlow : 2 * (m : ℝ) * (t (Fin.last m) - t 0) ≤
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |t i - t j| * 1 * 1 := by
    rw [sum_abs_sub_mul_eq_sorted ht (fun _ ↦ 1), last_sub_zero_eq_sum_diff t,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h1 : (∑ i : Fin (m + 1), if (i : ℕ) ≤ r then (1 : ℝ) else 0) = (r : ℝ) + 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_le_nat r]
      push_cast; ring
    have h2 : (∑ j : Fin (m + 1), if (r : ℕ) < j then (1 : ℝ) else 0) = (m : ℝ) - r := by
      have hsplit := sum_split_partial (fun _ : Fin (m + 1) ↦ (1 : ℝ)) r
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one] at hsplit
      rw [h1] at hsplit; linarith
    rw [h1, h2]
    have hd : 0 ≤ t r.succ - t r.castSucc := sub_nonneg.mpr (ht (Fin.castSucc_le_succ r))
    have hr_le : (r : ℝ) + 1 ≤ m := by exact_mod_cast r.isLt
    have hprod : (m : ℝ) ≤ ((r : ℝ) + 1) * ((m : ℝ) - r) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (r : ℕ)) (sub_nonneg.mpr hr_le)]
    nlinarith
  rw [hrew1, hrew2]; nlinarith

/-- **$\ell^1$ product $1$-negative type**: any finite $\ell^1$ product of pseudometric spaces of
$1$-negative type again has $1$-negative type. -/
theorem isPNegativeType_one_piLp {ι : Type*} [Fintype ι] (α : ι → Type*)
    [∀ k, PseudoMetricSpace (α k)] (hα : ∀ k, IsPNegativeType 1 (α k)) :
    IsPNegativeType 1 (PiLp 1 α) := by
  rw [isPNegativeType_iff]
  intro s ξ hξ
  have hsum : ∑ x : s, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  have hdist_pi : ∀ u v : PiLp 1 α, dist u v = ∑ k : ι, dist (u.ofLp k) (v.ofLp k) := by
    intro u v
    have hpos : (0 : ℝ) < (1 : ENNReal).toReal := by simp
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using PiLp.dist_eq_sum hpos u v
  rw [inner_pDistLin_self]
  have hterm : ∀ x y : s, distPow 1 x y * ξ.ofLp x * ξ.ofLp y =
      ∑ k : ι, dist (x.val.ofLp k) (y.val.ofLp k) * ξ.ofLp x * ξ.ofLp y := fun x y ↦ by
    rw [distPow_one, Subtype.dist_eq, hdist_pi, Finset.sum_mul, Finset.sum_mul]
  simp_rw [hterm]
  rw [sum_swap_outer]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  have hK : TauCeti.IsConditionallyNegDef (distPow 1 (X := α k)) :=
    isPNegativeType_iff_isConditionallyNegDef.mp (hα k)
  refine (hK.sum_nonpos (fun x : s ↦ x.val.ofLp k) hsum).trans_eq' ?_
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [distPow_one]; ring

/-- Every finite-dimensional real $\ell^1$ space $\ell^1(\iota)$ has $1$-negative type. -/
theorem isPNegativeType_one_piLp_real (ι : Type*) [Fintype ι] :
    IsPNegativeType 1 (PiLp 1 (fun _ : ι ↦ ℝ)) := by
  refine isPNegativeType_one_piLp (fun _ : ι ↦ ℝ) fun _ ↦ ?_
  rw [isPNegativeType_iff]
  intro s ξ hξ
  rw [inner_pDistLin_self]
  have hrew : (∑ x : s, ∑ y : s, distPow 1 x y * ξ.ofLp x * ξ.ofLp y) =
      ∑ x : s, ∑ y : s, |x.val - y.val| * ξ.ofLp x * ξ.ofLp y :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [distPow_one, Subtype.dist_eq, Real.dist_eq]
  rw [hrew]
  exact sum_abs_sub_mul_nonpos_fintype (Subtype.val : s → ℝ) ξ.ofLp
    (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ)

private lemma inner_pDistLin_one_le_card_div_four_mul_diam {X ι : Type*} [PseudoMetricSpace X]
    [Fintype X] [Nonempty X] [Fintype ι] {f : X → PiLp 1 (fun _ : ι ↦ ℝ)} (hf : Isometry f)
    {ξ : EuclideanSpace ℝ X} (hξ : ξ ∈ EuclideanSpace.unitSumSet X) :
    ⟪pDistLin 1 X ξ, ξ⟫_ℝ ≤ (Fintype.card X : ℝ) / 4 * Metric.diam (Set.univ : Set X) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := X))
  rcases eq_or_ne m 0 with rfl | hm_ne
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [inner_pDistLin_self, Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      rw [Subsingleton.elim x y, distPow_self, zero_mul, zero_mul]]
    positivity
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
    have hsum_ξ : ∑ x : X, ξ.ofLp x = 1 := EuclideanSpace.mem_unitSumSet_iff_sum.mp hξ
    have hdist_sum : ∀ x y : X, dist x y = ∑ k : ι, |(f x).ofLp k - (f y).ofLp k| := fun x y ↦ by
      rw [← hf.dist_eq x y, PiLp.dist_eq_of_L1]
      exact Finset.sum_congr rfl fun k _ ↦ Real.dist_eq _ _
    have h1 : ⟪pDistLin 1 X ξ, ξ⟫_ℝ =
        ∑ k : ι, ∑ x : X, ∑ y : X, |(f x).ofLp k - (f y).ofLp k| * ξ.ofLp x * ξ.ofLp y := by
      rw [inner_pDistLin_self]
      have hterm : ∀ x y : X, distPow 1 x y * ξ.ofLp x * ξ.ofLp y =
          ∑ k : ι, |(f x).ofLp k - (f y).ofLp k| * ξ.ofLp x * ξ.ofLp y := fun x y ↦ by
        rw [distPow_one, hdist_sum x y, Finset.sum_mul, Finset.sum_mul]
      simp_rw [hterm]; exact sum_swap_outer _
    have h2 : (∑ x : X, ∑ y : X, dist x y) =
        ∑ k : ι, ∑ x : X, ∑ y : X, |(f x).ofLp k - (f y).ofLp k| := by
      simp_rw [hdist_sum]; exact sum_swap_outer _
    have hquad_sum : 4 * (m : ℝ) * ⟪pDistLin 1 X ξ, ξ⟫_ℝ ≤ ∑ x : X, ∑ y : X, dist x y := by
      rw [h1, h2, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        four_mul_pred_mul_sum_abs_sub_mul_le_fintype hm (fun x ↦ (f x).ofLp k) ξ.ofLp hsum_ξ
    have hdiam_bound : (∑ x : X, ∑ y : X, dist x y) ≤
        (Fintype.card X : ℝ) * m * Metric.diam (Set.univ : Set X) := by
      have hbdd : Bornology.IsBounded (Set.univ : Set X) := (Set.finite_univ).isBounded
      have hrow : ∀ x : X, (∑ y : X, dist x y) ≤ (m : ℝ) * Metric.diam (Set.univ : Set X) := by
        intro x
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), dist_self, zero_add]
        refine (Finset.sum_le_sum fun y _ ↦
          Metric.dist_le_diam_of_mem hbdd (Set.mem_univ x) (Set.mem_univ y)).trans ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hm,
          Nat.succ_sub_one, nsmul_eq_mul]
      refine (Finset.sum_le_sum fun x _ ↦ hrow x).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring_nf; exact le_rfl
    have hcomb : 4 * (m : ℝ) * ⟪pDistLin 1 X ξ, ξ⟫_ℝ ≤
        4 * (m : ℝ) * ((Fintype.card X : ℝ) / 4 * Metric.diam (Set.univ : Set X)) := by
      linarith
    exact le_of_mul_le_mul_left hcomb (by positivity)

/-- Every nonempty finite pseudometric space admitting an isometric embedding into a
finite-dimensional real $\ell^1$ space has finite quadratic $M$-constant $M(X) < +\infty$. -/
theorem quadMConstant_lt_top_of_isometry_piLp {X ι : Type*} [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] [Fintype ι] {f : X → PiLp 1 (fun _ : ι ↦ ℝ)} (hf : Isometry f) :
    quadMConstant X < ⊤ := by
  refine (quadMConstant_lt_top_iff_bddAbove X).mpr
    ⟨(Fintype.card X : ℝ) / 4 * Metric.diam (Set.univ : Set X), ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  exact inner_pDistLin_one_le_card_div_four_mul_diam hf hξ

/-- **Nickolas–Wolf diameter bound**: if a nonempty finite pseudometric space $X$ embeds
isometrically into a finite-dimensional real $\ell^1$ space, then
$M_{\mathrm{fin}}(X) \le \frac{|X|}{4}\,\mathrm{diam}(X)$. -/
theorem finiteQuadMConstant_le_card_div_four_mul_diam {X ι : Type*} [PseudoMetricSpace X]
    [Fintype X] [Nonempty X] [Fintype ι] {f : X → PiLp 1 (fun _ : ι ↦ ℝ)} (hf : Isometry f) :
    finiteQuadMConstant X ≤ (Fintype.card X : ℝ) / 4 * Metric.diam (Set.univ : Set X) := by
  obtain ⟨ξ₀, hξ₀⟩ := EuclideanSpace.unitSumSet_nonempty X
  rw [finiteQuadMConstant_def]
  refine csSup_le ⟨_, ⟨ξ₀, hξ₀, rfl⟩⟩ ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact inner_pDistLin_one_le_card_div_four_mul_diam hf hξ

/-- **Kelleher–Miller–Osborne–Weston affine-independence theorem**: if a metric space $X$ admits
an isometric embedding $f : X \to \ell^1(\iota)$ whose image family is affinely independent over
$\mathbb{R}$, then $X$ has strict $1$-negative type. -/
theorem isStrictPNegativeType_one_of_affineIndependent_piLp {X ι : Type*} [MetricSpace X]
    [Fintype ι] {f : X → PiLp 1 (fun _ : ι ↦ ℝ)} (hf : Isometry f)
    (haff : AffineIndependent ℝ f) : IsStrictPNegativeType 1 X := by
  have hnt : IsPNegativeType 1 X := hf.isPNegativeType (isPNegativeType_one_piLp_real ι)
  rw [isStrictPNegativeType_iff]
  intro s ξ hξ hne
  have hle : ⟪pDistLin 1 s ξ, ξ⟫_ℝ ≤ 0 := (isPNegativeType_iff.mp hnt) s ξ hξ
  refine lt_of_le_of_ne hle fun heq0 ↦ hne ?_
  rcases isEmpty_or_nonempty s with hemp | hne_s
  · exact Subsingleton.elim _ _
  · have hsum_ξ : ∑ x : s, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
    have hdist_pi : ∀ x y : s, dist x y = ∑ k : ι, |(f x.val).ofLp k - (f y.val).ofLp k| := by
      intro x y
      rw [Subtype.dist_eq, ← hf.dist_eq x.val y.val, PiLp.dist_eq_of_L1]
      exact Finset.sum_congr rfl fun k _ ↦ Real.dist_eq _ _
    have hcoord_nonpos : ∀ k : ι,
        ∑ x : s, ∑ y : s, |(f x.val).ofLp k - (f y.val).ofLp k| * ξ.ofLp x * ξ.ofLp y ≤ 0 := fun k ↦
      sum_abs_sub_mul_nonpos_fintype (fun x : s ↦ (f x.val).ofLp k) ξ.ofLp hsum_ξ
    have hsum_k : (∑ k : ι, ∑ x : s, ∑ y : s,
        |(f x.val).ofLp k - (f y.val).ofLp k| * ξ.ofLp x * ξ.ofLp y) = 0 := by
      rw [← heq0, inner_pDistLin_self]
      have hterm : ∀ x y : s, distPow 1 x y * ξ.ofLp x * ξ.ofLp y =
          ∑ k : ι, |(f x.val).ofLp k - (f y.val).ofLp k| * ξ.ofLp x * ξ.ofLp y := fun x y ↦ by
        rw [distPow_one, hdist_pi x y, Finset.sum_mul, Finset.sum_mul]
      simp_rw [hterm]; exact (sum_swap_outer _).symm
    have hcoord_zero : ∀ k : ι,
        ∑ x : s, ∑ y : s, |(f x.val).ofLp k - (f y.val).ofLp k| * ξ.ofLp x * ξ.ofLp y = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hcoord_nonpos j).mp hsum_k k (Finset.mem_univ k)
    have hlin_k : ∀ k : ι, ∑ x : s, ξ.ofLp x * (f x.val).ofLp k = 0 := fun k ↦
      sum_mul_eq_zero_of_sum_abs_sub_mul_eq_zero_fintype (fun x : s ↦ (f x.val).ofLp k) ξ.ofLp
        hsum_ξ (hcoord_zero k)
    classical
    let w : X → ℝ := fun x ↦ if hx : x ∈ s then ξ.ofLp ⟨x, hx⟩ else 0
    have hw_sum : s.sum w = 0 := by
      rw [← s.sum_coe_sort (fun x ↦ w x)]
      exact (Finset.sum_congr rfl fun (x : s) _ ↦ by simp [w, x.property]).trans hsum_ξ
    have hw_lin : ∑ x ∈ s, w x • f x = 0 := by
      ext k
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply]
      rw [← s.sum_coe_sort (fun x ↦ w x * (f x).ofLp k)]
      exact (Finset.sum_congr rfl fun (x : s) _ ↦ by simp [w, x.property]).trans (hlin_k k)
    have hw0 := (affineIndependent_iff.mp haff) s w hw_sum hw_lin
    ext x; simpa [w, x.property] using hw0 x.val x.property

end L1AndKMOW

/-! ### Nickolas–Wolf Circumsphere Formula and Benchmarks -/

section Circumsphere

/-- **Nickolas–Wolf circumsphere quadratic identity**: if $\iota : X \to Y$ is a square-root
embedding into a real inner-product space whose image lies on the sphere of center $h$ and radius
$r$, then for every $\xi \in F_1(X)$,
$\langle D_1 \xi, \xi \rangle = 2 r^2 - 2\lVert \sum_x \xi_x \iota(x) - h \rVert^2$. -/
theorem inner_pDistLin_one_eq_two_mul_sq_sub_norm_sq {X Y : Type*} [PseudoMetricSpace X]
    [Fintype X] [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y] {ι : X → Y}
    (hι : IsSqrtEmbedding ι) {h : Y} {r : ℝ} (hsphere : ∀ x : X, ‖ι x - h‖ = r)
    {ξ : EuclideanSpace ℝ X} (hξ : ξ ∈ EuclideanSpace.unitSumSet X) :
    ⟪pDistLin 1 X ξ, ξ⟫_ℝ = 2 * r ^ 2 - 2 * ‖(∑ x : X, ξ.ofLp x • ι x) - h‖ ^ 2 := by
  have hsum : ∑ x : X, ξ.ofLp x = 1 := EuclideanSpace.mem_unitSumSet_iff_sum.mp hξ
  have hshift : (∑ x : X, ξ.ofLp x • (ι x - h)) = (∑ x : X, ξ.ofLp x • ι x) - h := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  rw [inner_pDistLin_self]
  have hterm : ∀ x y : X, distPow 1 x y * ξ.ofLp x * ξ.ofLp y =
      2 * r ^ 2 * ξ.ofLp x * ξ.ofLp y -
        2 * ⟪ξ.ofLp x • (ι x - h), ξ.ofLp y • (ι y - h)⟫_ℝ := fun x y ↦ by
    have hsub : ι x - ι y = (ι x - h) - (ι y - h) := by abel
    have hdist : dist x y = 2 * r ^ 2 - 2 * ⟪ι x - h, ι y - h⟫_ℝ := by
      rw [← hι.norm_sub_sq x y, hsub, norm_sub_sq_real, hsphere x, hsphere y]
      ring
    rw [distPow_one, hdist, inner_smul_left, inner_smul_right, conj_trivial]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : (∑ x : X, ∑ y : X, 2 * r ^ 2 * ξ.ofLp x * ξ.ofLp y) = 2 * r ^ 2 := by
    have hfac : (∑ x : X, ∑ y : X, 2 * r ^ 2 * ξ.ofLp x * ξ.ofLp y) =
        2 * r ^ 2 * (∑ x : X, ξ.ofLp x) * ∑ y : X, ξ.ofLp y := by
      rw [mul_sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hfac, hsum, mul_one, mul_one]
  have h2 : (∑ x : X, ∑ y : X, 2 * ⟪ξ.ofLp x • (ι x - h), ξ.ofLp y • (ι y - h)⟫_ℝ) =
      2 * ‖(∑ x : X, ξ.ofLp x • ι x) - h‖ ^ 2 := by
    have hpull : (∑ x : X, ∑ y : X, 2 * ⟪ξ.ofLp x • (ι x - h), ξ.ofLp y • (ι y - h)⟫_ℝ) =
        2 * ∑ x : X, ∑ y : X, ⟪ξ.ofLp x • (ι x - h), ξ.ofLp y • (ι y - h)⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hpull, ← hshift, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ (inner_sum _ _ _).symm
  rw [h1, h2]

/-- A finite nonempty pseudometric space admitting a spherical square-root embedding into a real
inner-product space has finite quadratic $M$-constant $M(X) < +\infty$. -/
theorem quadMConstant_lt_top_of_isSqrtEmbedding_sphere {X Y : Type*} [PseudoMetricSpace X]
    [Fintype X] [Nonempty X] [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y] {ι : X → Y}
    (hι : IsSqrtEmbedding ι) {h : Y} {r : ℝ} (hsphere : ∀ x : X, ‖ι x - h‖ = r) :
    quadMConstant X < ⊤ := by
  refine (quadMConstant_lt_top_iff_bddAbove X).mpr ⟨2 * r ^ 2, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  dsimp only
  rw [inner_pDistLin_one_eq_two_mul_sq_sub_norm_sq hι hsphere hξ]
  nlinarith [sq_nonneg ‖(∑ x : X, ξ.ofLp x • ι x) - h‖]

private lemma mem_affineSpan_range_iff_unitSumSet {X Y : Type*} [Fintype X] [AddCommGroup Y]
    [Module ℝ Y] (ι : X → Y) (z : Y) :
    z ∈ affineSpan ℝ (Set.range ι) ↔
      ∃ ξ ∈ EuclideanSpace.unitSumSet X, ∑ x : X, ξ.ofLp x • ι x = z := by
  constructor
  · intro hz
    obtain ⟨s, w, hws, rfl⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ Y).mp hz
    classical
    let ξ : EuclideanSpace ℝ X := WithLp.toLp 2 fun x ↦ if x ∈ s then w x else 0
    have hf : Finset.univ.filter (fun x : X ↦ x ∈ s) = s := by ext x; simp
    refine ⟨ξ, ?_, ?_⟩
    · rw [EuclideanSpace.mem_unitSumSet_iff_sum]
      change (∑ x : X, if x ∈ s then w x else 0) = 1
      rw [← Finset.sum_filter, hf, hws]
    · rw [Finset.affineCombination_eq_linear_combination s ι w hws]
      change (∑ x : X, (if x ∈ s then w x else 0) • ι x) = ∑ x ∈ s, w x • ι x
      have hite : ∀ x : X, (if x ∈ s then w x else 0) • ι x =
          if x ∈ s then w x • ι x else 0 := fun x ↦ by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter, hf]
  · rintro ⟨ξ, hξ, rfl⟩
    have hsum := EuclideanSpace.mem_unitSumSet_iff_sum.mp hξ
    rw [← Finset.univ.affineCombination_eq_linear_combination ι ξ.ofLp hsum]
    exact (mem_affineSpan_iff_eq_affineCombination ℝ Y).mpr ⟨Finset.univ, ξ.ofLp, hsum, rfl⟩

/-- **Nickolas–Wolf circumsphere formula**: if $\iota : X \to Y$ is a square-root embedding from a
nonempty finite pseudometric space into a real inner-product space whose image lies on a sphere of
center $h$ and radius $r$, then
$M_{\mathrm{fin}}(X) = 2 r^2 - 2\,\mathrm{dist}(h, \mathrm{aff}_{\mathbb{R}}(\iota(X)))^2$. -/
theorem finiteQuadMConstant_eq_two_mul_sq_sub_infDist_sq {X Y : Type*} [PseudoMetricSpace X]
    [Fintype X] [Nonempty X] [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y] {ι : X → Y}
    (hι : IsSqrtEmbedding ι) {h : Y} {r : ℝ} (hsphere : ∀ x : X, ‖ι x - h‖ = r) :
    finiteQuadMConstant X =
      2 * r ^ 2 - 2 * Metric.infDist h (affineSpan ℝ (Set.range ι) : Set Y) ^ 2 := by
  set Z : Set Y := (affineSpan ℝ (Set.range ι) : Set Y)
  set δ₀ : ℝ := Metric.infDist h Z
  have hδ₀_nonneg : 0 ≤ δ₀ := Metric.infDist_nonneg
  have hlt_top : quadMConstant X < ⊤ := quadMConstant_lt_top_of_isSqrtEmbedding_sphere hι hsphere
  obtain ⟨ξ₀, hξ₀⟩ := EuclideanSpace.unitSumSet_nonempty X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hZ_ne : Z.Nonempty := ⟨ι x₀, SetLike.mem_coe.mpr (subset_affineSpan ℝ _ ⟨x₀, rfl⟩)⟩
  refine le_antisymm ?_ ?_
  · rw [finiteQuadMConstant_def]
    refine csSup_le ⟨_, ⟨ξ₀, hξ₀, rfl⟩⟩ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only
    rw [inner_pDistLin_one_eq_two_mul_sq_sub_norm_sq hι hsphere hξ]
    set z : Y := ∑ x : X, ξ.ofLp x • ι x
    have hz_mem : z ∈ Z :=
      SetLike.mem_coe.mpr ((mem_affineSpan_range_iff_unitSumSet ι z).mpr ⟨ξ, hξ, rfl⟩)
    have hδ_le : δ₀ ≤ ‖z - h‖ := by
      calc δ₀ ≤ dist h z := Metric.infDist_le_dist_of_mem hz_mem
        _ = ‖z - h‖ := by rw [dist_eq_norm, norm_sub_rev]
    have hsq : δ₀ ^ 2 ≤ ‖z - h‖ ^ 2 := (sq_le_sq₀ hδ₀_nonneg (norm_nonneg _)).mpr hδ_le
    linarith
  · by_contra! hlt
    set ε : ℝ := 2 * r ^ 2 - 2 * δ₀ ^ 2 - finiteQuadMConstant X
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    set δ : ℝ := min 1 (ε / (4 * (δ₀ + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε_pos (by positivity))
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hδ_le_div : δ ≤ ε / (4 * (δ₀ + 1)) := min_le_right _ _
    have hlt_inf : Metric.infDist h Z < δ₀ + δ := by dsimp [δ₀]; linarith
    obtain ⟨z, hz_mem, hz_dist⟩ := (Metric.infDist_lt_iff hZ_ne).mp hlt_inf
    obtain ⟨ξ, hξ, rfl⟩ :=
      (mem_affineSpan_range_iff_unitSumSet ι z).mp (SetLike.mem_coe.mp hz_mem)
    have hnorm_lt : ‖(∑ x : X, ξ.ofLp x • ι x) - h‖ < δ₀ + δ := by
      rwa [norm_sub_rev, ← dist_eq_norm]
    have hsq_lt : ‖(∑ x : X, ξ.ofLp x • ι x) - h‖ ^ 2 < (δ₀ + δ) ^ 2 := by
      nlinarith [norm_nonneg ((∑ x : X, ξ.ofLp x • ι x) - h)]
    have hquad_le := le_finiteQuadMConstant_of_mem hlt_top hξ
    rw [inner_pDistLin_one_eq_two_mul_sq_sub_norm_sq hι hsphere hξ] at hquad_le
    have hbound1 : 2 * ((δ₀ + δ) ^ 2 - δ₀ ^ 2) < ε := by
      have hpos4 : (0 : ℝ) < 4 * (δ₀ + 1) := by positivity
      have h5 : 4 * (δ₀ + 1) * δ ≤ ε := by
        calc 4 * (δ₀ + 1) * δ ≤ 4 * (δ₀ + 1) * (ε / (4 * (δ₀ + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le_div hpos4.le
          _ = ε := by field_simp [hpos4.ne']
      nlinarith [mul_lt_mul_of_pos_left (by linarith : 2 * δ₀ + δ < 2 * (δ₀ + 1)) hδ_pos]
    linarith

/-- When the circumcenter $h$ lies in the affine span $\mathrm{aff}_{\mathbb{R}}(\iota(X))$ on a
nonempty finite pseudometric space, $M_{\mathrm{fin}}(X) = 2 r^2$. -/
theorem finiteQuadMConstant_eq_two_mul_radius_sq {X Y : Type*} [PseudoMetricSpace X] [Fintype X]
    [Nonempty X] [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y] {ι : X → Y}
    (hι : IsSqrtEmbedding ι) {h : Y} {r : ℝ} (hsphere : ∀ x : X, ‖ι x - h‖ = r)
    (hh : h ∈ affineSpan ℝ (Set.range ι)) :
    finiteQuadMConstant X = 2 * r ^ 2 := by
  rw [finiteQuadMConstant_eq_two_mul_sq_sub_infDist_sq hι hsphere, Metric.infDist_zero_of_mem hh]
  ring

end Circumsphere

/-! ### Exact Benchmarks on $\{0, 1\} \subset \mathbb{R}$ and $\{0, 1, 2\} \subset \mathbb{R}$ -/

section Benchmarks

private noncomputable def equivFinTwoPairZeroOne : Fin 2 ≃ ({0, 1} : Set ℝ) where
  toFun i := if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
  invFun x := by
    classical
    exact if (x : ℝ) = 0 then 0 else 1
  left_inv i := by fin_cases i <;> classical simp
  right_inv x := by
    rcases x with ⟨v, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> classical simp

private noncomputable def equivFinThreeCollinear : Fin 3 ≃ ({0, 1, 2} : Set ℝ) where
  toFun
    | ⟨0, _⟩ => ⟨0, by simp⟩
    | ⟨1, _⟩ => ⟨1, by simp⟩
    | ⟨2, _⟩ => ⟨2, by simp⟩
  invFun x := by
    classical
    exact if (x : ℝ) = 0 then 0 else if (x : ℝ) = 1 then 1 else 2
  left_inv i := by fin_cases i <;> classical simp
  right_inv x := by
    rcases x with ⟨v, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> classical simp

/-- On the two-point metric subspace $\{0, 1\} \subset \mathbb{R}$, the real-valued quadratic
$M$-constant equals $1 / 2$ (attaining equality in the Nickolas–Wolf diameter bound). -/
theorem finiteQuadMConstant_pair_zero_one (instF : Fintype ({0, 1} : Set ℝ)) :
    finiteQuadMConstant ({0, 1} : Set ℝ) = 1 / 2 := by
  let e := equivFinTwoPairZeroOne
  have : Nontrivial ({0, 1} : Set ℝ) := ⟨⟨e 0, e 1, e.injective.ne (by decide)⟩⟩
  have h1 : IsPNegativeType 1 ({0, 1} : Set ℝ) :=
    isometry_subtypeVal.isPNegativeType
      (isPNegativeType_of_innerProductSpace zero_le_one one_le_two)
  have hd : dist (e 0) (e 1) = 1 := by
    simp [e, equivFinTwoPairZeroOne, Subtype.dist_eq, Real.dist_eq]
  let b : EuclideanSpace ℝ ({0, 1} : Set ℝ) := EuclideanSpace.allOnes ({0, 1} : Set ℝ)
  have hb_eq : pDistLin 1 ({0, 1} : Set ℝ) b = EuclideanSpace.allOnes ({0, 1} : Set ℝ) := by
    ext x
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [ofLp_pDistLin_apply, EuclideanSpace.ofLp_allOnes_apply, ← e.sum_comp, Fin.sum_univ_two]
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp [b, hd]
    · simp [b, dist_comm (e 1) (e 0), hd]
  have hs : ⟪b, EuclideanSpace.allOnes ({0, 1} : Set ℝ)⟫_ℝ = 2 := by
    rw [EuclideanSpace.inner_allOnes_right, ← e.sum_comp, Fin.sum_univ_two]
    simp [b]; norm_num
  rw [finiteQuadMConstant_eq_inv_inner_allOnes h1 hb_eq (by linarith), hs]
  norm_num

/-- On the collinear three-point subspace $\{0, 1, 2\} \subset \mathbb{R}$, the real-valued
quadratic $M$-constant equals $1$. -/
theorem finiteQuadMConstant_collinear_three (instF : Fintype ({0, 1, 2} : Set ℝ)) :
    finiteQuadMConstant ({0, 1, 2} : Set ℝ) = 1 := by
  let e := equivFinThreeCollinear
  have : Nontrivial ({0, 1, 2} : Set ℝ) := ⟨⟨e 0, e 1, e.injective.ne (by decide)⟩⟩
  have h1 : IsPNegativeType 1 ({0, 1, 2} : Set ℝ) :=
    isometry_subtypeVal.isPNegativeType
      (isPNegativeType_of_innerProductSpace zero_le_one one_le_two)
  have hd : ∀ i j : Fin 3, dist (e i) (e j) = |(i : ℝ) - j| := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [e, equivFinThreeCollinear, Subtype.dist_eq, Real.dist_eq]
  let b : EuclideanSpace ℝ ({0, 1, 2} : Set ℝ) := by
    classical
    exact WithLp.toLp 2 fun x ↦ if (x : ℝ) = 1 then 0 else (1 / 2 : ℝ)
  have hb_val : ∀ i : Fin 3, b.ofLp (e i) = if i = 1 then 0 else (1 / 2 : ℝ) := fun i ↦ by
    classical
    change (if ((e i : ({0, 1, 2} : Set ℝ)) : ℝ) = 1 then (0 : ℝ) else 1 / 2) = _
    fin_cases i <;> simp [e, equivFinThreeCollinear]
  have hb_eq : pDistLin 1 ({0, 1, 2} : Set ℝ) b = EuclideanSpace.allOnes ({0, 1, 2} : Set ℝ) := by
    ext x
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [ofLp_pDistLin_apply, EuclideanSpace.ofLp_allOnes_apply, ← e.sum_comp, Fin.sum_univ_three]
    fin_cases i <;> simp [hd, hb_val]; norm_num
  have hs : ⟪b, EuclideanSpace.allOnes ({0, 1, 2} : Set ℝ)⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_allOnes_right, ← e.sum_comp, Fin.sum_univ_three,
      hb_val 0, hb_val 1, hb_val 2]
    norm_num
  rw [finiteQuadMConstant_eq_inv_inner_allOnes h1 hb_eq (by linarith), hs]
  norm_num

end Benchmarks

end Metric
