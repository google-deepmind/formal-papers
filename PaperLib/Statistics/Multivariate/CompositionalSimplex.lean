module

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.Distributions.LogisticNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Compositional Data Geometry and Power-Transform Calculus on the Open Simplex

This module extends `TauCeti.openStdSimplex` and `Convexity.centeredLogRatio`
(`PaperLib.Analysis.Convex.CenteredLogRatio`) and bridges
`TauCeti.Probability.dirichletNormalize`, `TauCeti.Probability.logisticNormalLogRatio`, and
`TauCeti.Probability.logisticNormalChart` (`TauCeti.Probability.Distributions.LogisticNormal.Basic`)
with Aitchison vector-space geometry, Aitchison inner product and squared distance, contrast and
Helmert matrices, isometric log-ratio (`ilr`) coordinates, Box–Cox and power-transform asymptotics,
and partial-derivative calculus on `ι → ℝ`, proved under standard Lean axioms:

1. **Geometric mean and `clr` formula (`geomMean`, `log_geomMean`,
   `centeredLogRatio_eq_log_div_geomMean`)**: coordinatewise geometric mean `(∏ i, q i) ^ (|ι|⁻¹)`,
   its arithmetic-mean log identity, and identification of `Convexity.centeredLogRatio q i` with
   `Real.log (q i / geomMean q)`.
2. **Simplex closure, perturbation, and powering (`simplexClosure`, `simplexPerturb`,
   `simplexPower`)**: unit-sum normalization bridged to `TauCeti.Probability.dirichletNormalize`
   (`dirichletNormalize_eq_simplexClosure`), closure onto `TauCeti.openStdSimplex ℝ ι`, abelian
   Aitchison perturbation monoid structure with uniform barycenter identity, real scalar powering
   laws, and linearity under `Convexity.centeredLogRatio`.
3. **Additive log-ratio bridge (`alr`, `alrInv`)**: coordinatewise additive log-ratio maps on
   `ι → ℝ` and `{i // i ≠ i₀} → ℝ` bridged directly to
   `TauCeti.Probability.logisticNormalLogRatio` and `TauCeti.Probability.logisticNormalChart`, with
   open-simplex bijection and Aitchison linearization laws.
4. **Aitchison inner product, squared distance, and power-transform limits (`aitchisonInner`,
   `aitchisonDistSq`, `boxCox`)**: pairwise log-ratio inner product, definiteness of
   `aitchisonDistSq` on `TauCeti.openStdSimplex ℝ ι`, pairwise and strictly lower-triangular
   log-ratio representations, zero-exponent Box–Cox limit to `Real.log`, and convergence of rescaled
   `simplexPower` squared Euclidean distances to `aitchisonDistSq` as `β → 0`.
5. **Coordinate partial derivatives of `Convexity.centeredLogRatio`
   (`hasDerivAt_centeredLogRatio_update`, `deriv_centeredLogRatio_update`,
   `hasDerivAt_deriv_centeredLogRatio_update`)**: exact first and second coordinate partial
   derivatives along `Function.update` on the positive orthant.
6. **Contrast matrices, Helmert matrices, and isometric log-ratio (`IsContrastMatrix`,
   `helmertMatrix`, `ilr`, `ilrInv`, `ilrEquiv`, `simplexBasisElem`)**: orthonormal contrast matrix
   identities, explicit $p \times (p + 1)$ Helmert contrast matrices,
   `TauCeti.openStdSimplex ℝ ι ≃ (Fin p → ℝ)` bijection, Aitchison isometry, orthonormal simplex
   basis, and two-part logit alignment.

## Main declarations

* `Statistics.geomMean`, `Statistics.geomMean_pos`, `Statistics.log_geomMean`,
  `Statistics.geomMean_const`, `Statistics.geomMean_uniform`.
* `Statistics.simplexClosure`, `Statistics.dirichletNormalize_eq_simplexClosure`,
  `Statistics.mem_openSimplex_simplexClosure`, `Statistics.simplexClosure_smul_pos`,
  `Statistics.simplexClosure_of_mem_openSimplex`, `Statistics.simplexPerturb`,
  `Statistics.simplexPerturb_comm`, `Statistics.simplexPerturb_assoc`, `Statistics.simplexPower`,
  `Statistics.simplexPower_zero`, `Statistics.simplexPower_one`, `Statistics.simplexPower_mul`.
* `Statistics.centeredLogRatio_eq_log_div_geomMean`, `Statistics.centeredLogRatio_simplexClosure`,
  `Statistics.centeredLogRatio_simplexPerturb`, `Statistics.centeredLogRatio_simplexPower`,
  `Statistics.centeredLogRatio_exp_geodesic`.
* `Statistics.alr`, `Statistics.alrInv`, `Statistics.alr_eq_logisticNormalLogRatio`,
  `Statistics.alrInv_eq_logisticNormalChart`, `Statistics.mem_openSimplex_alrInv`,
  `Statistics.alr_alrInv`, `Statistics.alrInv_alr`, `Statistics.alr_exp_geodesic`.
* `Statistics.aitchisonInner`, `Statistics.aitchisonInner_eq_sum_centeredLogRatio`,
  `Statistics.aitchisonDistSq`, `Statistics.aitchisonDistSq_eq_zero_iff`,
  `Statistics.aitchisonDistSq_eq_pairwise_sum`, `Statistics.aitchisonDistSq_eq_lt_sum`,
  `Statistics.boxCox`, `Statistics.tendsto_boxCox_zero`,
  `Statistics.hasDerivAt_simplexPower_zero`,
  `Statistics.tendsto_inv_sq_mul_weighted_sq_simplexPower`.
* `Statistics.hasDerivAt_centeredLogRatio_update`, `Statistics.deriv_centeredLogRatio_update`,
  `Statistics.hasDerivAt_deriv_centeredLogRatio_update`.
* `Statistics.IsContrastMatrix`, `Statistics.helmertMatrix`,
  `Statistics.isContrastMatrix_helmertMatrix`, `Statistics.ilr`, `Statistics.ilrInv`,
  `Statistics.ilr_ilrInv`, `Statistics.ilrInv_ilr`, `Statistics.ilrEquiv`,
  `Statistics.simplexBasisElem`, `Statistics.aitchisonDistSq_eq_sum_ilr_sub_sq`,
  `Statistics.ilr_helmertMatrix_one_apply`.
* `Statistics.fin3SampleDist`, `Statistics.fin3SampleDist_mem_openSimplex`,
  `Statistics.isProbDist_and_not_mem_openSimplex_fin3_boundary`.

## References

* Ionas Erb, *Power Transformations of Relative Count Data as a Shrinkage Problem*,
  arXiv:2205.09215 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Topology Matrix
open Convexity TauCeti.Probability

namespace Statistics

/-! ### 1. Geometric Mean and `centeredLogRatio` Division Identity -/

section GeomMean

variable {ι : Type*} [Fintype ι]

/-- The geometric mean `(∏ i, q i) ^ ((Fintype.card ι : ℝ)⁻¹)` of the coordinates of `q`. -/
noncomputable def geomMean (q : ι → ℝ) : ℝ :=
  (∏ i, q i) ^ ((Fintype.card ι : ℝ)⁻¹)

/-- Definitional expansion of `Statistics.geomMean`. -/
theorem geomMean_def (q : ι → ℝ) :
    geomMean q = (∏ i, q i) ^ ((Fintype.card ι : ℝ)⁻¹) := by rfl

/-- The geometric mean of a strictly positive vector is strictly positive. -/
theorem geomMean_pos {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    0 < geomMean q :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hq i) _

/-- The logarithm of the geometric mean of a strictly positive vector equals the arithmetic mean
of its coordinatewise logarithms. -/
theorem log_geomMean {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    Real.log (geomMean q) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.log (q i) := by
  rw [geomMean_def, Real.log_rpow (Finset.prod_pos fun i _ ↦ hq i),
    Real.log_prod (fun i _ ↦ (hq i).ne')]

/-- The geometric mean of a positive constant vector on a nonempty finite type equals `c`. -/
theorem geomMean_const [Nonempty ι] {c : ℝ} (hc : 0 < c) :
    geomMean (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [geomMean_def, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
    ← Real.rpow_mul hc.le, mul_inv_cancel₀ hcard, Real.rpow_one]

/-- The geometric mean of the uniform barycenter `fun _ ↦ (Fintype.card ι : ℝ)⁻¹` on a nonempty
finite type is `(Fintype.card ι : ℝ)⁻¹`. -/
theorem geomMean_uniform [Nonempty ι] :
    geomMean (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) = (Fintype.card ι : ℝ)⁻¹ :=
  geomMean_const (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- On a strictly positive vector `q`, `Convexity.centeredLogRatio q i` equals
`Real.log (q i / geomMean q)`. -/
theorem centeredLogRatio_eq_log_div_geomMean {q : ι → ℝ} (hq : ∀ k, 0 < q k) (i : ι) :
    centeredLogRatio q i = Real.log (q i / geomMean q) := by
  rw [centeredLogRatio_apply, Real.log_div (hq i).ne' (geomMean_pos hq).ne', log_geomMean hq,
    div_eq_mul_inv, mul_comm]

end GeomMean

/-! ### 2. Simplex Closure, Perturbation, Powering, and `centeredLogRatio` Linearization -/

section SimplexOperations

variable {ι : Type*} [Fintype ι]

/-- The simplex closure operator normalizing `x : ι → ℝ` via
`TauCeti.Probability.dirichletNormalize x`: coordinatewise `x i / ∑ k, x k`. -/
noncomputable def simplexClosure (x : ι → ℝ) : ι → ℝ :=
  EuclideanSpace.equiv ι ℝ (dirichletNormalize x)

/-- Definitional expansion of `Statistics.simplexClosure`. -/
theorem simplexClosure_def (x : ι → ℝ) :
    simplexClosure x = fun i ↦ x i / ∑ k, x k := by
  ext i; simp [simplexClosure, dirichletNormalize_apply]

/-- Pointwise evaluation formula for `Statistics.simplexClosure`. -/
@[simp, grind =]
theorem simplexClosure_apply (x : ι → ℝ) (i : ι) :
    simplexClosure x i = x i / ∑ k, x k := by
  simp [simplexClosure, dirichletNormalize_apply]

/-- Bridge between `TauCeti.Probability.dirichletNormalize` and `Statistics.simplexClosure`. -/
theorem dirichletNormalize_eq_simplexClosure (x : ι → ℝ) :
    dirichletNormalize x = (EuclideanSpace.equiv ι ℝ).symm (simplexClosure x) := by
  rw [simplexClosure, ContinuousLinearEquiv.symm_apply_apply]

private lemma sum_pos_of_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) (i : ι) :
    0 < ∑ k, x k :=
  Finset.sum_pos (fun k _ ↦ hx k) ⟨i, Finset.mem_univ i⟩

/-- Normalizing a strictly positive vector on a nonempty finite type yields an element of
`TauCeti.openStdSimplex ℝ ι`. -/
theorem mem_openSimplex_simplexClosure [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    simplexClosure x ∈ TauCeti.openStdSimplex ℝ ι := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsum : 0 < ∑ k, x k := sum_pos_of_pos hx i₀
  rw [TauCeti.mem_openStdSimplex_iff_sum_eq_one]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [simplexClosure_apply]; exact div_pos (hx i) hsum
  · simp_rw [simplexClosure_apply]
    rw [← Finset.sum_div, div_self hsum.ne']

/-- Simplex closure is invariant under multiplication by any strictly positive scalar. -/
theorem simplexClosure_smul_pos {c : ℝ} (hc : 0 < c) (x : ι → ℝ) :
    simplexClosure (fun i ↦ c * x i) = simplexClosure x := by
  rw [simplexClosure, dirichletNormalize_const_mul hc.ne']; rfl

/-- Simplex closure acts as the identity on `TauCeti.openStdSimplex ℝ ι`. -/
theorem simplexClosure_of_mem_openSimplex {q : ι → ℝ} (hq : q ∈ TauCeti.openStdSimplex ℝ ι) :
    simplexClosure q = q := by
  ext i
  rw [simplexClosure_apply, (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hq).2, div_one]

/-- Simplex closure is idempotent on strictly positive vectors. -/
theorem simplexClosure_idem {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    simplexClosure (simplexClosure x) = simplexClosure x := by
  ext i
  have : Nonempty ι := ⟨i⟩
  rw [simplexClosure_of_mem_openSimplex (mem_openSimplex_simplexClosure hx)]

/-- Aitchison perturbation: coordinatewise product followed by `simplexClosure`. -/
noncomputable def simplexPerturb (p q : ι → ℝ) (i : ι) : ℝ :=
  simplexClosure (fun k ↦ p k * q k) i

/-- Definitional expansion of `Statistics.simplexPerturb`. -/
theorem simplexPerturb_def (p q : ι → ℝ) :
    simplexPerturb p q = simplexClosure (fun k ↦ p k * q k) := by rfl

/-- Pointwise evaluation formula for `Statistics.simplexPerturb`. -/
@[simp, grind =]
theorem simplexPerturb_apply (p q : ι → ℝ) (i : ι) :
    simplexPerturb p q i = (p i * q i) / ∑ k, p k * q k := by
  rw [simplexPerturb, simplexClosure_apply]

/-- Perturbing two strictly positive vectors on a nonempty finite type yields a point of
`TauCeti.openStdSimplex ℝ ι`. -/
theorem mem_openSimplex_simplexPerturb [Nonempty ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    simplexPerturb p q ∈ TauCeti.openStdSimplex ℝ ι :=
  mem_openSimplex_simplexClosure fun i ↦ mul_pos (hp i) (hq i)

/-- Aitchison perturbation is commutative. -/
theorem simplexPerturb_comm (p q : ι → ℝ) :
    simplexPerturb p q = simplexPerturb q p := by
  ext i; simp only [simplexPerturb_apply, mul_comm]

/-- Aitchison perturbation is associative on strictly positive vectors. -/
theorem simplexPerturb_assoc {p q r : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i) :
    simplexPerturb (simplexPerturb p q) r = simplexPerturb p (simplexPerturb q r) := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have h1 : 0 < (∑ k, p k * q k)⁻¹ :=
      inv_pos.mpr (sum_pos_of_pos (fun k ↦ mul_pos (hp k) (hq k)) i)
    have h2 : 0 < (∑ k, q k * r k)⁻¹ :=
      inv_pos.mpr (sum_pos_of_pos (fun k ↦ mul_pos (hq k) (hr k)) i)
    have hL : (fun k ↦ simplexPerturb p q k * r k) =
        fun k ↦ (∑ j, p j * q j)⁻¹ * (p k * q k * r k) := by
      ext k; simp [div_eq_inv_mul, mul_assoc]
    have hR : (fun k ↦ p k * simplexPerturb q r k) =
        fun k ↦ (∑ j, q j * r j)⁻¹ * (p k * q k * r k) := by
      ext k; simp [div_eq_inv_mul]; ring
    rw [simplexPerturb_def (simplexPerturb p q) r, simplexPerturb_def p (simplexPerturb q r),
      hL, hR, simplexClosure_smul_pos h1, simplexClosure_smul_pos h2]
  · rw [not_nonempty_iff] at hι; ext i; exact IsEmpty.elim hι i

/-- Perturbing on the left by the uniform barycenter acts as the identity on
`TauCeti.openStdSimplex ℝ ι`. -/
theorem simplexPerturb_uniform_left {q : ι → ℝ} (hq : q ∈ TauCeti.openStdSimplex ℝ ι) :
    simplexPerturb (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) q = q := by
  have : Nonempty ι := nonempty_of_mem_openSimplex hq
  have hc : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [simplexPerturb_def, simplexClosure_smul_pos hc, simplexClosure_of_mem_openSimplex hq]

/-- Perturbing on the right by the uniform barycenter acts as the identity on
`TauCeti.openStdSimplex ℝ ι`. -/
theorem simplexPerturb_uniform_right {q : ι → ℝ} (hq : q ∈ TauCeti.openStdSimplex ℝ ι) :
    simplexPerturb q (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) = q := by
  rw [simplexPerturb_comm, simplexPerturb_uniform_left hq]

/-- Aitchison powering: coordinatewise real exponentiation `q k ^ β` followed by closure. -/
noncomputable def simplexPower (β : ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  simplexClosure (fun k ↦ q k ^ β) i

/-- Definitional expansion of `Statistics.simplexPower`. -/
theorem simplexPower_def (β : ℝ) (q : ι → ℝ) :
    simplexPower β q = simplexClosure (fun k ↦ q k ^ β) := by rfl

/-- Pointwise evaluation formula for `Statistics.simplexPower`. -/
@[simp, grind =]
theorem simplexPower_apply (β : ℝ) (q : ι → ℝ) (i : ι) :
    simplexPower β q i = q i ^ β / ∑ k, q k ^ β := by
  rw [simplexPower, simplexClosure_apply]

/-- Powering a strictly positive vector on a nonempty finite type yields a point of
`TauCeti.openStdSimplex ℝ ι`. -/
theorem mem_openSimplex_simplexPower [Nonempty ι] (β : ℝ) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    simplexPower β q ∈ TauCeti.openStdSimplex ℝ ι :=
  mem_openSimplex_simplexClosure fun i ↦ Real.rpow_pos_of_pos (hq i) β

/-- Powering by `0` maps every vector to the uniform barycenter `fun _ ↦ (Fintype.card ι : ℝ)⁻¹`. -/
theorem simplexPower_zero (q : ι → ℝ) :
    simplexPower 0 q = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := by
  ext i; simp [one_div]

/-- Powering by `1` acts as the identity on `TauCeti.openStdSimplex ℝ ι`. -/
theorem simplexPower_one {q : ι → ℝ} (hq : q ∈ TauCeti.openStdSimplex ℝ ι) :
    simplexPower 1 q = q := by
  have h1 : (fun k ↦ q k ^ (1 : ℝ)) = q := by ext k; exact Real.rpow_one (q k)
  rw [simplexPower_def, h1, simplexClosure_of_mem_openSimplex hq]

/-- Iterated Aitchison powering multiplies scalar exponents on strictly positive vectors. -/
theorem simplexPower_mul (α β : ℝ) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    simplexPower α (simplexPower β q) = simplexPower (α * β) q := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    set S : ℝ := ∑ k, q k ^ β
    have hS : 0 < S := sum_pos_of_pos (fun k ↦ Real.rpow_pos_of_pos (hq k) β) i
    have hfun : (fun k ↦ simplexPower β q k ^ α) = fun k ↦ (S ^ α)⁻¹ * q k ^ (α * β) := by
      ext k
      rw [simplexPower_apply, Real.div_rpow (Real.rpow_nonneg (hq k).le β) hS.le,
        ← Real.rpow_mul (hq k).le, mul_comm β α, div_eq_inv_mul]
    rw [simplexPower_def α (simplexPower β q), simplexPower_def (α * β) q, hfun,
      simplexClosure_smul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hS α))]
  · rw [not_nonempty_iff] at hι; ext i; exact IsEmpty.elim hι i

/-- Aitchison powering distributes additively in the scalar exponent into perturbation. -/
theorem simplexPower_add (α β : ℝ) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    simplexPerturb (simplexPower α q) (simplexPower β q) = simplexPower (α + β) q := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    set Sα : ℝ := ∑ k, q k ^ α
    set Sβ : ℝ := ∑ k, q k ^ β
    have hSα : 0 < Sα := sum_pos_of_pos (fun k ↦ Real.rpow_pos_of_pos (hq k) α) i
    have hSβ : 0 < Sβ := sum_pos_of_pos (fun k ↦ Real.rpow_pos_of_pos (hq k) β) i
    have hfun : (fun k ↦ simplexPower α q k * simplexPower β q k) =
        fun k ↦ (Sα * Sβ)⁻¹ * q k ^ (α + β) := by
      ext k
      rw [simplexPower_apply, simplexPower_apply, div_mul_div_comm,
        ← Real.rpow_add (hq k), div_eq_inv_mul]
    rw [simplexPerturb_def (simplexPower α q) (simplexPower β q), simplexPower_def (α + β) q,
      hfun, simplexClosure_smul_pos (inv_pos.mpr (mul_pos hSα hSβ))]
  · rw [not_nonempty_iff] at hι; ext i; exact IsEmpty.elim hι i

/-- Aitchison powering distributes over perturbation on strictly positive vectors. -/
theorem simplexPower_simplexPerturb (β : ℝ) {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    simplexPower β (simplexPerturb p q) =
      simplexPerturb (simplexPower β p) (simplexPower β q) := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    set Spq : ℝ := ∑ k, p k * q k
    set Sp : ℝ := ∑ k, p k ^ β
    set Sq : ℝ := ∑ k, q k ^ β
    have hSpq_pos : 0 < Spq := sum_pos_of_pos (fun k ↦ mul_pos (hp k) (hq k)) i
    have hSpq : 0 < (Spq ^ β)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hSpq_pos β)
    have hSpSq : 0 < (Sp * Sq)⁻¹ := inv_pos.mpr (mul_pos
      (sum_pos_of_pos (fun k ↦ Real.rpow_pos_of_pos (hp k) β) i)
      (sum_pos_of_pos (fun k ↦ Real.rpow_pos_of_pos (hq k) β) i))
    have hL : (fun k ↦ simplexPerturb p q k ^ β) =
        fun k ↦ (Spq ^ β)⁻¹ * (p k ^ β * q k ^ β) := by
      ext k
      rw [simplexPerturb_apply, Real.div_rpow (mul_nonneg (hp k).le (hq k).le) hSpq_pos.le,
        Real.mul_rpow (hp k).le (hq k).le, div_eq_inv_mul]
    have hR : (fun k ↦ simplexPower β p k * simplexPower β q k) =
        fun k ↦ (Sp * Sq)⁻¹ * (p k ^ β * q k ^ β) := by
      ext k; rw [simplexPower_apply, simplexPower_apply, div_mul_div_comm, div_eq_inv_mul]
    rw [simplexPower_def β (simplexPerturb p q),
      simplexPerturb_def (simplexPower β p) (simplexPower β q), hL, hR,
      simplexClosure_smul_pos hSpq, simplexClosure_smul_pos hSpSq]
  · rw [not_nonempty_iff] at hι; ext i; exact IsEmpty.elim hι i

/-- `Convexity.centeredLogRatio` is invariant under `simplexClosure` on positive vectors. -/
theorem centeredLogRatio_simplexClosure {x : ι → ℝ} (hx : ∀ k, 0 < x k) :
    centeredLogRatio (simplexClosure x) = centeredLogRatio x := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have hS : 0 < (∑ k, x k)⁻¹ := inv_pos.mpr (sum_pos_of_pos hx i)
    have hfun : simplexClosure x = (∑ j, x j)⁻¹ • x := by
      ext k; simp [simplexClosure_apply, div_eq_inv_mul]
    rw [hfun, centeredLogRatio_smul hS hx]
  · rw [not_nonempty_iff] at hι; ext i; exact IsEmpty.elim hι i

/-- `Convexity.centeredLogRatio` converts Aitchison perturbation into coordinatewise addition. -/
theorem centeredLogRatio_simplexPerturb {p q : ι → ℝ}
    (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k) (i : ι) :
    centeredLogRatio (simplexPerturb p q) i = centeredLogRatio p i + centeredLogRatio q i := by
  have hpos : ∀ k, 0 < p k * q k := fun k ↦ mul_pos (hp k) (hq k)
  rw [simplexPerturb_def, congr_fun (centeredLogRatio_simplexClosure hpos) i,
    centeredLogRatio_apply, centeredLogRatio_apply, centeredLogRatio_apply]
  have hlog : ∀ k, Real.log (p k * q k) = Real.log (p k) + Real.log (q k) :=
    fun k ↦ Real.log_mul (hp k).ne' (hq k).ne'
  simp_rw [hlog, Finset.sum_add_distrib]
  ring

/-- `Convexity.centeredLogRatio` converts Aitchison powering into scalar multiplication. -/
theorem centeredLogRatio_simplexPower (β : ℝ) {q : ι → ℝ} (hq : ∀ k, 0 < q k) (i : ι) :
    centeredLogRatio (simplexPower β q) i = β * centeredLogRatio q i := by
  have hpos : ∀ k, 0 < q k ^ β := fun k ↦ Real.rpow_pos_of_pos (hq k) β
  rw [simplexPower_def, congr_fun (centeredLogRatio_simplexClosure hpos) i,
    centeredLogRatio_apply, centeredLogRatio_apply]
  have hlog : ∀ k, Real.log (q k ^ β) = β * Real.log (q k) :=
    fun k ↦ Real.log_rpow (hq k) β
  simp_rw [hlog, ← Finset.mul_sum]
  ring

/-- Along the Aitchison exponential geodesic, `Convexity.centeredLogRatio` interpolates linearly. -/
theorem centeredLogRatio_exp_geodesic (lam : ℝ) {τ q : ι → ℝ}
    (hτ : ∀ k, 0 < τ k) (hq : ∀ k, 0 < q k) (i : ι) :
    centeredLogRatio (simplexPerturb (simplexPower lam τ) (simplexPower (1 - lam) q)) i =
      lam * centeredLogRatio τ i + (1 - lam) * centeredLogRatio q i := by
  have : Nonempty ι := ⟨i⟩
  have h1 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexPower lam hτ)).1
  have h2 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexPower (1 - lam) hq)).1
  rw [centeredLogRatio_simplexPerturb h1 h2,
    centeredLogRatio_simplexPower lam hτ, centeredLogRatio_simplexPower (1 - lam) hq]

end SimplexOperations

/-! ### 3. Additive Log-Ratio Transform (`alr`) and Logistic-Normal Chart Bridge (`alrInv`) -/

section AdditiveLogRatio

variable {ι : Type*}

/-- The additive log-ratio (`alr`) transform relative to `i₀ : ι`, mapping `q : ι → ℝ` to
`j ↦ Real.log (q j / q i₀)` on `{i // i ≠ i₀}`, matching
`TauCeti.Probability.logisticNormalLogRatio`. -/
noncomputable def alr (i₀ : ι) (q : ι → ℝ) (j : {i // i ≠ i₀}) : ℝ :=
  EuclideanSpace.equiv {i // i ≠ i₀} ℝ
    (logisticNormalLogRatio i₀ ((EuclideanSpace.equiv ι ℝ).symm q)) j

/-- Definitional expansion of `Statistics.alr`. -/
theorem alr_def (i₀ : ι) (q : ι → ℝ) :
    alr i₀ q = fun j : {i // i ≠ i₀} ↦ Real.log (q j / q i₀) := by
  ext j; simp [alr, logisticNormalLogRatio_apply]

/-- Pointwise evaluation formula for `Statistics.alr`. -/
@[simp, grind =]
theorem alr_apply (i₀ : ι) (q : ι → ℝ) (j : {i // i ≠ i₀}) :
    alr i₀ q j = Real.log (q j / q i₀) := by
  simp [alr, logisticNormalLogRatio_apply]

/-- Bridge identifying `Statistics.alr` with `TauCeti.Probability.logisticNormalLogRatio`. -/
theorem alr_eq_logisticNormalLogRatio (i₀ : ι) (q : ι → ℝ) :
    alr i₀ q =
      EuclideanSpace.equiv {i // i ≠ i₀} ℝ
        (logisticNormalLogRatio i₀ ((EuclideanSpace.equiv ι ℝ).symm q)) := by
  rfl

/-- Each `alr` coordinate equals the difference `centeredLogRatio q j - centeredLogRatio q i₀`. -/
theorem alr_eq_centeredLogRatio_sub [Fintype ι] (i₀ : ι) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (j : {i // i ≠ i₀}) :
    alr i₀ q j = centeredLogRatio q j - centeredLogRatio q i₀ := by
  rw [alr_apply, Real.log_div (hq j).ne' (hq i₀).ne', centeredLogRatio_apply,
    centeredLogRatio_apply]
  ring

/-- The inverse additive log-ratio map (`alrInv`) relative to `i₀ : ι`, defined directly via
`TauCeti.Probability.logisticNormalChart`. -/
noncomputable def alrInv [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (θ : {i // i ≠ i₀} → ℝ) : ι → ℝ :=
  EuclideanSpace.equiv ι ℝ
    (logisticNormalChart i₀ ((EuclideanSpace.equiv {i // i ≠ i₀} ℝ).symm θ))

/-- Definitional expansion of `Statistics.alrInv`. -/
theorem alrInv_def [Fintype ι] [DecidableEq ι] (i₀ : ι) (θ : {i // i ≠ i₀} → ℝ) :
    alrInv i₀ θ = fun i ↦ Real.exp (if h : i = i₀ then 0 else θ ⟨i, h⟩) /
      (1 + ∑ j : {k // k ≠ i₀}, Real.exp (θ j)) := by
  ext i
  change logisticNormalChart i₀ ((EuclideanSpace.equiv {i // i ≠ i₀} ℝ).symm θ) i = _
  rw [logisticNormalChart_apply]
  simp only [Equiv.funSplitAt_symm_apply]
  split_ifs with h <;> simp

/-- Bridge identifying `Statistics.alrInv` with `TauCeti.Probability.logisticNormalChart`. -/
theorem alrInv_eq_logisticNormalChart [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (θ : {i // i ≠ i₀} → ℝ) :
    (EuclideanSpace.equiv ι ℝ).symm (alrInv i₀ θ) =
      logisticNormalChart i₀ ((EuclideanSpace.equiv {i // i ≠ i₀} ℝ).symm θ) := by
  rw [alrInv, ContinuousLinearEquiv.symm_apply_apply]

/-- Evaluation of `alrInv i₀ θ` at the reference coordinate `i₀`. -/
@[simp]
theorem alrInv_apply_self [Fintype ι] [DecidableEq ι] (i₀ : ι) (θ : {i // i ≠ i₀} → ℝ) :
    alrInv i₀ θ i₀ = (1 + ∑ j : {k // k ≠ i₀}, Real.exp (θ j))⁻¹ := by
  simp [alrInv]

/-- Evaluation of `alrInv i₀ θ` away from the reference coordinate `i₀`. -/
@[simp]
theorem alrInv_apply_ne [Fintype ι] [DecidableEq ι] (i₀ : ι) (θ : {i // i ≠ i₀} → ℝ)
    {i : ι} (hi : i ≠ i₀) :
    alrInv i₀ θ i = Real.exp (θ ⟨i, hi⟩) / (1 + ∑ j : {k // k ≠ i₀}, Real.exp (θ j)) := by
  have hcoe := logisticNormalChart_apply_coe i₀
    ((EuclideanSpace.equiv {i // i ≠ i₀} ℝ).symm θ) ⟨i, hi⟩
  simpa [alrInv] using hcoe

/-- For every `θ`, `alrInv i₀ θ` lies in `TauCeti.openStdSimplex ℝ ι`. -/
theorem mem_openSimplex_alrInv [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (θ : {i // i ≠ i₀} → ℝ) :
    alrInv i₀ θ ∈ TauCeti.openStdSimplex ℝ ι := by
  rw [TauCeti.mem_openStdSimplex_iff_sum_eq_one]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa [alrInv] using
      logisticNormalChart_pos i₀ ((EuclideanSpace.equiv {i // i ≠ i₀} ℝ).symm θ) i
  · simp [alrInv]

/-- `alr i₀` is a left inverse to `alrInv i₀`. -/
@[simp]
theorem alr_alrInv [Fintype ι] [DecidableEq ι] (i₀ : ι) (θ : {i // i ≠ i₀} → ℝ) :
    alr i₀ (alrInv i₀ θ) = θ := by
  ext j
  rw [alr_eq_logisticNormalLogRatio, alrInv_eq_logisticNormalChart,
    logisticNormalLogRatio_chart]
  simp

/-- `alrInv i₀` is a left inverse to `alr i₀` on `TauCeti.openStdSimplex ℝ ι`. -/
theorem alrInv_alr [Fintype ι] [DecidableEq ι] (i₀ : ι) {q : ι → ℝ}
    (hq : q ∈ TauCeti.openStdSimplex ℝ ι) :
    alrInv i₀ (alr i₀ q) = q := by
  obtain ⟨hpos, hsum⟩ := TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hq
  ext i
  have h := logisticNormalChart_logRatio i₀ (x := (EuclideanSpace.equiv ι ℝ).symm q)
    (fun k ↦ by simpa using hpos k) (by simpa using hsum)
  have halr : (EuclideanSpace.equiv {i // i ≠ i₀} ℝ).symm (alr i₀ q) =
      logisticNormalLogRatio i₀ ((EuclideanSpace.equiv ι ℝ).symm q) := by
    rw [alr_eq_logisticNormalLogRatio, ContinuousLinearEquiv.symm_apply_apply]
  have hi := congrFun (congrArg (fun x ↦ EuclideanSpace.equiv ι ℝ x) h) i
  change (EuclideanSpace.equiv ι ℝ)
      (logisticNormalChart i₀ ((EuclideanSpace.equiv {i // i ≠ i₀} ℝ).symm (alr i₀ q))) i = q i
  rw [halr]
  exact hi

/-- The additive log-ratio transform of the uniform barycenter vanishes identically. -/
theorem alr_uniform [Fintype ι] (i₀ : ι) (j : {i // i ≠ i₀}) :
    alr i₀ (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) j = 0 := by
  have : Nonempty ι := ⟨i₀⟩
  have hpos : ∀ i : ι, 0 < (Fintype.card ι : ℝ)⁻¹ :=
    fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [alr_eq_centeredLogRatio_sub i₀ hpos, centeredLogRatio_uniform]
  simp

/-- The additive log-ratio transform is invariant under `simplexClosure` on positive vectors. -/
theorem alr_simplexClosure [Fintype ι] (i₀ : ι) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) (j : {i // i ≠ i₀}) :
    alr i₀ (simplexClosure x) j = alr i₀ x j := by
  have : Nonempty ι := ⟨i₀⟩
  have hpos := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexClosure hx)).1
  rw [alr_eq_centeredLogRatio_sub i₀ hpos,
    centeredLogRatio_simplexClosure hx, ← alr_eq_centeredLogRatio_sub i₀ hx]

/-- `alr` linearizes Aitchison perturbation into addition. -/
theorem alr_simplexPerturb [Fintype ι] (i₀ : ι) {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (j : {i // i ≠ i₀}) :
    alr i₀ (simplexPerturb p q) j = alr i₀ p j + alr i₀ q j := by
  have : Nonempty ι := ⟨i₀⟩
  have hpos := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexPerturb hp hq)).1
  rw [alr_eq_centeredLogRatio_sub i₀ hpos,
    centeredLogRatio_simplexPerturb hp hq, centeredLogRatio_simplexPerturb hp hq,
    alr_eq_centeredLogRatio_sub i₀ hp, alr_eq_centeredLogRatio_sub i₀ hq]
  ring

/-- `alr` linearizes Aitchison powering into scalar multiplication. -/
theorem alr_simplexPower [Fintype ι] (i₀ : ι) (β : ℝ) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (j : {i // i ≠ i₀}) :
    alr i₀ (simplexPower β q) j = β * alr i₀ q j := by
  have : Nonempty ι := ⟨i₀⟩
  have hpos := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexPower β hq)).1
  rw [alr_eq_centeredLogRatio_sub i₀ hpos,
    centeredLogRatio_simplexPower β hq, centeredLogRatio_simplexPower β hq,
    alr_eq_centeredLogRatio_sub i₀ hq]
  ring

/-- Along the Aitchison exponential geodesic, `alr` interpolates linearly. -/
theorem alr_exp_geodesic [Fintype ι] (i₀ : ι) (lam : ℝ) {τ q : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (hq : ∀ i, 0 < q i) (j : {i // i ≠ i₀}) :
    alr i₀ (simplexPerturb (simplexPower lam τ) (simplexPower (1 - lam) q)) j =
      lam * alr i₀ τ j + (1 - lam) * alr i₀ q j := by
  have : Nonempty ι := ⟨i₀⟩
  have h1 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexPower lam hτ)).1
  have h2 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexPower (1 - lam) hq)).1
  rw [alr_simplexPerturb i₀ h1 h2,
    alr_simplexPower i₀ lam hτ, alr_simplexPower i₀ (1 - lam) hq]

end AdditiveLogRatio

/-! ### 4. Aitchison Inner Product, Squared Distance, Box–Cox, and Power-Transform Limit -/

section AitchisonDistanceAndPowerLimit

variable {ι : Type*} [Fintype ι]

/-- The Aitchison inner product on `ι → ℝ`, defined directly via the pairwise log-ratio
double sum `(2 * |ι|)⁻¹ * ∑ l, ∑ k, Real.log (p l / p k) * Real.log (q l / q k)`. -/
noncomputable def aitchisonInner (p q : ι → ℝ) : ℝ :=
  (1 / (2 * (Fintype.card ι : ℝ))) *
    ∑ l : ι, ∑ k : ι, Real.log (p l / p k) * Real.log (q l / q k)

/-- Definitional expansion of `Statistics.aitchisonInner`. -/
theorem aitchisonInner_def (p q : ι → ℝ) :
    aitchisonInner p q = (1 / (2 * (Fintype.card ι : ℝ))) *
      ∑ l : ι, ∑ k : ι, Real.log (p l / p k) * Real.log (q l / q k) := by rfl

/-- The Aitchison inner product is symmetric. -/
theorem aitchisonInner_symm (p q : ι → ℝ) :
    aitchisonInner p q = aitchisonInner q p := by
  rw [aitchisonInner_def, aitchisonInner_def]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- On strictly positive vectors over a nonempty finite type, `aitchisonInner p q` equals the
Euclidean inner product `∑ i, centeredLogRatio p i * centeredLogRatio q i`. -/
theorem aitchisonInner_eq_sum_centeredLogRatio [Nonempty ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    aitchisonInner p q = ∑ i : ι, centeredLogRatio p i * centeredLogRatio q i := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlog : ∀ {z : ι → ℝ}, (∀ i, 0 < z i) → ∀ l k : ι,
      Real.log (z l / z k) = centeredLogRatio z l - centeredLogRatio z k := by
    intro z hz l k
    rw [centeredLogRatio_apply, centeredLogRatio_apply,
      Real.log_div (hz l).ne' (hz k).ne']
    ring
  rw [aitchisonInner_def]
  simp_rw [hlog hp, hlog hq]
  have hsum : ∑ l : ι, ∑ k : ι,
      (centeredLogRatio p l - centeredLogRatio p k) *
        (centeredLogRatio q l - centeredLogRatio q k) =
      2 * (Fintype.card ι : ℝ) * ∑ i : ι, centeredLogRatio p i * centeredLogRatio q i := by
    have h1 : ∑ l : ι, ∑ k : ι,
        (centeredLogRatio p l - centeredLogRatio p k) *
          (centeredLogRatio q l - centeredLogRatio q k) =
        ∑ l : ι, ∑ k : ι,
          ((centeredLogRatio p l * centeredLogRatio q l +
              centeredLogRatio p k * centeredLogRatio q k) -
            (centeredLogRatio p l * centeredLogRatio q k +
              centeredLogRatio p k * centeredLogRatio q l)) := by
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h1]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hll : ∑ l : ι, ∑ _k : ι, centeredLogRatio p l * centeredLogRatio q l =
        (Fintype.card ι : ℝ) * ∑ i : ι, centeredLogRatio p i * centeredLogRatio q i := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hkk : ∑ _l : ι, ∑ k : ι, centeredLogRatio p k * centeredLogRatio q k =
        (Fintype.card ι : ℝ) * ∑ i : ι, centeredLogRatio p i * centeredLogRatio q i := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlk : ∑ l : ι, ∑ k : ι, centeredLogRatio p l * centeredLogRatio q k = 0 := by
      simp_rw [← Finset.mul_sum, sum_centeredLogRatio q, mul_zero, Finset.sum_const_zero]
    have hkl : ∑ l : ι, ∑ k : ι, centeredLogRatio p k * centeredLogRatio q l = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_centeredLogRatio q, mul_zero, Finset.sum_const_zero]
    rw [hll, hkk, hlk, hkl]; ring
  rw [hsum, one_div, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hcard)]

/-- For any strictly positive vector `p`, `0 ≤ aitchisonInner p p`. -/
theorem aitchisonInner_self_nonneg [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    0 ≤ aitchisonInner p p := by
  rw [aitchisonInner_eq_sum_centeredLogRatio hp hp]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- The squared Aitchison distance
`∑ j, (centeredLogRatio p j - centeredLogRatio q j) ^ 2` between two compositions. -/
noncomputable def aitchisonDistSq (p q : ι → ℝ) : ℝ :=
  ∑ j, (centeredLogRatio p j - centeredLogRatio q j) ^ 2

/-- Definitional expansion of `Statistics.aitchisonDistSq`. -/
theorem aitchisonDistSq_def (p q : ι → ℝ) :
    aitchisonDistSq p q = ∑ j, (centeredLogRatio p j - centeredLogRatio q j) ^ 2 := by rfl

/-- Squared Aitchison distance is nonnegative. -/
theorem aitchisonDistSq_nonneg (p q : ι → ℝ) :
    0 ≤ aitchisonDistSq p q :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (centeredLogRatio p j - centeredLogRatio q j)

/-- Squared Aitchison distance from a vector to itself is `0`. -/
@[simp]
theorem aitchisonDistSq_self (q : ι → ℝ) :
    aitchisonDistSq q q = 0 := by simp [aitchisonDistSq_def]

/-- Squared Aitchison distance is symmetric. -/
theorem aitchisonDistSq_symm (p q : ι → ℝ) :
    aitchisonDistSq p q = aitchisonDistSq q p := by
  simp_rw [aitchisonDistSq_def]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- On `TauCeti.openStdSimplex ℝ ι`, `aitchisonDistSq p q = 0` holds if and only if `p = q`. -/
theorem aitchisonDistSq_eq_zero_iff {p q : ι → ℝ}
    (hp : p ∈ TauCeti.openStdSimplex ℝ ι) (hq : q ∈ TauCeti.openStdSimplex ℝ ι) :
    aitchisonDistSq p q = 0 ↔ p = q := by
  constructor
  · intro h
    rw [aitchisonDistSq_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at h
    have hclr : centeredLogRatio p = centeredLogRatio q := by
      ext j; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))
    exact centeredLogRatio_injOn_openSimplex hp hq hclr
  · rintro rfl; exact aitchisonDistSq_self p

private lemma log_div_sub_log_div_eq_clr_diff {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (i j : ι) :
    Real.log (p i / p j) - Real.log (q i / q j) =
      (centeredLogRatio p i - centeredLogRatio q i) -
        (centeredLogRatio p j - centeredLogRatio q j) := by
  rw [Real.log_div (hp i).ne' (hp j).ne', Real.log_div (hq i).ne' (hq j).ne',
    centeredLogRatio_apply, centeredLogRatio_apply,
    centeredLogRatio_apply, centeredLogRatio_apply]
  ring

/-- Pairwise log-ratio representation of squared Aitchison distance over `ι × ι`. -/
theorem aitchisonDistSq_eq_pairwise_sum {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    aitchisonDistSq p q = (2 * (Fintype.card ι : ℝ))⁻¹ *
      ∑ i, ∑ j, (Real.log (p i / p j) - Real.log (q i / q j)) ^ 2 := by
  by_cases hι : Nonempty ι
  · have hD : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set u : ι → ℝ := fun i ↦ centeredLogRatio p i - centeredLogRatio q i
    have hsum_u : ∑ i, u i = 0 := by
      simp only [u, Finset.sum_sub_distrib, sum_centeredLogRatio p, sum_centeredLogRatio q,
        sub_zero]
    have hpair : (∑ i, ∑ j, (Real.log (p i / p j) - Real.log (q i / q j)) ^ 2) =
        2 * (Fintype.card ι : ℝ) * ∑ i, u i ^ 2 := by
      have hexp : ∀ i, (∑ j, (Real.log (p i / p j) - Real.log (q i / q j)) ^ 2) =
          (Fintype.card ι : ℝ) * u i ^ 2 - 2 * u i * (∑ j, u j) + ∑ j, u j ^ 2 := by
        intro i
        have hcongr : (∑ j, (Real.log (p i / p j) - Real.log (q i / q j)) ^ 2) =
            ∑ j, (u i ^ 2 - 2 * u i * u j + u j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [log_div_sub_log_div_eq_clr_diff hp hq i j]; dsimp [u]; ring
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [hexp, hsum_u, mul_zero, sub_zero]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    rw [hpair, aitchisonDistSq_def]
    exact (inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hD) _).symm
  · rw [not_nonempty_iff] at hι; simp [aitchisonDistSq_def]

/-- Strictly lower-triangular pairwise log-ratio representation of squared Aitchison distance. -/
theorem aitchisonDistSq_eq_lt_sum [LinearOrder ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    aitchisonDistSq p q = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, ∑ j with j < i, (Real.log (p i / p j) - Real.log (q i / q j)) ^ 2 := by
  set f : ι → ι → ℝ := fun i j ↦ (Real.log (p i / p j) - Real.log (q i / q j)) ^ 2
  have hdiag : ∀ i, f i i = 0 := fun i ↦ by
    dsimp [f]; rw [log_div_sub_log_div_eq_clr_diff hp hq i i]; ring
  have hsymm : ∀ i j, f i j = f j i := fun i j ↦ by
    dsimp [f]
    rw [log_div_sub_log_div_eq_clr_diff hp hq i j, log_div_sub_log_div_eq_clr_diff hp hq j i]
    ring
  have hgt_eq_lt : (∑ i, ∑ j with i < j, f i j) = ∑ i, ∑ j with j < i, f i j := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm j i]
  have hsplit : (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j with j < i, f i j := by
    have hrow : ∀ i, (∑ j, f i j) = (∑ j with j < i, f i j) + (∑ j with i < j, f i j) := by
      intro i; simp_rw [Finset.sum_filter]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hdiag j]
      · simp [hgt, not_lt.mpr hgt.le]
    simp_rw [hrow, Finset.sum_add_distrib, hgt_eq_lt, two_mul]
  rw [aitchisonDistSq_eq_pairwise_sum hp hq]
  change (2 * (Fintype.card ι : ℝ))⁻¹ * (∑ i, ∑ j, f i j) =
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j with j < i, f i j
  rw [hsplit, mul_inv_rev]; ring

/-- The Box–Cox power transformation `(x ^ β - 1) / β` for exponent `β : ℝ` and `x : ℝ`. -/
noncomputable def boxCox (β x : ℝ) : ℝ :=
  (x ^ β - 1) / β

/-- Definitional expansion of `Statistics.boxCox`. -/
theorem boxCox_def : boxCox = fun β x : ℝ ↦ (x ^ β - 1) / β := by rfl

/-- Pointwise evaluation formula for `Statistics.boxCox`. -/
@[simp, grind =]
theorem boxCox_apply (β x : ℝ) : boxCox β x = (x ^ β - 1) / β := by rfl

private lemma hasDerivAt_const_rpow_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun β : ℝ ↦ x ^ β) (Real.log x) 0 := by
  have hfun : (fun β : ℝ ↦ x ^ β) = fun β : ℝ ↦ Real.exp (Real.log x * β) := by
    ext β; exact Real.rpow_def_of_pos hx β
  rw [hfun]
  have hlin : HasDerivAt (fun β : ℝ ↦ Real.log x * β) (Real.log x * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul (Real.log x)
  simpa using hlin.exp

private lemma tendsto_finset_sum_nhds {α β : Type*} (s : Finset α) {f : α → β → ℝ}
    {l : Filter β} {g : α → ℝ} (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (𝓝 (g a))) :
    Filter.Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))
    simpa [Finset.sum_insert ha] using hadd

/-- As `β → 0` (`β ≠ 0`), `boxCox β x` converges to `Real.log x` for `x > 0`. -/
theorem tendsto_boxCox_zero {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun β ↦ boxCox β x) (𝓝[≠] 0) (𝓝 (Real.log x)) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_const_rpow_zero hx)).congr fun β ↦ ?_
  simp [boxCox_apply, div_eq_inv_mul]

/-- The derivative of `β ↦ simplexPower β p j` at `β = 0` equals
`(Fintype.card ι : ℝ)⁻¹ * centeredLogRatio p j` for any strictly positive vector `p`. -/
theorem hasDerivAt_simplexPower_zero {p : ι → ℝ} (hp : ∀ i, 0 < p i) (j : ι) :
    HasDerivAt (fun β ↦ simplexPower β p j)
      ((Fintype.card ι : ℝ)⁻¹ * centeredLogRatio p j) 0 := by
  have : Nonempty ι := ⟨j⟩
  have hD : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnum := hasDerivAt_const_rpow_zero (hp j)
  have hden := HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset ι)) ↦
    hasDerivAt_const_rpow_zero (hp k)
  have hden0 : (∑ _k : ι, p _k ^ (0 : ℝ)) ≠ 0 := by simp
  have hdiv := hnum.div hden hden0
  simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, one_mul] at hdiv
  have heq : (Real.log (p j) * (Fintype.card ι : ℝ) - ∑ k, Real.log (p k)) /
      (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ)⁻¹ * centeredLogRatio p j := by
    rw [centeredLogRatio_apply]; field_simp [hD]
  rw [heq] at hdiv
  convert hdiv using 1
  ext β
  exact simplexPower_apply β p j

/-- Rescaled squared Euclidean distances between `simplexPower β p` and `simplexPower β q`
converge to `aitchisonDistSq p q` as `β → 0` through nonzero exponents. -/
theorem tendsto_inv_sq_mul_weighted_sq_simplexPower {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    Filter.Tendsto
      (fun β : ℝ ↦ β⁻¹ ^ 2 *
        ∑ j : ι, (Fintype.card ι : ℝ) ^ 2 * (simplexPower β p j - simplexPower β q j) ^ 2)
      (𝓝[≠] 0) (𝓝 (aitchisonDistSq p q)) := by
  have hrewrite : (fun β : ℝ ↦ β⁻¹ ^ 2 *
        ∑ j : ι, (Fintype.card ι : ℝ) ^ 2 * (simplexPower β p j - simplexPower β q j) ^ 2) =
      fun β : ℝ ↦ ∑ j : ι,
        ((Fintype.card ι : ℝ) * (β⁻¹ * (simplexPower β p j - simplexPower β q j))) ^ 2 := by
    ext β; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrewrite, aitchisonDistSq_def]
  refine tendsto_finset_sum_nhds Finset.univ fun j _ ↦ ?_
  have : Nonempty ι := ⟨j⟩
  have hD : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiff := (hasDerivAt_simplexPower_zero hp j).sub (hasDerivAt_simplexPower_zero hq j)
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdiff
  have hslope' : Filter.Tendsto
      (fun β : ℝ ↦ β⁻¹ * (simplexPower β p j - simplexPower β q j)) (𝓝[≠] 0)
      (𝓝 ((Fintype.card ι : ℝ)⁻¹ * centeredLogRatio p j -
        (Fintype.card ι : ℝ)⁻¹ * centeredLogRatio q j)) :=
    hslope.congr fun β ↦ by simp
  have hmul := hslope'.const_mul (Fintype.card ι : ℝ)
  have hlim : (Fintype.card ι : ℝ) *
      ((Fintype.card ι : ℝ)⁻¹ * centeredLogRatio p j -
        (Fintype.card ι : ℝ)⁻¹ * centeredLogRatio q j) =
      centeredLogRatio p j - centeredLogRatio q j := by field_simp [hD]
  rw [hlim] at hmul
  exact hmul.pow 2

end AitchisonDistanceAndPowerLimit

/-! ### 5. Coordinate Partial Derivatives of `centeredLogRatio` and `Fin 3` Witnesses -/

section ClrPartialDerivatives

variable {ι : Type*} [Fintype ι]

/-- First coordinate partial derivative of `Convexity.centeredLogRatio` along coordinate `k` at a
strictly positive vector `q`: `(1 - D⁻¹) / q j` on the diagonal `j = k` and `-(D * q k)⁻¹` off
the diagonal. -/
theorem hasDerivAt_centeredLogRatio_update [DecidableEq ι] {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (j k : ι) :
    HasDerivAt (fun t ↦ centeredLogRatio (Function.update q k t) j)
      (if j = k then (1 - (Fintype.card ι : ℝ)⁻¹) / q j
        else -((Fintype.card ι : ℝ) * q k)⁻¹) (q k) := by
  set C : ℝ := ∑ i ∈ Finset.univ.erase k, Real.log (q i)
  have hsum_upd : ∀ t : ℝ, (∑ i : ι, Real.log (Function.update q k t i)) = Real.log t + C := by
    intro t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hmodel : HasDerivAt
        (fun t : ℝ ↦ (1 - (Fintype.card ι : ℝ)⁻¹) * Real.log t -
          (Fintype.card ι : ℝ)⁻¹ * C)
        ((1 - (Fintype.card ι : ℝ)⁻¹) / q j) (q j) := by
      have hd := ((Real.hasDerivAt_log (hq j).ne').const_mul
        (1 - (Fintype.card ι : ℝ)⁻¹)).sub_const ((Fintype.card ι : ℝ)⁻¹ * C)
      simpa [div_eq_mul_inv] using hd
    refine hmodel.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (hq j)] with t _
    rw [centeredLogRatio_apply, Function.update_self, hsum_upd t, div_eq_inv_mul]
    ring
  · simp only [hjk, ↓reduceIte]
    have hmodel : HasDerivAt
        (fun t : ℝ ↦ (Real.log (q j) - (Fintype.card ι : ℝ)⁻¹ * C) -
          (Fintype.card ι : ℝ)⁻¹ * Real.log t)
        (-((Fintype.card ι : ℝ) * q k)⁻¹) (q k) := by
      have hd := (hasDerivAt_const (q k) (Real.log (q j) - (Fintype.card ι : ℝ)⁻¹ * C)).sub
        ((Real.hasDerivAt_log (hq k).ne').const_mul (Fintype.card ι : ℝ)⁻¹)
      convert hd using 1
      rw [zero_sub, mul_inv_rev, mul_comm]
    refine hmodel.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (hq k)] with t _
    rw [centeredLogRatio_apply, Function.update_of_ne hjk, hsum_upd t, div_eq_inv_mul]
    ring

/-- Explicit formula for `deriv (fun t ↦ centeredLogRatio (Function.update q k t) j) (q k)`. -/
theorem deriv_centeredLogRatio_update [DecidableEq ι] {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (j k : ι) :
    deriv (fun t ↦ centeredLogRatio (Function.update q k t) j) (q k) =
      if j = k then (1 - (Fintype.card ι : ℝ)⁻¹) / q j
      else -((Fintype.card ι : ℝ) * q k)⁻¹ :=
  (hasDerivAt_centeredLogRatio_update hq j k).deriv

/-- Second coordinate partial derivative `∂² centeredLogRatio_j / (∂q_l ∂q_k)` at a strictly
positive vector `q`: mixed partial derivatives (`k ≠ l`) vanish, while pure second partial
derivatives (`k = l`) equal `-(1 - D⁻¹) / q j ^ 2` for `j = k` and `(D * q k ^ 2)⁻¹` for
`j ≠ k`. -/
theorem hasDerivAt_deriv_centeredLogRatio_update [DecidableEq ι] {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (j k l : ι) :
    HasDerivAt
      (fun t ↦ deriv (fun s ↦ centeredLogRatio (Function.update (Function.update q l t) k s) j)
        (Function.update q l t k))
      (if k = l then
        (if j = k then -(1 - (Fintype.card ι : ℝ)⁻¹) / q j ^ 2
          else ((Fintype.card ι : ℝ) * q k ^ 2)⁻¹)
      else 0) (q l) := by
  have hev : ∀ᶠ t : ℝ in 𝓝 (q l),
      deriv (fun s ↦ centeredLogRatio (Function.update (Function.update q l t) k s) j)
        (Function.update q l t k) =
      if j = k then (1 - (Fintype.card ι : ℝ)⁻¹) / Function.update q l t j
      else -((Fintype.card ι : ℝ) * Function.update q l t k)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds (hq l)] with t ht
    have hqt : ∀ i, 0 < Function.update q l t i := fun i ↦ by
      by_cases hil : i = l
      · subst hil; simpa using ht
      · simpa [hil] using hq i
    exact deriv_centeredLogRatio_update hqt j k
  by_cases hkl : k = l
  · subst hkl
    by_cases hjk : j = k
    · subst hjk
      have hmodel : HasDerivAt (fun t : ℝ ↦ (1 - (Fintype.card ι : ℝ)⁻¹) / t)
          (-(1 - (Fintype.card ι : ℝ)⁻¹) / q j ^ 2) (q j) := by
        have hd := (hasDerivAt_inv (hq j).ne').const_mul (1 - (Fintype.card ι : ℝ)⁻¹)
        convert hd using 1
        · ext t; exact div_eq_mul_inv _ t
        · ring
      simp only [↓reduceIte]
      refine hmodel.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht; simpa using ht
    · have hmodel : HasDerivAt (fun t : ℝ ↦ -((Fintype.card ι : ℝ) * t)⁻¹)
          (((Fintype.card ι : ℝ) * q k ^ 2)⁻¹) (q k) := by
        have hd := (hasDerivAt_inv (hq k).ne').const_mul (-(Fintype.card ι : ℝ)⁻¹)
        convert hd using 1
        · ext t; rw [mul_inv_rev]; ring
        · rw [mul_inv_rev]; ring
      simp only [↓reduceIte, hjk]
      refine hmodel.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht; simpa [hjk] using ht
  · simp only [hkl, ↓reduceIte]
    set c : ℝ := if j = k then (1 - (Fintype.card ι : ℝ)⁻¹) / q j
      else -((Fintype.card ι : ℝ) * q k)⁻¹
    refine (hasDerivAt_const (q l) c).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    rw [ht]
    by_cases hjk : j = k
    · subst hjk; simp [c, Function.update_of_ne hkl]
    · simp [c, hjk, Function.update_of_ne hkl]

end ClrPartialDerivatives

/-! ### 6. Contrast Matrices, Helmert Matrices, and Isometric Log-Ratio (`ilr`) -/

section ContrastMatricesAndIlr

/-- A matrix `V : Matrix (Fin p) ι ℝ` is a contrast matrix if its rows are orthonormal
(`V * Vᵀ = 1`) and `Vᵀ * V` is the orthogonal projection `1 - (card ι)⁻¹ • J` onto the zero-sum
hyperplane in `ℝ^ι`. -/
def IsContrastMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : Matrix (Fin p) ι ℝ) : Prop :=
  V * Vᵀ = 1 ∧ Vᵀ * V = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))

/-- Definitional characterization of `Statistics.IsContrastMatrix`. -/
theorem isContrastMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : Matrix (Fin p) ι ℝ) : IsContrastMatrix V ↔
      V * Vᵀ = 1 ∧ Vᵀ * V = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) :=
  Iff.rfl

/-- Equivalence characterization of `Statistics.IsContrastMatrix`. -/
theorem isContrastMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} : IsContrastMatrix V ↔
      V * Vᵀ = 1 ∧ Vᵀ * V = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) :=
  Iff.rfl

/-- Row orthonormality `V * Vᵀ = 1` of a contrast matrix. -/
theorem IsContrastMatrix.mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) : V * Vᵀ = 1 := hV.1

/-- Zero-sum hyperplane projection identity `Vᵀ * V = 1 - |ι|⁻¹ • J` for a contrast matrix. -/
theorem IsContrastMatrix.transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) :
    Vᵀ * V = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) := hV.2

/-- Every row of a contrast matrix sums to zero. -/
theorem IsContrastMatrix.row_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (j : Fin p) : ∑ i : ι, V j i = 0 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hones : (Vᵀ * V) *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0 := by
      rw [hV.2]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard, sub_self, Pi.zero_apply]
    have hv : V *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0 := by
      calc
        V *ᵥ (fun _ : ι ↦ (1 : ℝ)) = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ (V *ᵥ fun _ ↦ 1) := by
          rw [Matrix.one_mulVec]
        _ = (V * Vᵀ) *ᵥ (V *ᵥ fun _ ↦ 1) := by rw [hV.1]
        _ = V *ᵥ ((Vᵀ * V) *ᵥ fun _ ↦ 1) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hones, Matrix.mulVec_zero]
    simpa [Matrix.mulVec, dotProduct] using congrFun hv j

/-- On any nonempty index type `ι`, the row dimension `p` of a contrast matrix satisfies
`Fintype.card ι = p + 1`. -/
theorem IsContrastMatrix.card_eq_add_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ℕ} {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) : Fintype.card ι = p + 1 := by
  have htr1 : Matrix.trace (V * Vᵀ) = (p : ℝ) := by rw [hV.1, Matrix.trace_one, Fintype.card_fin]
  have htr2 : Matrix.trace (Vᵀ * V) = (Fintype.card ι : ℝ) - 1 := by
    rw [hV.2, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul]
    simp [Matrix.trace, Matrix.diag, smul_eq_mul]
  have heq : (p : ℝ) = (Fintype.card ι : ℝ) - 1 := by rw [← htr1, Matrix.trace_mul_comm, htr2]
  exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)

/-- The explicit `p × (p + 1)` Helmert contrast matrix whose `j`-th row (`0 ≤ j < p`) has
first `j + 1` entries `1 / √((j + 1)(j + 2))`, `(j + 1)`-st entry `-(j + 1) / √((j + 1)(j + 2))`,
and remaining entries `0`. -/
noncomputable def helmertMatrix (p : ℕ) : Matrix (Fin p) (Fin (p + 1)) ℝ :=
  Matrix.of fun (j : Fin p) (i : Fin (p + 1)) ↦
    if i.val ≤ j.val then 1 / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ)))
    else if i.val = j.val + 1 then
      -((j.val + 1 : ℝ) / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ))))
    else 0

/-- Definitional expansion of `Statistics.helmertMatrix`. -/
theorem helmertMatrix_def (p : ℕ) :
    helmertMatrix p = Matrix.of fun (j : Fin p) (i : Fin (p + 1)) ↦
      if i.val ≤ j.val then 1 / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ)))
      else if i.val = j.val + 1 then
        -((j.val + 1 : ℝ) / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ))))
      else 0 := by rfl

/-- Entrywise evaluation formula for `Statistics.helmertMatrix`. -/
@[simp]
theorem helmertMatrix_apply (p : ℕ) (j : Fin p) (i : Fin (p + 1)) :
    helmertMatrix p j i =
      if i.val ≤ j.val then 1 / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ)))
      else if i.val = j.val + 1 then
        -((j.val + 1 : ℝ) / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ))))
      else 0 := by rfl

private lemma helmertMatrix_succ_castSucc_castSucc {p : ℕ} (j : Fin p) (i : Fin (p + 1)) :
    helmertMatrix (p + 1) j.castSucc i.castSucc = helmertMatrix p j i := by
  simp [helmertMatrix_apply]

private lemma helmertMatrix_succ_castSucc_last {p : ℕ} (j : Fin p) :
    helmertMatrix (p + 1) j.castSucc (Fin.last (p + 1)) = 0 := by
  rw [helmertMatrix_apply, Fin.val_last, Fin.val_castSucc]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

private lemma helmertMatrix_succ_last_castSucc {p : ℕ} (i : Fin (p + 1)) :
    helmertMatrix (p + 1) (Fin.last p) i.castSucc =
      1 / Real.sqrt (((p + 1 : ℝ) * (p + 2 : ℝ))) := by
  rw [helmertMatrix_apply, Fin.val_last, Fin.val_castSucc]
  simp [Nat.le_of_lt_succ i.isLt]

private lemma helmertMatrix_succ_last_last (p : ℕ) :
    helmertMatrix (p + 1) (Fin.last p) (Fin.last (p + 1)) =
      -((p + 1 : ℝ) / Real.sqrt (((p + 1 : ℝ) * (p + 2 : ℝ)))) := by
  rw [helmertMatrix_apply, Fin.val_last, Fin.val_last]
  have h1 : ¬ p + 1 ≤ p := by omega
  simp [h1]

/-- For every `p : ℕ`, `helmertMatrix p` is a valid contrast matrix on `Fin (p + 1)`. -/
theorem isContrastMatrix_helmertMatrix (p : ℕ) : IsContrastMatrix (helmertMatrix p) := by
  induction p with
  | zero =>
    rw [isContrastMatrix_iff]
    refine ⟨by ext j k; exact Fin.elim0 j, ?_⟩
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
  | succ p ih =>
    have hrow : ∀ j : Fin p, ∑ i : Fin (p + 1), helmertMatrix p j i = 0 := ih.row_sum_eq_zero
    have hp1 : (0 : ℝ) < (p + 1 : ℝ) := by positivity
    have hp2 : (0 : ℝ) < (p + 2 : ℝ) := by positivity
    have hsq : Real.sqrt (((p + 1 : ℝ) * (p + 2 : ℝ))) *
        Real.sqrt (((p + 1 : ℝ) * (p + 2 : ℝ))) = (p + 1 : ℝ) * (p + 2 : ℝ) :=
      Real.mul_self_sqrt (mul_pos hp1 hp2).le
    rw [isContrastMatrix_iff]
    constructor
    · ext j k
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_last_castSucc,
            helmertMatrix_succ_last_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Matrix.one_apply_eq]
          rw [div_mul_div_comm, one_mul, neg_mul_neg, div_mul_div_comm, hsq]
          push_cast; field_simp [hp1.ne', hp2.ne']; ring
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_last_castSucc,
            helmertMatrix_succ_castSucc_castSucc, helmertMatrix_succ_castSucc_last, mul_zero,
            add_zero, Matrix.one_apply_ne (Fin.castSucc_ne_last k₀).symm]
          rw [← Finset.mul_sum, hrow k₀, mul_zero]
      · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_castSucc,
            helmertMatrix_succ_last_castSucc, helmertMatrix_succ_castSucc_last, zero_mul,
            add_zero, Matrix.one_apply_ne (Fin.castSucc_ne_last j₀)]
          rw [← Finset.sum_mul, hrow j₀, zero_mul]
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_castSucc,
            helmertMatrix_succ_castSucc_last, zero_mul, add_zero]
          have hij := congrFun (congrFun ih.1 j₀) k₀
          simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hij
    · ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
      · refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_last, zero_mul,
            Finset.sum_const_zero, zero_add, helmertMatrix_succ_last_last, neg_mul_neg,
            div_mul_div_comm, hsq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
            Matrix.of_apply, Fintype.card_fin, smul_eq_mul, mul_one]
          push_cast; field_simp [hp1.ne', hp2.ne']; ring
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_last, zero_mul,
            Finset.sum_const_zero, zero_add, helmertMatrix_succ_last_last,
            helmertMatrix_succ_last_castSucc, neg_mul, div_mul_div_comm, mul_one, hsq,
            Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last b₀).symm,
            Matrix.smul_apply, Matrix.of_apply, Fintype.card_fin, smul_eq_mul]
          push_cast; field_simp [hp1.ne', hp2.ne']; ring
      · refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_last, mul_zero,
            Finset.sum_const_zero, zero_add, helmertMatrix_succ_last_castSucc,
            helmertMatrix_succ_last_last, mul_neg, div_mul_div_comm, one_mul, hsq,
            Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last a₀), Matrix.smul_apply,
            Matrix.of_apply, Fintype.card_fin, smul_eq_mul, mul_one]
          push_cast; field_simp [hp1.ne', hp2.ne']; ring
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_castSucc,
            helmertMatrix_succ_last_castSucc, div_mul_div_comm, one_mul, hsq]
          have hab := congrFun (congrFun ih.2 a₀) b₀
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.of_apply, Fintype.card_fin, smul_eq_mul, mul_one] at hab
          rw [hab]
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Fintype.card_fin,
            smul_eq_mul, mul_one, Matrix.one_apply, Fin.castSucc_inj]
          push_cast
          by_cases h : a₀ = b₀ <;> simp [h] <;> field_simp [hp1.ne', hp2.ne'] <;> ring

variable {ι : Type*} [Fintype ι]

/-- The isometric log-ratio (`ilr`) transformation associated with a matrix
`V : Matrix (Fin p) ι ℝ`, mapping `q : ι → ℝ` to `V *ᵥ centeredLogRatio q`. -/
noncomputable def ilr {p : ℕ} (V : Matrix (Fin p) ι ℝ) (q : ι → ℝ) : Fin p → ℝ :=
  V *ᵥ centeredLogRatio q

/-- Definitional expansion of `Statistics.ilr`. -/
theorem ilr_def {p : ℕ} (V : Matrix (Fin p) ι ℝ) (q : ι → ℝ) :
    ilr V q = V *ᵥ centeredLogRatio q := by rfl

/-- Pointwise evaluation formula for `Statistics.ilr`. -/
@[simp, grind =]
theorem ilr_apply {p : ℕ} (V : Matrix (Fin p) ι ℝ) (q : ι → ℝ) (k : Fin p) :
    ilr V q k = (V *ᵥ centeredLogRatio q) k := by rfl

/-- Row-vector representation `ilr V q = centeredLogRatio q ᵥ* Vᵀ`. -/
theorem ilr_eq_vecMul_transpose {p : ℕ} (V : Matrix (Fin p) ι ℝ) (q : ι → ℝ) :
    ilr V q = centeredLogRatio q ᵥ* Vᵀ := by
  ext k; simp [ilr_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

/-- `ilr` vanishes at the uniform barycenter. -/
theorem ilr_uniform [Nonempty ι] {p : ℕ} (V : Matrix (Fin p) ι ℝ) :
    ilr V (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) = 0 := by
  rw [ilr_def, centeredLogRatio_uniform, Matrix.mulVec_zero]

/-- `ilr` is invariant under `simplexClosure` on positive vectors. -/
theorem ilr_simplexClosure {p : ℕ} (V : Matrix (Fin p) ι ℝ) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ilr V (simplexClosure x) = ilr V x := by
  rw [ilr_def, centeredLogRatio_simplexClosure hx, ilr_def]

/-- `ilr` linearizes Aitchison perturbation into vector addition. -/
theorem ilr_simplexPerturb {p : ℕ} (V : Matrix (Fin p) ι ℝ) {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ilr V (simplexPerturb a b) = ilr V a + ilr V b := by
  have hclr : centeredLogRatio (simplexPerturb a b) =
      centeredLogRatio a + centeredLogRatio b :=
    funext fun i ↦ centeredLogRatio_simplexPerturb ha hb i
  rw [ilr_def, hclr, Matrix.mulVec_add, ilr_def, ilr_def]

/-- `ilr` linearizes Aitchison powering into scalar multiplication. -/
theorem ilr_simplexPower {p : ℕ} (V : Matrix (Fin p) ι ℝ) (β : ℝ) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) :
    ilr V (simplexPower β q) = β • ilr V q := by
  have hclr : centeredLogRatio (simplexPower β q) = β • centeredLogRatio q :=
    funext fun i ↦ centeredLogRatio_simplexPower β hq i
  rw [ilr_def, hclr, Matrix.mulVec_smul, ilr_def]

/-- Along the Aitchison exponential geodesic, `ilr` interpolates linearly. -/
theorem ilr_exp_geodesic {p : ℕ} (V : Matrix (Fin p) ι ℝ) (lam : ℝ) {τ q : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (hq : ∀ i, 0 < q i) :
    ilr V (simplexPerturb (simplexPower lam τ) (simplexPower (1 - lam) q)) =
      lam • ilr V τ + (1 - lam) • ilr V q := by
  by_cases hι : Nonempty ι
  · have h1 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
      (mem_openSimplex_simplexPower lam hτ)).1
    have h2 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
      (mem_openSimplex_simplexPower (1 - lam) hq)).1
    rw [ilr_simplexPerturb V h1 h2,
      ilr_simplexPower V lam hτ, ilr_simplexPower V (1 - lam) hq]
  · rw [not_nonempty_iff] at hι
    ext k
    simp [ilr_apply, Matrix.mulVec, dotProduct]

/-- Inverse isometric log-ratio map `ilrInv V y = Finset.univ.softmax (Vᵀ *ᵥ y)` on
`TauCeti.openStdSimplex ℝ ι`. -/
noncomputable def ilrInv {p : ℕ} (V : Matrix (Fin p) ι ℝ) (y : Fin p → ℝ) :
    ι → ℝ :=
  Finset.univ.softmax (Vᵀ *ᵥ y)

/-- Definitional expansion of `Statistics.ilrInv`. -/
theorem ilrInv_def {p : ℕ} (V : Matrix (Fin p) ι ℝ) (y : Fin p → ℝ) :
    ilrInv V y = Finset.univ.softmax (Vᵀ *ᵥ y) := by rfl

/-- Pointwise evaluation formula for `Statistics.ilrInv`. -/
@[simp, grind =]
theorem ilrInv_apply {p : ℕ} (V : Matrix (Fin p) ι ℝ) (y : Fin p → ℝ) (i : ι) :
    ilrInv V y i = Finset.univ.softmax (Vᵀ *ᵥ y) i := by rfl

/-- For every `y : Fin p → ℝ`, `ilrInv V y` lies in `TauCeti.openStdSimplex ℝ ι`. -/
theorem mem_openSimplex_ilrInv [Nonempty ι] {p : ℕ} (V : Matrix (Fin p) ι ℝ) (y : Fin p → ℝ) :
    ilrInv V y ∈ TauCeti.openStdSimplex ℝ ι :=
  softmax_mem_openSimplex (Vᵀ *ᵥ y)

private lemma transpose_mul_mulVec_of_mem_zeroSum [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) {v : ι → ℝ}
    (hv : v ∈ zeroSumHyperplane ι) :
    (Vᵀ * V) *ᵥ v = v := by
  rw [hV.2]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    mem_zeroSumHyperplane.mp hv, mul_zero, sub_zero]

/-- For a contrast matrix `V`, `centeredLogRatio (ilrInv V y) = Vᵀ *ᵥ y`. -/
theorem centeredLogRatio_ilrInv [Nonempty ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (y : Fin p → ℝ) :
    centeredLogRatio (ilrInv V y) = Vᵀ *ᵥ y := by
  refine centeredLogRatio_softmax_of_mem_zeroSumHyperplane ?_
  rw [mem_zeroSumHyperplane]
  simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hV.row_sum_eq_zero, zero_mul, Finset.sum_const_zero]

/-- Right-inverse identity `ilr V (ilrInv V y) = y` for any contrast matrix `V`. -/
@[simp]
theorem ilr_ilrInv [Nonempty ι] [DecidableEq ι] {p : ℕ} {V : Matrix (Fin p) ι ℝ}
    (hV : IsContrastMatrix V) (y : Fin p → ℝ) : ilr V (ilrInv V y) = y := by
  rw [ilr_def, centeredLogRatio_ilrInv hV, Matrix.mulVec_mulVec, hV.1, Matrix.one_mulVec]

/-- Left-inverse identity `ilrInv V (ilr V q) = q` on `TauCeti.openStdSimplex ℝ ι` for any contrast
matrix `V`. -/
theorem ilrInv_ilr [Nonempty ι] [DecidableEq ι] {p : ℕ} {V : Matrix (Fin p) ι ℝ}
    (hV : IsContrastMatrix V) {q : ι → ℝ} (hq : q ∈ TauCeti.openStdSimplex ℝ ι) :
    ilrInv V (ilr V q) = q := by
  rw [ilrInv_def, ilr_def, Matrix.mulVec_mulVec,
    transpose_mul_mulVec_of_mem_zeroSum hV (centeredLogRatio_mem_zeroSumHyperplane q),
    softmax_centeredLogRatio_of_mem_openSimplex hq]

/-- Isometry of `ilr` for the Aitchison inner product on positive vectors. -/
theorem aitchisonInner_eq_dotProduct_ilr [Nonempty ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    aitchisonInner a b = ilr V a ⬝ᵥ ilr V b := by
  rw [aitchisonInner_eq_sum_centeredLogRatio ha hb]
  calc
    ∑ i : ι, centeredLogRatio a i * centeredLogRatio b i =
        centeredLogRatio a ⬝ᵥ centeredLogRatio b := rfl
    _ = centeredLogRatio a ⬝ᵥ ((Vᵀ * V) *ᵥ centeredLogRatio b) := by
        rw [transpose_mul_mulVec_of_mem_zeroSum hV (centeredLogRatio_mem_zeroSumHyperplane b)]
    _ = (V *ᵥ centeredLogRatio a) ⬝ᵥ (V *ᵥ centeredLogRatio b) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ilr V a ⬝ᵥ ilr V b := rfl

/-- Isometry of `ilr` for squared Aitchison distance: `aitchisonDistSq a b = ∑ k, (ilr V a k -
ilr V b k) ^ 2`. -/
theorem aitchisonDistSq_eq_sum_ilr_sub_sq [Nonempty ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (a b : ι → ℝ) :
    aitchisonDistSq a b = ∑ k : Fin p, (ilr V a k - ilr V b k) ^ 2 := by
  set w : ι → ℝ := centeredLogRatio a - centeredLogRatio b
  have hw : w ∈ zeroSumHyperplane ι :=
    (zeroSumHyperplane ι).sub_mem (centeredLogRatio_mem_zeroSumHyperplane a)
      (centeredLogRatio_mem_zeroSumHyperplane b)
  have hVw : V *ᵥ w = ilr V a - ilr V b := by
    rw [ilr_def, ilr_def, ← Matrix.mulVec_sub]
  have hdot : (V *ᵥ w) ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, transpose_mul_mulVec_of_mem_zeroSum hV hw]
  simpa only [aitchisonDistSq_def, w, Pi.sub_apply, hVw, dotProduct, sq] using hdot.symm

/-- Explicit bijection `TauCeti.openStdSimplex ℝ ι ≃ (Fin p → ℝ)` induced by `ilr V` and `ilrInv V`
for any contrast matrix `V`. -/
noncomputable def ilrEquiv [Nonempty ι] [DecidableEq ι] {p : ℕ} {V : Matrix (Fin p) ι ℝ}
    (hV : IsContrastMatrix V) : TauCeti.openStdSimplex ℝ ι ≃ (Fin p → ℝ) where
  toFun q := ilr V q.val
  invFun y := ⟨ilrInv V y, mem_openSimplex_ilrInv V y⟩
  left_inv q := Subtype.ext (ilrInv_ilr hV q.property)
  right_inv y := ilr_ilrInv hV y

/-- Definitional expansion of `Statistics.ilrEquiv`. -/
lemma ilrEquiv_def [Nonempty ι] [DecidableEq ι] {p : ℕ} {V : Matrix (Fin p) ι ℝ}
    (hV : IsContrastMatrix V) :
    ilrEquiv hV =
      { toFun := fun q ↦ ilr V q.val
        invFun := fun y ↦ ⟨ilrInv V y, mem_openSimplex_ilrInv V y⟩
        left_inv := fun q ↦ Subtype.ext (ilrInv_ilr hV q.property)
        right_inv := ilr_ilrInv hV } := by rfl

/-- Forward evaluation of `Statistics.ilrEquiv`. -/
@[simp, grind =]
lemma ilrEquiv_apply [Nonempty ι] [DecidableEq ι] {p : ℕ} {V : Matrix (Fin p) ι ℝ}
    (hV : IsContrastMatrix V) (q : TauCeti.openStdSimplex ℝ ι) :
    ilrEquiv hV q = ilr V q.val := by rfl

/-- Inverse evaluation of `Statistics.ilrEquiv`. -/
@[simp, grind =]
lemma ilrEquiv_symm_apply [Nonempty ι] [DecidableEq ι] {p : ℕ} {V : Matrix (Fin p) ι ℝ}
    (hV : IsContrastMatrix V) (y : Fin p → ℝ) :
    ((ilrEquiv hV).symm y : ι → ℝ) = ilrInv V y := by rfl

/-- The `k`-th orthonormal simplex basis composition `Finset.univ.softmax (V k)` in
`TauCeti.openStdSimplex ℝ ι` associated with row `k` of `V`. -/
noncomputable def simplexBasisElem {p : ℕ} (V : Matrix (Fin p) ι ℝ)
    (k : Fin p) : ι → ℝ :=
  Finset.univ.softmax (V k)

/-- Definitional expansion of `Statistics.simplexBasisElem`. -/
theorem simplexBasisElem_def {p : ℕ} (V : Matrix (Fin p) ι ℝ) (k : Fin p) :
    simplexBasisElem V k = Finset.univ.softmax (V k) := by rfl

/-- Pointwise evaluation formula for `Statistics.simplexBasisElem`. -/
@[simp, grind =]
theorem simplexBasisElem_apply {p : ℕ} (V : Matrix (Fin p) ι ℝ) (k : Fin p) (i : ι) :
    simplexBasisElem V k i = Finset.univ.softmax (V k) i := by rfl

/-- Every `simplexBasisElem V k` lies in `TauCeti.openStdSimplex ℝ ι`. -/
theorem mem_openSimplex_simplexBasisElem [Nonempty ι] {p : ℕ} (V : Matrix (Fin p) ι ℝ)
    (k : Fin p) : simplexBasisElem V k ∈ TauCeti.openStdSimplex ℝ ι :=
  softmax_mem_openSimplex (V k)

/-- For a contrast matrix `V`, `centeredLogRatio (simplexBasisElem V k)` recovers row `V k`. -/
theorem centeredLogRatio_simplexBasisElem [Nonempty ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (k : Fin p) :
    centeredLogRatio (simplexBasisElem V k) = V k :=
  centeredLogRatio_softmax_of_mem_zeroSumHyperplane
    (mem_zeroSumHyperplane.mpr (hV.row_sum_eq_zero k))

/-- Coordinate characterization `ilr V q k = aitchisonInner q (simplexBasisElem V k)` for
positive vectors `q`. -/
theorem ilr_eq_aitchisonInner_simplexBasisElem [Nonempty ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (k : Fin p) :
    ilr V q k = aitchisonInner q (simplexBasisElem V k) := by
  have hpos := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexBasisElem V k)).1
  rw [aitchisonInner_eq_sum_centeredLogRatio hq hpos, centeredLogRatio_simplexBasisElem hV,
    ilr_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Orthonormality of `simplexBasisElem V` under `aitchisonInner` for any contrast matrix `V`. -/
theorem aitchisonInner_simplexBasisElem [Nonempty ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (j k : Fin p) :
    aitchisonInner (simplexBasisElem V j) (simplexBasisElem V k) = if j = k then 1 else 0 := by
  have hj := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexBasisElem V j)).1
  have hk := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp
    (mem_openSimplex_simplexBasisElem V k)).1
  rw [aitchisonInner_eq_sum_centeredLogRatio hj hk, centeredLogRatio_simplexBasisElem hV,
    centeredLogRatio_simplexBasisElem hV]
  have hjk := congrFun (congrFun hV.1 j) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using hjk

/-- Two-part logit alignment (`p = 1`, `Fin 2`): the single Helmert isometric log-ratio
coordinate equals `(1 / √2) * log (q 0 / q 1)`. -/
theorem ilr_helmertMatrix_one_apply {q : Fin 2 → ℝ} (hq : ∀ i, 0 < q i) :
    ilr (helmertMatrix 1) q 0 = (1 / Real.sqrt 2) * Real.log (q 0 / q 1) := by
  rw [ilr_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, centeredLogRatio_apply,
    centeredLogRatio_apply, Real.log_div (hq 0).ne' (hq 1).ne']
  norm_num [helmertMatrix_apply]
  ring

end ContrastMatricesAndIlr

/-! ### 7. Non-Degenerate `Fin 3` Compositional Witnesses -/

section Witnesses

/-- Asymmetric strictly positive three-part composition `![1 / 2, 1 / 3, 1 / 6]` on `Fin 3`. -/
noncomputable def fin3SampleDist : Fin 3 → ℝ :=
  ![1 / 2, 1 / 3, 1 / 6]

/-- Definitional expansion of `Statistics.fin3SampleDist`. -/
theorem fin3SampleDist_def : fin3SampleDist = ![1 / 2, 1 / 3, 1 / 6] := by rfl

/-- `fin3SampleDist` belongs to `TauCeti.openStdSimplex ℝ (Fin 3)`. -/
theorem fin3SampleDist_mem_openSimplex : fin3SampleDist ∈ TauCeti.openStdSimplex ℝ (Fin 3) := by
  refine TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [fin3SampleDist_def]
  · simp [Fin.sum_univ_three, fin3SampleDist_def]; norm_num

/-- The boundary probability distribution `![1 / 2, 1 / 2, 0]` satisfies
`ProbabilityTheory.IsProbDist` while failing `TauCeti.openStdSimplex ℝ (Fin 3)`. -/
theorem isProbDist_and_not_mem_openSimplex_fin3_boundary :
    ProbabilityTheory.IsProbDist (![1 / 2, 1 / 2, (0 : ℝ)] : Fin 3 → ℝ) ∧
      (![1 / 2, 1 / 2, (0 : ℝ)] : Fin 3 → ℝ) ∉ TauCeti.openStdSimplex ℝ (Fin 3) := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun h ↦ ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · have h2 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp h).1 2; norm_num at h2

example :
    ∃ q : Fin 3 → ℝ,
      q ∈ TauCeti.openStdSimplex ℝ (Fin 3) ∧
      ∑ i : Fin 3, centeredLogRatio q i = 0 ∧
      0 < aitchisonDistSq q (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) ∧
      alrInv 0 (alr 0 q) = q := by
  refine ⟨fin3SampleDist, fin3SampleDist_mem_openSimplex,
    sum_centeredLogRatio fin3SampleDist, ?_,
    alrInv_alr 0 fin3SampleDist_mem_openSimplex⟩
  have hunif : (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) ∈ TauCeti.openStdSimplex ℝ (Fin 3) := by
    simp
  have hne : fin3SampleDist ≠ (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) := by
    intro h
    have h0 := congr_fun h 0
    norm_num [fin3SampleDist_def] at h0
  have hnz : aitchisonDistSq fin3SampleDist (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) ≠ 0 := by
    rwa [ne_eq, aitchisonDistSq_eq_zero_iff fin3SampleDist_mem_openSimplex hunif]
  exact lt_of_le_of_ne (aitchisonDistSq_nonneg _ _) hnz.symm

end Witnesses

end Statistics
