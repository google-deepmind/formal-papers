module

public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Zero-Sum Multivariate Gaussian Distributions

A centered multivariate Gaussian distribution on `EuclideanSpace ℝ ι` whose coordinates have equal
marginal variance `σ ^ 2` and equal negative pairwise covariance `-(σ ^ 2) / (Fintype.card ι - 1)`
so that the coordinate sum vanishes almost surely when `1 < Fintype.card ι`.

Equivalently, `zeroSumCovMatrix ι σ` is the projection covariance matrix
`(σ ^ 2 / (n - 1)) * (n • I - J)` onto the orthogonal complement of the all-ones vector, where
`n = Fintype.card ι` and `J` is the all-ones matrix. Because `n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 ≥ 0`
by Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`), the matrix is positive semidefinite for all
finite index types `ι` (reducing to `Matrix.diagonal (fun _ ↦ σ ^ 2)` when `Fintype.card ι ≤ 1`),
and for `1 < Fintype.card ι` the resulting measure `zeroSumGaussian ι σ` concentrates on the
hyperplane `{x | ∑ i, x i = 0}`.

## Main declarations

* `ProbabilityTheory.zeroSumCovMatrix`, `ProbabilityTheory.zeroSumGaussian`: the zero-sum Gaussian
  covariance matrix and centered multivariate Gaussian measure on `EuclideanSpace ℝ ι`, with
  `zeroSumCovMatrix_def`, `zeroSumGaussian_def`, `zeroSumCovMatrix_apply`,
  `zeroSumCovMatrix_apply_same`, `zeroSumCovMatrix_apply_ne`, `zeroSumCovMatrix_isSymm`,
  `zeroSumCovMatrix_isHermitian`, `zeroSumCovMatrix_zero`, `zeroSumCovMatrix_neg`,
  `zeroSumCovMatrix_smul`, `zeroSumCovMatrix_add_self`, `isGaussian_zeroSumGaussian`,
  `isProbabilityMeasure_zeroSumGaussian`, `zeroSumGaussian_zero`, `zeroSumGaussian_neg`, and
  `covMatrix_zeroSumGaussian`.
* `ProbabilityTheory.dotProduct_mulVec_zeroSumCovMatrix`,
  `ProbabilityTheory.inner_toEuclideanLin_zeroSumCovMatrix`,
  `ProbabilityTheory.posSemidef_zeroSumCovMatrix`: quadratic-form factorization for
  `1 < Fintype.card ι` and unconditional positive semidefiniteness.
* `ProbabilityTheory.measurePreserving_eval_zeroSumGaussian`,
  `ProbabilityTheory.map_eval_zeroSumGaussian`, `ProbabilityTheory.HasLaw.eval_zeroSumGaussian`:
  marginal `gaussianReal 0 (σ ^ 2).toNNReal` law of each coordinate.
* `ProbabilityTheory.ae_sum_eq_zero_zeroSumGaussian`, `ProbabilityTheory.HasLaw.ae_sum_eq_zero`:
  almost-sure zero-sum property `∑ i, x i = 0` when `1 < Fintype.card ι`.
* `ProbabilityTheory.map_sum_finset_zeroSumGaussian`,
  `ProbabilityTheory.integral_abs_sum_finset_zeroSumGaussian`,
  `ProbabilityTheory.integral_abs_sum_finset_zeroSumGaussian_le`,
  `ProbabilityTheory.HasLaw.integral_abs_sum_finset_le`: exact Gaussian law, exact `L¹`
  expectation, and `L¹` norm bound `≤ √(2 / π) * σ * √Q.card` for `Finset` coordinate sums.
* `ProbabilityTheory.integral_sum_posPart_zeroSumGaussian`,
  `ProbabilityTheory.integral_sum_abs_zeroSumGaussian`,
  `ProbabilityTheory.HasLaw.integral_sum_posPart`,
  `ProbabilityTheory.HasLaw.integral_sum_abs`: exact expected total positive part
  `(Fintype.card ι) * σ / √(2 * π)` and expected `ℓ¹` norm `(Fintype.card ι) * √(2 / π) * σ`.
* `ProbabilityTheory.IndepFun.hasLaw_sub_zeroSumGaussian`: difference of two independent zero-sum
  Gaussian random vectors with scale `σ` has zero-sum Gaussian law with scale `√2 * σ`.
* `ProbabilityTheory.zeroSumGaussian_fin_four_witness`,
  `ProbabilityTheory.zeroSumCovMatrix_fin_two_sharpness`: positive witness on `Fin 4` and negative
  sharpness witnesses on `Fin 2`.

## References

* Erik Lager, Gilles Mordant, Amit Moscovich, *Quantifying the noise sensitivity of the
  Wasserstein metric for images*, arXiv:2510.01015 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real
open scoped BigOperators NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Covariance Matrix, Measure, and Algebraic Identities -/

section Defs

/-- Covariance matrix of the zero-sum multivariate Gaussian distribution on `EuclideanSpace ℝ ι`
with marginal standard deviation parameter `σ`: diagonal entries equal `σ ^ 2` and off-diagonal
entries equal `-(σ ^ 2) / (Fintype.card ι - 1)`. -/
def zeroSumCovMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] (σ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then σ ^ 2 else -(σ ^ 2) / ((Fintype.card ι : ℝ) - 1)

/-- Centered multivariate Gaussian distribution on `EuclideanSpace ℝ ι` with covariance matrix
`zeroSumCovMatrix ι σ`. When `1 < Fintype.card ι`, its coordinates have marginal law
`gaussianReal 0 (σ ^ 2).toNNReal` and sum to `0` almost surely. -/
def zeroSumGaussian (ι : Type*) [Fintype ι] [DecidableEq ι] (σ : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian 0 (zeroSumCovMatrix ι σ)

/-- Definitional unfolding of `zeroSumCovMatrix`. -/
theorem zeroSumCovMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] (σ : ℝ) :
    zeroSumCovMatrix ι σ =
      Matrix.of fun i j ↦ if i = j then σ ^ 2 else -(σ ^ 2) / ((Fintype.card ι : ℝ) - 1) :=
  rfl

/-- Definitional unfolding of `zeroSumGaussian`. -/
theorem zeroSumGaussian_def (ι : Type*) [Fintype ι] [DecidableEq ι] (σ : ℝ) :
    zeroSumGaussian ι σ = multivariateGaussian 0 (zeroSumCovMatrix ι σ) :=
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise formula for `zeroSumCovMatrix`. -/
theorem zeroSumCovMatrix_apply (σ : ℝ) (i j : ι) :
    zeroSumCovMatrix ι σ i j =
      if i = j then σ ^ 2 else -(σ ^ 2) / ((Fintype.card ι : ℝ) - 1) :=
  rfl

/-- Diagonal entries of `zeroSumCovMatrix ι σ` equal `σ ^ 2`. -/
@[simp, grind =]
theorem zeroSumCovMatrix_apply_same (σ : ℝ) (i : ι) :
    zeroSumCovMatrix ι σ i i = σ ^ 2 := by
  simp [zeroSumCovMatrix_apply]

/-- Off-diagonal entries of `zeroSumCovMatrix ι σ` equal `-(σ ^ 2) / (Fintype.card ι - 1)`. -/
@[simp, grind =]
theorem zeroSumCovMatrix_apply_ne (σ : ℝ) {i j : ι} (hij : i ≠ j) :
    zeroSumCovMatrix ι σ i j = -(σ ^ 2) / ((Fintype.card ι : ℝ) - 1) := by
  simp [zeroSumCovMatrix_apply, hij]

/-- Every `zeroSumCovMatrix ι σ` is symmetric. -/
theorem zeroSumCovMatrix_isSymm (σ : ℝ) : (zeroSumCovMatrix ι σ).IsSymm := by
  ext i j
  simp [zeroSumCovMatrix_apply, eq_comm]

/-- Every `zeroSumCovMatrix ι σ` is Hermitian. -/
theorem zeroSumCovMatrix_isHermitian (σ : ℝ) : (zeroSumCovMatrix ι σ).IsHermitian :=
  zeroSumCovMatrix_isSymm σ

/-- At scale `σ = 0`, `zeroSumCovMatrix ι 0` is the zero matrix. -/
@[simp]
theorem zeroSumCovMatrix_zero : zeroSumCovMatrix ι 0 = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Negating the scale parameter leaves `zeroSumCovMatrix` unchanged. -/
@[simp]
theorem zeroSumCovMatrix_neg (σ : ℝ) : zeroSumCovMatrix ι (-σ) = zeroSumCovMatrix ι σ := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Scaling `zeroSumCovMatrix ι σ` by `c ^ 2` equals `zeroSumCovMatrix ι (c * σ)`. -/
theorem zeroSumCovMatrix_smul (c σ : ℝ) :
    c ^ 2 • zeroSumCovMatrix ι σ = zeroSumCovMatrix ι (c * σ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, smul_eq_mul, zeroSumCovMatrix_apply_same]
    ring
  · simp only [Matrix.smul_apply, smul_eq_mul, zeroSumCovMatrix_apply_ne _ hij]
    ring

/-- Adding `zeroSumCovMatrix ι σ` to itself multiplies the scale parameter by `√2`. -/
theorem zeroSumCovMatrix_add_self (σ : ℝ) :
    zeroSumCovMatrix ι σ + zeroSumCovMatrix ι σ = zeroSumCovMatrix ι (√2 * σ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, zeroSumCovMatrix_apply_same, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  · simp only [Matrix.add_apply, zeroSumCovMatrix_apply_ne _ hij, mul_pow,
      Real.sq_sqrt zero_le_two]
    ring

/-- Every `zeroSumGaussian ι σ` is a Gaussian measure. -/
instance isGaussian_zeroSumGaussian (σ : ℝ) : IsGaussian (zeroSumGaussian ι σ) := by
  rw [zeroSumGaussian_def]
  infer_instance

/-- Every `zeroSumGaussian ι σ` is a probability measure. -/
instance isProbabilityMeasure_zeroSumGaussian (σ : ℝ) :
    IsProbabilityMeasure (zeroSumGaussian ι σ) :=
  inferInstance

/-- At scale `σ = 0`, `zeroSumGaussian ι 0` is the Dirac mass at `0`. -/
@[simp]
theorem zeroSumGaussian_zero : zeroSumGaussian ι 0 = Measure.dirac 0 := by
  rw [zeroSumGaussian_def, zeroSumCovMatrix_zero,
    TauCeti.Probability.multivariateGaussian_zero_right]

/-- Negating the scale parameter leaves `zeroSumGaussian` unchanged. -/
@[simp]
theorem zeroSumGaussian_neg (σ : ℝ) : zeroSumGaussian ι (-σ) = zeroSumGaussian ι σ := by
  rw [zeroSumGaussian_def, zeroSumCovMatrix_neg, ← zeroSumGaussian_def]

end Defs

/-! ### Quadratic Form and Positive Semidefiniteness -/

section PosSemidef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- When `1 < Fintype.card ι`, the quadratic form of `zeroSumCovMatrix ι σ` factors as
`(σ ^ 2 / (n - 1)) * (n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2)` where `n = Fintype.card ι`. -/
theorem dotProduct_mulVec_zeroSumCovMatrix (hcard : 1 < Fintype.card ι) (σ : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (zeroSumCovMatrix ι σ) *ᵥ x =
      (σ ^ 2 / ((Fintype.card ι : ℝ) - 1)) *
        ((Fintype.card ι : ℝ) * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
  have hn : n - 1 ≠ 0 := by
    dsimp only [n]
    linarith
  have hentry (i j : ι) :
      zeroSumCovMatrix ι σ i j =
        (if i = j then n * (σ ^ 2 / (n - 1)) else 0) - σ ^ 2 / (n - 1) := by
    by_cases hij : i = j
    · subst hij
      simp only [zeroSumCovMatrix_apply_same, ↓reduceIte, n]
      field_simp [hn]
    · simp only [zeroSumCovMatrix_apply_ne σ hij, hij, ↓reduceIte, zero_sub, n]
      ring
  have hmulVec (i : ι) :
      ((zeroSumCovMatrix ι σ) *ᵥ x) i =
        n * (σ ^ 2 / (n - 1)) * x i - (σ ^ 2 / (n - 1)) * ∑ j, x j := by
    simp only [mulVec, dotProduct, hentry, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [dotProduct, hmulVec, mul_sub, Finset.sum_sub_distrib]
  have hsq : (∑ i, x i * (n * (σ ^ 2 / (n - 1)) * x i)) =
      n * (σ ^ 2 / (n - 1)) * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum : (∑ i, x i * ((σ ^ 2 / (n - 1)) * ∑ j, x j)) =
      (σ ^ 2 / (n - 1)) * (∑ i, x i) ^ 2 := by
    simp only [← Finset.sum_mul, sq]
    ring
  rw [hsq, hsum]
  ring

/-- Euclidean inner-product form of `dotProduct_mulVec_zeroSumCovMatrix`. -/
theorem inner_toEuclideanLin_zeroSumCovMatrix (hcard : 1 < Fintype.card ι) (σ : ℝ)
    (q : EuclideanSpace ℝ ι) :
    ⟪q, (zeroSumCovMatrix ι σ).toEuclideanLin q⟫ =
      (σ ^ 2 / ((Fintype.card ι : ℝ) - 1)) *
        ((Fintype.card ι : ℝ) * ∑ i, q i ^ 2 - (∑ i, q i) ^ 2) := by
  have hinner : ⟪q, (zeroSumCovMatrix ι σ).toEuclideanLin q⟫ =
      q.ofLp ⬝ᵥ (zeroSumCovMatrix ι σ) *ᵥ q.ofLp := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin] using
      dotProduct_comm ((zeroSumCovMatrix ι σ) *ᵥ q.ofLp) q.ofLp
  rw [hinner]
  exact dotProduct_mulVec_zeroSumCovMatrix hcard σ q.ofLp

/-- `zeroSumCovMatrix ι σ` is positive semidefinite for every finite index type `ι` and scale
`σ : ℝ`. For `Fintype.card ι ≤ 1` it reduces to `Matrix.diagonal (fun _ ↦ σ ^ 2)`, and for
`1 < Fintype.card ι` positive semidefiniteness follows from `sq_sum_le_card_mul_sum_sq`. -/
theorem posSemidef_zeroSumCovMatrix (σ : ℝ) : (zeroSumCovMatrix ι σ).PosSemidef := by
  by_cases hcard : 1 < Fintype.card ι
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (zeroSumCovMatrix_isHermitian σ) fun x ↦ ?_
    rw [star_trivial, dotProduct_mulVec_zeroSumCovMatrix hcard σ x]
    have hn : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
      linarith
    have hcs : (∑ i : ι, x i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, x i ^ 2 := by
      simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    exact mul_nonneg (div_nonneg (sq_nonneg σ) hn.le) (sub_nonneg.mpr hcs)
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp hcard)
    have hdiag : zeroSumCovMatrix ι σ = Matrix.diagonal (fun _ ↦ σ ^ 2) := by
      ext i j
      simp [Subsingleton.elim i j]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg σ

/-- The `TauCeti.covMatrix` of `zeroSumGaussian ι σ` is `zeroSumCovMatrix ι σ`. -/
@[simp]
theorem covMatrix_zeroSumGaussian (σ : ℝ) :
    TauCeti.covMatrix (zeroSumGaussian ι σ) = zeroSumCovMatrix ι σ := by
  rw [zeroSumGaussian_def,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_zeroSumCovMatrix σ)]

end PosSemidef

/-! ### Coordinate Marginals, Zero-Sum Property, and Finset-Sum Laws -/

section Marginals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each coordinate evaluation `x ↦ x i` pushes `zeroSumGaussian ι σ` forward to
`gaussianReal 0 (σ ^ 2).toNNReal` in a measure-preserving way. -/
theorem measurePreserving_eval_zeroSumGaussian (σ : ℝ) (i : ι) :
    MeasurePreserving (fun x : EuclideanSpace ℝ ι ↦ x i) (zeroSumGaussian ι σ)
      (gaussianReal 0 (σ ^ 2).toNNReal) := by
  simpa only [zeroSumGaussian_def, PiLp.zero_apply, zeroSumCovMatrix_apply_same] using
    measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
      (posSemidef_zeroSumCovMatrix σ) (i := i)

/-- The pushforward of `zeroSumGaussian ι σ` by coordinate evaluation `x ↦ x i` is
`gaussianReal 0 (σ ^ 2).toNNReal`. -/
@[simp]
theorem map_eval_zeroSumGaussian (σ : ℝ) (i : ι) :
    (zeroSumGaussian ι σ).map (fun x : EuclideanSpace ℝ ι ↦ x i) =
      gaussianReal 0 (σ ^ 2).toNNReal :=
  (measurePreserving_eval_zeroSumGaussian σ i).map_eq

/-- If `X` has law `zeroSumGaussian ι σ`, then each coordinate `fun ω ↦ X ω i` has law
`gaussianReal 0 (σ ^ 2).toNNReal`. -/
theorem HasLaw.eval_zeroSumGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hX : HasLaw X (zeroSumGaussian ι σ) P) (i : ι) :
    HasLaw (fun ω ↦ X ω i) (gaussianReal 0 (σ ^ 2).toNNReal) P :=
  (measurePreserving_eval_zeroSumGaussian σ i).fun_comp_hasLaw hX

/-- When `1 < Fintype.card ι`, the coordinate sum `∑ i, x i` vanishes almost surely under
`zeroSumGaussian ι σ`. -/
theorem ae_sum_eq_zero_zeroSumGaussian (hcard : 1 < Fintype.card ι) (σ : ℝ) :
    ∀ᵐ x ∂zeroSumGaussian ι σ, ∑ i : ι, x i = 0 := by
  let q : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ 1
  have hinner (x : EuclideanSpace ℝ ι) : ⟪q, x⟫ = ∑ i : ι, x i := by
    simp [q, PiLp.inner_apply]
  have hmapfn : (fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫) = fun x ↦ ∑ i : ι, x i :=
    funext hinner
  have hvar : ⟪q, (zeroSumCovMatrix ι σ).toEuclideanLin q⟫ = 0 := by
    rw [inner_toEuclideanLin_zeroSumCovMatrix hcard σ q]
    have hq : ∀ i : ι, q i = 1 := fun _ ↦ rfl
    simp only [hq, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hmap : (zeroSumGaussian ι σ).map (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, x i) =
      Measure.dirac 0 := by
    have h := TauCeti.Probability.map_inner_multivariateGaussian 0 q
      (posSemidef_zeroSumCovMatrix σ)
    rw [← zeroSumGaussian_def, hmapfn, inner_zero_right, hvar, Real.toNNReal_zero,
      gaussianReal_zero_var] at h
    exact h
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, x i) (Measure.dirac 0)
      (zeroSumGaussian ι σ) :=
    ⟨by fun_prop, hmap⟩
  exact hlaw.ae_eq_of_dirac

/-- If `X` has law `zeroSumGaussian ι σ` and `1 < Fintype.card ι`, then `∑ i, X ω i = 0`
almost surely. -/
theorem HasLaw.ae_sum_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hX : HasLaw X (zeroSumGaussian ι σ) P)
    (hcard : 1 < Fintype.card ι) :
    ∀ᵐ ω ∂P, ∑ i : ι, X ω i = 0 := by
  have hae : ∀ᵐ x ∂P.map X, ∑ i : ι, x i = 0 := by
    rw [hX.map_eq]
    exact ae_sum_eq_zero_zeroSumGaussian hcard σ
  exact ae_of_ae_map hX.aemeasurable hae

/-- When `1 < Fintype.card ι`, the sum `∑ i ∈ Q, x i` over any `Q : Finset ι` has centered
real Gaussian law with variance `Q.card * (1 - (Q.card - 1) / (Fintype.card ι - 1)) * σ ^ 2`
(including `Q = ∅`, where the variance is `0`). -/
theorem map_sum_finset_zeroSumGaussian (hcard : 1 < Fintype.card ι) (σ : ℝ) (Q : Finset ι) :
    (zeroSumGaussian ι σ).map (fun x : EuclideanSpace ℝ ι ↦ ∑ i ∈ Q, x i) =
      gaussianReal 0
        ((Q.card : ℝ) * (1 - ((Q.card : ℝ) - 1) /
          ((Fintype.card ι : ℝ) - 1)) * σ ^ 2).toNNReal := by
  let q : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if i ∈ Q then 1 else 0
  have hinner (x : EuclideanSpace ℝ ι) : ⟪q, x⟫ = ∑ i ∈ Q, x i := by
    simp [q, PiLp.inner_apply, Finset.sum_ite_mem]
  have hmapfn : (fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫) = fun x ↦ ∑ i ∈ Q, x i :=
    funext hinner
  have hqsq : ∑ i : ι, q i ^ 2 = (Q.card : ℝ) := by
    have hterm (i : ι) : q i ^ 2 = if i ∈ Q then (1 : ℝ) else 0 := by
      by_cases hi : i ∈ Q <;> simp [q, hi]
    simp [hterm]
  have hqsum : ∑ i : ι, q i = (Q.card : ℝ) := by
    simp [q]
  have hn : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hvar : ⟪q, (zeroSumCovMatrix ι σ).toEuclideanLin q⟫ =
      (Q.card : ℝ) * (1 - ((Q.card : ℝ) - 1) / ((Fintype.card ι : ℝ) - 1)) * σ ^ 2 := by
    rw [inner_toEuclideanLin_zeroSumCovMatrix hcard σ q, hqsq, hqsum]
    field_simp [hn]
    ring
  have h := TauCeti.Probability.map_inner_multivariateGaussian 0 q
    (posSemidef_zeroSumCovMatrix σ)
  rw [← zeroSumGaussian_def, hmapfn, inner_zero_right, hvar] at h
  exact h

end Marginals

/-! ### Moment Formulas and Bounds -/

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma finset_sum_var_nonneg (hcard : 1 < Fintype.card ι) (σ : ℝ) (Q : Finset ι) :
    0 ≤ (Q.card : ℝ) * (1 - ((Q.card : ℝ) - 1) / ((Fintype.card ι : ℝ) - 1)) * σ ^ 2 := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hle : (Q.card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Q.card_le_univ
  have hfrac : ((Q.card : ℝ) - 1) / ((Fintype.card ι : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hn]
    linarith
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hfrac)) (sq_nonneg σ)

omit [DecidableEq ι] in
private lemma finset_sum_var_le (hcard : 1 < Fintype.card ι) (σ : ℝ) (Q : Finset ι) :
    (Q.card : ℝ) * (1 - ((Q.card : ℝ) - 1) / ((Fintype.card ι : ℝ) - 1)) * σ ^ 2 ≤
      (Q.card : ℝ) * σ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q.card with hQ | hQ
  · simp [hQ]
  · have hn : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
      linarith
    have hQ1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ
    have hfrac : 0 ≤ ((Q.card : ℝ) - 1) / ((Fintype.card ι : ℝ) - 1) :=
      div_nonneg (sub_nonneg.mpr hQ1) hn.le
    have hle1 : 1 - ((Q.card : ℝ) - 1) / ((Fintype.card ι : ℝ) - 1) ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg Q.card)
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg σ)

/-- Exact expected absolute value of a `Finset` coordinate sum under `zeroSumGaussian ι σ`
when `1 < Fintype.card ι`. -/
theorem integral_abs_sum_finset_zeroSumGaussian (hcard : 1 < Fintype.card ι) (σ : ℝ)
    (Q : Finset ι) :
    ∫ x : EuclideanSpace ℝ ι, |∑ i ∈ Q, x i| ∂zeroSumGaussian ι σ =
      √(2 * ((Q.card : ℝ) * (1 - ((Q.card : ℝ) - 1) /
        ((Fintype.card ι : ℝ) - 1)) * σ ^ 2) / Real.pi) := by
  have hmap :
      ∫ x : EuclideanSpace ℝ ι, |∑ i ∈ Q, x i| ∂zeroSumGaussian ι σ =
        ∫ y : ℝ, |y| ∂(zeroSumGaussian ι σ).map (fun x : EuclideanSpace ℝ ι ↦ ∑ i ∈ Q, x i) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, map_sum_finset_zeroSumGaussian hcard σ Q,
    TauCeti.Probability.integral_abs_gaussianReal,
    Real.coe_toNNReal _ (finset_sum_var_nonneg hcard σ Q)]

/-- Expected absolute value of a `Finset` coordinate sum under `zeroSumGaussian ι σ` when
`1 < Fintype.card ι` and `0 ≤ σ`:
`∫ x, |∑ i ∈ Q, x i| ∂(zeroSumGaussian ι σ) ≤ √(2 / π) * σ * √(Q.card)`. -/
theorem integral_abs_sum_finset_zeroSumGaussian_le (hcard : 1 < Fintype.card ι)
    {σ : ℝ} (hσ : 0 ≤ σ) (Q : Finset ι) :
    ∫ x : EuclideanSpace ℝ ι, |∑ i ∈ Q, x i| ∂zeroSumGaussian ι σ ≤
      √(2 / Real.pi) * σ * √(Q.card : ℝ) := by
  rw [integral_abs_sum_finset_zeroSumGaussian hcard σ Q]
  calc
    √(2 * ((Q.card : ℝ) * (1 - ((Q.card : ℝ) - 1) / ((Fintype.card ι : ℝ) - 1)) * σ ^ 2) /
          Real.pi)
      ≤ √(2 * ((Q.card : ℝ) * σ ^ 2) / Real.pi) := by
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)
        exact mul_le_mul_of_nonneg_left (finset_sum_var_le hcard σ Q) zero_le_two
    _ = √((2 / Real.pi) * σ ^ 2 * (Q.card : ℝ)) := by ring_nf
    _ = √(2 / Real.pi) * σ * √(Q.card : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ]

/-- `HasLaw` wrapper for `integral_abs_sum_finset_zeroSumGaussian_le`. -/
theorem HasLaw.integral_abs_sum_finset_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hX : HasLaw X (zeroSumGaussian ι σ) P)
    (hcard : 1 < Fintype.card ι) (hσ : 0 ≤ σ) (Q : Finset ι) :
    ∫ ω, |∑ i ∈ Q, X ω i| ∂P ≤ √(2 / Real.pi) * σ * √(Q.card : ℝ) := by
  have hcomp := hX.integral_comp (f := fun x : EuclideanSpace ℝ ι ↦ |∑ i ∈ Q, x i|)
    (Measurable.aestronglyMeasurable (by fun_prop))
  simpa only [Function.comp_apply] using
    hcomp.symm ▸ integral_abs_sum_finset_zeroSumGaussian_le hcard hσ Q

private lemma integrable_eval_zeroSumGaussian (σ : ℝ) (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) (zeroSumGaussian ι σ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_id

private lemma integral_abs_eval_zeroSumGaussian {σ : ℝ} (hσ : 0 ≤ σ) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, |x i| ∂zeroSumGaussian ι σ = √(2 / Real.pi) * σ := by
  have hmap :
      ∫ x : EuclideanSpace ℝ ι, |x i| ∂zeroSumGaussian ι σ =
        ∫ y : ℝ, |y| ∂(zeroSumGaussian ι σ).map (fun x : EuclideanSpace ℝ ι ↦ x i) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, map_eval_zeroSumGaussian σ i, TauCeti.Probability.integral_abs_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg σ), show 2 * σ ^ 2 / Real.pi = (2 / Real.pi) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hσ]

private lemma integral_posPart_eval_zeroSumGaussian {σ : ℝ} (hσ : 0 ≤ σ) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, max (x i) 0 ∂zeroSumGaussian ι σ = σ / √(2 * Real.pi) := by
  have hmax : (fun x : EuclideanSpace ℝ ι ↦ max (x i) 0) =
      fun x ↦ (2⁻¹ : ℝ) * (x i + |x i|) := by
    funext x
    cases le_total (x i) 0 with
    | inl h =>
        rw [max_eq_right h, abs_of_nonpos h]
        ring
    | inr h =>
        rw [max_eq_left h, abs_of_nonneg h]
        ring
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) (zeroSumGaussian ι σ) :=
    integrable_eval_zeroSumGaussian σ i
  have hmean : ∫ x : EuclideanSpace ℝ ι, x i ∂zeroSumGaussian ι σ = 0 := by
    rw [zeroSumGaussian_def]
    exact TauCeti.Probability.integral_eval_multivariateGaussian 0 (zeroSumCovMatrix ι σ) i
  rw [hmax, integral_const_mul, integral_add hint hint.abs, hmean,
    integral_abs_eval_zeroSumGaussian hσ i, zero_add,
    Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  have hsqrt2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hsqrtpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hsqrt2, hsqrtpi]
  rw [Real.sq_sqrt zero_le_two]

/-- Expected sum of coordinate positive parts under `zeroSumGaussian ι σ` for `0 ≤ σ`:
`∫ x, ∑ i, max (x i) 0 ∂(zeroSumGaussian ι σ) = Fintype.card ι * σ / √(2 * π)`. -/
theorem integral_sum_posPart_zeroSumGaussian {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ x : EuclideanSpace ℝ ι, ∑ i : ι, max (x i) 0 ∂zeroSumGaussian ι σ =
      (Fintype.card ι : ℝ) * σ / √(2 * Real.pi) := by
  have hint (i : ι) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ max (x i) 0) (zeroSumGaussian ι σ) := by
    have heval := integrable_eval_zeroSumGaussian (ι := ι) σ i
    refine (heval.add heval.abs).const_mul (2⁻¹ : ℝ) |>.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    cases le_total (x i) 0 with
    | inl h => rw [max_eq_right h, abs_of_nonpos h]; ring
    | inr h => rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp_rw [integral_posPart_eval_zeroSumGaussian hσ]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Expected `ℓ¹` norm `∑ i, |x i|` under `zeroSumGaussian ι σ` for `0 ≤ σ`:
`∫ x, ∑ i, |x i| ∂(zeroSumGaussian ι σ) = Fintype.card ι * √(2 / π) * σ`. -/
theorem integral_sum_abs_zeroSumGaussian {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ x : EuclideanSpace ℝ ι, ∑ i : ι, |x i| ∂zeroSumGaussian ι σ =
      (Fintype.card ι : ℝ) * √(2 / Real.pi) * σ := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_eval_zeroSumGaussian σ i).abs]
  simp_rw [integral_abs_eval_zeroSumGaussian hσ]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- `HasLaw` wrapper for `integral_sum_posPart_zeroSumGaussian`. -/
theorem HasLaw.integral_sum_posPart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hX : HasLaw X (zeroSumGaussian ι σ) P)
    (hσ : 0 ≤ σ) :
    ∫ ω, ∑ i : ι, max (X ω i) 0 ∂P = (Fintype.card ι : ℝ) * σ / √(2 * Real.pi) := by
  have hcomp := hX.integral_comp (f := fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, max (x i) 0)
    (Measurable.aestronglyMeasurable (by fun_prop))
  dsimp only [Function.comp_apply] at hcomp
  rw [hcomp, integral_sum_posPart_zeroSumGaussian hσ]

/-- `HasLaw` wrapper for `integral_sum_abs_zeroSumGaussian`. -/
theorem HasLaw.integral_sum_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hX : HasLaw X (zeroSumGaussian ι σ) P)
    (hσ : 0 ≤ σ) :
    ∫ ω, ∑ i : ι, |X ω i| ∂P = (Fintype.card ι : ℝ) * √(2 / Real.pi) * σ := by
  have hcomp := hX.integral_comp (f := fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, |x i|)
    (Measurable.aestronglyMeasurable (by fun_prop))
  dsimp only [Function.comp_apply] at hcomp
  rw [hcomp, integral_sum_abs_zeroSumGaussian hσ]

end Moments

/-! ### Difference of Independent Zero-Sum Gaussian Vectors -/

section Difference

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- The difference of two independent random vectors with law `zeroSumGaussian ι σ` has law
`zeroSumGaussian ι (√2 * σ)`. -/
theorem IndepFun.hasLaw_sub_zeroSumGaussian {X Y : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (zeroSumGaussian ι σ) P)
    (hY : HasLaw Y (zeroSumGaussian ι σ) P) :
    HasLaw (X - Y) (zeroSumGaussian ι (√2 * σ)) P := by
  have hmapNeg : (zeroSumGaussian ι σ).map (fun z : EuclideanSpace ℝ ι ↦ -z) =
      zeroSumGaussian ι σ := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (posSemidef_zeroSumCovMatrix σ) 0 (-1)
    simpa only [zeroSumGaussian_def, zero_add, neg_one_smul, neg_zero, neg_one_sq, one_smul]
      using h
  have hnegY : HasLaw (-Y) (zeroSumGaussian ι σ) P :=
    (⟨by fun_prop, hmapNeg⟩ : HasLaw (fun z : EuclideanSpace ℝ ι ↦ -z)
      (zeroSumGaussian ι σ) (zeroSumGaussian ι σ)).comp hY
  have hconv : (zeroSumGaussian ι σ) ∗ (zeroSumGaussian ι σ) = zeroSumGaussian ι (√2 * σ) := by
    rw [zeroSumGaussian_def, zeroSumGaussian_def,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
        (posSemidef_zeroSumCovMatrix σ) (posSemidef_zeroSumCovMatrix σ),
      zero_add, zeroSumCovMatrix_add_self, ← zeroSumGaussian_def]
  rw [sub_eq_add_neg, ← hconv]
  exact hXY.neg_right.hasLaw_add hX hnegY

end Difference

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 4)` at `σ = 1`: `zeroSumCovMatrix` is
positive semidefinite, coordinates sum to `0` almost surely, and the expected total positive part
equals `4 / √(2 * π)`. -/
theorem zeroSumGaussian_fin_four_witness :
    (zeroSumCovMatrix (Fin 4) 1).PosSemidef ∧
      (∀ᵐ x ∂zeroSumGaussian (Fin 4) 1, ∑ i : Fin 4, x i = 0) ∧
      ∫ x : EuclideanSpace ℝ (Fin 4), ∑ i : Fin 4, max (x i) 0 ∂zeroSumGaussian (Fin 4) 1 =
        4 / √(2 * Real.pi) := by
  have hcard : 1 < Fintype.card (Fin 4) := by norm_num
  refine ⟨posSemidef_zeroSumCovMatrix 1, ae_sum_eq_zero_zeroSumGaussian hcard 1, ?_⟩
  simpa using integral_sum_posPart_zeroSumGaussian (ι := Fin 4) (σ := 1) zero_le_one

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 2)` at `σ = 1`: changing the off-diagonal
entry from `-1` to `+1` preserves positive semidefiniteness but gives coordinate-sum variance
`4 ≠ 0` (so the sum is not almost surely zero), while changing the off-diagonal entry to `-2`
violates positive semidefiniteness. -/
theorem zeroSumCovMatrix_fin_two_sharpness :
    let S_pos : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let S_neg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -2
    S_pos.PosSemidef ∧
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i, x i; multivariateGaussian 0 S_pos] = 4 ∧
      ¬ (∀ᵐ x ∂multivariateGaussian 0 S_pos, ∑ i : Fin 2, x i = 0) ∧
      ¬ S_neg.PosSemidef := by
  intro S_pos S_neg
  have hsymm_pos : S_pos.IsHermitian := by
    ext i j
    simp [S_pos]
  have hpsd_pos : S_pos.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm_pos fun x ↦ ?_
    have hquad : star x ⬝ᵥ S_pos *ᵥ x = (x 0 + x 1) ^ 2 := by
      simp only [S_pos, star_trivial, dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_two,
        one_mul]
      ring
    rw [hquad]
    exact sq_nonneg _
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1
  have hinner (x : EuclideanSpace ℝ (Fin 2)) : ⟪q, x⟫ = ∑ i : Fin 2, x i := by
    simp [q, PiLp.inner_apply]
  have hmapfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪q, x⟫) = fun x ↦ ∑ i : Fin 2, x i :=
    funext hinner
  have hqS : ⟪q, S_pos.toEuclideanLin q⟫ = 4 := by
    have h1 : ⟪q, S_pos.toEuclideanLin q⟫ = q.ofLp ⬝ᵥ S_pos *ᵥ q.ofLp := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin] using
        dotProduct_comm (S_pos *ᵥ q.ofLp) q.ofLp
    rw [h1]
    simp only [S_pos, q, dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hmap : (multivariateGaussian 0 S_pos).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i, x i) =
      gaussianReal 0 4 := by
    have h := TauCeti.Probability.map_inner_multivariateGaussian 0 q hpsd_pos
    rw [hmapfn, inner_zero_right, hqS] at h
    simpa using h
  have hvar :
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i, x i; multivariateGaussian 0 S_pos] = 4 := by
    rw [← variance_id_map (by fun_prop), hmap, variance_id_gaussianReal]
    norm_num
  have hnot_ae : ¬ (∀ᵐ x ∂multivariateGaussian 0 S_pos, ∑ i : Fin 2, x i = 0) := by
    intro hae
    have hdirac : (multivariateGaussian 0 S_pos).map
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i, x i) = Measure.dirac 0 :=
      (hasLaw_dirac_of_ae_eq hae).map_eq
    rw [hmap, ← gaussianReal_zero_var 0, gaussianReal_ext_iff] at hdirac
    have h40 : (4 : ℝ≥0) = 0 := hdirac.2
    norm_num at h40
  have hnpsd : ¬ S_neg.PosSemidef := by
    intro hpsd
    have hnonneg := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 2 ↦ 1)
    have hval : star (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ S_neg *ᵥ (fun _ : Fin 2 ↦ 1) = -2 := by
      simp only [S_neg, star_trivial, dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
    linarith
  exact ⟨hpsd_pos, hvar, hnot_ae, hnpsd⟩

end Witnesses

end ProbabilityTheory
