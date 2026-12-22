module

public import PaperLib.Optimization.ConsensusBased.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted Empirical Covariance Matrices and Gibbs–Boltzmann Second-Moment Concentration

This module develops the general finite-ensemble theory of weighted empirical means, weighted
empirical covariance matrices, their symmetric positive-semidefinite matrix square roots, and
quantitative Gibbs–Boltzmann concentration on finite-dimensional Euclidean space
`EuclideanSpace ℝ (Fin d)`:

1. **Weighted empirical mean and covariance**: `WeightedCovariance.weightedMean` and
   `WeightedCovariance.weightedCovariance` for arbitrary real weight families on a finite index
   type, coordinate evaluation lemmas, symmetry
   (`WeightedCovariance.isHermitian_weightedCovariance`), positive semidefiniteness for nonnegative
   weights (`WeightedCovariance.posSemidef_weightedCovariance`), trace-dispersion identity
   (`WeightedCovariance.trace_weightedCovariance`), and the parallel-axis variance identity
   (`WeightedCovariance.norm_sq_weightedMean_sub_add_trace_weightedCovariance`) on the simplex.
2. **Gibbs–Boltzmann empirical covariance and square root**:
   `WeightedCovariance.softmaxCovariance` and its continuous-functional-calculus matrix square root
   `WeightedCovariance.softmaxCovarianceSqrt`, positive semidefiniteness, square-root factorization
   (`WeightedCovariance.softmaxCovarianceSqrt_mul_transpose_self`), squared Frobenius norm identity
   (`WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt`), and Euclidean linear map
   Frobenius bound (`WeightedCovariance.norm_toEuclideanCLM_le_frobenius`).
3. **Sublevel concentration bounds**: nonasymptotic exponential tail bounds for Gibbs–Boltzmann
   simplex mass outside sublevel sets (`WeightedCovariance.sum_softmax_neg_mul_le_of_sublevel`)
   and simultaneous deviation bounds for `ConsensusBased.softminPoint` and
   `WeightedCovariance.softmaxCovarianceSqrt` (`WeightedCovariance.norm_softminPoint_sub_le` and
   `WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt_le`).

## Main declarations

- `WeightedCovariance.weightedMean`, `WeightedCovariance.weightedMean_def`,
  `WeightedCovariance.weightedMean_apply`
- `WeightedCovariance.weightedCovariance`, `WeightedCovariance.weightedCovariance_def`,
  `WeightedCovariance.weightedCovariance_apply`,
  `WeightedCovariance.isHermitian_weightedCovariance`,
  `WeightedCovariance.posSemidef_weightedCovariance`,
  `WeightedCovariance.trace_weightedCovariance`,
  `WeightedCovariance.norm_sq_weightedMean_sub_add_trace_weightedCovariance`
- `WeightedCovariance.softmaxCovariance`, `WeightedCovariance.softmaxCovariance_def`,
  `WeightedCovariance.posSemidef_softmaxCovariance`,
  `WeightedCovariance.softmaxCovarianceSqrt`, `WeightedCovariance.softmaxCovarianceSqrt_def`,
  `WeightedCovariance.softmaxCovarianceSqrt_posSemidef`,
  `WeightedCovariance.softmaxCovarianceSqrt_mul_transpose_self`,
  `WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt`,
  `WeightedCovariance.norm_toEuclideanCLM_le_frobenius`
- `WeightedCovariance.sum_softmax_neg_mul_le_of_sublevel`,
  `WeightedCovariance.norm_softminPoint_sub_le`,
  `WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt_le`

## References

* Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, János Tóth, *MAC, a novel stochastic
  optimization method*, arXiv:2304.12248 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix
open scoped BigOperators InnerProductSpace MatrixOrder Matrix.Norms.Frobenius

namespace WeightedCovariance

/-! ### Weighted empirical mean and covariance matrix -/

section WeightedStats

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Weighted empirical mean `∑ i, w i • x i` of a finite family `x : ι → EuclideanSpace ℝ (Fin d)`
with scalar weights `w : ι → ℝ`. -/
noncomputable def weightedMean (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : ι, w i • x i

/-- Definitional expansion of `WeightedCovariance.weightedMean`. -/
lemma weightedMean_def (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    weightedMean w x = ∑ i : ι, w i • x i :=
  rfl

/-- Coordinate evaluation of `WeightedCovariance.weightedMean`. -/
@[simp, grind =]
lemma weightedMean_apply (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    weightedMean w x k = ∑ i : ι, w i * x i k := by
  simp [weightedMean_def, Finset.sum_apply, smul_eq_mul]

/-- Centered weighted empirical covariance matrix
`∑ i, w i • vecMulVec (x i - weightedMean w x) (x i - weightedMean w x)`
of a finite family `x : ι → EuclideanSpace ℝ (Fin d)` with scalar weights `w : ι → ℝ`. -/
noncomputable def weightedCovariance (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : ι, w i • Matrix.vecMulVec (x i - weightedMean w x) (x i - weightedMean w x)

/-- Definitional expansion of `WeightedCovariance.weightedCovariance`. -/
lemma weightedCovariance_def (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    weightedCovariance w x =
      ∑ i : ι, w i • Matrix.vecMulVec (x i - weightedMean w x) (x i - weightedMean w x) :=
  rfl

/-- Entrywise evaluation of `WeightedCovariance.weightedCovariance`. -/
@[simp, grind =]
lemma weightedCovariance_apply (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    weightedCovariance w x a b =
      ∑ i : ι, w i * (x i a - weightedMean w x a) * (x i b - weightedMean w x b) := by
  simp [weightedCovariance_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, mul_assoc]

/-- The weighted empirical covariance matrix is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_weightedCovariance (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    (weightedCovariance w x).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, weightedCovariance_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- When all weights `w i` are nonnegative, `weightedCovariance w x` is positive semidefinite. -/
theorem posSemidef_weightedCovariance {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    (weightedCovariance w x).PosSemidef := by
  rw [weightedCovariance_def]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  simpa only [star_trivial] using
    (Matrix.posSemidef_vecMulVec_self_star (x i - weightedMean w x)).smul (hw i)

/-- The trace of `weightedCovariance w x` equals the weighted dispersion
`∑ i, w i * ‖x i - weightedMean w x‖ ^ 2`. -/
theorem trace_weightedCovariance (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    (weightedCovariance w x).trace = ∑ i : ι, w i * ‖x i - weightedMean w x‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, weightedCovariance_apply, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Parallel-axis variance identity: for normalized weights `∑ i, w i = 1` and any reference
point `c : EuclideanSpace ℝ (Fin d)`,
`‖weightedMean w x - c‖ ^ 2 + (weightedCovariance w x).trace = ∑ i, w i * ‖x i - c‖ ^ 2`. -/
theorem norm_sq_weightedMean_sub_add_trace_weightedCovariance {w : ι → ℝ}
    (hw : ∑ i : ι, w i = 1) (x : ι → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    ‖weightedMean w x - c‖ ^ 2 + (weightedCovariance w x).trace =
      ∑ i : ι, w i * ‖x i - c‖ ^ 2 := by
  rw [trace_weightedCovariance]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
    weightedMean_apply]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  set m : ℝ := ∑ i : ι, w i * x i a
  have hleft : ∑ i : ι, w i * (x i a - m) ^ 2 =
      (∑ i : ι, w i * x i a ^ 2) - 2 * m * m + (∑ i : ι, w i) * m ^ 2 := by
    have h1 : ∀ i : ι, w i * (x i a - m) ^ 2 =
        w i * x i a ^ 2 - 2 * m * (w i * x i a) + w i * m ^ 2 := fun i ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hright : ∑ i : ι, w i * (x i a - c a) ^ 2 =
      (∑ i : ι, w i * x i a ^ 2) - 2 * c a * m + (∑ i : ι, w i) * c a ^ 2 := by
    have h2 : ∀ i : ι, w i * (x i a - c a) ^ 2 =
        w i * x i a ^ 2 - 2 * c a * (w i * x i a) + w i * c a ^ 2 := fun i ↦ by ring
    simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hleft, hright, hw, one_mul, one_mul]
  ring

end WeightedStats

/-! ### Gibbs–Boltzmann empirical covariance and square root -/

section SoftmaxCovariance

variable {d N : ℕ}

/-- Empirical Gibbs–Boltzmann covariance matrix of an `N`-particle configuration
`x : Fin N → EuclideanSpace ℝ (Fin d)` at inverse temperature `β` for objective `f`. -/
noncomputable def softmaxCovariance (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  weightedCovariance (fun k ↦ Finset.univ.softmax (fun j ↦ -(β * f (x j))) k) x

/-- Definitional expansion of `WeightedCovariance.softmaxCovariance`. -/
lemma softmaxCovariance_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    softmaxCovariance f β x =
      weightedCovariance (fun k ↦ Finset.univ.softmax (fun j ↦ -(β * f (x j))) k) x :=
  rfl

/-- `softmaxCovariance f β x` agrees with `weightedCovariance` around
`ConsensusBased.softminPoint`. -/
lemma weightedMean_softmax_eq_softminPoint (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    weightedMean (fun k ↦ Finset.univ.softmax (fun j ↦ -(β * f (x j))) k) x =
      ConsensusBased.softminPoint f β x :=
  rfl

/-- The Gibbs–Boltzmann empirical covariance matrix is positive semidefinite. -/
theorem posSemidef_softmaxCovariance (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (softmaxCovariance f β x).PosSemidef :=
  posSemidef_weightedCovariance (fun k ↦ Finset.univ.softmax_nonneg _ k) x

/-- Symmetric positive-semidefinite square root of `softmaxCovariance f β x` via the
continuous functional calculus. -/
noncomputable def softmaxCovarianceSqrt (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (softmaxCovariance f β x)

/-- Definitional expansion of `WeightedCovariance.softmaxCovarianceSqrt`. -/
lemma softmaxCovarianceSqrt_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    softmaxCovarianceSqrt f β x = CFC.sqrt (softmaxCovariance f β x) :=
  rfl

/-- `softmaxCovarianceSqrt f β x` is positive semidefinite. -/
theorem softmaxCovarianceSqrt_posSemidef (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (softmaxCovarianceSqrt f β x).PosSemidef :=
  Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)

/-- Multiplying `softmaxCovarianceSqrt f β x` by its transpose recovers
`softmaxCovariance f β x`. -/
theorem softmaxCovarianceSqrt_mul_transpose_self (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    softmaxCovarianceSqrt f β x * (softmaxCovarianceSqrt f β x)ᵀ = softmaxCovariance f β x :=
  (posSemidef_softmaxCovariance f β x).sqrt_mul_transpose_sqrt

/-- The squared Frobenius norm of `softmaxCovarianceSqrt f β x` equals the trace of
`softmaxCovariance f β x`. -/
theorem frobenius_norm_sq_softmaxCovarianceSqrt (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖softmaxCovarianceSqrt f β x‖ ^ 2 = (softmaxCovariance f β x).trace := by
  rw [← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℝ),
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm,
    softmaxCovarianceSqrt_mul_transpose_self]

/-- The Euclidean operator action of any real square matrix `U` is bounded by its Frobenius norm:
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) U v‖ ≤ ‖U‖ * ‖v‖`. -/
theorem norm_toEuclideanCLM_le_frobenius (U : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U v‖ ≤ ‖U‖ * ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U v‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖v‖ ^ 2 := by
    have hU : ‖U‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, U i j * U i j := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hcoord : ∀ i : Fin d,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) U v) i = ∑ j : Fin d, U i j * v j := fun i ↦ by
      simp [Matrix.toEuclideanLin, Matrix.mulVec_apply, dotProduct]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hU]
    simp only [Real.norm_eq_abs, sq_abs, hcoord]
    calc
      ∑ i : Fin d, (∑ j : Fin d, U i j * v.ofLp j) ^ 2
        ≤ ∑ i : Fin d, (∑ j : Fin d, U i j ^ 2) * ∑ j : Fin d, v.ofLp j ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ U i j) (fun j ↦ v.ofLp j)
      _ = (∑ i : Fin d, ∑ j : Fin d, U i j * U i j) * ∑ j : Fin d, v.ofLp j ^ 2 := by
            simp only [← sq, ← Finset.sum_mul]
  have hmul : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U v‖ ^ 2 ≤ (‖U‖ * ‖v‖) ^ 2 := by
    simpa only [mul_pow] using hsq
  exact le_of_sq_le_sq hmul (mul_nonneg (norm_nonneg U) (norm_nonneg v))

end SoftmaxCovariance

/-! ### Quantitative Gibbs–Boltzmann sublevel concentration -/

section SublevelConcentration

variable {d N : ℕ}

/-- Quantitative exponential tail bound for Gibbs–Boltzmann weights on a sublevel complement:
if `u ⊆ Finset.univ` is nonempty with `f (x j) ≤ q₀` for all `j ∈ u`, and every `i ∈ t`
satisfies `q₁ ≤ f (x i)`, then for `0 ≤ β` the total softmax mass on `t` is at most
`(t.card / u.card : ℝ) * Real.exp (-(β * (q₁ - q₀)))`. -/
theorem sum_softmax_neg_mul_le_of_sublevel [NeZero N]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {β q₀ q₁ : ℝ} (hβ : 0 ≤ β)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {u t : Finset (Fin N)} (hu : u.Nonempty)
    (hlow : ∀ j ∈ u, f (x j) ≤ q₀) (hhigh : ∀ i ∈ t, q₁ ≤ f (x i)) :
    ∑ i ∈ t, Finset.univ.softmax (fun j ↦ -(β * f (x j))) i ≤
      (t.card / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) := by
  set Z : ℝ := ∑ j : Fin N, Real.exp (-(β * f (x j)))
  have hZ_pos : 0 < Z := Finset.sum_exp_pos Finset.univ Finset.univ_nonempty _
  have hZ_lower : (u.card : ℝ) * Real.exp (-(β * q₀)) ≤ Z := by
    calc
      (u.card : ℝ) * Real.exp (-(β * q₀))
        = ∑ _ ∈ u, Real.exp (-(β * q₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ u, Real.exp (-(β * f (x j))) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hlow j hj) hβ))
      _ ≤ Z := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.exp_nonneg _
  have hnum_upper :
      ∑ i ∈ t, Real.exp (-(β * f (x i))) ≤ (t.card : ℝ) * Real.exp (-(β * q₁)) := by
    calc
      ∑ i ∈ t, Real.exp (-(β * f (x i)))
        ≤ ∑ _ ∈ t, Real.exp (-(β * q₁)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hhigh i hi) hβ))
      _ = (t.card : ℝ) * Real.exp (-(β * q₁)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hu_pos : (0 : ℝ) < u.card := Nat.cast_pos.mpr hu.card_pos
  calc
    ∑ i ∈ t, Finset.univ.softmax (fun j ↦ -(β * f (x j))) i
      = (∑ i ∈ t, Real.exp (-(β * f (x i)))) / Z := by
          simp_rw [Finset.softmax_apply, ← Finset.sum_div, Z]
    _ ≤ ((t.card : ℝ) * Real.exp (-(β * q₁))) / ((u.card : ℝ) * Real.exp (-(β * q₀))) :=
          div_le_div₀ (by positivity) hnum_upper (mul_pos hu_pos (Real.exp_pos _)) hZ_lower
    _ = (t.card / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) := by
          rw [mul_div_mul_comm, ← Real.exp_sub]
          congr 2
          ring

/-- Simultaneous deviation bound for the empirical softmin `ConsensusBased.softminPoint`:
if every particle `x i` lies in `Metric.closedBall xStar R` (`0 ≤ R`), every particle outside
`Metric.ball xStar r` (`0 ≤ r`) has objective value at least `q₁`, and at least `M ≥ 1` particles
have objective value at most `q₀`, then for `0 ≤ β`,
`‖ConsensusBased.softminPoint f β x - xStar‖ ≤ r + (N / M) * exp (-(β * (q₁ - q₀))) * R`. -/
theorem norm_softminPoint_sub_le [NeZero N]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    {β r R q₀ q₁ : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hball : ∀ i : Fin N, ‖x i - xStar‖ ≤ R)
    {u : Finset (Fin N)} (hu : u.Nonempty)
    (hlow : ∀ j ∈ u, f (x j) ≤ q₀)
    (hhigh : ∀ i : Fin N, r ≤ ‖x i - xStar‖ → q₁ ≤ f (x i)) :
    ‖ConsensusBased.softminPoint f β x - xStar‖ ≤
      r + (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) * R := by
  classical
  let w : Fin N → ℝ := fun i ↦ Finset.univ.softmax (fun j ↦ -(β * f (x j))) i
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ Finset.univ.softmax_nonneg _ i
  have hw_sum : ∑ i : Fin N, w i = 1 := Finset.sum_softmax Finset.univ_nonempty _
  have hdiff : ConsensusBased.softminPoint f β x - xStar = ∑ i : Fin N, w i • (x i - xStar) := by
    rw [ConsensusBased.softminPoint_def]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, w]
  let near : Finset (Fin N) := Finset.univ.filter fun i ↦ ‖x i - xStar‖ < r
  let far : Finset (Fin N) := Finset.univ.filter fun i ↦ ¬ ‖x i - xStar‖ < r
  have hfar_mass : ∑ i ∈ far, w i ≤ (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) := by
    have hcard_le : (far.card : ℝ) ≤ N := by
      exact_mod_cast (far.card_le_univ.trans_eq (Fintype.card_fin N))
    refine (sum_softmax_neg_mul_le_of_sublevel f hβ x hu hlow fun i hi ↦
      hhigh i (not_lt.mp (Finset.mem_filter.mp hi).2)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)) (Real.exp_nonneg _)
  have hnear_sum : ∑ i ∈ near, w i * ‖x i - xStar‖ ≤ r := by
    calc
      ∑ i ∈ near, w i * ‖x i - xStar‖
        ≤ ∑ i ∈ near, w i * r := by
            refine Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2.le (hw_nonneg i)
      _ = (∑ i ∈ near, w i) * r := (Finset.sum_mul near w r).symm
      _ ≤ (∑ i : Fin N, w i) * r :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg hw_nonneg) hr
      _ = r := by rw [hw_sum, one_mul]
  have hfar_sum :
      ∑ i ∈ far, w i * ‖x i - xStar‖ ≤
        (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) * R := by
    calc
      ∑ i ∈ far, w i * ‖x i - xStar‖
        ≤ ∑ i ∈ far, w i * R :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hball i) (hw_nonneg i)
      _ = (∑ i ∈ far, w i) * R := (Finset.sum_mul far w R).symm
      _ ≤ (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) * R :=
            mul_le_mul_of_nonneg_right hfar_mass hR
  calc
    ‖ConsensusBased.softminPoint f β x - xStar‖
      = ‖∑ i : Fin N, w i • (x i - xStar)‖ := by rw [hdiff]
    _ ≤ ∑ i : Fin N, ‖w i • (x i - xStar)‖ := norm_sum_le _ _
    _ = ∑ i : Fin N, w i * ‖x i - xStar‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg i)]
    _ = (∑ i ∈ near, w i * ‖x i - xStar‖) + ∑ i ∈ far, w i * ‖x i - xStar‖ :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ ‖x i - xStar‖ < r) _).symm
    _ ≤ r + (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) * R := add_le_add hnear_sum hfar_sum

/-- Simultaneous squared Frobenius norm bound for `softmaxCovarianceSqrt f β x`:
under the hypotheses of `norm_softminPoint_sub_le`,
`‖softmaxCovarianceSqrt f β x‖ ^ 2 ≤ r ^ 2 + (N / u.card) * exp (-(β * (q₁ - q₀))) * R ^ 2`. -/
theorem frobenius_norm_sq_softmaxCovarianceSqrt_le [NeZero N]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    {β r R q₀ q₁ : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hball : ∀ i : Fin N, ‖x i - xStar‖ ≤ R)
    {u : Finset (Fin N)} (hu : u.Nonempty)
    (hlow : ∀ j ∈ u, f (x j) ≤ q₀)
    (hhigh : ∀ i : Fin N, r ≤ ‖x i - xStar‖ → q₁ ≤ f (x i)) :
    ‖softmaxCovarianceSqrt f β x‖ ^ 2 ≤
      r ^ 2 + (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) * R ^ 2 := by
  classical
  let w : Fin N → ℝ := fun i ↦ Finset.univ.softmax (fun j ↦ -(β * f (x j))) i
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ Finset.univ.softmax_nonneg _ i
  have hw_sum : ∑ i : Fin N, w i = 1 := Finset.sum_softmax Finset.univ_nonempty _
  have hvar := norm_sq_weightedMean_sub_add_trace_weightedCovariance hw_sum x xStar
  have htrace_le : (softmaxCovariance f β x).trace ≤ ∑ i : Fin N, w i * ‖x i - xStar‖ ^ 2 := by
    rw [softmaxCovariance_def]
    linarith [sq_nonneg ‖weightedMean w x - xStar‖]
  let near : Finset (Fin N) := Finset.univ.filter fun i ↦ ‖x i - xStar‖ < r
  let far : Finset (Fin N) := Finset.univ.filter fun i ↦ ¬ ‖x i - xStar‖ < r
  have hfar_mass : ∑ i ∈ far, w i ≤ (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) := by
    have hcard_le : (far.card : ℝ) ≤ N := by
      exact_mod_cast (far.card_le_univ.trans_eq (Fintype.card_fin N))
    refine (sum_softmax_neg_mul_le_of_sublevel f hβ x hu hlow fun i hi ↦
      hhigh i (not_lt.mp (Finset.mem_filter.mp hi).2)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)) (Real.exp_nonneg _)
  have hnear_sum : ∑ i ∈ near, w i * ‖x i - xStar‖ ^ 2 ≤ r ^ 2 := by
    calc
      ∑ i ∈ near, w i * ‖x i - xStar‖ ^ 2
        ≤ ∑ i ∈ near, w i * r ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw_nonneg i)
            exact sq_le_sq' (by linarith [norm_nonneg (x i - xStar)])
              (Finset.mem_filter.mp hi).2.le
      _ = (∑ i ∈ near, w i) * r ^ 2 := (Finset.sum_mul near w (r ^ 2)).symm
      _ ≤ (∑ i : Fin N, w i) * r ^ 2 :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg hw_nonneg) (sq_nonneg r)
      _ = r ^ 2 := by rw [hw_sum, one_mul]
  have hfar_sum :
      ∑ i ∈ far, w i * ‖x i - xStar‖ ^ 2 ≤
        (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) * R ^ 2 := by
    calc
      ∑ i ∈ far, w i * ‖x i - xStar‖ ^ 2
        ≤ ∑ i ∈ far, w i * R ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nonneg i)
            exact sq_le_sq' (by linarith [norm_nonneg (x i - xStar)]) (hball i)
      _ = (∑ i ∈ far, w i) * R ^ 2 := (Finset.sum_mul far w (R ^ 2)).symm
      _ ≤ (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) * R ^ 2 :=
            mul_le_mul_of_nonneg_right hfar_mass (sq_nonneg R)
  rw [frobenius_norm_sq_softmaxCovarianceSqrt]
  calc
    (softmaxCovariance f β x).trace
      ≤ ∑ i : Fin N, w i * ‖x i - xStar‖ ^ 2 := htrace_le
    _ = (∑ i ∈ near, w i * ‖x i - xStar‖ ^ 2) + ∑ i ∈ far, w i * ‖x i - xStar‖ ^ 2 :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ ‖x i - xStar‖ < r) _).symm
    _ ≤ r ^ 2 + (N / (u.card : ℝ)) * Real.exp (-(β * (q₁ - q₀))) * R ^ 2 :=
          add_le_add hnear_sum hfar_sum

end SublevelConcentration

end WeightedCovariance
