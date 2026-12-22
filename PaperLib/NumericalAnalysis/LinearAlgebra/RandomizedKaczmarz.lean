module

public import PaperLib.NumericalAnalysis.LinearAlgebra.RowSubmatrixGram

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Randomized, Noisy, and Averaged Block Kaczmarz Iterations

For linear systems `A x ≈ b` (`A : Matrix m n ℝ`, `b : m → ℝ`) over finite-dimensional Euclidean
spaces, this module develops single-row randomized Kaczmarz convergence in consistent and noisy
regimes together with Necoara's randomized averaged block Kaczmarz method under standard Lean
axioms:

1. **Single-row Kaczmarz, Strohmer–Vershynin, and Needell noisy randomized Kaczmarz**
   (`Matrix.kaczmarzRowStep`, `Matrix.rowNormIndexPMF`, `Matrix.kaczmarzStepPMF`,
   `Matrix.kaczmarzIterPMF`, `Matrix.expected_sq_error_kaczmarzIterPMF_le`,
   `Matrix.expected_sq_error_noisy_kaczmarzIterPMF_le`,
   `Matrix.expected_sq_error_noisy_kaczmarzIterPMF_linfty_le`): noisy and noiseless Pythagorean
   identities, exponential `1 - σ_min(A)^2 / ‖A‖_F^2` convergence, and `ℓ^2` / `ℓ^∞` noise horizons.
2. **Necoara's randomized averaged block Kaczmarz method** (`Matrix.averagedBlockKaczmarzStep`,
   `Matrix.averagedBlockKaczmarzIterPMF`, `Matrix.blockSketchMaxSingularValueSq`,
   `Matrix.uniformRowFinsetPMF`, `Matrix.expected_sq_error_averagedBlockKaczmarzIterPMF_le`,
   `Matrix.expected_sq_error_averagedBlockKaczmarz_uniformRowFinsetPMF_le`): unit-row reduction,
   `1 ≤ β_max(A, D) ≤ min(s, ‖A‖^2)`, geometric contraction under uniform row-inclusion marginals,
   the unconditional uniform `s`-subset corollary, and a `Fin 2` marginal-sharpness counterexample.

## Main declarations

- `Matrix.kaczmarzRowStep`, `Matrix.norm_kaczmarzRowStep_sub_sq_of_add`,
  `Matrix.norm_kaczmarzRowStep_sub_sq_of_eq`, `Matrix.rowNormIndexPMF`, `Matrix.kaczmarzStepPMF`,
  `Matrix.kaczmarzIterPMF`, `Matrix.expected_sq_error_kaczmarzIterPMF_le`,
  `Matrix.expected_sq_error_noisy_kaczmarzIterPMF_le`,
  `Matrix.expected_sq_error_noisy_kaczmarzIterPMF_linfty_le`.
- `Matrix.averagedBlockKaczmarzWeightedStep`, `Matrix.averagedBlockKaczmarzStep`,
  `Matrix.averagedBlockKaczmarzUnitStep`, `Matrix.averagedBlockKaczmarzIterPMF`,
  `Matrix.blockSketchMaxSingularValueSq`, `Matrix.uniformRowFinsetPMF`,
  `Matrix.measureReal_mem_uniformRowFinsetPMF`,
  `Matrix.expected_sq_error_averagedBlockKaczmarzIterPMF_le`,
  `Matrix.expected_sq_error_averagedBlockKaczmarz_uniformRowFinsetPMF_le`,
  `Matrix.not_expected_sq_error_averagedBlockKaczmarz_nonuniform_fin_two`.

## References

* Lu Cheng, Benjamin Jarman, Deanna Needell, Elizaveta Rebrova, *On Block Accelerations of
  Quantile Randomized Kaczmarz for Corrupted Systems of Linear Equations*, arXiv:2206.12554
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

variable {m n : Type*}

/-! ### Classical single-row Kaczmarz, Strohmer–Vershynin, and Needell noisy RK -/

section SingleRowKaczmarz

/-- Single-row Kaczmarz hyperplane projection step
$x \mapsto x + \frac{b_i - \langle a_i, x \rangle}{\|a_i\|_2^2}\,a_i$ on `EuclideanSpace ℝ n`. -/
noncomputable def kaczmarzRowStep [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (i : m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + ((b i - ⟪A.rowLp i, x⟫_ℝ) / ‖A.rowLp i‖ ^ 2) • A.rowLp i

/-- Definitional expansion of `Matrix.kaczmarzRowStep`. -/
theorem kaczmarzRowStep_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (i : m)
    (x : EuclideanSpace ℝ n) :
    A.kaczmarzRowStep b i x = x + ((b i - ⟪A.rowLp i, x⟫_ℝ) / ‖A.rowLp i‖ ^ 2) • A.rowLp i := by
  rfl

/-- `Matrix.kaczmarzRowStep` leaves `x` fixed whenever `A.rowLp i = 0`. -/
@[simp, grind =] theorem kaczmarzRowStep_of_rowLp_eq_zero [Fintype n] {A : Matrix m n ℝ}
    (b : m → ℝ) {i : m} (hi : A.rowLp i = 0) (x : EuclideanSpace ℝ n) :
    A.kaczmarzRowStep b i x = x := by simp [kaczmarzRowStep_def, hi]

/-- When `A.rowLp i ≠ 0`, `A.kaczmarzRowStep b i x` satisfies `⟪A.rowLp i, y⟫_ℝ = b i`. -/
theorem inner_rowLp_kaczmarzRowStep [Fintype n] {A : Matrix m n ℝ} (b : m → ℝ) {i : m}
    (hi : A.rowLp i ≠ 0) (x : EuclideanSpace ℝ n) :
    ⟪A.rowLp i, A.kaczmarzRowStep b i x⟫_ℝ = b i := by
  have hsq : ‖A.rowLp i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
  rw [kaczmarzRowStep_def, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hsq, add_sub_cancel]

/-- **Exact noisy Pythagorean identity for `Matrix.kaczmarzRowStep`** when `A.rowLp i ≠ 0` and
`b i = ⟪A.rowLp i, x_star⟫_ℝ + r_i`. -/
theorem norm_kaczmarzRowStep_sub_sq_of_add [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {i : m}
    {x_star : EuclideanSpace ℝ n} {r_i : ℝ} (hi : A.rowLp i ≠ 0)
    (hb : b i = ⟪A.rowLp i, x_star⟫_ℝ + r_i) (x : EuclideanSpace ℝ n) :
    ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 - ⟪A.rowLp i, x - x_star⟫_ℝ ^ 2 / ‖A.rowLp i‖ ^ 2 +
        r_i ^ 2 / ‖A.rowLp i‖ ^ 2 := by
  have ha_sq : ‖A.rowLp i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
  have hdiff : b i - ⟪A.rowLp i, x⟫_ℝ = r_i - ⟪A.rowLp i, x - x_star⟫_ℝ := by
    rw [hb, inner_sub_right]; ring
  have hstep : A.kaczmarzRowStep b i x - x_star =
      (x - x_star) + ((r_i - ⟪A.rowLp i, x - x_star⟫_ℝ) / ‖A.rowLp i‖ ^ 2) • A.rowLp i := by
    rw [kaczmarzRowStep_def, hdiff]; abel
  rw [hstep, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm (x - x_star) (A.rowLp i)]
  field_simp [ha_sq]; ring

/-- **Noiseless Pythagorean identity for `Matrix.kaczmarzRowStep`** when `A.rowLp i ≠ 0` and
`b i = ⟪A.rowLp i, x_star⟫_ℝ`. -/
theorem norm_kaczmarzRowStep_sub_sq_of_eq [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {i : m}
    {x_star : EuclideanSpace ℝ n} (hi : A.rowLp i ≠ 0) (hb : b i = ⟪A.rowLp i, x_star⟫_ℝ)
    (x : EuclideanSpace ℝ n) :
    ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 - ⟪A.rowLp i, x - x_star⟫_ℝ ^ 2 / ‖A.rowLp i‖ ^ 2 := by
  simpa using norm_kaczmarzRowStep_sub_sq_of_add hi (r_i := 0) (by simpa using hb) x

/-- Strohmer–Vershynin row-index `PMF` assigning mass `‖A.rowLp i‖ ^ 2 / A.frobLp ^ 2` to `i`. -/
noncomputable def rowNormIndexPMF [Fintype m] [Fintype n] (A : Matrix m n ℝ) (hA : A ≠ 0) :
    PMF m :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (‖A.rowLp i‖ ^ 2 / A.frobLp ^ 2)) <| by
    have hfrob : 0 < A.frobLp ^ 2 := pow_pos ((frobLp_pos_iff A).mpr hA) 2
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) hfrob.le,
      ← Finset.sum_div, ← frobLp_sq_eq_sum_row_norm_sq, div_self hfrob.ne', ENNReal.ofReal_one]

/-- Definitional expansion of `Matrix.rowNormIndexPMF`. -/
theorem rowNormIndexPMF_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (hA : A ≠ 0) (i : m) :
    A.rowNormIndexPMF hA i = ENNReal.ofReal (‖A.rowLp i‖ ^ 2 / A.frobLp ^ 2) := by rfl

/-- Evaluation of `Matrix.rowNormIndexPMF` at row `i : m`. -/
@[simp, grind =] theorem rowNormIndexPMF_apply [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (hA : A ≠ 0) (i : m) :
    A.rowNormIndexPMF hA i = ENNReal.ofReal (‖A.rowLp i‖ ^ 2 / A.frobLp ^ 2) := by rfl

/-- Real-valued probability mass `(A.rowNormIndexPMF hA i).toReal`. -/
@[grind =] theorem toReal_rowNormIndexPMF_apply [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (hA : A ≠ 0) (i : m) :
    (A.rowNormIndexPMF hA i).toReal = ‖A.rowLp i‖ ^ 2 / A.frobLp ^ 2 :=
  ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- `A.rowNormIndexPMF hA` has finite support. -/
theorem support_finite_rowNormIndexPMF [Fintype m] [Fintype n] (A : Matrix m n ℝ) (hA : A ≠ 0) :
    (A.rowNormIndexPMF hA).support.Finite := (A.rowNormIndexPMF hA).support.toFinite

/-- One-step randomized Kaczmarz transition kernel pushing `A.rowNormIndexPMF hA` forward. -/
noncomputable def kaczmarzStepPMF [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (hA : A ≠ 0) (x : EuclideanSpace ℝ n) : PMF (EuclideanSpace ℝ n) :=
  (A.rowNormIndexPMF hA).map fun i ↦ A.kaczmarzRowStep b i x

/-- Definitional expansion of `Matrix.kaczmarzStepPMF`. -/
theorem kaczmarzStepPMF_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (hA : A ≠ 0)
    (x : EuclideanSpace ℝ n) :
    A.kaczmarzStepPMF b hA x = (A.rowNormIndexPMF hA).map fun i ↦ A.kaczmarzRowStep b i x := by rfl

/-- `A.kaczmarzStepPMF b hA x` has finite support. -/
theorem support_finite_kaczmarzStepPMF [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (hA : A ≠ 0) (x : EuclideanSpace ℝ n) : (A.kaczmarzStepPMF b hA x).support.Finite := by
  rw [kaczmarzStepPMF_def, PMF.support_map]; exact (A.support_finite_rowNormIndexPMF hA).image _

/-- The `k`-step randomized Kaczmarz iterate law starting from `x₀ : EuclideanSpace ℝ n`. -/
noncomputable def kaczmarzIterPMF [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (hA : A ≠ 0) (x₀ : EuclideanSpace ℝ n) (k : ℕ) : PMF (EuclideanSpace ℝ n) :=
  PMF.iterBind (A.kaczmarzStepPMF b hA) x₀ k

/-- Definitional expansion of `Matrix.kaczmarzIterPMF`. -/
theorem kaczmarzIterPMF_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (hA : A ≠ 0)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    A.kaczmarzIterPMF b hA x₀ k = PMF.iterBind (A.kaczmarzStepPMF b hA) x₀ k := by rfl

/-- Initial randomized Kaczmarz iterate law at `k = 0`. -/
@[simp, grind =] theorem kaczmarzIterPMF_zero [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (hA : A ≠ 0) (x₀ : EuclideanSpace ℝ n) :
    A.kaczmarzIterPMF b hA x₀ 0 = PMF.pure x₀ := by
  rw [kaczmarzIterPMF_def, PMF.iterBind_zero]

/-- One-step recursion for `Matrix.kaczmarzIterPMF`. -/
@[simp, grind =] theorem kaczmarzIterPMF_succ [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (hA : A ≠ 0) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    A.kaczmarzIterPMF b hA x₀ (k + 1) =
      (A.kaczmarzIterPMF b hA x₀ k).bind (A.kaczmarzStepPMF b hA) := by
  rw [kaczmarzIterPMF_def, kaczmarzIterPMF_def, PMF.iterBind_succ]

/-- `A.kaczmarzIterPMF b hA x₀ k` has finite support for every `k : ℕ`. -/
theorem support_finite_kaczmarzIterPMF [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (hA : A ≠ 0) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    (A.kaczmarzIterPMF b hA x₀ k).support.Finite :=
  PMF.support_finite_iterBind (A.support_finite_kaczmarzStepPMF b hA) x₀ k

private lemma one_sub_minSingularValue_sq_div_frobLp_sq_nonneg [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) : 0 ≤ 1 - A.minSingularValue ^ 2 / A.frobLp ^ 2 := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hfrob_pos : 0 < A.frobLp ^ 2 := pow_pos ((frobLp_pos_iff A).mpr hA) 2
    have hle : A.minSingularValue ≤ A.frobLp := A.minSingularValue_le_opNorm.trans
      A.opNorm_le_frobLp
    exact sub_nonneg.mpr
      (div_le_one_of_le₀ (pow_le_pow_left₀ A.minSingularValue_nonneg hle 2) hfrob_pos.le)

/-- **One-step noisy randomized Kaczmarz expectation bound**. -/
theorem expected_sq_error_kaczmarzStepPMF_noisy_le [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b r : m → ℝ} {x_star : EuclideanSpace ℝ n} (hA : A ≠ 0)
    (hb : ∀ i, b i = ⟪A.rowLp i, x_star⟫_ℝ + r i) (x : EuclideanSpace ℝ n) :
    ∫ y, ‖y - x_star‖ ^ 2 ∂(A.kaczmarzStepPMF b hA x).toMeasure ≤
      (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) * ‖x - x_star‖ ^ 2 +
        (∑ i : m, (r i) ^ 2) / A.frobLp ^ 2 := by
  classical
  let mTop : MeasurableSpace m := ⊤
  have hsing : MeasurableSingletonClass m := ⟨fun _ ↦ trivial⟩
  have hfrob_pos : 0 < A.frobLp ^ 2 := pow_pos ((frobLp_pos_iff A).mpr hA) 2
  have hfin := A.support_finite_rowNormIndexPMF hA
  rw [kaczmarzStepPMF_def, PMF.integral_map_of_support_finite hfin,
    PMF.integral_toMeasure_eq_sum_of_support_finite hfin]
  have hsum_eq : ∑ i ∈ hfin.toFinset,
      (A.rowNormIndexPMF hA i).toReal • ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 =
      ∑ i : m, (‖A.rowLp i‖ ^ 2 / A.frobLp ^ 2) * ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [toReal_rowNormIndexPMF_apply, smul_eq_mul])
    simp [((A.rowNormIndexPMF hA).apply_eq_zero_iff i).mpr fun hm ↦ hi (hfin.mem_toFinset.mpr hm)]
  rw [hsum_eq]
  have hterm (i : m) :
      (‖A.rowLp i‖ ^ 2 / A.frobLp ^ 2) * ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 ≤
        (‖A.rowLp i‖ ^ 2 * ‖x - x_star‖ ^ 2 - ⟪A.rowLp i, x - x_star⟫_ℝ ^ 2 + (r i) ^ 2) /
          A.frobLp ^ 2 := by
    rcases eq_or_ne (A.rowLp i) 0 with hi0 | hi
    · simp only [hi0, norm_zero, zero_pow two_ne_zero, zero_div, zero_mul, inner_zero_left,
        sub_zero, zero_add]
      exact div_nonneg (sq_nonneg _) hfrob_pos.le
    · have ha_sq : ‖A.rowLp i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
      rw [norm_kaczmarzRowStep_sub_sq_of_add hi (hb i) x]
      exact le_of_eq (by field_simp [hfrob_pos.ne', ha_sq])
  have hAx_sq : ∑ i : m, ⟪A.rowLp i, x - x_star⟫_ℝ ^ 2 = ‖A.toEuclideanLin (x - x_star)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [toEuclideanLin_apply_eq_inner_rowLp, Real.norm_eq_abs, sq_abs]
  calc ∑ i : m, (‖A.rowLp i‖ ^ 2 / A.frobLp ^ 2) * ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2
      ≤ ∑ i : m,
          (‖A.rowLp i‖ ^ 2 * ‖x - x_star‖ ^ 2 - ⟪A.rowLp i, x - x_star⟫_ℝ ^ 2 + (r i) ^ 2) /
            A.frobLp ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((∑ i : m, ‖A.rowLp i‖ ^ 2) * ‖x - x_star‖ ^ 2 -
          ∑ i : m, ⟪A.rowLp i, x - x_star⟫_ℝ ^ 2 + ∑ i : m, (r i) ^ 2) / A.frobLp ^ 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = ‖x - x_star‖ ^ 2 - ‖A.toEuclideanLin (x - x_star)‖ ^ 2 / A.frobLp ^ 2 +
          (∑ i : m, (r i) ^ 2) / A.frobLp ^ 2 := by
          rw [← frobLp_sq_eq_sum_row_norm_sq, hAx_sq]
          field_simp [((frobLp_pos_iff A).mpr hA).ne']
    _ ≤ ‖x - x_star‖ ^ 2 - (A.minSingularValue ^ 2 * ‖x - x_star‖ ^ 2) / A.frobLp ^ 2 +
          (∑ i : m, (r i) ^ 2) / A.frobLp ^ 2 := by
          gcongr; exact A.sq_minSingularValue_mul_norm_sq_le (x - x_star)
    _ = (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) * ‖x - x_star‖ ^ 2 +
          (∑ i : m, (r i) ^ 2) / A.frobLp ^ 2 := by ring

/-- **Strohmer–Vershynin randomized Kaczmarz convergence theorem**: for `hA : A ≠ 0` and
consistent `hb : ∀ i, b i = ⟪A.rowLp i, x_star⟫_ℝ`,
`∫ x, ‖x - x_star‖ ^ 2 ∂(A.kaczmarzIterPMF b hA x₀ k).toMeasure ≤
  (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) ^ k * ‖x₀ - x_star‖ ^ 2`. -/
theorem expected_sq_error_kaczmarzIterPMF_le [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n} (hA : A ≠ 0)
    (hb : ∀ i, b i = ⟪A.rowLp i, x_star⟫_ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(A.kaczmarzIterPMF b hA x₀ k).toMeasure ≤
      (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  rw [kaczmarzIterPMF_def]
  refine PMF.integral_iterBind_le_pow (A.support_finite_kaczmarzStepPMF b hA)
    (one_sub_minSingularValue_sq_div_frobLp_sq_nonneg A) (fun x ↦ ?_) x₀ k
  simpa using expected_sq_error_kaczmarzStepPMF_noisy_le (r := 0) hA (by simpa using hb) x

/-- **Needell noisy randomized Kaczmarz `ℓ²` convergence-horizon theorem**. -/
theorem expected_sq_error_noisy_kaczmarzIterPMF_le [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b r : m → ℝ} {x_star : EuclideanSpace ℝ n} (hA : A ≠ 0)
    (hσ : 0 < A.minSingularValue) (hb : ∀ i, b i = ⟪A.rowLp i, x_star⟫_ℝ + r i)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(A.kaczmarzIterPMF b hA x₀ k).toMeasure ≤
      (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) ^ k * ‖x₀ - x_star‖ ^ 2 +
        (∑ i : m, (r i) ^ 2) / A.minSingularValue ^ 2 := by
  have hfrob_pos : 0 < A.frobLp ^ 2 := pow_pos ((frobLp_pos_iff A).mpr hA) 2
  have hσ_sq_pos : 0 < A.minSingularValue ^ 2 := pow_pos hσ 2
  have hρ_lt : 1 - A.minSingularValue ^ 2 / A.frobLp ^ 2 < 1 :=
    sub_lt_self 1 (div_pos hσ_sq_pos hfrob_pos)
  have hc_nn : 0 ≤ (∑ i : m, (r i) ^ 2) / A.frobLp ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hfrob_pos.le
  have hbound := PMF.integral_iterBind_le_pow_add_div (A.support_finite_kaczmarzStepPMF b hA)
    (one_sub_minSingularValue_sq_div_frobLp_sq_nonneg A) hρ_lt hc_nn
    (expected_sq_error_kaczmarzStepPMF_noisy_le hA hb) x₀ k
  have hdiv : ((∑ i : m, (r i) ^ 2) / A.frobLp ^ 2) /
      (1 - (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2)) =
      (∑ i : m, (r i) ^ 2) / A.minSingularValue ^ 2 := by
    field_simp [hfrob_pos.ne', hσ_sq_pos.ne']; ring
  rw [kaczmarzIterPMF_def]; exact hdiv ▸ hbound

/-- **Needell noisy randomized Kaczmarz `ℓ^∞` convergence-horizon theorem**. -/
theorem expected_sq_error_noisy_kaczmarzIterPMF_linfty_le [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b r : m → ℝ} {x_star : EuclideanSpace ℝ n} (hA : A ≠ 0)
    (hσ : 0 < A.minSingularValue) (hb : ∀ i, b i = ⟪A.rowLp i, x_star⟫_ℝ + r i)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(A.kaczmarzIterPMF b hA x₀ k).toMeasure ≤
      (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) ^ k * ‖x₀ - x_star‖ ^ 2 +
        (Fintype.card m : ℝ) / A.minSingularValue ^ 2 * ‖r‖ ^ 2 := by
  refine (expected_sq_error_noisy_kaczmarzIterPMF_le hA hσ hb x₀ k).trans ?_
  have hsum : ∑ i : m, (r i) ^ 2 ≤ (Fintype.card m : ℝ) * ‖r‖ ^ 2 := by
    calc ∑ i : m, (r i) ^ 2
        = ∑ i : m, ‖r i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _i : m, ‖r‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm r i) 2
      _ = (Fintype.card m : ℝ) * ‖r‖ ^ 2 := by simp
  have hdiv : (∑ i : m, (r i) ^ 2) / A.minSingularValue ^ 2 ≤
      (Fintype.card m : ℝ) / A.minSingularValue ^ 2 * ‖r‖ ^ 2 := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsum (sq_nonneg _)
  exact add_le_add_right hdiv _

end SingleRowKaczmarz

/-! ### Necoara's randomized averaged block Kaczmarz method -/

section AveragedBlockKaczmarz

/-- Weighted averaged block Kaczmarz update
$x \mapsto x + \alpha \sum_{i \in \tau} w_i (\mathcal{K}_{A, b, i}(x) - x)$. -/
noncomputable def averagedBlockKaczmarzWeightedStep [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (α : ℝ) (w : m → ℝ) (τ : Finset m) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + α • ∑ i ∈ τ, w i • (A.kaczmarzRowStep b i x - x)

/-- Definitional expansion of `Matrix.averagedBlockKaczmarzWeightedStep`. -/
theorem averagedBlockKaczmarzWeightedStep_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (w : m → ℝ) (τ : Finset m) (x : EuclideanSpace ℝ n) :
    A.averagedBlockKaczmarzWeightedStep b α w τ x =
      x + α • ∑ i ∈ τ, w i • (A.kaczmarzRowStep b i x - x) := by rfl

/-- On `τ = ∅`, `Matrix.averagedBlockKaczmarzWeightedStep` is the identity. -/
@[simp, grind =] theorem averagedBlockKaczmarzWeightedStep_empty [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (α : ℝ) (w : m → ℝ) (x : EuclideanSpace ℝ n) :
    A.averagedBlockKaczmarzWeightedStep b α w ∅ x = x := by
  simp [averagedBlockKaczmarzWeightedStep_def]

/-- Uniformly weighted averaged block Kaczmarz update
$x \mapsto x + \frac{\alpha}{|\tau|} \sum_{i \in \tau} \frac{b_i - \langle a_i, x \rangle}
{\|a_i\|_2^2} a_i$. -/
noncomputable def averagedBlockKaczmarzStep [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (τ : Finset m) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + (α / (τ.card : ℝ)) • ∑ i ∈ τ, ((b i - ⟪A.rowLp i, x⟫_ℝ) / ‖A.rowLp i‖ ^ 2) • A.rowLp i

/-- Definitional expansion of `Matrix.averagedBlockKaczmarzStep`. -/
theorem averagedBlockKaczmarzStep_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (τ : Finset m) (x : EuclideanSpace ℝ n) :
    A.averagedBlockKaczmarzStep b α τ x =
      x + (α / (τ.card : ℝ)) •
        ∑ i ∈ τ, ((b i - ⟪A.rowLp i, x⟫_ℝ) / ‖A.rowLp i‖ ^ 2) • A.rowLp i := by rfl

/-- `Matrix.averagedBlockKaczmarzStep` is `Matrix.averagedBlockKaczmarzWeightedStep` with uniform
weights `(τ.card : ℝ)⁻¹`. -/
theorem averagedBlockKaczmarzStep_eq_weightedStep [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (α : ℝ) (τ : Finset m) (x : EuclideanSpace ℝ n) :
    A.averagedBlockKaczmarzStep b α τ x =
      A.averagedBlockKaczmarzWeightedStep b α (fun _ ↦ (τ.card : ℝ)⁻¹) τ x := by
  rw [averagedBlockKaczmarzStep_def, averagedBlockKaczmarzWeightedStep_def, div_eq_mul_inv,
    mul_smul, ← Finset.smul_sum]
  simp [kaczmarzRowStep_def]

/-- On `τ = ∅`, `Matrix.averagedBlockKaczmarzStep` is the identity. -/
@[simp, grind =] theorem averagedBlockKaczmarzStep_empty [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (α : ℝ) (x : EuclideanSpace ℝ n) : A.averagedBlockKaczmarzStep b α ∅ x = x := by
  simp [averagedBlockKaczmarzStep_def]

/-- Unit-row averaged block Kaczmarz update
$x \mapsto x + \frac{\alpha}{|\tau|} \sum_{i \in \tau} (b_i - \langle a_i, x \rangle)\,a_i$. -/
noncomputable def averagedBlockKaczmarzUnitStep [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (τ : Finset m) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + (α / (τ.card : ℝ)) • ∑ i ∈ τ, (b i - ⟪A.rowLp i, x⟫_ℝ) • A.rowLp i

/-- Definitional expansion of `Matrix.averagedBlockKaczmarzUnitStep`. -/
theorem averagedBlockKaczmarzUnitStep_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (τ : Finset m) (x : EuclideanSpace ℝ n) :
    A.averagedBlockKaczmarzUnitStep b α τ x =
      x + (α / (τ.card : ℝ)) • ∑ i ∈ τ, (b i - ⟪A.rowLp i, x⟫_ℝ) • A.rowLp i := by rfl

/-- Under `A.HasUnitNormRows`, `averagedBlockKaczmarzStep` equals `averagedBlockKaczmarzUnitStep`.
-/
theorem averagedBlockKaczmarzStep_eq_unitStep [Fintype n] {A : Matrix m n ℝ}
    (hunit : A.HasUnitNormRows) (b : m → ℝ) (α : ℝ) (τ : Finset m) (x : EuclideanSpace ℝ n) :
    A.averagedBlockKaczmarzStep b α τ x = A.averagedBlockKaczmarzUnitStep b α τ x := by
  simp [averagedBlockKaczmarzStep_def, averagedBlockKaczmarzUnitStep_def,
    hasUnitNormRows_iff.mp hunit]

/-- Error propagation identity on a consistent system `b i = ⟪A.rowLp i, x_star⟫_ℝ`. -/
theorem averagedBlockKaczmarzUnitStep_sub_eq_rowBlockGramLin [Fintype n] (A : Matrix m n ℝ)
    {b : m → ℝ} {x_star : EuclideanSpace ℝ n} (hb : ∀ i, b i = ⟪A.rowLp i, x_star⟫_ℝ) (α : ℝ)
    (τ : Finset m) (x : EuclideanSpace ℝ n) :
    A.averagedBlockKaczmarzUnitStep b α τ x - x_star =
      (x - x_star) - (α / (τ.card : ℝ)) • A.rowBlockGramLin τ (x - x_star) := by
  have hsum : ∑ i ∈ τ, (b i - ⟪A.rowLp i, x⟫_ℝ) • A.rowLp i =
      -A.rowBlockGramLin τ (x - x_star) := by
    rw [rowBlockGramLin_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hb i, inner_sub_right, ← neg_smul, neg_sub]
  rw [averagedBlockKaczmarzUnitStep_def, hsum, smul_neg]; abel

/-- One-step Markov kernel for averaged block Kaczmarz under `D : PMF (Finset m)`. -/
noncomputable def averagedBlockKaczmarzStepPMF [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (D : PMF (Finset m)) (x : EuclideanSpace ℝ n) : PMF (EuclideanSpace ℝ n) :=
  D.map fun τ ↦ A.averagedBlockKaczmarzStep b α τ x

/-- Definitional expansion of `Matrix.averagedBlockKaczmarzStepPMF`. -/
theorem averagedBlockKaczmarzStepPMF_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (D : PMF (Finset m)) (x : EuclideanSpace ℝ n) :
    A.averagedBlockKaczmarzStepPMF b α D x = D.map fun τ ↦ A.averagedBlockKaczmarzStep b α τ x :=
  by rfl

/-- On a finite row index set `m`, `A.averagedBlockKaczmarzStepPMF b α D x` has finite support. -/
theorem support_finite_averagedBlockKaczmarzStepPMF [Finite m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (α : ℝ) (D : PMF (Finset m)) (x : EuclideanSpace ℝ n) :
    (A.averagedBlockKaczmarzStepPMF b α D x).support.Finite := by
  rw [averagedBlockKaczmarzStepPMF_def, PMF.support_map]; exact D.support.toFinite.image _

/-- The `k`-step averaged block Kaczmarz iterate law starting from `x₀ : EuclideanSpace ℝ n`. -/
noncomputable def averagedBlockKaczmarzIterPMF [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (D : PMF (Finset m)) (x₀ : EuclideanSpace ℝ n) (k : ℕ) : PMF (EuclideanSpace ℝ n) :=
  PMF.iterBind (A.averagedBlockKaczmarzStepPMF b α D) x₀ k

/-- Definitional expansion of `Matrix.averagedBlockKaczmarzIterPMF`. -/
theorem averagedBlockKaczmarzIterPMF_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (D : PMF (Finset m)) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    A.averagedBlockKaczmarzIterPMF b α D x₀ k =
      PMF.iterBind (A.averagedBlockKaczmarzStepPMF b α D) x₀ k := by rfl

/-- Initial averaged block Kaczmarz iterate law at `k = 0`. -/
@[simp, grind =] theorem averagedBlockKaczmarzIterPMF_zero [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (α : ℝ) (D : PMF (Finset m)) (x₀ : EuclideanSpace ℝ n) :
    A.averagedBlockKaczmarzIterPMF b α D x₀ 0 = PMF.pure x₀ := by
  rw [averagedBlockKaczmarzIterPMF_def, PMF.iterBind_zero]

/-- One-step recursion for `Matrix.averagedBlockKaczmarzIterPMF`. -/
@[simp, grind =] theorem averagedBlockKaczmarzIterPMF_succ [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (α : ℝ) (D : PMF (Finset m)) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    A.averagedBlockKaczmarzIterPMF b α D x₀ (k + 1) =
      (A.averagedBlockKaczmarzIterPMF b α D x₀ k).bind (A.averagedBlockKaczmarzStepPMF b α D) := by
  rw [averagedBlockKaczmarzIterPMF_def, averagedBlockKaczmarzIterPMF_def, PMF.iterBind_succ]

/-- On a finite row index set `m`, `A.averagedBlockKaczmarzIterPMF b α D x₀ k` has finite support.
-/
theorem support_finite_averagedBlockKaczmarzIterPMF [Finite m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (α : ℝ) (D : PMF (Finset m)) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    (A.averagedBlockKaczmarzIterPMF b α D x₀ k).support.Finite :=
  PMF.support_finite_iterBind (A.support_finite_averagedBlockKaczmarzStepPMF b α D) x₀ k

/-- Maximum squared spectral norm $\beta_{\max}(A, \mathcal{D}) = \sup_{\tau \in \mathrm{supp}(D)}
\|A_{\tau, :}\|_{2 \to 2}^2$ across the support of `D : PMF (Finset m)`. -/
noncomputable def blockSketchMaxSingularValueSq [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (D : PMF (Finset m)) : ℝ :=
  sSup ((fun τ : Finset m ↦ ‖A.finsetRowSubmatrix τ‖ ^ 2) '' D.support)

/-- Definitional expansion of `Matrix.blockSketchMaxSingularValueSq`. -/
theorem blockSketchMaxSingularValueSq_def [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (D : PMF (Finset m)) : A.blockSketchMaxSingularValueSq D =
      sSup ((fun τ : Finset m ↦ ‖A.finsetRowSubmatrix τ‖ ^ 2) '' D.support) := by rfl

/-- On a finite row index set `m`, every `τ ∈ D.support` satisfies
`‖A.finsetRowSubmatrix τ‖ ^ 2 ≤ A.blockSketchMaxSingularValueSq D`. -/
theorem norm_finsetRowSubmatrix_sq_le_blockSketchMaxSingularValueSq [Finite m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {D : PMF (Finset m)} {τ : Finset m} (hτ : τ ∈ D.support) :
    ‖A.finsetRowSubmatrix τ‖ ^ 2 ≤ A.blockSketchMaxSingularValueSq D := by
  rw [blockSketchMaxSingularValueSq_def]
  exact le_csSup (D.support.toFinite.image _).bddAbove ⟨τ, hτ, rfl⟩

/-- If `A.HasUnitNormRows` and `D` is supported on nonempty subsets of a finite set `m`, then
`1 ≤ A.blockSketchMaxSingularValueSq D`. -/
theorem one_le_blockSketchMaxSingularValueSq [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hunit : A.HasUnitNormRows) {D : PMF (Finset m)}
    (hne : ∀ τ ∈ D.support, τ.Nonempty) : 1 ≤ A.blockSketchMaxSingularValueSq D := by
  obtain ⟨τ₀, hτ₀⟩ := D.support_nonempty
  obtain ⟨i₀, hi₀⟩ := hne τ₀ hτ₀
  have hv : ‖A.rowLp i₀‖ = 1 := hasUnitNormRows_iff.mp hunit i₀
  refine (?_ : 1 ≤ ‖A.finsetRowSubmatrix τ₀‖ ^ 2).trans
    (A.norm_finsetRowSubmatrix_sq_le_blockSketchMaxSingularValueSq hτ₀)
  calc (1 : ℝ) = ⟪A.rowLp i₀, A.rowLp i₀⟫_ℝ ^ 2 := by
          rw [real_inner_self_eq_norm_sq, hv, one_pow, one_pow]
    _ ≤ ∑ i ∈ τ₀, ⟪A.rowLp i, A.rowLp i₀⟫_ℝ ^ 2 :=
          Finset.single_le_sum (f := fun i ↦ ⟪A.rowLp i, A.rowLp i₀⟫_ℝ ^ 2)
            (fun _ _ ↦ sq_nonneg _) hi₀
    _ = ‖(A.finsetRowSubmatrix τ₀).toEuclideanLin (A.rowLp i₀)‖ ^ 2 :=
          (A.norm_finsetRowSubmatrix_toEuclideanLin_sq τ₀ (A.rowLp i₀)).symm
    _ ≤ (‖A.finsetRowSubmatrix τ₀‖ * ‖A.rowLp i₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          ((A.finsetRowSubmatrix τ₀).l2_opNorm_mulVec _) 2
    _ = ‖A.finsetRowSubmatrix τ₀‖ ^ 2 := by rw [hv, mul_one]

/-- If `A.HasUnitNormRows` and every `τ ∈ D.support` has `τ.card ≤ s`, then
`A.blockSketchMaxSingularValueSq D ≤ s`. -/
theorem blockSketchMaxSingularValueSq_le_card [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hunit : A.HasUnitNormRows) {D : PMF (Finset m)} {s : ℕ}
    (hcard : ∀ τ ∈ D.support, τ.card ≤ s) : A.blockSketchMaxSingularValueSq D ≤ s := by
  obtain ⟨τ₀, hτ₀⟩ := D.support_nonempty
  rw [blockSketchMaxSingularValueSq_def]; refine csSup_le ⟨_, ⟨τ₀, hτ₀, rfl⟩⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  calc ‖A.finsetRowSubmatrix τ‖ ^ 2
      ≤ (A.finsetRowSubmatrix τ).frobLp ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_frobLp _) 2
    _ = ∑ i : τ, ‖(A.finsetRowSubmatrix τ).rowLp i‖ ^ 2 :=
        frobLp_sq_eq_sum_row_norm_sq _
    _ = (τ.card : ℝ) := by simp [hasUnitNormRows_iff.mp hunit]
    _ ≤ s := Nat.cast_le.mpr (hcard τ hτ)

/-- On a finite row index set `m`, `A.blockSketchMaxSingularValueSq D ≤ ‖A‖ ^ 2`. -/
theorem blockSketchMaxSingularValueSq_le_opNorm_sq [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (D : PMF (Finset m)) : A.blockSketchMaxSingularValueSq D ≤ ‖A‖ ^ 2 := by
  obtain ⟨τ₀, hτ₀⟩ := D.support_nonempty
  rw [blockSketchMaxSingularValueSq_def]; refine csSup_le ⟨_, ⟨τ₀, hτ₀, rfl⟩⟩ ?_
  rintro _ ⟨τ, -, rfl⟩; exact pow_le_pow_left₀ (norm_nonneg _) (A.opNorm_finsetRowSubmatrix_le τ) 2

private lemma sum_toReal_mem_eq_measureReal [DecidableEq m] (D : PMF (Finset m))
    (hfin : D.support.Finite) (i : m) :
    (∑ τ ∈ hfin.toFinset, if i ∈ τ then (D τ).toReal else 0) = D.toMeasure.real {τ | i ∈ τ} := by
  classical
  rw [Measure.real, D.toMeasure_apply (measurableSet_mem_finset i)]
  have htsum : (∑' τ : Finset m, ({τ : Finset m | i ∈ τ}).indicator D τ) =
      ∑ τ ∈ hfin.toFinset, if i ∈ τ then D τ else 0 := by
    refine (tsum_eq_sum (s := hfin.toFinset) fun τ hτ ↦ ?_).trans
      (Finset.sum_congr rfl fun τ _ ↦ by simp [Set.indicator])
    simp [Set.indicator, (D.apply_eq_zero_iff τ).mpr fun hm ↦ hτ (hfin.mem_toFinset.mpr hm)]
  rw [htsum, ENNReal.toReal_sum (fun τ _ ↦ by split_ifs <;> simp [D.apply_ne_top τ])]
  exact (Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> simp).symm

/-- **Necoara's randomized averaged block Kaczmarz convergence theorem**. -/
theorem expected_sq_error_averagedBlockKaczmarzIterPMF_le [Fintype m] [Nonempty m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hunit : A.HasUnitNormRows) {b : m → ℝ}
    {x_star : EuclideanSpace ℝ n} {D : PMF (Finset m)} {s : ℕ} {α : ℝ} (hs_pos : 1 ≤ s)
    (hcard : ∀ τ ∈ D.support, τ.card = s)
    (hmarg : ∀ i : m, D.toMeasure.real {τ | i ∈ τ} = (s : ℝ) / Fintype.card m)
    (hb : ∀ i, b i = ⟪A.rowLp i, x_star⟫_ℝ)
    (hα : α = (s : ℝ) / A.blockSketchMaxSingularValueSq D) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(A.averagedBlockKaczmarzIterPMF b α D x₀ k).toMeasure ≤
      (1 - (s : ℝ) * A.minSingularValue ^ 2 /
        ((Fintype.card m : ℝ) * A.blockSketchMaxSingularValueSq D)) ^ k *
          ‖x₀ - x_star‖ ^ 2 := by
  classical
  set β := A.blockSketchMaxSingularValueSq D
  have hβ_pos : 0 < β := zero_lt_one.trans_le <| one_le_blockSketchMaxSingularValueSq hunit
    fun τ hτ ↦ Finset.card_pos.mp (by rw [hcard τ hτ]; omega)
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : 0 < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set ρ := 1 - (s : ℝ) * A.minSingularValue ^ 2 / ((Fintype.card m : ℝ) * β)
  have hfinD : D.support.Finite := D.support.toFinite
  have hone_step (x : EuclideanSpace ℝ n) :
      ∫ y, ‖y - x_star‖ ^ 2 ∂(A.averagedBlockKaczmarzStepPMF b α D x).toMeasure ≤
        ρ * ‖x - x_star‖ ^ 2 := by
    set e := x - x_star
    rw [averagedBlockKaczmarzStepPMF_def, PMF.integral_map_of_support_finite hfinD,
      PMF.integral_toMeasure_eq_sum_of_support_finite hfinD]
    have hτ_bound : ∀ τ ∈ hfinD.toFinset, ‖A.averagedBlockKaczmarzStep b α τ x - x_star‖ ^ 2 ≤
        ‖e‖ ^ 2 - β⁻¹ * ∑ i ∈ τ, ⟪A.rowLp i, e⟫_ℝ ^ 2 := fun τ hτF ↦ by
      have hτ : τ ∈ D.support := hfinD.mem_toFinset.mp hτF
      have hstep_eq : A.averagedBlockKaczmarzStep b α τ x - x_star =
          e - β⁻¹ • A.rowBlockGramLin τ e := by
        rw [averagedBlockKaczmarzStep_eq_unitStep hunit,
          averagedBlockKaczmarzUnitStep_sub_eq_rowBlockGramLin A hb, hcard τ hτ, hα,
          show (s : ℝ) / β / (s : ℝ) = β⁻¹ by field_simp [hs_ne, hβ_pos.ne']]
      have hG_nn : 0 ≤ ⟪A.rowBlockGramLin τ e, e⟫_ℝ := by
        rw [inner_rowBlockGramLin_self_eq_norm_sq]; exact sq_nonneg _
      have hG_sq : ‖A.rowBlockGramLin τ e‖ ^ 2 ≤ β * ⟪A.rowBlockGramLin τ e, e⟫_ℝ :=
        (A.norm_rowBlockGramLin_sq_le τ e).trans (mul_le_mul_of_nonneg_right
          (A.norm_finsetRowSubmatrix_sq_le_blockSketchMaxSingularValueSq hτ) hG_nn)
      have hmul_le : (β⁻¹) ^ 2 * ‖A.rowBlockGramLin τ e‖ ^ 2 ≤
          β⁻¹ * ⟪A.rowBlockGramLin τ e, e⟫_ℝ :=
        (mul_le_mul_of_nonneg_left hG_sq (sq_nonneg _)).trans_eq (by field_simp [hβ_pos.ne'])
      rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ_pos),
        mul_pow, real_inner_smul_right, real_inner_comm (A.rowBlockGramLin τ e) e,
        ← inner_rowBlockGramLin_self]
      linarith
    have hsum_prob : ∑ τ ∈ hfinD.toFinset, (D τ).toReal = 1 := by
      simpa using (D.integral_toMeasure_eq_sum_of_support_finite hfinD fun _ ↦ (1 : ℝ)).symm
    have hdouble_sum :
        ∑ τ ∈ hfinD.toFinset, (D τ).toReal * (∑ i ∈ τ, ⟪A.rowLp i, e⟫_ℝ ^ 2) =
          ((s : ℝ) / Fintype.card m) * ‖A.toEuclideanLin e‖ ^ 2 := by
      have hrewrite (τ : Finset m) :
          (D τ).toReal * (∑ i ∈ τ, ⟪A.rowLp i, e⟫_ℝ ^ 2) =
            ∑ i : m, (if i ∈ τ then (D τ).toReal else 0) * ⟪A.rowLp i, e⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
          (Finset.sum_subset (Finset.subset_univ τ) fun i _ hi ↦ by simp [hi])
        simp [hi]
      simp_rw [hrewrite]; rw [Finset.sum_comm]
      have hinner_i (i : m) :
          (∑ τ ∈ hfinD.toFinset, (if i ∈ τ then (D τ).toReal else 0) * ⟪A.rowLp i, e⟫_ℝ ^ 2) =
            ((s : ℝ) / Fintype.card m) * ⟪A.rowLp i, e⟫_ℝ ^ 2 := by
        rw [← Finset.sum_mul, sum_toReal_mem_eq_measureReal D hfinD i, hmarg i]
      simp_rw [hinner_i, ← Finset.mul_sum]; congr 1; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [toEuclideanLin_apply_eq_inner_rowLp, Real.norm_eq_abs, sq_abs]
    calc ∑ τ ∈ hfinD.toFinset, (D τ).toReal • ‖A.averagedBlockKaczmarzStep b α τ x - x_star‖ ^ 2
        ≤ ∑ τ ∈ hfinD.toFinset,
            (D τ).toReal * (‖e‖ ^ 2 - β⁻¹ * ∑ i ∈ τ, ⟪A.rowLp i, e⟫_ℝ ^ 2) :=
          Finset.sum_le_sum fun τ hτF ↦
            mul_le_mul_of_nonneg_left (hτ_bound τ hτF) ENNReal.toReal_nonneg
      _ = (∑ τ ∈ hfinD.toFinset, (D τ).toReal) * ‖e‖ ^ 2 -
            β⁻¹ * ∑ τ ∈ hfinD.toFinset, (D τ).toReal * ∑ i ∈ τ, ⟪A.rowLp i, e⟫_ℝ ^ 2 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; congr 1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ‖e‖ ^ 2 - β⁻¹ * (((s : ℝ) / Fintype.card m) * ‖A.toEuclideanLin e‖ ^ 2) := by
          rw [hsum_prob, one_mul, hdouble_sum]
      _ ≤ ‖e‖ ^ 2 - β⁻¹ * (((s : ℝ) / Fintype.card m) * (A.minSingularValue ^ 2 * ‖e‖ ^ 2)) := by
          gcongr; exact A.sq_minSingularValue_mul_norm_sq_le e
      _ = ρ * ‖e‖ ^ 2 := by dsimp [ρ]; field_simp [hm_pos.ne', hβ_pos.ne']
  have hρ_nn : 0 ≤ ρ := by
    by_cases hn : Nonempty n
    · obtain ⟨j₀⟩ := hn; let u : EuclideanSpace ℝ n := EuclideanSpace.single j₀ 1
      exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
        (by simpa [u, add_sub_cancel_left] using hone_step (x_star + u))
    · have : IsEmpty n := not_nonempty_iff.mp hn; simp [ρ]
  rw [averagedBlockKaczmarzIterPMF_def]
  exact PMF.integral_iterBind_le_pow
    (A.support_finite_averagedBlockKaczmarzStepPMF b α D) hρ_nn hone_step x₀ k

/-- Uniform `PMF` over the `m.choose s` subsets of `Fin m` of cardinality `s` (`s ≤ m`). -/
noncomputable def uniformRowFinsetPMF (m s : ℕ) (hs : s ≤ m) : PMF (Finset (Fin m)) :=
  PMF.ofFinset (fun τ ↦ if τ.card = s then (m.choose s : ℝ≥0∞)⁻¹ else 0)
    ((Finset.univ : Finset (Fin m)).powersetCard s)
    (by
      have hcongr : ∑ τ ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          (if τ.card = s then (m.choose s : ℝ≥0∞)⁻¹ else 0) =
          ∑ _τ ∈ (Finset.univ : Finset (Fin m)).powersetCard s, (m.choose s : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun τ hτ ↦ by simp [(Finset.mem_powersetCard.mp hτ).2]
      rw [hcongr]
      simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne')
        (ENNReal.natCast_ne_top _)])
    (fun τ hτ ↦ by
      simp [show τ.card ≠ s from fun hc ↦
        hτ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ τ, hc⟩)])

/-- Definitional expansion of `Matrix.uniformRowFinsetPMF`. -/
theorem uniformRowFinsetPMF_def (m s : ℕ) (hs : s ≤ m) (τ : Finset (Fin m)) :
    uniformRowFinsetPMF m s hs τ = if τ.card = s then (m.choose s : ℝ≥0∞)⁻¹ else 0 := by rfl

/-- Evaluation of `Matrix.uniformRowFinsetPMF` at `τ : Finset (Fin m)`. -/
@[simp, grind =] theorem uniformRowFinsetPMF_apply (m s : ℕ) (hs : s ≤ m) (τ : Finset (Fin m)) :
    uniformRowFinsetPMF m s hs τ = if τ.card = s then (m.choose s : ℝ≥0∞)⁻¹ else 0 := by rfl

/-- Support membership characterization for `Matrix.uniformRowFinsetPMF`. -/
@[grind =] theorem mem_support_uniformRowFinsetPMF_iff {m s : ℕ} (hs : s ≤ m)
    (τ : Finset (Fin m)) : τ ∈ (uniformRowFinsetPMF m s hs).support ↔ τ.card = s := by
  rw [PMF.mem_support_iff, uniformRowFinsetPMF_apply]
  have hne : (m.choose s : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  split_ifs with h <;> simp [h, hne]

/-- `Matrix.uniformRowFinsetPMF` has finite support. -/
theorem support_finite_uniformRowFinsetPMF (m s : ℕ) (hs : s ≤ m) :
    (uniformRowFinsetPMF m s hs).support.Finite :=
  (uniformRowFinsetPMF m s hs).support.toFinite

private lemma card_powersetCard_filter_mem (m s : ℕ) (hs_pos : 1 ≤ s) (i : Fin m) :
    (((Finset.univ : Finset (Fin m)).powersetCard s).filter fun τ ↦ i ∈ τ).card =
      (m - 1).choose (s - 1) := by
  have hbij : (((Finset.univ : Finset (Fin m)).powersetCard s).filter fun τ ↦ i ∈ τ).card =
      (((Finset.univ : Finset (Fin m)).erase i).powersetCard (s - 1)).card := by
    refine Finset.card_bij (fun τ _ ↦ τ.erase i) ?_ ?_ ?_
    · intro τ hτ; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hτ ⊢
      exact ⟨Finset.erase_subset_erase i hτ.1.1, by rw [Finset.card_erase_of_mem hτ.2, hτ.1.2]⟩
    · intro τ₁ hτ₁ τ₂ hτ₂ heq; simp only [Finset.mem_filter] at hτ₁ hτ₂
      rw [← Finset.insert_erase hτ₁.2, heq, Finset.insert_erase hτ₂.2]
    · intro t ht; rw [Finset.mem_powersetCard] at ht
      have hni : i ∉ t := fun hi ↦ (Finset.mem_erase.mp (ht.1 hi)).1 rfl
      refine ⟨insert i t, ?_, Finset.erase_insert hni⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem hni, ht.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- **Exact row-inclusion marginal of `Matrix.uniformRowFinsetPMF`**: for `s ≤ m` and every
`i : Fin m`, `(uniformRowFinsetPMF m s hs).toMeasure.real {τ | i ∈ τ} = (s : ℝ) / m`. -/
theorem measureReal_mem_uniformRowFinsetPMF (m s : ℕ) (hs : s ≤ m) (i : Fin m) :
    (uniformRowFinsetPMF m s hs).toMeasure.real {τ | i ∈ τ} = (s : ℝ) / m := by
  have hfin := support_finite_uniformRowFinsetPMF m s hs
  rw [← sum_toReal_mem_eq_measureReal (uniformRowFinsetPMF m s hs) hfin i]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp only [Nat.cast_zero, zero_div]; refine Finset.sum_eq_zero fun τ hτF ↦ ?_
    rw [Finset.card_eq_zero.mp ((mem_support_uniformRowFinsetPMF_iff hs τ).mp
      (hfin.mem_toFinset.mp hτF))]; simp
  · have htoFin : hfin.toFinset = (Finset.univ : Finset (Fin m)).powersetCard s := by
      ext τ; simp [hfin.mem_toFinset, Finset.mem_powersetCard]
    rw [htoFin]
    have hcongr : ∑ τ ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
        (if i ∈ τ then (uniformRowFinsetPMF m s hs τ).toReal else 0) =
        ∑ τ ∈ ((Finset.univ : Finset (Fin m)).powersetCard s).filter (fun τ ↦ i ∈ τ),
          (m.choose s : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      simp [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hτ).1).2, ENNReal.toReal_inv]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_powersetCard_filter_mem m s hs_pos i]
    have hm1 : 1 ≤ m := by omega
    have hs1 : 1 ≤ s := by omega
    have hbinom : (m : ℝ) * ((m - 1).choose (s - 1) : ℝ) = (m.choose s : ℝ) * (s : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq (m - 1) (s - 1)
      rw [Nat.sub_add_cancel hm1, Nat.sub_add_cancel hs1] at hnat; exact_mod_cast hnat
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch_ne : (m.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
    field_simp [hm_ne, hch_ne]; linarith

/-- **Unconditional uniform-block Necoara convergence corollary** on `Matrix (Fin m) n ℝ` under
`Matrix.uniformRowFinsetPMF m s hs` (`1 ≤ s ≤ m`). -/
theorem expected_sq_error_averagedBlockKaczmarz_uniformRowFinsetPMF_le {m s : ℕ} [Fintype n]
    [DecidableEq n] {A : Matrix (Fin m) n ℝ} (hunit : A.HasUnitNormRows) {b : Fin m → ℝ}
    {x_star : EuclideanSpace ℝ n} {α : ℝ} (hs_pos : 1 ≤ s) (hs : s ≤ m)
    (hb : ∀ i, b i = ⟪A.rowLp i, x_star⟫_ℝ)
    (hα : α = (s : ℝ) / A.blockSketchMaxSingularValueSq (uniformRowFinsetPMF m s hs))
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂
      (A.averagedBlockKaczmarzIterPMF b α (uniformRowFinsetPMF m s hs) x₀ k).toMeasure ≤
      (1 - (s : ℝ) * A.minSingularValue ^ 2 /
        ((m : ℝ) * A.blockSketchMaxSingularValueSq (uniformRowFinsetPMF m s hs))) ^ k *
          ‖x₀ - x_star‖ ^ 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, lt_of_lt_of_le (Nat.zero_lt_of_lt hs_pos) hs⟩⟩
  simpa [Fintype.card_fin] using expected_sq_error_averagedBlockKaczmarzIterPMF_le hunit hs_pos
    (fun τ hτ ↦ (mem_support_uniformRowFinsetPMF_iff hs τ).mp hτ)
    (fun i ↦ by simpa [Fintype.card_fin] using measureReal_mem_uniformRowFinsetPMF m s hs i)
    hb hα x₀ k

end AveragedBlockKaczmarz

/-! ### Marginal-sharpness counterexample on `Matrix (Fin 2) (Fin 2) ℝ` -/

section FinTwoSharpness

private lemma hasUnitNormRows_one_fin_two : (1 : Matrix (Fin 2) (Fin 2) ℝ).HasUnitNormRows := by
  rw [hasUnitNormRows_iff]; intro i
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_rowLp_sq]
  fin_cases i <;> simp [Matrix.one_apply]

private lemma minSingularValue_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue = 1 := by
  let T := (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
  have hT (x : EuclideanSpace ℝ (Fin 2)) : T x = x := by
    apply WithLp.ofLp_injective 2; ext j
    change ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x) j = x j
    rw [toEuclideanLin_apply_eq_inner_rowLp]
    fin_cases j <;> simp [PiLp.inner_apply, Matrix.one_apply]
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨1, by rw [finrank_euclideanSpace]; decide⟩
  have h1 := T.norm_apply_rightSingularBasis idx
  rw [hT, T.rightSingularBasis.norm_eq_one] at h1
  rw [minSingularValue_def, Fintype.card_fin]; exact h1.symm

/-- **Sharpness of uniform row-inclusion marginals in Necoara's theorem**: on
`Matrix (Fin 2) (Fin 2) ℝ` with `A = 1`, `D = PMF.pure {0}`, `s = 1`, `b = 0`, `x_star = 0`, and
`x₀ = WithLp.toLp 2 ![0, 1]`, all other hypotheses of
`Matrix.expected_sq_error_averagedBlockKaczmarzIterPMF_le` hold, yet the `k = 1` expected squared
error equals `1 > 1 / 2`. -/
theorem not_expected_sq_error_averagedBlockKaczmarz_nonuniform_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : PMF (Finset (Fin 2)) := PMF.pure {0}
    let b : Fin 2 → ℝ := 0
    let x_star : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let α : ℝ := (1 : ℝ) / A.blockSketchMaxSingularValueSq D
    A.HasUnitNormRows ∧ (∀ τ ∈ D.support, τ.card = 1) ∧
      (∀ i : Fin 2, b i = ⟪A.rowLp i, x_star⟫_ℝ) ∧
      ∫ x, ‖x - x_star‖ ^ 2 ∂(A.averagedBlockKaczmarzIterPMF b α D x₀ 1).toMeasure = 1 ∧
      ¬ (∫ x, ‖x - x_star‖ ^ 2 ∂(A.averagedBlockKaczmarzIterPMF b α D x₀ 1).toMeasure ≤
          (1 - (1 : ℝ) * A.minSingularValue ^ 2 /
            ((Fintype.card (Fin 2) : ℝ) * A.blockSketchMaxSingularValueSq D)) ^ 1 *
              ‖x₀ - x_star‖ ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : PMF (Finset (Fin 2)) := PMF.pure {0}
  let b : Fin 2 → ℝ := 0
  let x_star : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let α : ℝ := (1 : ℝ) / A.blockSketchMaxSingularValueSq D
  have hunit : A.HasUnitNormRows := hasUnitNormRows_one_fin_two
  have hcard : ∀ τ ∈ D.support, τ.card = 1 := fun τ hτ ↦ by
    have hτ0 : τ = {0} := by simpa [D] using hτ
    simp [hτ0]
  have hβ : A.blockSketchMaxSingularValueSq D = 1 := by
    refine le_antisymm ?_ ?_
    · simpa using blockSketchMaxSingularValueSq_le_card hunit (D := D) (s := 1)
        fun τ hτ ↦ (hcard τ hτ).le
    · exact one_le_blockSketchMaxSingularValueSq hunit fun τ hτ ↦
        Finset.card_pos.mp (by rw [hcard τ hτ]; decide)
  have hx0_sq : ‖x₀ - x_star‖ ^ 2 = 1 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
  have hinner0 : ⟪A.rowLp 0, x₀⟫_ℝ = 0 := by simp [A, x₀, PiLp.inner_apply, Fin.sum_univ_two]
  have hstep_fix : A.averagedBlockKaczmarzStep b α {0} x₀ = x₀ := by
    rw [averagedBlockKaczmarzStep_eq_unitStep hunit, averagedBlockKaczmarzUnitStep_def]
    simp [b, hinner0]
  have hiter1 : A.averagedBlockKaczmarzIterPMF b α D x₀ 1 = PMF.pure x₀ := by
    simp [averagedBlockKaczmarzIterPMF_def, averagedBlockKaczmarzStepPMF_def, D, PMF.pure_map,
      hstep_fix]
  have hint : ∫ x, ‖x - x_star‖ ^ 2 ∂(A.averagedBlockKaczmarzIterPMF b α D x₀ 1).toMeasure = 1 := by
    rw [hiter1, PMF.toMeasure_pure, integral_dirac, hx0_sq]
  refine ⟨hunit, hcard, fun _ ↦ by simp, hint, ?_⟩
  rw [hint, minSingularValue_one_fin_two, hβ, hx0_sq, Fintype.card_fin]; norm_num

end FinTwoSharpness

end Matrix
