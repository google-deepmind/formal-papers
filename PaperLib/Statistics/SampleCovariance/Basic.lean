module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bessel-Corrected Sample Covariance and Diagonal Ridge Regularization

Finite-sample Bessel-corrected empirical covariance matrices on `EuclideanSpace ℝ ι` and
diagonal ridge regularization for positive-semidefinite covariance matrices:

1. **Bessel-corrected sample covariance (`ProbabilityTheory.besselSampleCov`)**:
   for a finite sample `X : κ → EuclideanSpace ℝ ι`, defines
   `((Fintype.card κ : ℝ) - 1)⁻¹ • ∑ i : κ, vecMulVec (X i - m) (X i - m)` where
   `m = TauCeti.finiteMean ℝ X`, yielding `0` when `Fintype.card κ ≤ 1` via totalized inversion.
   Establishes entrywise evaluation, vanishing on empty/singleton or constant samples,
   reindexing invariance, translation invariance, quadratic scaling under scalar multiplication,
   linear transformation congruence under `Matrix.toEuclideanLin`, trace formula, and the exact
   factor `(card κ) / (card κ - 1)` bridge to `TauCeti.sampleSecondMoment` when `2 ≤ card κ`.
2. **Symmetry, Hermitian structure, PSD, and quadratic form**:
   proves `IsSymm`, `IsHermitian`, `PosSemidef`, and the quadratic form identity
   `⟪v, (besselSampleCov X).toEuclideanLin v⟫_ℝ = (card κ - 1)⁻¹ * ∑ i, ⟪v, X i - m⟫_ℝ ^ 2`,
   together with kernel and positive-definiteness characterizations when `2 ≤ card κ`.
3. **Rank bound and small-sample singularity**:
   proves `(besselSampleCov X).rank = 0` for `card κ ≤ 1`, the centered-deviation rank bound
   `(besselSampleCov X).rank ≤ card κ - 1` for `1 ≤ card κ` via the Gram factorization
   `Dᵀ * D` and `TauCeti.sum_sub_finiteMean`, vanishing of trailing sorted eigenvalues, and
   singularity (`det = 0`, `¬ PosDef`) whenever `1 ≤ card ι` and `card κ ≤ card ι`.
4. **Diagonal ridge regularization (`ProbabilityTheory.diagRidgeCov`)**:
   defines `S + ε • 1`, proving symmetry, Hermitian structure, positive semidefiniteness
   (`0 ≤ ε`), strict positive definiteness (`0 < ε`), positive determinant, invertibility,
   stability under nonnegative diagonal additions, exact sorted-eigenvalue shift, and the
   eigenvalue lower bound `ε ≤ eigenvalues₀ k`.
5. **Nontrivial `EuclideanSpace ℝ (Fin 2)` witnesses**:
   exhibits `M = 2` points in `ℝ²` whose unregularized Bessel sample covariance is nonzero yet
   singular (`det = 0`, `¬ PosDef`) and stabilized to `PosDef` with eigenvalues `≥ 10⁻¹²` by
   `diagRidgeCov`, and `M = 3` points in `ℝ²` whose unregularized Bessel sample covariance is
   already `PosDef`.

## Main declarations

* `ProbabilityTheory.besselSampleCov`, `ProbabilityTheory.besselSampleCov_def`,
  `ProbabilityTheory.besselSampleCov_apply`, `ProbabilityTheory.besselSampleCov_of_card_le_one`,
  `ProbabilityTheory.besselSampleCov_const`, `ProbabilityTheory.besselSampleCov_comp_equiv`,
  `ProbabilityTheory.besselSampleCov_add_const`, `ProbabilityTheory.besselSampleCov_sub_const`,
  `ProbabilityTheory.besselSampleCov_smul`,
  `ProbabilityTheory.besselSampleCov_map_toEuclideanLin`,
  `ProbabilityTheory.besselSampleCov_eq_smul_sampleSecondMoment`,
  `ProbabilityTheory.trace_besselSampleCov`.
* `ProbabilityTheory.isSymm_besselSampleCov`, `ProbabilityTheory.isHermitian_besselSampleCov`,
  `ProbabilityTheory.posSemidef_besselSampleCov`,
  `ProbabilityTheory.quadraticForm_besselSampleCov`,
  `ProbabilityTheory.posDef_besselSampleCov_iff`.
* `ProbabilityTheory.rank_besselSampleCov_of_card_le_one`,
  `ProbabilityTheory.rank_besselSampleCov_le`,
  `ProbabilityTheory.det_besselSampleCov_eq_zero_of_card_le`,
  `ProbabilityTheory.not_posDef_besselSampleCov_of_card_le`,
  `ProbabilityTheory.eigenvalues₀_besselSampleCov_eq_zero_of_card_le`.
* `ProbabilityTheory.diagRidgeCov`, `ProbabilityTheory.diagRidgeCov_def`,
  `ProbabilityTheory.diagRidgeCov_apply`, `ProbabilityTheory.diagRidgeCov_zero`,
  `ProbabilityTheory.isSymm_diagRidgeCov`, `ProbabilityTheory.isHermitian_diagRidgeCov`,
  `ProbabilityTheory.posSemidef_diagRidgeCov`, `ProbabilityTheory.posDef_diagRidgeCov`,
  `ProbabilityTheory.det_pos_diagRidgeCov`, `ProbabilityTheory.isUnit_det_diagRidgeCov`,
  `ProbabilityTheory.posDef_diagRidgeCov_add_diagonal`,
  `ProbabilityTheory.eigenvalues₀_diagRidgeCov_eq`,
  `ProbabilityTheory.eigenvalues₀_diagRidgeCov_ge`.
* `ProbabilityTheory.exists_fin2_besselSampleCov_det_zero_diagRidgeCov_posDef`,
  `ProbabilityTheory.exists_fin2_besselSampleCov_posDef`.

## References

* Julian G. Soltes, *QUASAR: An Evolutionary Algorithm to Accelerate High-Dimensional Numerical
  Optimization*, arXiv:2511.13843 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Bessel-Corrected Sample Covariance and Basic Invariances -/

section BesselSampleCov

variable {κ ι : Type*} [Fintype κ]

/-- The **Bessel-corrected empirical sample covariance matrix** of a finite sample
`X : κ → EuclideanSpace ℝ ι`, given by
`((card κ : ℝ) - 1)⁻¹ • ∑ i, vecMulVec (X i - m) (X i - m)` where `m = TauCeti.finiteMean ℝ X`.
When `Fintype.card κ ≤ 1`, totalized inversion and empty sums yield `0`. -/
noncomputable def besselSampleCov (X : κ → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  ((Fintype.card κ : ℝ) - 1)⁻¹ •
    ∑ i : κ,
      Matrix.vecMulVec (fun k ↦ (X i - TauCeti.finiteMean ℝ X) k)
        (fun k ↦ (X i - TauCeti.finiteMean ℝ X) k)

/-- Unfolding lemma for `ProbabilityTheory.besselSampleCov`. -/
theorem besselSampleCov_def (X : κ → EuclideanSpace ℝ ι) :
    besselSampleCov X =
      ((Fintype.card κ : ℝ) - 1)⁻¹ •
        ∑ i : κ,
          Matrix.vecMulVec (fun k ↦ (X i - TauCeti.finiteMean ℝ X) k)
            (fun k ↦ (X i - TauCeti.finiteMean ℝ X) k) :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.besselSampleCov`. -/
@[simp, grind =]
theorem besselSampleCov_apply (X : κ → EuclideanSpace ℝ ι) (j k : ι) :
    besselSampleCov X j k =
      ((Fintype.card κ : ℝ) - 1)⁻¹ *
        ∑ i : κ,
          (X i - TauCeti.finiteMean ℝ X) j * (X i - TauCeti.finiteMean ℝ X) k := by
  simp [besselSampleCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- When the sample size satisfies `Fintype.card κ ≤ 1`, the Bessel-corrected sample covariance
matrix vanishes identically (by empty sum for `card κ = 0` and totalized `0⁻¹ = 0` for
`card κ = 1`). -/
@[simp]
theorem besselSampleCov_of_card_le_one (X : κ → EuclideanSpace ℝ ι)
    (hκ : Fintype.card κ ≤ 1) :
    besselSampleCov X = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hκ with h0 | h1
  · have hEmpty : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
    ext j k
    simp [besselSampleCov_apply]
  · ext j k
    simp [besselSampleCov_apply, h1]

/-- Over a subsingleton sample index type, `ProbabilityTheory.besselSampleCov` is `0`. -/
theorem besselSampleCov_of_subsingleton [Subsingleton κ] (X : κ → EuclideanSpace ℝ ι) :
    besselSampleCov X = 0 :=
  besselSampleCov_of_card_le_one X (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)

private lemma finiteMean_const_vec (c : EuclideanSpace ℝ ι) [Nonempty κ] :
    TauCeti.finiteMean ℝ (fun _ : κ ↦ c) = c := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hcard]

/-- The Bessel-corrected sample covariance of any constant sample is `0`. -/
@[simp]
theorem besselSampleCov_const (c : EuclideanSpace ℝ ι) :
    besselSampleCov (fun _ : κ ↦ c) = 0 := by
  rcases isEmpty_or_nonempty κ with hEmpty | hNe
  · exact besselSampleCov_of_card_le_one _ (by simp [Fintype.card_eq_zero])
  · ext j k
    simp [besselSampleCov_apply, finiteMean_const_vec]

private lemma finiteMean_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (X : κ → EuclideanSpace ℝ ι) :
    TauCeti.finiteMean ℝ (X ∘ e) = TauCeti.finiteMean ℝ X := by
  simp only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_congr e, Function.comp_apply]
  rw [e.sum_comp X]

/-- Reindexing the sample along an equivalence preserves `ProbabilityTheory.besselSampleCov`. -/
@[simp, grind =]
theorem besselSampleCov_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (X : κ → EuclideanSpace ℝ ι) :
    besselSampleCov (X ∘ e) = besselSampleCov X := by
  ext j k
  simp only [besselSampleCov_apply, Fintype.card_congr e, Function.comp_apply,
    finiteMean_comp_equiv]
  congr 1
  exact e.sum_comp fun i ↦
    (X i - TauCeti.finiteMean ℝ X) j * (X i - TauCeti.finiteMean ℝ X) k

/-- Adding a constant vector `c` to every observation leaves `ProbabilityTheory.besselSampleCov`
invariant. -/
theorem besselSampleCov_add_const (X : κ → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) :
    besselSampleCov (fun i ↦ X i + c) = besselSampleCov X := by
  rcases isEmpty_or_nonempty κ with hEmpty | hNe
  · have h0 : Fintype.card κ ≤ 1 := by simp [Fintype.card_eq_zero]
    rw [besselSampleCov_of_card_le_one _ h0, besselSampleCov_of_card_le_one _ h0]
  · have hmean : TauCeti.finiteMean ℝ (fun i ↦ X i + c) = TauCeti.finiteMean ℝ X + c := by
      simpa [sub_neg_eq_add] using TauCeti.finiteMean_sub_const (R := ℝ) X (-c)
    ext j k
    simp only [besselSampleCov_apply, hmean]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : (X i + c) - (TauCeti.finiteMean ℝ X + c) = X i - TauCeti.finiteMean ℝ X := by
      abel
    rw [hdiff]

/-- Subtracting a constant vector `c` from every observation leaves
`ProbabilityTheory.besselSampleCov` invariant. -/
theorem besselSampleCov_sub_const (X : κ → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) :
    besselSampleCov (fun i ↦ X i - c) = besselSampleCov X := by
  simpa [sub_eq_add_neg] using besselSampleCov_add_const X (-c)

private lemma finiteMean_smul_vec (c : ℝ) (X : κ → EuclideanSpace ℝ ι) :
    TauCeti.finiteMean ℝ (fun i ↦ c • X i) = c • TauCeti.finiteMean ℝ X := by
  simp only [TauCeti.finiteMean_eq_inv_smul_sum, ← Finset.smul_sum, smul_comm c]

/-- Scaling every observation by `c : ℝ` scales `ProbabilityTheory.besselSampleCov` by `c ^ 2`. -/
theorem besselSampleCov_smul (c : ℝ) (X : κ → EuclideanSpace ℝ ι) :
    besselSampleCov (fun i ↦ c • X i) = c ^ 2 • besselSampleCov X := by
  ext j k
  simp only [besselSampleCov_apply, finiteMean_smul_vec, Matrix.smul_apply, smul_eq_mul]
  have hterm :
      ∑ i : κ, (c • X i - c • TauCeti.finiteMean ℝ X) j *
          (c • X i - c • TauCeti.finiteMean ℝ X) k =
        c ^ 2 * ∑ i : κ,
          (X i - TauCeti.finiteMean ℝ X) j * (X i - TauCeti.finiteMean ℝ X) k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hterm]
  ring

/-- Negating every observation leaves `ProbabilityTheory.besselSampleCov` invariant. -/
theorem besselSampleCov_neg (X : κ → EuclideanSpace ℝ ι) :
    besselSampleCov (fun i ↦ -X i) = besselSampleCov X := by
  simpa using besselSampleCov_smul (-1 : ℝ) X

/-- For sample sizes `2 ≤ Fintype.card κ`, the Bessel-corrected sample covariance equals
`(card κ) / (card κ - 1)` times the uncentered `TauCeti.sampleSecondMoment` of the centered
sample vectors. -/
theorem besselSampleCov_eq_smul_sampleSecondMoment (X : κ → EuclideanSpace ℝ ι)
    (hκ : 2 ≤ Fintype.card κ) :
    besselSampleCov X =
      ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) •
        TauCeti.sampleSecondMoment fun i k ↦ (X i - TauCeti.finiteMean ℝ X) k := by
  have hcard0 : (Fintype.card κ : ℝ) ≠ 0 := by
    have : Fintype.card κ ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr this
  have hcard1 : (Fintype.card κ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card κ)
    linarith
  ext j k
  simp only [besselSampleCov_apply, Matrix.smul_apply, smul_eq_mul,
    TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum, star_trivial]
  field_simp

/-- Linear transformation covariance law: applying `A.toEuclideanLin` to each observation
conjugates `ProbabilityTheory.besselSampleCov` to `A * besselSampleCov X * Aᵀ`. -/
theorem besselSampleCov_map_toEuclideanLin {ι' : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι' ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    besselSampleCov (fun i ↦ A.toEuclideanLin (X i)) = A * besselSampleCov X * Aᵀ := by
  have hmean :
      TauCeti.finiteMean ℝ (fun i ↦ A.toEuclideanLin (X i)) =
        A.toEuclideanLin (TauCeti.finiteMean ℝ X) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, map_smul, map_sum]
  have hsub (i : κ) :
      A.toEuclideanLin (X i) - TauCeti.finiteMean ℝ (fun r ↦ A.toEuclideanLin (X r)) =
        A.toEuclideanLin (X i - TauCeti.finiteMean ℝ X) := by
    rw [hmean, map_sub]
  have hcoord (y : EuclideanSpace ℝ ι) (j : ι') :
      (A.toEuclideanLin y) j = ∑ a : ι, A j a * y a := by
    simp [toLpLin_apply, mulVec, dotProduct]
  ext j k
  simp only [besselSampleCov_apply]
  simp_rw [hsub, hcoord]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, besselSampleCov_apply]
  calc ((Fintype.card κ : ℝ) - 1)⁻¹ *
          ∑ i : κ,
            (∑ a : ι, A j a * (X i - TauCeti.finiteMean ℝ X) a) *
              (∑ b : ι, A k b * (X i - TauCeti.finiteMean ℝ X) b)
      = ((Fintype.card κ : ℝ) - 1)⁻¹ *
          ∑ i : κ, ∑ b : ι, ∑ a : ι,
            (A j a * ((X i - TauCeti.finiteMean ℝ X) a * (X i - TauCeti.finiteMean ℝ X) b)) *
              A k b := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
    _ = ((Fintype.card κ : ℝ) - 1)⁻¹ *
          ∑ b : ι, ∑ a : ι, ∑ i : κ,
            (A j a * ((X i - TauCeti.finiteMean ℝ X) a * (X i - TauCeti.finiteMean ℝ X) b)) *
              A k b := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = ∑ b : ι, (∑ a : ι,
            A j a * (((Fintype.card κ : ℝ) - 1)⁻¹ *
              ∑ i : κ, (X i - TauCeti.finiteMean ℝ X) a *
                (X i - TauCeti.finiteMean ℝ X) b)) * A k b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring

/-- The trace of `ProbabilityTheory.besselSampleCov` equals `((card κ : ℝ) - 1)⁻¹` times the
sum of squared Euclidean norms of the centered observations. -/
theorem trace_besselSampleCov [Fintype ι] (X : κ → EuclideanSpace ℝ ι) :
    (besselSampleCov X).trace =
      ((Fintype.card κ : ℝ) - 1)⁻¹ * ∑ i : κ, ‖X i - TauCeti.finiteMean ℝ X‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, besselSampleCov_apply, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The trace of `ProbabilityTheory.besselSampleCov` is nonnegative. -/
theorem trace_besselSampleCov_nonneg [Fintype ι] (X : κ → EuclideanSpace ℝ ι) :
    0 ≤ (besselSampleCov X).trace := by
  rw [trace_besselSampleCov]
  rcases le_or_gt (Fintype.card κ) 1 with hκ | hκ
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hκ with h0 | h1
    · have hEmpty : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
      simp
    · simp [h1]
  · have hpos : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
      have : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hκ
      linarith
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end BesselSampleCov

/-! ### 2. Symmetry, Hermitian Structure, PSD, and Quadratic Form -/

section SymmetryAndPSD

variable {κ ι : Type*} [Fintype κ]

/-- The Bessel-corrected sample covariance matrix is symmetric. -/
theorem isSymm_besselSampleCov (X : κ → EuclideanSpace ℝ ι) :
    (besselSampleCov X).IsSymm := by
  refine Matrix.IsSymm.ext fun j k ↦ ?_
  simp only [besselSampleCov_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The Bessel-corrected sample covariance matrix is Hermitian (real symmetric). -/
theorem isHermitian_besselSampleCov (X : κ → EuclideanSpace ℝ ι) :
    (besselSampleCov X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_besselSampleCov X)

/-- The Bessel-corrected sample covariance matrix is positive semidefinite. -/
theorem posSemidef_besselSampleCov [Finite ι] (X : κ → EuclideanSpace ℝ ι) :
    (besselSampleCov X).PosSemidef := by
  rcases le_or_gt (Fintype.card κ) 1 with hκ | hκ
  · rw [besselSampleCov_of_card_le_one X hκ]
    exact Matrix.PosSemidef.zero
  · have hpos : 0 ≤ ((Fintype.card κ : ℝ) - 1)⁻¹ := by
      have : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hκ
      positivity
    rw [besselSampleCov_def]
    refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul hpos
    simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star fun k ↦ (X i - TauCeti.finiteMean ℝ X) k

section QuadraticForm

variable [Fintype ι] [DecidableEq ι]

/-- The determinant of `ProbabilityTheory.besselSampleCov` is nonnegative. -/
theorem det_nonneg_besselSampleCov (X : κ → EuclideanSpace ℝ ι) :
    0 ≤ (besselSampleCov X).det :=
  (posSemidef_besselSampleCov X).det_nonneg

/-- Quadratic form identity for `ProbabilityTheory.besselSampleCov` on `EuclideanSpace ℝ ι`:
`⟪v, (besselSampleCov X).toEuclideanLin v⟫_ℝ` equals `((card κ : ℝ) - 1)⁻¹` times the sum of
squared inner products `⟪v, X i - TauCeti.finiteMean ℝ X⟫_ℝ ^ 2`. -/
theorem quadraticForm_besselSampleCov (X : κ → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    ⟪v, (besselSampleCov X).toEuclideanLin v⟫_ℝ =
      ((Fintype.card κ : ℝ) - 1)⁻¹ *
        ∑ i : κ, ⟪v, X i - TauCeti.finiteMean ℝ X⟫_ℝ ^ 2 := by
  simp only [PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, besselSampleCov_apply,
    RCLike.inner_apply, conj_trivial]
  symm
  calc ((Fintype.card κ : ℝ) - 1)⁻¹ *
          ∑ i : κ, (∑ j : ι, (X i - TauCeti.finiteMean ℝ X) j * v j) ^ 2
      = ((Fintype.card κ : ℝ) - 1)⁻¹ *
          ∑ i : κ, ∑ j : ι, ∑ k : ι,
            ((X i - TauCeti.finiteMean ℝ X) j * (X i - TauCeti.finiteMean ℝ X) k * v k) *
              v j := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = ((Fintype.card κ : ℝ) - 1)⁻¹ *
          ∑ j : ι, ∑ k : ι, ∑ i : κ,
            ((X i - TauCeti.finiteMean ℝ X) j * (X i - TauCeti.finiteMean ℝ X) k * v k) *
              v j := by
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j : ι, (∑ k : ι,
            (((Fintype.card κ : ℝ) - 1)⁻¹ *
              ∑ i : κ, (X i - TauCeti.finiteMean ℝ X) j *
                (X i - TauCeti.finiteMean ℝ X) k) * v k) * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring

/-- When `2 ≤ Fintype.card κ`, the directional quadratic form of `besselSampleCov X` vanishes
at `v` if and only if `v` is orthogonal to every centered observation
`X i - TauCeti.finiteMean ℝ X`. -/
theorem quadraticForm_besselSampleCov_eq_zero_iff (X : κ → EuclideanSpace ℝ ι)
    (hκ : 2 ≤ Fintype.card κ) (v : EuclideanSpace ℝ ι) :
    ⟪v, (besselSampleCov X).toEuclideanLin v⟫_ℝ = 0 ↔
      ∀ i : κ, ⟪v, X i - TauCeti.finiteMean ℝ X⟫_ℝ = 0 := by
  have hinv : ((Fintype.card κ : ℝ) - 1)⁻¹ ≠ 0 := by
    have : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card κ)
    exact inv_ne_zero (by linarith)
  rw [quadraticForm_besselSampleCov, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [Finset.mem_univ]

end QuadraticForm

section KernelAndPosDef

variable [Fintype ι]

/-- When `2 ≤ Fintype.card κ`, a vector `v` lies in the kernel of `besselSampleCov X` if and only
if `v` is orthogonal to every centered observation. -/
theorem besselSampleCov_mulVec_eq_zero_iff (X : κ → EuclideanSpace ℝ ι)
    (hκ : 2 ≤ Fintype.card κ) (v : EuclideanSpace ℝ ι) :
    (besselSampleCov X) *ᵥ v.ofLp = 0 ↔
      ∀ i : κ, ⟪v, X i - TauCeti.finiteMean ℝ X⟫_ℝ = 0 := by
  classical
  have hpsd := posSemidef_besselSampleCov X
  rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial,
    ← quadraticForm_besselSampleCov_eq_zero_iff X hκ]
  have hinner : v.ofLp ⬝ᵥ (besselSampleCov X) *ᵥ v.ofLp =
      ⟪v, (besselSampleCov X).toEuclideanLin v⟫_ℝ := by
    simp [PiLp.inner_apply, toLpLin_apply, dotProduct, mulVec, mul_comm]
  rw [hinner]

/-- Geometric characterization of positive definiteness: when `2 ≤ Fintype.card κ`,
`(besselSampleCov X).PosDef` holds if and only if no nonzero vector is orthogonal to all centered
observations (i.e., the centered observations span `EuclideanSpace ℝ ι`). -/
theorem posDef_besselSampleCov_iff (X : κ → EuclideanSpace ℝ ι) (hκ : 2 ≤ Fintype.card κ) :
    (besselSampleCov X).PosDef ↔
      ∀ v : EuclideanSpace ℝ ι, (∀ i : κ, ⟪v, X i - TauCeti.finiteMean ℝ X⟫_ℝ = 0) → v = 0 := by
  classical
  have hpsd := posSemidef_besselSampleCov X
  rw [hpsd.posDef_iff_mulVec_injective]
  constructor
  · intro hinj v hv
    have hmul : (besselSampleCov X) *ᵥ v.ofLp = (besselSampleCov X) *ᵥ 0 := by
      rw [mulVec_zero]
      exact (besselSampleCov_mulVec_eq_zero_iff X hκ v).mpr hv
    exact (WithLp.equiv 2 (ι → ℝ)).injective (hinj hmul)
  · intro h u v huv
    have hsub : (besselSampleCov X) *ᵥ (u - v) = 0 := by
      rw [mulVec_sub, huv, sub_self]
    have h0 := h (WithLp.toLp 2 (u - v)) ((besselSampleCov_mulVec_eq_zero_iff X hκ _).mp hsub)
    exact sub_eq_zero.mp (congrArg WithLp.ofLp h0)

end KernelAndPosDef

end SymmetryAndPSD

/-! ### 3. Rank Bound and Small-Sample Singularity -/

section RankAndSingularity

variable {κ ι : Type*} [Fintype κ]

/-- When `Fintype.card κ ≤ 1`, the Bessel-corrected sample covariance matrix has rank `0`. -/
theorem rank_besselSampleCov_of_card_le_one (X : κ → EuclideanSpace ℝ ι)
    (hκ : Fintype.card κ ≤ 1) :
    (besselSampleCov X).rank = 0 := by
  rw [besselSampleCov_of_card_le_one X hκ, Matrix.rank_zero]

/-- **Centered-sample rank bound**: for any nonempty finite sample (`1 ≤ Fintype.card κ`), the
rank of `ProbabilityTheory.besselSampleCov` is at most `Fintype.card κ - 1`. -/
theorem rank_besselSampleCov_le [Finite ι] (X : κ → EuclideanSpace ℝ ι) (hκ : 1 ≤ Fintype.card κ) :
    (besselSampleCov X).rank ≤ Fintype.card κ - 1 := by
  have := Fintype.ofFinite ι
  rcases eq_or_lt_of_le hκ with h1 | hgt
  · rw [← h1, rank_besselSampleCov_of_card_le_one X (by omega)]
  · let D : Matrix κ ι ℝ := Matrix.of fun i k ↦ (X i - TauCeti.finiteMean ℝ X) k
    have hfac : besselSampleCov X = ((Fintype.card κ : ℝ) - 1)⁻¹ • (Dᵀ * D) := by
      ext j k
      simp only [besselSampleCov_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, D, Matrix.of_apply]
    have hinv_ne : ((Fintype.card κ : ℝ) - 1)⁻¹ ≠ 0 := by
      have hgtR : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hgt
      exact inv_ne_zero (by linarith)
    have hrank_eq : (besselSampleCov X).rank = Dᵀ.rank := by
      rw [hfac, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hinv_ne),
        Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
    have hle : Dᵀ.rank ≤ Fintype.card κ := Matrix.rank_le_card_width Dᵀ
    have hker : Dᵀ.mulVec (fun _ ↦ (1 : ℝ)) = 0 := by
      ext k
      have hsum : ∑ i : κ, (X i - TauCeti.finiteMean ℝ X) k = 0 := by
        have hvec := TauCeti.sum_sub_finiteMean (R := ℝ) X
        simpa [PiLp.zero_apply] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) hvec
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, mul_one] using hsum
    have hne : Dᵀ.rank ≠ Fintype.card κ := by
      rw [ne_eq, Matrix.rank_eq_card_iff_mulVec_injective]
      intro hinj
      have hzero : (fun _ : κ ↦ (1 : ℝ)) = 0 := hinj (by simpa [Matrix.mulVec_zero] using hker)
      obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hκ
      exact one_ne_zero (congrFun hzero i₀)
    omega

/-- **Small-sample singularity**: whenever the ambient dimension is at least `1` and the sample
size satisfies `Fintype.card κ ≤ Fintype.card ι`, `besselSampleCov X` has rank strictly less
than `Fintype.card ι` and therefore vanishing determinant. -/
theorem det_besselSampleCov_eq_zero_of_card_le [Fintype ι] [DecidableEq ι]
    (X : κ → EuclideanSpace ℝ ι)
    (hι : 1 ≤ Fintype.card ι) (hκ : Fintype.card κ ≤ Fintype.card ι) :
    (besselSampleCov X).det = 0 := by
  have hrank_lt : (besselSampleCov X).rank < Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
    · rw [rank_besselSampleCov_of_card_le_one X (by omega)]
      exact hι
    · exact (rank_besselSampleCov_le X hpos).trans_lt (by omega)
  by_contra hdet
  have hfull : (besselSampleCov X).rank = Fintype.card ι := Matrix.rank_of_det_ne_zero hdet
  omega

/-- Whenever `1 ≤ Fintype.card ι` and `Fintype.card κ ≤ Fintype.card ι`, the Bessel-corrected
sample covariance matrix is never positive definite. -/
theorem not_posDef_besselSampleCov_of_card_le [Fintype ι] (X : κ → EuclideanSpace ℝ ι)
    (hι : 1 ≤ Fintype.card ι) (hκ : Fintype.card κ ≤ Fintype.card ι) :
    ¬ (besselSampleCov X).PosDef := by
  classical
  exact fun hpd ↦ hpd.det_pos.ne' (det_besselSampleCov_eq_zero_of_card_le X hι hκ)

/-- When `1 ≤ Fintype.card κ`, all sorted eigenvalues of `besselSampleCov X` from index
`Fintype.card κ - 1` onward vanish. -/
theorem eigenvalues₀_besselSampleCov_eq_zero_of_card_le [Fintype ι] [DecidableEq ι]
    (X : κ → EuclideanSpace ℝ ι) (hκ : 1 ≤ Fintype.card κ) (i : Fin (Fintype.card ι))
    (hi : Fintype.card κ - 1 ≤ (i : ℕ)) :
    (isHermitian_besselSampleCov X).eigenvalues₀ i = 0 :=
  (posSemidef_besselSampleCov X).eigenvalues₀_eq_zero_of_rank_le
    (rank_besselSampleCov_le X hκ) i hi

end RankAndSingularity

/-! ### 4. Diagonal Ridge Regularization -/

section DiagRidgeCov

section DefsAndBasic

variable {ι : Type*} [DecidableEq ι]

/-- **Diagonal ridge regularization** of a square matrix `S : Matrix ι ι ℝ` with ridge parameter
`ε : ℝ`, defined as `S + ε • 1`. -/
def diagRidgeCov (ε : ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  S + ε • (1 : Matrix ι ι ℝ)

/-- Unfolding lemma for `ProbabilityTheory.diagRidgeCov`. -/
theorem diagRidgeCov_def (ε : ℝ) (S : Matrix ι ι ℝ) :
    diagRidgeCov ε S = S + ε • (1 : Matrix ι ι ℝ) :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.diagRidgeCov`. -/
@[simp, grind =]
theorem diagRidgeCov_apply (ε : ℝ) (S : Matrix ι ι ℝ) (i j : ι) :
    diagRidgeCov ε S i j = S i j + if i = j then ε else 0 := by
  simp [diagRidgeCov_def, Matrix.one_apply, mul_ite]

/-- Diagonal entries of `ProbabilityTheory.diagRidgeCov`. -/
theorem diagRidgeCov_apply_same (ε : ℝ) (S : Matrix ι ι ℝ) (i : ι) :
    diagRidgeCov ε S i i = S i i + ε := by
  simp

/-- Off-diagonal entries of `ProbabilityTheory.diagRidgeCov` agree with those of `S`. -/
theorem diagRidgeCov_apply_of_ne (ε : ℝ) (S : Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) :
    diagRidgeCov ε S i j = S i j := by
  simp [h]

/-- Zero ridge regularization returns `S`. -/
@[simp, grind =]
theorem diagRidgeCov_zero (S : Matrix ι ι ℝ) : diagRidgeCov 0 S = S := by
  simp [diagRidgeCov_def]

/-- Sequential diagonal ridge shifts add. -/
theorem diagRidgeCov_add_ridge (ε₁ ε₂ : ℝ) (S : Matrix ι ι ℝ) :
    diagRidgeCov ε₁ (diagRidgeCov ε₂ S) = diagRidgeCov (ε₁ + ε₂) S := by
  rw [diagRidgeCov_def, diagRidgeCov_def, diagRidgeCov_def, add_assoc, ← add_smul,
    add_comm ε₂ ε₁]

/-- Diagonal ridge regularization preserves symmetry. -/
theorem isSymm_diagRidgeCov {S : Matrix ι ι ℝ} (ε : ℝ) (hS : S.IsSymm) :
    (diagRidgeCov ε S).IsSymm := by
  rw [diagRidgeCov_def]
  exact hS.add (Matrix.isSymm_one.smul ε)

/-- Diagonal ridge regularization preserves Hermitian structure (real symmetry). -/
theorem isHermitian_diagRidgeCov {S : Matrix ι ι ℝ} (ε : ℝ) (hS : S.IsHermitian) :
    (diagRidgeCov ε S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_diagRidgeCov ε hS.isSymm)

/-- Nonnegative diagonal ridge regularization preserves positive semidefiniteness. -/
theorem posSemidef_diagRidgeCov {S : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hS : S.PosSemidef) :
    (diagRidgeCov ε S).PosSemidef := by
  rw [diagRidgeCov_def]
  exact hS.add (Matrix.PosSemidef.one.smul hε)

/-- Strictly positive diagonal ridge regularization turns any positive-semidefinite matrix into
a strictly positive-definite matrix. -/
theorem posDef_diagRidgeCov {S : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 < ε) (hS : S.PosSemidef) :
    (diagRidgeCov ε S).PosDef := by
  rw [diagRidgeCov_def]
  exact Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul hε)

/-- Adding a nonnegative diagonal matrix after strictly positive ridge regularization preserves
strict positive definiteness. -/
theorem posDef_diagRidgeCov_add_diagonal {S : Matrix ι ι ℝ} {ε : ℝ} {d : ι → ℝ}
    (hε : 0 < ε) (hS : S.PosSemidef) (hd : ∀ i, 0 ≤ d i) :
    (diagRidgeCov ε S + Matrix.diagonal d).PosDef :=
  (posDef_diagRidgeCov hε hS).add_posSemidef (Matrix.PosSemidef.diagonal hd)

/-- Ridge regularization of `besselSampleCov X` with `0 < ε` is strictly positive definite. -/
theorem posDef_diagRidgeCov_besselSampleCov {κ : Type*} [Fintype κ] [Finite ι]
    (X : κ → EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) :
    (diagRidgeCov ε (besselSampleCov X)).PosDef :=
  posDef_diagRidgeCov hε (posSemidef_besselSampleCov X)

private lemma isHermitian_smul_one (ε : ℝ) : (ε • (1 : Matrix ι ι ℝ)).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul ε)

end DefsAndBasic

section SpectralAndDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strictly positive diagonal ridge regularization of a positive-semidefinite matrix has
strictly positive determinant. -/
theorem det_pos_diagRidgeCov {S : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 < ε) (hS : S.PosSemidef) :
    0 < (diagRidgeCov ε S).det :=
  (posDef_diagRidgeCov hε hS).det_pos

/-- Strictly positive diagonal ridge regularization of a positive-semidefinite matrix has
invertible determinant. -/
theorem isUnit_det_diagRidgeCov {S : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 < ε) (hS : S.PosSemidef) :
    IsUnit (diagRidgeCov ε S).det :=
  isUnit_iff_ne_zero.mpr (det_pos_diagRidgeCov hε hS).ne'

/-- Strictly positive diagonal ridge regularization of a positive-semidefinite matrix is
invertible (`IsUnit`). -/
theorem isUnit_diagRidgeCov {S : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 < ε) (hS : S.PosSemidef) :
    IsUnit (diagRidgeCov ε S) :=
  (posDef_diagRidgeCov hε hS).isUnit

/-- Trace of `diagRidgeCov ε S` equals `S.trace + Fintype.card ι * ε`. -/
theorem trace_diagRidgeCov (ε : ℝ) (S : Matrix ι ι ℝ) :
    (diagRidgeCov ε S).trace = S.trace + (Fintype.card ι : ℝ) * ε := by
  simp [Matrix.trace, Matrix.diag, Finset.sum_add_distrib]

/-- Quadratic form of `diagRidgeCov ε S` on `EuclideanSpace ℝ ι`. -/
theorem quadraticForm_diagRidgeCov (ε : ℝ) (S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, (diagRidgeCov ε S).toEuclideanLin v⟫_ℝ =
      ⟪v, S.toEuclideanLin v⟫_ℝ + ε * ‖v‖ ^ 2 := by
  have h1 : ⟪v, (1 : Matrix ι ι ℝ).toEuclideanLin v⟫_ℝ = ‖v‖ ^ 2 := by
    simp [sq]
  rw [diagRidgeCov_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, h1]

private lemma eigenvalues₀_smul_one (ε : ℝ) (j : Fin (Fintype.card ι)) :
    (isHermitian_smul_one (ι := ι) ε).eigenvalues₀ j = ε := by
  let E : Matrix ι ι ℝ := ε • (1 : Matrix ι ι ℝ)
  let hE : E.IsHermitian := isHermitian_smul_one ε
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hE j, hE.eigenvalues_eq, dotProduct_comm]
  have hmul :
      E *ᵥ ⇑(hE.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) j)) =
        ε • ⇑(hE.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) j)) := by
    simp [E, Matrix.smul_mulVec]
  rw [hmul, smul_dotProduct, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, RCLike.smul_re,
    hE.eigenvectorBasis.orthonormal.1
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) j)]
  simp

/-- **Exact eigenvalue shift under diagonal ridge regularization**: adding `ε • 1` to any
Hermitian matrix `S` shifts every sorted eigenvalue `eigenvalues₀ k` by `ε`. -/
theorem eigenvalues₀_diagRidgeCov_eq {S : Matrix ι ι ℝ} (ε : ℝ) (hS : S.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    (isHermitian_diagRidgeCov ε hS).eigenvalues₀ k = hS.eigenvalues₀ k + ε := by
  let hE : (ε • (1 : Matrix ι ι ℝ)).IsHermitian := isHermitian_smul_one ε
  have hpos : 0 < Fintype.card ι := Nat.lt_of_le_of_lt (Nat.zero_le k) k.isLt
  have hlo :
      hS.eigenvalues₀ k + hE.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt hpos zero_lt_one⟩ ≤
        (hS.add hE).eigenvalues₀ k :=
    hS.le_eigenvalues₀_add hE (i := k)
      (j := ⟨Fintype.card ι - 1, Nat.sub_lt hpos zero_lt_one⟩) (k := k) (by dsimp; omega)
  have hhi : (hS.add hE).eigenvalues₀ k ≤
      hS.eigenvalues₀ k + hE.eigenvalues₀ ⟨0, hpos⟩ :=
    hS.eigenvalues₀_add_le hE (i := k) (j := ⟨0, hpos⟩) (k := k) (by dsimp; omega)
  rw [eigenvalues₀_smul_one] at hlo hhi
  exact le_antisymm hhi hlo

/-- **Spectral lower bound for diagonal ridge regularization**: whenever `S` is positive
semidefinite, every sorted eigenvalue of `diagRidgeCov ε S` is at least `ε` for every `ε : ℝ`. -/
theorem eigenvalues₀_diagRidgeCov_ge {S : Matrix ι ι ℝ} (ε : ℝ) (hS : S.PosSemidef)
    (k : Fin (Fintype.card ι)) :
    ε ≤ (isHermitian_diagRidgeCov ε hS.isHermitian).eigenvalues₀ k := by
  have hnonneg : 0 ≤ hS.isHermitian.eigenvalues₀ k := hS.eigenvalues₀_nonneg k
  have hadd := eigenvalues₀_diagRidgeCov_eq ε hS.isHermitian k
  linarith

/-- Ridge regularization of `besselSampleCov X` with `0 < ε` has positive determinant. -/
theorem det_pos_diagRidgeCov_besselSampleCov {κ : Type*} [Fintype κ]
    (X : κ → EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) :
    0 < (diagRidgeCov ε (besselSampleCov X)).det :=
  det_pos_diagRidgeCov hε (posSemidef_besselSampleCov X)

/-- Every sorted eigenvalue of `diagRidgeCov ε (besselSampleCov X)` is at least `ε`. -/
theorem eigenvalues₀_diagRidgeCov_besselSampleCov_ge {κ : Type*} [Fintype κ]
    (X : κ → EuclideanSpace ℝ ι) (ε : ℝ) (k : Fin (Fintype.card ι)) :
    ε ≤ (isHermitian_diagRidgeCov ε (isHermitian_besselSampleCov X)).eigenvalues₀ k :=
  eigenvalues₀_diagRidgeCov_ge ε (posSemidef_besselSampleCov X) k

end SpectralAndDet

end DiagRidgeCov

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

/-- Concrete two-dimensional small-sample singularity and ridge-stabilization witness:
there exist `M = 2` distinct vectors in `EuclideanSpace ℝ (Fin 2)` whose unregularized
Bessel-corrected sample covariance is nonzero yet singular (`det = 0`, `¬ PosDef`), while adding
diagonal ridge regularization with `ε = 10⁻¹²` yields a strictly positive-definite matrix with
strictly positive determinant and all sorted eigenvalues at least `10⁻¹²`. -/
theorem exists_fin2_besselSampleCov_det_zero_diagRidgeCov_posDef :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
        X 0 ≠ X 1 ∧
        besselSampleCov X ≠ 0 ∧
        (besselSampleCov X).det = 0 ∧
        ¬ (besselSampleCov X).PosDef ∧
        (diagRidgeCov ((10 : ℝ) ^ (-12 : ℤ)) (besselSampleCov X)).PosDef ∧
        0 < (diagRidgeCov ((10 : ℝ) ^ (-12 : ℤ)) (besselSampleCov X)).det ∧
        ∀ k : Fin (Fintype.card (Fin 2)),
          (10 : ℝ) ^ (-12 : ℤ) ≤
            (isHermitian_diagRidgeCov ((10 : ℝ) ^ (-12 : ℤ))
              (isHermitian_besselSampleCov X)).eigenvalues₀ k := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, !₂[1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then !₂[1, 0] else !₂[-1, 0]
  have hne : X 0 ≠ X 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [X] at h0
  have hmean : TauCeti.finiteMean ℝ X = 0 := by
    ext j
    fin_cases j <;> simp [TauCeti.finiteMean_eq_inv_smul_sum, Fin.sum_univ_two, X]
  have hcov00 : besselSampleCov X 0 0 = 2 := by
    simp [besselSampleCov_apply, hmean, Fin.sum_univ_two, X]
    norm_num
  have hcov_ne : besselSampleCov X ≠ 0 := by
    intro h0
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [hcov00, Matrix.zero_apply] at hentry
    norm_num at hentry
  have hdet0 : (besselSampleCov X).det = 0 :=
    det_besselSampleCov_eq_zero_of_card_le X (by simp) (by simp)
  have hnot_pd : ¬ (besselSampleCov X).PosDef :=
    not_posDef_besselSampleCov_of_card_le X (by simp) (by simp)
  have hε : (0 : ℝ) < (10 : ℝ) ^ (-12 : ℤ) := by positivity
  refine ⟨hnt, X, hne, hcov_ne, hdet0, hnot_pd,
    posDef_diagRidgeCov_besselSampleCov X hε,
    det_pos_diagRidgeCov_besselSampleCov X hε,
    eigenvalues₀_diagRidgeCov_besselSampleCov_ge X _⟩

/-- Concrete two-dimensional nonsingular witness: there exist `M = 3` points in
`EuclideanSpace ℝ (Fin 2)` whose unregularized Bessel-corrected sample covariance is already
strictly positive definite with positive determinant. -/
theorem exists_fin2_besselSampleCov_posDef :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
        (besselSampleCov X).PosDef ∧ 0 < (besselSampleCov X).det := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, !₂[1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let X : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[1, 1], !₂[-1, 1], !₂[0, -2]]
  have hmean : TauCeti.finiteMean ℝ X = 0 := by
    ext j
    fin_cases j <;> simp [TauCeti.finiteMean_eq_inv_smul_sum, Fin.sum_univ_three, X]
    norm_num
  have hcov : besselSampleCov X = Matrix.diagonal ![1, 3] := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [besselSampleCov_apply, hmean, Fin.sum_univ_three, X]
    all_goals norm_num
  have hpd : (besselSampleCov X).PosDef := by
    rw [hcov]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  exact ⟨hnt, X, hpd, hpd.det_pos⟩

end Witnesses

end ProbabilityTheory
