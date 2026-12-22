module

public import PaperLib.Probability.RandomMatrix.ComplexWishartChart
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Complex Householder--Stereographic Chart on the Hermitian Positive-Definite Cone

In Lean with standard axioms, this module constructs the complex Householder--stereographic chart
`(0, ∞) × (Fin m → ℂ) × Herm m → Herm (m + 1)` on the Hermitian positive-definite cone and proves
that it is injective and covers almost every positive-definite Hermitian matrix relative to
`hermitianLebesgue (m + 1)` (outside the zero locus of a nonzero multivariate polynomial).

## Main declarations

* `ProbabilityTheory.hermitianCongruenceLinearMap`,
  `ProbabilityTheory.det_hermitianCongruence_unitary`: unitary congruence on Hermitian matrices
  has unit real determinant.
* `ProbabilityTheory.cHouseRefl`, `ProbabilityTheory.cHouseUnit`,
  `ProbabilityTheory.diagBlockHerm`, `ProbabilityTheory.hermSplitEquiv`: complex Householder
  reflection and Hermitian block-splitting equivalence.
* `ProbabilityTheory.cHouseChart`, `ProbabilityTheory.cHouseDomain`: the complex
  Householder--stereographic chart and its open domain.
* `ProbabilityTheory.injOn_cHouseChart`,
  `ProbabilityTheory.hermitianLebesgue_posDef_diff_cHouseImage_eq_zero`: injectivity and
  full-measure coverage of the positive-definite Hermitian cone.

## References

* Anna Yesypenko, *Quasi-Optimal Randomized Recovery of $\mathcal{H}^2$ Matrices*,
  arXiv:2610.04574 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private abbrev Herm (n : ℕ) := selfAdjoint.submodule ℝ (CMat n)

/-! ### 1. Unitary congruence determinant and complex Householder reflection -/

/-- Unitary congruence linear map `A ↦ U * A * Uᴴ` on `n × n` Hermitian matrices. -/
def hermitianCongruenceLinearMap {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) →ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  { toFun := fun A ↦ ⟨U * (A : CMat n) * Uᴴ,
      Matrix.isHermitian_mul_mul_conjTranspose U (isHermitian_coe_herm A)⟩
    map_add' := fun _ _ ↦ Subtype.ext <| by simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun _ _ ↦ Subtype.ext <| by simp }

@[simp, grind =]
theorem coe_hermitianCongruenceLinearMap_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    (hermitianCongruenceLinearMap U A : Matrix (Fin n) (Fin n) ℂ) =
      U * (A : Matrix (Fin n) (Fin n) ℂ) * Uᴴ := by
  rfl

theorem det_hermitianCongruence_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U * Uᴴ = 1) :
    |LinearMap.det (hermitianCongruenceLinearMap U)| = 1 := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hcomp : (hermitianCongruenceLinearMap U).comp (hermitianCongruenceLinearMap Uᴴ) =
      LinearMap.id := LinearMap.ext fun A ↦ Subtype.ext <| by
    change U * (Uᴴ * (A : CMat n) * (Uᴴ)ᴴ) * Uᴴ = (A : CMat n)
    rw [Matrix.conjTranspose_conjTranspose]
    calc U * (Uᴴ * (A : CMat n) * U) * Uᴴ
        = (U * Uᴴ) * ((A : CMat n) * (U * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = (A : CMat n) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hcomp' : (hermitianCongruenceLinearMap Uᴴ).comp (hermitianCongruenceLinearMap U) =
      LinearMap.id := LinearMap.ext fun A ↦ Subtype.ext <| by
    change Uᴴ * (U * (A : CMat n) * Uᴴ) * (Uᴴ)ᴴ = (A : CMat n)
    rw [Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * (U * (A : CMat n) * Uᴴ) * U
        = (Uᴴ * U) * ((A : CMat n) * (Uᴴ * U)) := by simp only [Matrix.mul_assoc]
      _ = (A : CMat n) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
  let e : Herm n ≃L[ℝ] Herm n := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofLinearMap (hermitianCongruenceLinearMap U) (hermitianCongruenceLinearMap Uᴴ)
      hcomp hcomp')
  let μ := hermitianLebesgue n
  have hne : LinearMap.det (e : Herm n →ₗ[ℝ] Herm n) ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
  have hhaar : μ.map e = ENNReal.ofReal |(LinearMap.det (e : Herm n →ₗ[ℝ] Herm n))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hne
  have hiso : Isometry e := Isometry.of_dist_eq fun A B ↦ by
    let _ : NormedAddCommGroup (CMat n) := Matrix.frobeniusNormedAddCommGroup
    change dist (U * (A : CMat n) * Uᴴ) (U * (B : CMat n) * Uᴴ) = dist (A : CMat n) (B : CMat n)
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hsq : ‖U * ((A : CMat n) - (B : CMat n)) * Uᴴ‖ ^ 2 =
        ‖(A : CMat n) - (B : CMat n)‖ ^ 2 := by
      have hc := Matrix.frobenius_norm_sq_conj_unitary Uᴴ ((A : CMat n) - (B : CMat n))
        (Matrix.mem_unitaryGroup_iff.mpr (by simpa [star_eq_conjTranspose] using hU'))
      simpa [Matrix.conjTranspose_conjTranspose] using hc
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hball_pre : e ⁻¹' Metric.ball (0 : Herm n) 1 = Metric.ball (0 : Herm n) 1 := by
    ext A; change dist (e A) 0 < 1 ↔ dist A 0 < 1
    conv_lhs => rw [← map_zero e, hiso.dist_eq]
  have hpos : μ (Metric.ball (0 : Herm n) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
  have htop : μ (Metric.ball (0 : Herm n) 1) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (ProperSpace.isCompact_closedBall (0 : Herm n) 1).measure_lt_top).ne
  have heval := congrArg (fun ν : Measure (Herm n) ↦ ν (Metric.ball 0 1)) hhaar
  rw [Measure.map_apply e.continuous.measurable Metric.isOpen_ball.measurableSet, hball_pre,
    smul_apply, smul_eq_mul] at heval
  have hm : 1 * μ (Metric.ball 0 1) =
      ENNReal.ofReal |(LinearMap.det (e : Herm n →ₗ[ℝ] Herm n))⁻¹| * μ (Metric.ball 0 1) := by
    rw [one_mul]; exact heval
  have h1 := ((ENNReal.mul_left_inj hpos htop).mp hm).symm
  have habs_inv : |(LinearMap.det (e : Herm n →ₗ[ℝ] Herm n))⁻¹| = 1 := by
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using congrArg ENNReal.toReal h1
  rw [abs_inv] at habs_inv
  exact inv_eq_one.mp habs_inv

/-- Unit eigenvector direction associated to a stereographic vector `y : Fin m → ℂ`. -/
def cHouseUnit {m : ℕ} (y : Fin m → ℂ) : Fin (m + 1) → ℂ :=
  let r := Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j))
  Fin.cons ((r : ℂ)⁻¹) (fun j ↦ y j / (r : ℂ))

private lemma cHouseR_pos {m : ℕ} (y : Fin m → ℂ) :
    0 < Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) :=
  Real.sqrt_pos.mpr <| by
    have : 0 ≤ ∑ j : Fin m, Complex.normSq (y j) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    linarith

private lemma cHouseUnit_dotProduct_self {m : ℕ} (y : Fin m → ℂ) :
    star (cHouseUnit y) ⬝ᵥ cHouseUnit y = 1 := by
  have h1s : 0 < 1 + ∑ j : Fin m, Complex.normSq (y j) := by
    have : 0 ≤ ∑ j : Fin m, Complex.normSq (y j) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    linarith
  set r := Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j))
  have hr : 0 < r := Real.sqrt_pos.mpr h1s
  have hr2 : r ^ 2 = 1 + ∑ j : Fin m, Complex.normSq (y j) := Real.sq_sqrt h1s.le
  simp only [cHouseUnit, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.star_apply]
  have h0 : star ((r : ℂ)⁻¹) * (r : ℂ)⁻¹ = ((1 / r ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hs : ∑ j : Fin m, star (y j / (r : ℂ)) * (y j / (r : ℂ)) =
      (((∑ j : Fin m, Complex.normSq (y j)) / r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, mul_comm _ (y j),
      Complex.mul_conj, sq]
  rw [h0, hs, ← Complex.ofReal_add, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr.ne'),
    Complex.ofReal_one]

/-- Hermitian unitary complex Householder reflection sending `e₀` to `-cHouseUnit y`. -/
def cHouseRefl {m : ℕ} (y : Fin m → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  let r := Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j))
  Matrix.of fun i j ↦ Fin.cases (Fin.cases (-(r : ℂ)⁻¹) (fun l ↦ -(star (y l) / (r : ℂ))) j)
    (fun k ↦ Fin.cases (-(y k / (r : ℂ)))
      (fun l ↦ (if k = l then (1 : ℂ) else 0) - y k * star (y l) / ((r * (r + 1) : ℝ) : ℂ)) j) i

@[simp, grind =]
theorem cHouseRefl_zero_zero {m : ℕ} (y : Fin m → ℂ) :
    cHouseRefl y 0 0 = -((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) : ℂ))⁻¹ := by
  rfl

@[simp, grind =]
theorem cHouseRefl_zero_succ {m : ℕ} (y : Fin m → ℂ) (l : Fin m) :
    cHouseRefl y 0 l.succ =
      -(star (y l) / (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) : ℂ)) := by
  rfl

@[simp, grind =]
theorem cHouseRefl_succ_zero {m : ℕ} (y : Fin m → ℂ) (k : Fin m) :
    cHouseRefl y k.succ 0 =
      -(y k / (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) : ℂ)) := by
  rfl

@[simp, grind =]
theorem cHouseRefl_succ_succ {m : ℕ} (y : Fin m → ℂ) (k l : Fin m) :
    cHouseRefl y k.succ l.succ = (if k = l then (1 : ℂ) else 0) - y k * star (y l) /
      (((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) *
        (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) + 1) : ℝ) : ℂ)) := by
  rfl

private lemma cHouseRefl_eq_one_sub {m : ℕ} (y : Fin m → ℂ) :
    let r := Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j))
    let v : Fin (m + 1) → ℂ := Pi.single 0 (1 : ℂ) + cHouseUnit y
    cHouseRefl y = 1 - ((1 + r⁻¹)⁻¹ : ℝ) • Matrix.vecMulVec v (star v) := by
  intro r v
  have hr : 0 < r := cHouseR_pos y
  have hr1 : 0 < r + 1 := by linarith
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr1c : ((r + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1.ne'
  have h1r : (((1 + r⁻¹)⁻¹ : ℝ) : ℂ) = (r : ℂ) / ((r + 1 : ℝ) : ℂ) := by
    rw [show (1 + r⁻¹)⁻¹ = r / (r + 1) by field_simp [hr.ne'], Complex.ofReal_div]
  have hv0 : v 0 = 1 + (r : ℂ)⁻¹ := by simp [v, cHouseUnit, r]
  have hvs : ∀ l : Fin m, v l.succ = y l / (r : ℂ) := fun l ↦ by simp [v, cHouseUnit, r]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.real_smul, h1r]
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · change -(r : ℂ)⁻¹ = _
    rw [hv0, Matrix.one_apply_eq, star_add, star_one, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    push_cast; field_simp [hrc, hr1c]; ring
  · change -(star (y l) / (r : ℂ)) = _
    rw [hv0, hvs, Matrix.one_apply_ne (Fin.succ_ne_zero l).symm, star_div₀, Complex.star_def,
      Complex.conj_ofReal]
    push_cast; field_simp [hrc, hr1c]; ring
  · change -(y k / (r : ℂ)) = _
    rw [hv0, hvs, Matrix.one_apply_ne (Fin.succ_ne_zero k), star_add, star_one, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
    push_cast; field_simp [hrc, hr1c]; ring
  · change (if k = l then (1 : ℂ) else 0) - y k * star (y l) / ((r * (r + 1) : ℝ) : ℂ) = _
    simp only [hvs, Matrix.one_apply, Fin.succ_inj, star_div₀, Complex.star_def,
      Complex.conj_ofReal]
    push_cast; field_simp [hrc, hr1c]

theorem cHouseRefl_conjTranspose {m : ℕ} (y : Fin m → ℂ) :
    (cHouseRefl y)ᴴ = cHouseRefl y := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;>
    simp [cHouseRefl, eq_comm, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem cHouseRefl_mul_self {m : ℕ} (y : Fin m → ℂ) :
    cHouseRefl y * cHouseRefl y = 1 := by
  set r := Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j))
  set v : Fin (m + 1) → ℂ := Pi.single 0 (1 : ℂ) + cHouseUnit y
  have hr : 0 < r := cHouseR_pos y
  have hc : 1 + r⁻¹ ≠ 0 := by positivity
  have hvv : star v ⬝ᵥ v = ((2 * (1 + r⁻¹) : ℝ) : ℂ) := by
    rw [show v = Pi.single 0 (1 : ℂ) + cHouseUnit y from rfl, star_add, add_dotProduct,
      dotProduct_add, dotProduct_add, Pi.star_single, star_one, single_dotProduct, one_mul,
      Pi.single_eq_same, cHouseUnit_dotProduct_self, single_dotProduct, one_mul,
      dotProduct_single, mul_one]
    simp [cHouseUnit, r]; ring
  have hsq : Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) =
      (star v ⬝ᵥ v) • Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Pi.star_apply]
    simp_rw [show ∀ a, v i * star (v a) * (v a * star (v j)) =
      (star (v a) * v a) * (v i * star (v j)) from fun _ ↦ by ring, ← Finset.sum_mul]
  set c : ℝ := (1 + r⁻¹)⁻¹
  have hcc : c * (c * (2 * (1 + r⁻¹))) = 2 * c := by simp only [c]; field_simp [hc]
  rw [cHouseRefl_eq_one_sub y, mul_sub, sub_mul, sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hsq, hvv,
    Complex.coe_smul, smul_smul, smul_smul, show c * c * (2 * (1 + r⁻¹)) = 2 * c by linarith]
  module

theorem cHouseRefl_mul_conjTranspose {m : ℕ} (y : Fin m → ℂ) :
    cHouseRefl y * (cHouseRefl y)ᴴ = 1 := by
  rw [cHouseRefl_conjTranspose, cHouseRefl_mul_self]

private lemma cHouseRefl_mulVec_single_zero {m : ℕ} (y : Fin m → ℂ) :
    cHouseRefl y *ᵥ Pi.single 0 (1 : ℂ) = -cHouseUnit y := by
  ext i
  rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply, Pi.neg_apply]
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [cHouseRefl, cHouseUnit]

private lemma cHouseRefl_mulVec_unit {m : ℕ} (y : Fin m → ℂ) :
    cHouseRefl y *ᵥ cHouseUnit y = -Pi.single 0 (1 : ℂ) := by
  have h := congrArg (cHouseRefl y *ᵥ ·) (cHouseRefl_mulVec_single_zero y)
  rw [Matrix.mulVec_mulVec, cHouseRefl_mul_self, Matrix.one_mulVec, Matrix.mulVec_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-! ### 2. Block splitting, complex Householder chart, and full-measure Krylov image -/

/-- Block-diagonal `(m + 1) × (m + 1)` Hermitian matrix `diag(λ, B)`. -/
def diagBlockHerm {m : ℕ} (lam : ℝ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) :
    selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
  ⟨Matrix.of fun i j ↦ Fin.cases (Fin.cases (lam : ℂ) (fun _ ↦ 0) j)
      (fun k ↦ Fin.cases 0 (fun l ↦ (B : CMat m) k l) j) i,
    Matrix.IsHermitian.ext fun i j ↦ by
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
      · simp
      · simp
      · simp
      · simpa using congr_fun (congr_fun (isHermitian_coe_herm B).eq k) l⟩

@[simp, grind =]
theorem coe_diagBlockHerm_zero_zero {m : ℕ} (lam : ℝ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) :
    (diagBlockHerm lam B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0 = (lam : ℂ) := by
  rfl

@[simp, grind =]
theorem coe_diagBlockHerm_zero_succ {m : ℕ} (lam : ℝ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) (l : Fin m) :
    (diagBlockHerm lam B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 l.succ = 0 := by
  rfl

@[simp, grind =]
theorem coe_diagBlockHerm_succ_zero {m : ℕ} (lam : ℝ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) (k : Fin m) :
    (diagBlockHerm lam B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) k.succ 0 = 0 := by
  rfl

@[simp, grind =]
theorem coe_diagBlockHerm_succ_succ {m : ℕ} (lam : ℝ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) (k l : Fin m) :
    (diagBlockHerm lam B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) k.succ l.succ =
      (B : Matrix (Fin m) (Fin m) ℂ) k l := by
  rfl

theorem det_diagBlockHerm {m : ℕ} (lam : ℝ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) :
    (diagBlockHerm lam B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (lam : ℂ) * (B : Matrix (Fin m) (Fin m) ℂ).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, diagBlockHerm, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Fin.val_zero, pow_zero, one_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1

theorem trace_diagBlockHerm {m : ℕ} (lam : ℝ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) :
    (diagBlockHerm lam B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).trace =
      (lam : ℂ) + (B : Matrix (Fin m) (Fin m) ℂ).trace := by
  simp [Matrix.trace, Fin.sum_univ_succ, diagBlockHerm]

private lemma diagBlockHerm_mulVec_single_zero {m : ℕ} (lam : ℝ) (B : Herm m) :
    (diagBlockHerm lam B : CMat (m + 1)) *ᵥ Pi.single 0 (1 : ℂ) =
      (lam : ℂ) • Pi.single 0 (1 : ℂ) := by
  ext i
  rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [diagBlockHerm]

/-- Continuous linear equivalence splitting a `(m + 1) × (m + 1)` Hermitian matrix into its
`(0, 0)` diagonal entry, strictly lower-triangular first column, and trailing `m × m` block. -/
def hermSplitEquiv (m : ℕ) :
    (ℝ × (Fin m → ℂ) × selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) ≃L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ ⟨Matrix.of fun i j ↦
          Fin.cases (Fin.cases (p.1 : ℂ) (fun l ↦ star (p.2.1 l)) j)
            (fun k ↦ Fin.cases (p.2.1 k) (fun l ↦ (p.2.2 : CMat m) k l) j) i,
        Matrix.IsHermitian.ext fun i j ↦ by
          refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
          · simp
          · simp
          · simp
          · simpa using congr_fun (congr_fun (isHermitian_coe_herm p.2.2).eq k) l⟩
      invFun := fun A ↦ (((A : CMat (m + 1)) 0 0).re, fun k ↦ (A : CMat (m + 1)) k.succ 0,
        ⟨Matrix.of fun k l ↦ (A : CMat (m + 1)) k.succ l.succ,
          Matrix.IsHermitian.ext fun k l ↦ by
            simpa using congr_fun (congr_fun (isHermitian_coe_herm A).eq k.succ) l.succ⟩)
      map_add' := fun _ _ ↦ Subtype.ext <| by
        ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
          simp [Complex.real_smul]
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (by simp)
        (Prod.ext (funext fun _ ↦ rfl) (Subtype.ext <| Matrix.ext fun _ _ ↦ rfl))
      right_inv := fun A ↦ Subtype.ext <| by
        ext i j
        refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
        · change (((A : CMat (m + 1)) 0 0).re : ℂ) = (A : CMat (m + 1)) 0 0
          have him : ((A : CMat (m + 1)) 0 0).im = 0 := by
            have h := congrArg Complex.im (congr_fun (congr_fun (isHermitian_coe_herm A).eq 0) 0)
            simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
          exact Complex.ext rfl him.symm
        · change star ((A : CMat (m + 1)) l.succ 0) = (A : CMat (m + 1)) 0 l.succ
          exact congr_fun (congr_fun (isHermitian_coe_herm A).eq 0) l.succ
        · rfl
        · rfl }

@[simp, grind =]
theorem hermSplitEquiv_symm_fst {m : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
    ((hermSplitEquiv m).symm A).1 = ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0).re := by
  rfl

@[simp, grind =]
theorem hermSplitEquiv_symm_snd_fst {m : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) (k : Fin m) :
    ((hermSplitEquiv m).symm A).2.1 k = (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) k.succ 0 := by
  rfl

@[simp, grind =]
theorem coe_hermSplitEquiv_symm_snd_snd {m : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) (k l : Fin m) :
    (((hermSplitEquiv m).symm A).2.2 : Matrix (Fin m) (Fin m) ℂ) k l =
      (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) k.succ l.succ := by
  rfl

theorem measurePreserving_hermSplitEquiv (m : ℕ) :
    MeasurePreserving (hermSplitEquiv m)
      (volume.prod (volume.prod (hermitianLebesgue m))) (hermitianLebesgue (m + 1)) := by
  let Pdiag : Fin (m + 1) → Prop := fun i ↦ i = 0
  let ed0 : {i : Fin (m + 1) // Pdiag i} ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, rfl⟩
      left_inv := fun ⟨_, hi⟩ ↦ Subtype.ext hi.symm, right_inv := fun ⟨⟩ ↦ rfl }
  let ed1 : {i : Fin (m + 1) // ¬ Pdiag i} ≃ Fin m :=
    { toFun := fun ⟨i, hi⟩ ↦ i.pred hi, invFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.succ_pred i hi)
      right_inv := fun k ↦ Fin.pred_succ k }
  let Plow : strictLowerTriangle (m + 1) → Prop := fun x ↦ x.val.2 = 0
  let el0 : {x : strictLowerTriangle (m + 1) // Plow x} ≃ Fin m :=
    { toFun := fun ⟨⟨⟨i, _⟩, hij⟩, hj⟩ ↦ i.pred fun hi ↦ by
        rw [hi, hj] at hij; exact lt_irrefl 0 hij
      invFun := fun k ↦ ⟨⟨(k.succ, 0), Fin.succ_pos k⟩, rfl⟩
      left_inv := fun ⟨⟨⟨i, _⟩, hij⟩, hj⟩ ↦ Subtype.ext <| Subtype.ext <|
        Prod.ext (Fin.succ_pred i fun hi ↦ by rw [hi, hj] at hij; exact lt_irrefl 0 hij) hj.symm
      right_inv := fun k ↦ Fin.pred_succ k }
  let el1 : {x : strictLowerTriangle (m + 1) // ¬ Plow x} ≃ strictLowerTriangle m :=
    { toFun := fun ⟨⟨⟨i, j⟩, hij⟩, hj⟩ ↦
        have hi : i ≠ 0 := fun h0 ↦ absurd (h0 ▸ hij) (Fin.not_lt_zero j)
        ⟨(i.pred hi, j.pred hj), by
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact hij⟩
      invFun := fun ⟨⟨k, l⟩, hkl⟩ ↦
        ⟨⟨(k.succ, l.succ), Fin.succ_lt_succ_iff.mpr hkl⟩, Fin.succ_ne_zero l⟩
      left_inv := fun ⟨⟨⟨i, j⟩, hij⟩, hj⟩ ↦ Subtype.ext <| Subtype.ext <|
        Prod.ext (Fin.succ_pred i fun h0 ↦ absurd (h0 ▸ hij) (Fin.not_lt_zero j))
          (Fin.succ_pred j hj)
      right_inv := fun ⟨⟨k, l⟩, _⟩ ↦ Subtype.ext <| by
        simp [Fin.pred_succ] }
  have hmp_d : MeasurePreserving
      ((Prod.map (MeasurableEquiv.funUnique Unit ℝ) id) ∘
        (Prod.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ed0)
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ed1)) ∘
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (m + 1) ↦ ℝ) Pdiag))
      (volume : Measure (Fin (m + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
    let : Fintype {i : Fin (m + 1) // Pdiag i} := Subtype.fintype Pdiag
    let : Fintype {i : Fin (m + 1) // ¬ Pdiag i} := Subtype.fintype (fun i ↦ ¬ Pdiag i)
    have hp1 : MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (m + 1) ↦ ℝ) Pdiag)
        (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ({i : Fin (m + 1) // Pdiag i} → ℝ)).prod
          (volume : Measure ({i : Fin (m + 1) // ¬ Pdiag i} → ℝ))) := by
      simpa only [Measure.volume_eq_prod] using
        MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (m + 1) ↦ ℝ) Pdiag
    have hp2 := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) ed0).prod
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) ed1)
    have hp3 := (MeasureTheory.volume_preserving_funUnique Unit ℝ).prod
      (MeasurePreserving.id (volume : Measure (Fin m → ℝ)))
    exact hp3.comp (hp2.comp hp1)
  have hmp_z : MeasurePreserving
      ((Prod.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) el0)
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) el1)) ∘
        (MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : strictLowerTriangle (m + 1) ↦ ℂ) Plow))
      (volume : Measure (strictLowerTriangle (m + 1) → ℂ))
      ((volume : Measure (Fin m → ℂ)).prod (volume : Measure (strictLowerTriangle m → ℂ))) := by
    let : Fintype {x : strictLowerTriangle (m + 1) // Plow x} := Subtype.fintype Plow
    let : Fintype {x : strictLowerTriangle (m + 1) // ¬ Plow x} :=
      Subtype.fintype (fun x ↦ ¬ Plow x)
    have hz1 : MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : strictLowerTriangle (m + 1) ↦ ℂ) Plow)
        (volume : Measure (strictLowerTriangle (m + 1) → ℂ))
        ((volume : Measure ({x : strictLowerTriangle (m + 1) // Plow x} → ℂ)).prod
          (volume : Measure ({x : strictLowerTriangle (m + 1) // ¬ Plow x} → ℂ))) := by
      simpa only [Measure.volume_eq_prod] using
        MeasureTheory.volume_preserving_piEquivPiSubtypeProd
          (fun _ : strictLowerTriangle (m + 1) ↦ ℂ) Plow
    have hz2 := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) el0).prod
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) el1)
    exact hz2.comp hz1
  let eRearr : ((ℝ × (Fin m → ℝ)) × ((Fin m → ℂ) × (strictLowerTriangle m → ℂ))) ≃ᵐ
      (ℝ × (Fin m → ℂ) × ((Fin m → ℝ) × (strictLowerTriangle m → ℂ))) :=
    { toFun := fun p ↦ (p.1.1, p.2.1, (p.1.2, p.2.2))
      invFun := fun q ↦ ((q.1, q.2.2.1), (q.2.1, q.2.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun := measurable_fst.fst.prodMk
        (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
      measurable_invFun := (measurable_fst.prodMk measurable_snd.snd.fst).prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.snd) }
  have hmp_rearr : MeasurePreserving eRearr
      (((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))).prod
        ((volume : Measure (Fin m → ℂ)).prod (volume : Measure (strictLowerTriangle m → ℂ))))
      ((volume : Measure ℝ).prod
        ((volume : Measure (Fin m → ℂ)).prod
          ((volume : Measure (Fin m → ℝ)).prod
            (volume : Measure (strictLowerTriangle m → ℂ))))) := by
    have h1 := MeasureTheory.measurePreserving_prodAssoc
      (volume : Measure ℝ) (volume : Measure (Fin m → ℝ))
      ((volume : Measure (Fin m → ℂ)).prod (volume : Measure (strictLowerTriangle m → ℂ)))
    have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod <|
      (MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin m → ℂ))
        (volume : Measure (Fin m → ℝ)) (volume : Measure (strictLowerTriangle m → ℂ))).comp <|
      ((MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure (Fin m → ℝ)))
          (ν := (volume : Measure (Fin m → ℂ)))).prod
        (MeasurePreserving.id (volume : Measure (strictLowerTriangle m → ℂ)))).comp <|
      (MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin m → ℝ))
        (volume : Measure (Fin m → ℂ))
        (volume : Measure (strictLowerTriangle m → ℂ))).symm MeasurableEquiv.prodAssoc
    exact (h2.comp h1).congr eRearr.measurable (ae_of_all _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl)
  have hinv_mp : MeasurePreserving (hermSplitEquiv m).symm
      (hermitianLebesgue (m + 1)) (volume.prod (volume.prod (hermitianLebesgue m))) := by
    have hl1 : MeasurePreserving (hermitianLowerCoordinates (m + 1)) (hermitianLebesgue (m + 1))
        ((volume : Measure (Fin (m + 1) → ℝ)).prod
          (volume : Measure (strictLowerTriangle (m + 1) → ℂ))) := by
      simpa only [Measure.volume_eq_prod] using measurePreserving_hermitianLowerCoordinates (m + 1)
    have hl2 : MeasurePreserving (hermitianLowerCoordinates m).symm
        ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (strictLowerTriangle m → ℂ)))
        (hermitianLebesgue m) := by
      simpa only [Measure.volume_eq_prod] using
        measurePreserving_hermitianLowerCoordinates_symm m
    have h2 := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((MeasurePreserving.id (volume : Measure (Fin m → ℂ))).prod hl2)).comp
      (hmp_rearr.comp ((hmp_d.prod hmp_z).comp hl1))
    refine h2.congr (hermSplitEquiv m).symm.continuous.measurable (ae_of_all _ fun A ↦ ?_)
    refine Prod.ext ?_ (Prod.ext (funext fun k ↦ ?_) (Subtype.ext <| Matrix.ext fun k l ↦ ?_))
    · change (MeasurableEquiv.funUnique Unit ℝ
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ed0
            (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (m + 1) ↦ ℝ) Pdiag
              (hermitianLowerCoordinates (m + 1) A).1).1)) = ((A : CMat (m + 1)) 0 0).re
      rw [MeasurableEquiv.funUnique_apply]
      have hed0 : (default : Unit) = ed0 ⟨0, rfl⟩ := rfl
      dsimp only
      rw [hed0, MeasurableEquiv.piCongrLeft_apply_apply]
      simp [MeasurableEquiv.piEquivPiSubtypeProd_apply]
    · change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) el0
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : strictLowerTriangle (m + 1) ↦ ℂ) Plow
            (hermitianLowerCoordinates (m + 1) A).2).1) k = (A : CMat (m + 1)) k.succ 0
      have hk0 : k = el0 ⟨⟨(k.succ, 0), Fin.succ_pos k⟩, rfl⟩ := (el0.right_inv k).symm
      nth_rw 1 [hk0]; rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp [MeasurableEquiv.piEquivPiSubtypeProd_apply]
    · change ((hermitianLowerCoordinates m).symm
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ed1
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (m + 1) ↦ ℝ) Pdiag
                (hermitianLowerCoordinates (m + 1) A).1).2,
            MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) el1
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : strictLowerTriangle (m + 1) ↦ ℂ) Plow
                (hermitianLowerCoordinates (m + 1) A).2).2) : CMat m) k l =
        (A : CMat (m + 1)) k.succ l.succ
      rw [coe_hermitianLowerCoordinates_symm_apply]
      by_cases h1lt : l < k
      · simp only [h1lt, dite_true]
        have hkl1 : (⟨(k, l), h1lt⟩ : strictLowerTriangle m) =
            el1 ⟨⟨(k.succ, l.succ), Fin.succ_lt_succ_iff.mpr h1lt⟩, Fin.succ_ne_zero l⟩ :=
          (el1.right_inv ⟨(k, l), h1lt⟩).symm
        rw [hkl1, MeasurableEquiv.piCongrLeft_apply_apply]
        simp [MeasurableEquiv.piEquivPiSubtypeProd_apply]
      · by_cases h2lt : k < l
        · simp only [h1lt, dite_false, h2lt, dite_true]
          have hlk1 : (⟨(l, k), h2lt⟩ : strictLowerTriangle m) =
              el1 ⟨⟨(l.succ, k.succ), Fin.succ_lt_succ_iff.mpr h2lt⟩, Fin.succ_ne_zero k⟩ :=
            (el1.right_inv ⟨(l, k), h2lt⟩).symm
          rw [hlk1, MeasurableEquiv.piCongrLeft_apply_apply]
          simp only [MeasurableEquiv.piEquivPiSubtypeProd_apply,
            hermitianLowerCoordinates_apply_snd]
          exact congr_fun (congr_fun (isHermitian_coe_herm A).eq k.succ) l.succ
        · have hkl : k = l := le_antisymm (not_lt.mp h1lt) (not_lt.mp h2lt)
          subst hkl
          simp only [lt_irrefl, dite_false]
          have hk1 : k = ed1 ⟨k.succ, Fin.succ_ne_zero k⟩ := (ed1.right_inv k).symm
          nth_rw 1 [hk1]; rw [MeasurableEquiv.piCongrLeft_apply_apply]
          simp only [MeasurableEquiv.piEquivPiSubtypeProd_apply,
            hermitianLowerCoordinates_apply_fst]
          change (((A : CMat (m + 1)) k.succ k.succ).re : ℂ) = (A : CMat (m + 1)) k.succ k.succ
          have him : ((A : CMat (m + 1)) k.succ k.succ).im = 0 := by
            have h := congrArg Complex.im
              (congr_fun (congr_fun (isHermitian_coe_herm A).eq k.succ) k.succ)
            simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
          exact Complex.ext rfl him.symm
  exact hinv_mp.symm (hermSplitEquiv m).symm.toHomeomorph.toMeasurableEquiv

/-- The complex Householder--stereographic chart `(λ, y, B) ↦ Q(y) diag(λ, B) Q(y)`. -/
def cHouseChart {m : ℕ}
    (p : ℝ × (Fin m → ℂ) × selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) :
    selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
  hermitianCongruenceLinearMap (cHouseRefl p.2.1) (diagBlockHerm p.1 p.2.2)

theorem coe_cHouseChart {m : ℕ}
    (p : ℝ × (Fin m → ℂ) × selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) :
    (cHouseChart p : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      cHouseRefl p.2.1 * (diagBlockHerm p.1 p.2.2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        cHouseRefl p.2.1 := by
  change cHouseRefl p.2.1 * (diagBlockHerm p.1 p.2.2 : CMat (m + 1)) * (cHouseRefl p.2.1)ᴴ = _
  rw [cHouseRefl_conjTranspose]

/-- Open domain `{(λ, y, B) : λ > 0, B - λ I_m ≻ 0}` of the complex Householder chart. -/
def cHouseDomain (m : ℕ) :
    Set (ℝ × (Fin m → ℂ) × selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) :=
  {p | 0 < p.1 ∧ ((p.2.2 : CMat m) - (p.1 : ℂ) • 1).PosDef}

@[simp, grind =]
theorem mem_cHouseDomain_iff {m : ℕ}
    {p : ℝ × (Fin m → ℂ) × selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)} :
    p ∈ cHouseDomain m ↔
      0 < p.1 ∧ ((p.2.2 : Matrix (Fin m) (Fin m) ℂ) - (p.1 : ℂ) • 1).PosDef :=
  Iff.rfl

theorem measurableSet_cHouseDomain (m : ℕ) : MeasurableSet (cHouseDomain m) := by
  have hc : Continuous fun p : ℝ × (Fin m → ℂ) × Herm m ↦
      p.2.2 - p.1 • (⟨1, Matrix.isHermitian_one⟩ : Herm m) :=
    (continuous_snd.comp continuous_snd).sub (continuous_fst.smul continuous_const)
  have heq : cHouseDomain m = (Prod.fst ⁻¹' Ioi 0) ∩
      ((fun p : ℝ × (Fin m → ℂ) × Herm m ↦
          p.2.2 - p.1 • (⟨1, Matrix.isHermitian_one⟩ : Herm m)) ⁻¹'
        {B : Herm m | (B : CMat m).PosDef}) := by
    ext ⟨lam, y, B⟩; simp only [cHouseDomain, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
      Set.mem_ofPred_eq, Submodule.coe_sub, Submodule.coe_smul_of_tower]
    rw [show lam • (1 : CMat m) = (lam : ℂ) • (1 : CMat m) by ext; simp [Complex.real_smul]]
  rw [heq]
  exact ((isOpen_Ioi.preimage continuous_fst).inter
    ((isOpen_posDefHermMat m).preimage hc)).measurableSet

theorem cPosDef_of_sub_smul_posDef {m : ℕ} {lam : ℝ}
    {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)}
    (hlam : 0 < lam) (hB : ((B : Matrix (Fin m) (Fin m) ℂ) - (lam : ℂ) • 1).PosDef) :
    (B : Matrix (Fin m) (Fin m) ℂ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_coe_herm B, fun w hw ↦ ?_⟩
  have hBw := hB.re_dotProduct_pos hw
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
    smul_eq_mul, RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hBw
  have hww : 0 ≤ (star w ⬝ᵥ w).re := by
    have hc : star w ⬝ᵥ w = ((∑ j : Fin m, Complex.normSq (w j) : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hc, Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have him : (star w ⬝ᵥ ((B : CMat m) *ᵥ w)).im = 0 := by
    have hconj : star (star w ⬝ᵥ ((B : CMat m) *ᵥ w)) = star w ⬝ᵥ ((B : CMat m) *ᵥ w) := by
      calc star (star w ⬝ᵥ ((B : CMat m) *ᵥ w))
          = star ((B : CMat m) *ᵥ w) ⬝ᵥ w := by rw [Matrix.star_dotProduct, star_star]
        _ = (star w ᵥ* (B : CMat m)) ⬝ᵥ w := by
            rw [Matrix.star_mulVec, (isHermitian_coe_herm B).eq]
        _ = star w ⬝ᵥ ((B : CMat m) *ᵥ w) := by rw [← Matrix.dotProduct_mulVec]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  rw [Complex.pos_iff]
  exact ⟨by nlinarith, him.symm⟩

private lemma diagBlockHerm_posDef {m : ℕ} {lam : ℝ} {B : Herm m}
    (hlam : 0 < lam) (hB : ((B : CMat m) - (lam : ℂ) • 1).PosDef) :
    (diagBlockHerm lam B : CMat (m + 1)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_coe_herm _, fun v hv ↦ ?_⟩
  set w : Fin m → ℂ := fun j ↦ v j.succ
  have hquad : star v ⬝ᵥ ((diagBlockHerm lam B : CMat (m + 1)) *ᵥ v) =
      ((lam * Complex.normSq (v 0) : ℝ) : ℂ) + star w ⬝ᵥ ((B : CMat m) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, diagBlockHerm, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      Pi.star_apply, w]
    congr 1
    calc star (v 0) * ((lam : ℂ) * v 0) = (lam : ℂ) * (v 0 * star (v 0)) := by ring
      _ = ((lam * Complex.normSq (v 0) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_mul]
  rw [hquad, Complex.pos_iff]
  by_cases hw : w = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hw j) i)
    rw [hw, Matrix.mulVec_zero, dotProduct_zero, add_zero, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_pos hlam (Complex.normSq_pos.mpr hv0), rfl⟩
  · have hBw := Complex.pos_iff.mp
      ((Matrix.posDef_iff_dotProduct_mulVec.mp (cPosDef_of_sub_smul_posDef hlam hB)).2 hw)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg hlam.le (Complex.normSq_nonneg _)) hBw.1, hBw.2⟩

theorem cHouseChart_posDef {m : ℕ}
    {p : ℝ × (Fin m → ℂ) × selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)}
    (hp : p ∈ cHouseDomain m) :
    (cHouseChart p : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).PosDef := by
  have hdet : (cHouseRefl p.2.1).det ≠ 0 := fun h0 ↦ by
    have h := congrArg Matrix.det (cHouseRefl_mul_self p.2.1)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h; exact zero_ne_one h
  rw [coe_cHouseChart, show cHouseRefl p.2.1 * (diagBlockHerm p.1 p.2.2 : CMat (m + 1)) *
      cHouseRefl p.2.1 = (cHouseRefl p.2.1)ᴴ * (diagBlockHerm p.1 p.2.2 : CMat (m + 1)) *
      cHouseRefl p.2.1 by rw [cHouseRefl_conjTranspose]]
  exact (diagBlockHerm_posDef hp.1 hp.2).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hdet)))

theorem cHouseChart_sub_posSemidef_and_ker {m : ℕ}
    {p : ℝ × (Fin m → ℂ) × selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)}
    (hp : p ∈ cHouseDomain m) :
    complexWishartMinEigenvalue (cHouseChart p) = p.1 ∧
    ∀ v : Fin (m + 1) → ℂ,
      ((cHouseChart p : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ v = (p.1 : ℂ) • v) →
      ∃ c : ℂ, v = c • cHouseUnit p.2.1 := by
  have hQ2 := cHouseRefl_mul_self p.2.1
  have hQh := cHouseRefl_conjTranspose p.2.1
  have heig_u : (cHouseChart p : CMat (m + 1)) *ᵥ cHouseUnit p.2.1 =
      (p.1 : ℂ) • cHouseUnit p.2.1 := by
    rw [coe_cHouseChart, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      cHouseRefl_mulVec_unit, Matrix.mulVec_neg, diagBlockHerm_mulVec_single_zero,
      Matrix.mulVec_neg, Matrix.mulVec_smul, cHouseRefl_mulVec_single_zero, smul_neg, neg_neg]
  have hle : ∀ v : Fin (m + 1) → ℂ, p.1 * (star v ⬝ᵥ v).re ≤
      (star v ⬝ᵥ ((cHouseChart p : CMat (m + 1)) *ᵥ v)).re := fun v ↦ by
    set w := cHouseRefl p.2.1 *ᵥ v
    set z : Fin m → ℂ := fun j ↦ w j.succ
    have hww : star w ⬝ᵥ w = star v ⬝ᵥ v := by
      calc star w ⬝ᵥ w
          = (star v ᵥ* cHouseRefl p.2.1) ⬝ᵥ (cHouseRefl p.2.1 *ᵥ v) := by
            rw [show w = cHouseRefl p.2.1 *ᵥ v from rfl, Matrix.star_mulVec, hQh]
        _ = star v ⬝ᵥ (cHouseRefl p.2.1 *ᵥ (cHouseRefl p.2.1 *ᵥ v)) := by
            rw [← Matrix.dotProduct_mulVec]
        _ = star v ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
    have hquad : star v ⬝ᵥ ((cHouseChart p : CMat (m + 1)) *ᵥ v) =
        star w ⬝ᵥ ((diagBlockHerm p.1 p.2.2 : CMat (m + 1)) *ᵥ w) := by
      calc star v ⬝ᵥ ((cHouseChart p : CMat (m + 1)) *ᵥ v)
          = star v ⬝ᵥ (cHouseRefl p.2.1 *ᵥ ((diagBlockHerm p.1 p.2.2 : CMat (m + 1)) *ᵥ w)) := by
            rw [coe_cHouseChart, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (star v ᵥ* cHouseRefl p.2.1) ⬝ᵥ ((diagBlockHerm p.1 p.2.2 : CMat (m + 1)) *ᵥ w) := by
            rw [Matrix.dotProduct_mulVec]
        _ = star w ⬝ᵥ ((diagBlockHerm p.1 p.2.2 : CMat (m + 1)) *ᵥ w) := by
            rw [show w = cHouseRefl p.2.1 *ᵥ v from rfl, Matrix.star_mulVec, hQh]
    have hdiff : (star w ⬝ᵥ ((diagBlockHerm p.1 p.2.2 : CMat (m + 1)) *ᵥ w)).re -
          p.1 * (star w ⬝ᵥ w).re =
        (star z ⬝ᵥ (((p.2.2 : CMat m) - (p.1 : ℂ) • 1) *ᵥ z)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.one_mulVec, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, diagBlockHerm, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Pi.star_apply, Complex.add_re, z]
      have hw0 : (star (w 0) * ((p.1 : ℂ) * w 0)).re = p.1 * (star (w 0) * w 0).re := by
        rw [show star (w 0) * ((p.1 : ℂ) * w 0) = (p.1 : ℂ) * (star (w 0) * w 0) by ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    have hnn : 0 ≤ (star z ⬝ᵥ (((p.2.2 : CMat m) - (p.1 : ℂ) • 1) *ᵥ z)).re := by
      by_cases hz : z = 0
      · simp [hz]
      · exact (hp.2.re_dotProduct_pos hz).le
    rw [hquad, ← hww]; linarith
  have hmin : complexWishartMinEigenvalue (cHouseChart p) = p.1 := le_antisymm (by
      have h1 := complexWishartMinEigenvalue_mul_re_dotProduct_le (cHouseChart p) (cHouseUnit p.2.1)
      rw [heig_u, dotProduct_smul, smul_eq_mul, cHouseUnit_dotProduct_self, mul_one,
        Complex.ofReal_re, Complex.one_re, mul_one] at h1
      exact h1)
    ((le_complexWishartMinEigenvalue_iff _ _).mpr hle)
  refine ⟨hmin, fun v hv ↦ ?_⟩
  set w := cHouseRefl p.2.1 *ᵥ v
  set z : Fin m → ℂ := fun j ↦ w j.succ
  have hDw : (diagBlockHerm p.1 p.2.2 : CMat (m + 1)) *ᵥ w = (p.1 : ℂ) • w := by
    have h := congrArg (cHouseRefl p.2.1 *ᵥ ·) hv
    rwa [coe_cHouseChart, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hQ2, Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h
  have hz0 : z = 0 := by
    by_contra hne
    have hpos := hp.2.re_dotProduct_pos hne
    have hBz : ((p.2.2 : CMat m) - (p.1 : ℂ) • 1) *ᵥ z = 0 := by
      ext j
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hj := congrFun hDw j.succ
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, diagBlockHerm, Matrix.of_apply,
        Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] at hj
      exact sub_eq_zero.mpr hj
    rw [hBz, dotProduct_zero] at hpos; simp at hpos
  refine ⟨-w 0, ?_⟩
  have hw_single : w = w 0 • Pi.single 0 (1 : ℂ) := funext fun i ↦
    Fin.cases (by simp) (fun j ↦ by simp [show w j.succ = 0 from congrFun hz0 j]) i
  calc v = cHouseRefl p.2.1 *ᵥ w := by simp [w, Matrix.mulVec_mulVec, hQ2]
    _ = cHouseRefl p.2.1 *ᵥ (w 0 • Pi.single 0 (1 : ℂ)) := by rw [← hw_single]
    _ = (-w 0) • cHouseUnit p.2.1 := by
        rw [Matrix.mulVec_smul, cHouseRefl_mulVec_single_zero, smul_neg, neg_smul]

theorem injOn_cHouseChart (m : ℕ) :
    Set.InjOn (cHouseChart (m := m)) (cHouseDomain m) := by
  rintro ⟨lam1, y1, B1⟩ h1 ⟨lam2, y2, B2⟩ h2 heq
  have hmin1 := cHouseChart_sub_posSemidef_and_ker h1
  have hmin2 := cHouseChart_sub_posSemidef_and_ker h2
  dsimp only at hmin1 hmin2
  have hlam : lam1 = lam2 := by rw [← hmin1.1, heq, hmin2.1]
  subst hlam
  obtain ⟨c, hc⟩ := hmin2.2 (cHouseUnit y1) (by
    rw [← heq, coe_cHouseChart, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      cHouseRefl_mulVec_unit, Matrix.mulVec_neg, diagBlockHerm_mulVec_single_zero,
      Matrix.mulVec_neg, Matrix.mulVec_smul, cHouseRefl_mulVec_single_zero, smul_neg, neg_neg])
  have hc_norm : Complex.normSq c = 1 := by
    have hdot := congrArg (fun v ↦ star v ⬝ᵥ v) hc
    rw [cHouseUnit_dotProduct_self, star_smul, smul_dotProduct, dotProduct_smul,
      cHouseUnit_dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
      Complex.star_def, Complex.mul_conj] at hdot
    exact Complex.ofReal_injective hdot.symm
  have hc0 := congrFun hc 0
  simp only [cHouseUnit, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_inv] at hc0
  have hc_im : c.im = 0 := by
    have him := congrArg Complex.im hc0
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right (inv_ne_zero (cHouseR_pos y2).ne')
  have hc_re_pos : 0 < c.re := by
    have hre := congrArg Complex.re hc0
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have := inv_pos.mpr (cHouseR_pos y1)
    have := inv_pos.mpr (cHouseR_pos y2)
    nlinarith
  have hc_eq_one : c = 1 := by
    rw [Complex.normSq_apply, hc_im, mul_zero, add_zero] at hc_norm
    have hre1 : c.re = 1 ∨ c.re = -1 := mul_self_eq_one_iff.mp hc_norm
    exact Complex.ext (hre1.resolve_right (by linarith)) hc_im
  rw [hc_eq_one, one_smul] at hc
  have hr_eq : Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y1 j)) =
      Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y2 j)) := by
    have h0 := congrFun hc 0
    simp only [cHouseUnit, Fin.cons_zero, ← Complex.ofReal_inv] at h0
    exact inv_injective (Complex.ofReal_injective h0)
  have hy : y1 = y2 := funext fun j ↦ by
    have hj := congrFun hc j.succ
    simp only [cHouseUnit, Fin.cons_succ, hr_eq] at hj
    exact (div_left_inj₀ (Complex.ofReal_ne_zero.mpr (cHouseR_pos y2).ne')).mp hj
  subst hy
  have hD : (diagBlockHerm lam1 B1 : CMat (m + 1)) = (diagBlockHerm lam1 B2 : CMat (m + 1)) := by
    have h := congrArg (fun M : Herm (m + 1) ↦
      cHouseRefl y1 * (M : CMat (m + 1)) * cHouseRefl y1) heq
    have hQ := cHouseRefl_mul_self y1
    simp only [coe_cHouseChart] at h
    have hs : ∀ X : CMat (m + 1), cHouseRefl y1 * (cHouseRefl y1 * X * cHouseRefl y1) *
        cHouseRefl y1 = X := fun X ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_assoc, hQ,
        Matrix.mul_one]
    simpa only [hs] using h
  have hB : B1 = B2 := Subtype.ext <| Matrix.ext fun i j ↦ by
    simpa [diagBlockHerm] using congrFun (congrFun hD i.succ) j.succ
  subst hB; rfl

private abbrev hermRealIdx (k : ℕ) := Fin k ⊕ (strictLowerTriangle k × Fin 2)

private def hermRealCoords (k : ℕ) : Herm k ≃L[ℝ] (hermRealIdx k → ℝ) :=
  (hermitianLowerCoordinates k).trans <| LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ Sum.elim p.1 (fun q ↦ ![(p.2 q.1).re, (p.2 q.1).im] q.2)
      invFun := fun x ↦ (fun j ↦ x (Sum.inl j),
        fun ij ↦ ⟨x (Sum.inr (ij, 0)), x (Sum.inr (ij, 1))⟩)
      map_add' := fun _ _ ↦ funext fun c ↦ by
        rcases c with j | ⟨ij, b⟩; · rfl
        fin_cases b <;> rfl
      map_smul' := fun _ _ ↦ funext fun c ↦ by
        rcases c with j | ⟨ij, b⟩; · rfl
        fin_cases b <;> simp [Complex.real_smul]
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ Complex.ext rfl rfl)
      right_inv := fun _ ↦ funext fun c ↦ by
        rcases c with j | ⟨ij, b⟩; · rfl
        fin_cases b <;> rfl }

private lemma measurePreserving_hermRealCoords (k : ℕ) :
    MeasurePreserving (hermRealCoords k) (hermitianLebesgue k)
      (volume : Measure (hermRealIdx k → ℝ)) := by
  have hsplit : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi fun _ : hermRealIdx k ↦ ℝ)
      (volume : Measure (hermRealIdx k → ℝ))
      ((volume : Measure (Fin k → ℝ)).prod
        (volume : Measure ((strictLowerTriangle k × Fin 2) → ℝ))) := by
    simpa only [volume_pi] using MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : hermRealIdx k ↦ (volume : Measure ℝ))
  have hsig : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : (_ : strictLowerTriangle k) × Fin 2 ↦ ℝ)
        (Equiv.sigmaEquivProd (strictLowerTriangle k) (Fin 2)).symm)
      (volume : Measure ((strictLowerTriangle k × Fin 2) → ℝ))
      (Measure.pi fun _ : (_ : strictLowerTriangle k) × Fin 2 ↦ (volume : Measure ℝ)) := by
    simpa only [volume_pi] using MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : (_ : strictLowerTriangle k) × Fin 2 ↦ ℝ)
      (Equiv.sigmaEquivProd (strictLowerTriangle k) (Fin 2)).symm
  have hcur : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (_ : strictLowerTriangle k) (_ : Fin 2) ↦ ℝ))
      (Measure.pi fun _ : (_ : strictLowerTriangle k) × Fin 2 ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : strictLowerTriangle k ↦ (volume : Measure (Fin 2 → ℝ))) := by
    simpa only [volume_pi] using TauCeti.measurePreserving_piCurry
      (fun (_ : strictLowerTriangle k) (_ : Fin 2) ↦ (volume : Measure ℝ))
  have hcpx : MeasurePreserving
      (fun f : strictLowerTriangle k → (Fin 2 → ℝ) ↦
        fun ij ↦ Complex.measurableEquivPi.symm (f ij))
      (Measure.pi fun _ : strictLowerTriangle k ↦ (volume : Measure (Fin 2 → ℝ)))
      (volume : Measure (strictLowerTriangle k → ℂ)) := by
    rw [volume_pi]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      Complex.volume_preserving_equiv_pi.symm Complex.measurableEquivPi
  have hprod_mp : MeasurePreserving
      (Prod.map id (fun f : (strictLowerTriangle k × Fin 2) → ℝ ↦
        fun ij ↦ Complex.measurableEquivPi.symm
          (MeasurableEquiv.piCurry (fun (_ : strictLowerTriangle k) (_ : Fin 2) ↦ ℝ)
            (MeasurableEquiv.piCongrLeft (fun _ : (_ : strictLowerTriangle k) × Fin 2 ↦ ℝ)
              (Equiv.sigmaEquivProd (strictLowerTriangle k) (Fin 2)).symm f) ij)))
      ((volume : Measure (Fin k → ℝ)).prod
        (volume : Measure ((strictLowerTriangle k × Fin 2) → ℝ)))
      (volume : Measure ((Fin k → ℝ) × (strictLowerTriangle k → ℂ))) := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure (Fin k → ℝ))).prod (hcpx.comp (hcur.comp hsig))
  have htot := (measurePreserving_hermitianLowerCoordinates_symm k).comp (hprod_mp.comp hsplit)
  have hinv : MeasurePreserving (hermRealCoords k).symm
      (volume : Measure (hermRealIdx k → ℝ)) (hermitianLebesgue k) := by
    refine htot.congr (hermRealCoords k).symm.continuous.measurable (ae_of_all _ fun x ↦ ?_)
    refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
    simp only [Function.comp_apply, hermRealCoords,
      ContinuousLinearEquiv.symm_trans_apply, coe_hermitianLowerCoordinates_symm_apply]
    by_cases h1 : j < i
    · simp only [h1, dite_true]; exact Complex.ext
        (by simp [MeasurableEquiv.piCurry, Sigma.curry, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.sumPiEquivProdPi])
        (by simp [MeasurableEquiv.piCurry, Sigma.curry, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.sumPiEquivProdPi])
    · by_cases h2 : i < j
      · simp only [h1, dite_false, h2, dite_true]; congr 1; exact Complex.ext
          (by simp [MeasurableEquiv.piCurry, Sigma.curry, MeasurableEquiv.piCongrLeft,
            Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.sumPiEquivProdPi])
          (by simp [MeasurableEquiv.piCurry, Sigma.curry, MeasurableEquiv.piCongrLeft,
            Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.sumPiEquivProdPi])
      · have hij : i = j := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        subst hij; simp [MeasurableEquiv.sumPiEquivProdPi]
  exact hinv.symm (hermRealCoords k).symm.toHomeomorph.toMeasurableEquiv

private def cKrylovRealPoly (m : ℕ) : MvPolynomial (hermRealIdx (m + 1)) ℝ :=
  let C : Matrix (Fin m) (Fin m) (MvPolynomial (hermRealIdx (m + 1)) ℂ) := Matrix.of fun k l ↦
    if h : l < k then
      MvPolynomial.X (Sum.inr (⟨(k.succ, l.succ), Fin.succ_lt_succ_iff.mpr h⟩, 0)) +
        MvPolynomial.C Complex.I *
          MvPolynomial.X (Sum.inr (⟨(k.succ, l.succ), Fin.succ_lt_succ_iff.mpr h⟩, 1))
    else if h' : k < l then
      MvPolynomial.X (Sum.inr (⟨(l.succ, k.succ), Fin.succ_lt_succ_iff.mpr h'⟩, 0)) -
        MvPolynomial.C Complex.I *
          MvPolynomial.X (Sum.inr (⟨(l.succ, k.succ), Fin.succ_lt_succ_iff.mpr h'⟩, 1))
    else MvPolynomial.X (Sum.inl k.succ)
  let a : Fin m → MvPolynomial (hermRealIdx (m + 1)) ℂ := fun k ↦
    MvPolynomial.X (Sum.inr (⟨(k.succ, 0), Fin.succ_pos k⟩, 0)) +
      MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr (⟨(k.succ, 0), Fin.succ_pos k⟩, 1))
  let D : MvPolynomial (hermRealIdx (m + 1)) ℂ :=
    (Matrix.of fun k (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) k).det
  D.support.sum fun s ↦ MvPolynomial.monomial s (D.coeff s).re

private lemma eval_rePoly {σ : Type*} (Q : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (Q.support.sum fun s ↦ MvPolynomial.monomial s (Q.coeff s).re) =
      (MvPolynomial.eval (fun i ↦ (x i : ℂ)) Q).re := by
  classical
  conv_rhs => rw [MvPolynomial.as_sum (p := Q)]
  rw [map_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (s.prod fun n e ↦ (x n : ℂ) ^ e) = ((s.prod fun n e ↦ x n ^ e : ℝ) : ℂ) := by
    simp only [Finsupp.prod, Complex.ofReal_prod, Complex.ofReal_pow]
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma eval_cKrylovRealPoly (m : ℕ) (x : hermRealIdx (m + 1) → ℝ) :
    MvPolynomial.eval x (cKrylovRealPoly m) =
      let A : CMat (m + 1) := ((hermRealCoords (m + 1)).symm x : Herm (m + 1)).val
      let C : CMat m := Matrix.of fun k l ↦ A k.succ l.succ
      let a : Fin m → ℂ := fun k ↦ A k.succ 0
      ((Matrix.of fun k (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) k).det).re := by
  rw [cKrylovRealPoly, eval_rePoly]
  set A : CMat (m + 1) := ((hermRealCoords (m + 1)).symm x : Herm (m + 1)).val
  set C : CMat m := Matrix.of fun k l ↦ A k.succ l.succ
  set a : Fin m → ℂ := fun k ↦ A k.succ 0
  let evC := MvPolynomial.eval (fun idx : hermRealIdx (m + 1) ↦ (x idx : ℂ))
  let Cpoly : Matrix (Fin m) (Fin m) (MvPolynomial (hermRealIdx (m + 1)) ℂ) := Matrix.of fun k l ↦
    if h : l < k then
      MvPolynomial.X (Sum.inr (⟨(k.succ, l.succ), Fin.succ_lt_succ_iff.mpr h⟩, 0)) +
        MvPolynomial.C Complex.I *
          MvPolynomial.X (Sum.inr (⟨(k.succ, l.succ), Fin.succ_lt_succ_iff.mpr h⟩, 1))
    else if h' : k < l then
      MvPolynomial.X (Sum.inr (⟨(l.succ, k.succ), Fin.succ_lt_succ_iff.mpr h'⟩, 0)) -
        MvPolynomial.C Complex.I *
          MvPolynomial.X (Sum.inr (⟨(l.succ, k.succ), Fin.succ_lt_succ_iff.mpr h'⟩, 1))
    else MvPolynomial.X (Sum.inl k.succ)
  let apoly : Fin m → MvPolynomial (hermRealIdx (m + 1)) ℂ := fun k ↦
    MvPolynomial.X (Sum.inr (⟨(k.succ, 0), Fin.succ_pos k⟩, 0)) +
      MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr (⟨(k.succ, 0), Fin.succ_pos k⟩, 1))
  have hCmap : Cpoly.map evC = C := by
    ext k l; simp only [Cpoly, C, Matrix.map_apply, Matrix.of_apply, A, hermRealCoords,
      ContinuousLinearEquiv.symm_trans_apply, coe_hermitianLowerCoordinates_symm_apply]
    by_cases h1 : l < k
    · have hs : l.succ < k.succ := Fin.succ_lt_succ_iff.mpr h1
      simp only [h1, hs, dite_true, evC, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact Complex.ext (by simp) (by simp)
    · by_cases h2 : k < l
      · have hs1 : ¬ l.succ < k.succ := not_lt.mpr (Fin.succ_le_succ_iff.mpr (not_lt.mp h1))
        have hs2 : k.succ < l.succ := Fin.succ_lt_succ_iff.mpr h2
        simp only [h1, hs1, dite_false, h2, hs2, dite_true, evC, map_sub, map_mul,
          MvPolynomial.eval_X, MvPolynomial.eval_C]
        exact Complex.ext (by simp) (by simp)
      · have hkl : k = l := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        subst hkl; simp [evC]
  have hpow : ∀ n : ℕ, (Cpoly ^ n).map evC = C ^ n := fun n ↦ by
    induction n with
    | zero => ext k l; simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih, ← hCmap]; ext k l; simp [Matrix.mul_apply, map_sum, map_mul]
  congr 1
  rw [show (Matrix.of fun k (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) k) =
      (Matrix.of fun k (j : Fin m) ↦ ((Cpoly ^ (j : ℕ)) *ᵥ apoly) k).map evC from by
    ext k j
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
      Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, ← Matrix.map_apply (f := evC), hpow (j : ℕ)]
    congr 1
    simp only [apoly, a, evC, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, A,
      hermRealCoords, ContinuousLinearEquiv.symm_trans_apply,
      coe_hermitianLowerCoordinates_symm_apply, Fin.succ_pos, dite_true]
    exact Complex.ext (by simp) (by simp),
    ← RingHom.mapMatrix_apply, RingHom.map_det]

private lemma cKrylovRealPoly_ne_zero (m : ℕ) : cKrylovRealPoly m ≠ 0 := by
  intro h0
  let D : CMat m := Matrix.diagonal (fun k : Fin m ↦ (k.val : ℂ))
  let A : Herm (m + 1) := hermSplitEquiv m (0, fun _ ↦ 1, ⟨D,
    Matrix.isHermitian_diagonal_of_self_adjoint _ (Pi.isSelfAdjoint.mpr fun _ ↦ by simp)⟩)
  have hev := eval_cKrylovRealPoly m (hermRealCoords (m + 1) A)
  rw [h0, map_zero] at hev; dsimp only at hev; rw [ContinuousLinearEquiv.symm_apply_apply] at hev
  have hC : (Matrix.of fun k l ↦ (A : CMat (m + 1)) k.succ l.succ) = D := Matrix.ext fun _ _ ↦ rfl
  have ha : (fun k : Fin m ↦ (A : CMat (m + 1)) k.succ 0) = fun _ ↦ (1 : ℂ) := rfl
  have hV : (Matrix.of fun k (j : Fin m) ↦ ((D ^ (j : ℕ)) *ᵥ (fun _ ↦ (1 : ℂ))) k) =
      Matrix.vandermonde (fun k : Fin m ↦ (k.val : ℂ)) := Matrix.ext fun k j ↦ by
    rw [Matrix.of_apply, show D ^ (j : ℕ) = Matrix.diagonal (fun l : Fin m ↦
      (l.val : ℂ) ^ (j : ℕ)) by simp [D, Matrix.diagonal_pow, Pi.pow_def],
      Matrix.mulVec_diagonal, Matrix.vandermonde_apply, mul_one]
  rw [hC, ha, hV, Matrix.det_vandermonde] at hev
  have hreal : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((j.val : ℂ) - (i.val : ℂ))) =
      ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((j.val : ℝ) - (i.val : ℝ)) : ℝ) : ℂ) := by
    simp [Complex.ofReal_prod]
  rw [hreal, Complex.ofReal_re] at hev
  have hpos : 0 < ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((j.val : ℝ) - (i.val : ℝ)) :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)))
  linarith

private lemma posDef_mem_cHouseImage_of_krylov_ne_zero {m : ℕ} {A : Herm (m + 1)}
    (hA : (A : CMat (m + 1)).PosDef)
    (hkry : MvPolynomial.eval (hermRealCoords (m + 1) A) (cKrylovRealPoly m) ≠ 0) :
    A ∈ cHouseChart '' cHouseDomain m := by
  set M : CMat (m + 1) := A.val
  set C : CMat m := Matrix.of fun k l ↦ M k.succ l.succ
  set a : Fin m → ℂ := fun k ↦ M k.succ 0
  have hC_herm : Cᴴ = C := Matrix.ext fun k l ↦ by
    simpa [C, M] using congr_fun (congr_fun (isHermitian_coe_herm A).eq k.succ) l.succ
  have ha_star : ∀ l : Fin m, M 0 l.succ = star (a l) := fun l ↦ by
    simpa [a, M] using (congr_fun (congr_fun (isHermitian_coe_herm A).eq 0) l.succ).symm
  have hdetK : (Matrix.of fun k (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) k).det ≠ 0 := by
    intro h0
    have hev := eval_cKrylovRealPoly m (hermRealCoords (m + 1) A)
    dsimp only at hev; rw [ContinuousLinearEquiv.symm_apply_apply, h0, Complex.zero_re] at hev
    exact hkry hev
  have heig_zero_first : ∀ (μ : ℝ) (v : Fin (m + 1) → ℂ),
      M *ᵥ v = (μ : ℂ) • v → v 0 = 0 → v = 0 := by
    intro μ v hv hv0
    set w : Fin m → ℂ := fun j ↦ v j.succ
    have haw : star a ⬝ᵥ w = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv0, ha_star, w] using congrFun hv 0
    have hCw : C *ᵥ w = (μ : ℂ) • w := funext fun k ↦ by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv0, C, w] using congrFun hv k.succ
    have hCpow : ∀ n : ℕ, C ^ n *ᵥ w = ((μ : ℂ) ^ n) • w := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hCw, smul_smul, pow_succ]
    have hKHw : (Matrix.of fun k (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) k)ᴴ *ᵥ w = 0 := by
      ext j
      change star ((C ^ (j : ℕ)) *ᵥ a) ⬝ᵥ w = 0
      calc star ((C ^ (j : ℕ)) *ᵥ a) ⬝ᵥ w
          = (star a ᵥ* (C ^ (j : ℕ))ᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
        _ = (star a ᵥ* C ^ (j : ℕ)) ⬝ᵥ w := by rw [Matrix.conjTranspose_pow, hC_herm]
        _ = star a ⬝ᵥ (C ^ (j : ℕ) *ᵥ w) := by rw [← Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hCpow, dotProduct_smul, smul_eq_mul, haw, mul_zero]
    have hdetKH : (Matrix.of fun k (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) k)ᴴ.det ≠ 0 := by
      rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hdetK
    have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hdetKH hKHw
    exact funext fun i ↦ Fin.cases hv0 (fun j ↦ congrFun hw0 j) i
  set lam := complexWishartMinEigenvalue A
  have hlam : 0 < lam := complexWishartMinEigenvalue_pos hA
  obtain ⟨v0, hv0_unit, hv0_eig⟩ := exists_unit_eigenvector_complexWishartMinEigenvalue A
  have hv0_0 : v0 0 ≠ 0 := fun h ↦ by
    have h0 := heig_zero_first lam v0 hv0_eig h
    simp [h0] at hv0_unit
  let ph : ℂ := star (v0 0) / (‖v0 0‖ : ℂ)
  let u : Fin (m + 1) → ℂ := ph • v0
  have hph_norm : Complex.normSq ph = 1 := by
    simp only [ph, map_div₀, Complex.normSq_eq_norm_sq, norm_star, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), sq]
    exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hv0_0) (norm_ne_zero_iff.mpr hv0_0))
  have hu0_eq : u 0 = (‖v0 0‖ : ℂ) := by
    change (star (v0 0) / (‖v0 0‖ : ℂ)) * v0 0 = (‖v0 0‖ : ℂ)
    rw [div_mul_eq_mul_div, mul_comm (star (v0 0)) (v0 0), Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0_0))
  have hu0_re : 0 < (u 0).re := by rw [hu0_eq, Complex.ofReal_re]; exact norm_pos_iff.mpr hv0_0
  have hu_unit : (star u ⬝ᵥ u).re = 1 := by
    rw [show u = ph • v0 from rfl, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, mul_comm (star ph) ph, Complex.star_def, Complex.mul_conj,
      hph_norm, Complex.ofReal_one, one_mul, hv0_unit]
  have hu_eig : M *ᵥ u = (lam : ℂ) • u := by
    rw [show u = ph • v0 from rfl, Matrix.mulVec_smul, hv0_eig, smul_comm]
  let y : Fin m → ℂ := fun j ↦ u j.succ / u 0
  have hr_eq : Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) = (‖v0 0‖)⁻¹ := by
    have hu_sum : ∑ i : Fin (m + 1), Complex.normSq (u i) = 1 := by
      have hc : star u ⬝ᵥ u = ((∑ i : Fin (m + 1), Complex.normSq (u i) : ℝ) : ℂ) := by
        rw [dotProduct, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hc, Complex.ofReal_re] at hu_unit; exact hu_unit
    rw [Fin.sum_univ_succ, hu0_eq, Complex.normSq_ofReal] at hu_sum
    have hn0 : 0 < ‖v0 0‖ := norm_pos_iff.mpr hv0_0
    have h1y : 1 + ∑ j : Fin m, Complex.normSq (y j) = (‖v0 0‖⁻¹) ^ 2 := by
      simp only [y, map_div₀, hu0_eq, Complex.normSq_ofReal, ← Finset.sum_div]
      field_simp [hn0.ne']; linarith
    rw [h1y, Real.sqrt_sq (inv_pos.mpr hn0).le]
  have hu_eq : cHouseUnit y = u := funext fun i ↦ Fin.cases
    (by simp [cHouseUnit, hr_eq, hu0_eq])
    (fun j ↦ by
      change (u j.succ / u 0) / (Real.sqrt (1 + ∑ k : Fin m, Complex.normSq (y k)) : ℂ) = u j.succ
      rw [hr_eq, hu0_eq, Complex.ofReal_inv, div_inv_eq_mul]
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0_0))) i
  set Q := cHouseRefl y
  have hQ2 : Q * Q = 1 := cHouseRefl_mul_self y
  have hQh : Qᴴ = Q := cHouseRefl_conjTranspose y
  set D : CMat (m + 1) := Q * M * Q
  have hD_herm : D.IsHermitian := by
    have h := Matrix.isHermitian_mul_mul_conjTranspose Q (isHermitian_coe_herm A)
    rwa [hQh] at h
  have hDe0 : D *ᵥ Pi.single 0 (1 : ℂ) = (lam : ℂ) • Pi.single 0 (1 : ℂ) := by
    rw [show D = Q * M * Q from rfl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      cHouseRefl_mulVec_single_zero, hu_eq, Matrix.mulVec_neg, hu_eig, Matrix.mulVec_neg,
      Matrix.mulVec_smul, ← hu_eq, cHouseRefl_mulVec_unit, smul_neg, neg_neg]
  let B : Herm m := ⟨Matrix.of fun k l ↦ D k.succ l.succ, Matrix.IsHermitian.ext fun k l ↦ by
    simpa using congr_fun (congr_fun hD_herm.eq k.succ) l.succ⟩
  have hD_eq : D = (diagBlockHerm lam B : CMat (m + 1)) := by
    have hcol0 : ∀ i : Fin (m + 1), D i 0 = (lam : ℂ) * (Pi.single 0 (1 : ℂ) : Fin (m + 1) → ℂ) i :=
      fun i ↦ by
        have hi := congrFun hDe0 i
        rwa [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply,
          Pi.smul_apply, smul_eq_mul] at hi
    ext i j; refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
    · simpa [diagBlockHerm] using hcol0 0
    · rw [show D 0 l.succ = star (D l.succ 0) by
        simpa using (congr_fun (congr_fun hD_herm.eq 0) l.succ).symm, hcol0]
      simp [diagBlockHerm]
    · rw [hcol0]; simp [diagBlockHerm]
    · rfl
  have hB_pos : ((B : CMat m) - (lam : ℂ) • 1).PosDef := by
    set S : CMat m := (B : CMat m) - (lam : ℂ) • 1
    have hS_herm : S.IsHermitian :=
      (isHermitian_coe_herm B).sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
    have hge : ∀ x : Fin m → ℂ, 0 ≤ (star x ⬝ᵥ (S *ᵥ x)).re := fun x ↦ by
      set zx : Fin (m + 1) → ℂ := Fin.cons 0 x
      have hq : (star x ⬝ᵥ (S *ᵥ x)).re =
          (star (Q *ᵥ zx) ⬝ᵥ (M *ᵥ (Q *ᵥ zx))).re - lam * (star (Q *ᵥ zx) ⬝ᵥ (Q *ᵥ zx)).re := by
        have h1 : star (Q *ᵥ zx) ⬝ᵥ (M *ᵥ (Q *ᵥ zx)) = star zx ⬝ᵥ (D *ᵥ zx) := by
          calc star (Q *ᵥ zx) ⬝ᵥ (M *ᵥ (Q *ᵥ zx))
              = (star zx ᵥ* Qᴴ) ⬝ᵥ (M *ᵥ (Q *ᵥ zx)) := by rw [Matrix.star_mulVec]
            _ = (star zx ᵥ* Q) ⬝ᵥ (M *ᵥ (Q *ᵥ zx)) := by rw [hQh]
            _ = star zx ⬝ᵥ (Q *ᵥ (M *ᵥ (Q *ᵥ zx))) := by rw [← Matrix.dotProduct_mulVec]
            _ = star zx ⬝ᵥ (D *ᵥ zx) := by simp [D, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have h2 : star (Q *ᵥ zx) ⬝ᵥ (Q *ᵥ zx) = star zx ⬝ᵥ zx := by
          calc star (Q *ᵥ zx) ⬝ᵥ (Q *ᵥ zx)
              = (star zx ᵥ* Q) ⬝ᵥ (Q *ᵥ zx) := by rw [Matrix.star_mulVec, hQh]
            _ = star zx ⬝ᵥ (Q *ᵥ (Q *ᵥ zx)) := by rw [← Matrix.dotProduct_mulVec]
            _ = star zx ⬝ᵥ zx := by rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
        rw [h1, h2, hD_eq, show S = (B : CMat m) - (lam : ℂ) • 1 from rfl, Matrix.sub_mulVec,
          dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, diagBlockHerm, zx]
      rw [hq]; linarith [complexWishartMinEigenvalue_mul_re_dotProduct_le A (Q *ᵥ zx)]
    have hS_psd : S.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hS_herm, fun x ↦ ?_⟩
      have him : (star x ⬝ᵥ (S *ᵥ x)).im = 0 := by
        have hconj : star (star x ⬝ᵥ (S *ᵥ x)) = star x ⬝ᵥ (S *ᵥ x) := by
          calc star (star x ⬝ᵥ (S *ᵥ x))
              = star (S *ᵥ x) ⬝ᵥ x := by rw [Matrix.star_dotProduct, star_star]
            _ = (star x ᵥ* S) ⬝ᵥ x := by rw [Matrix.star_mulVec, hS_herm.eq]
            _ = star x ⬝ᵥ (S *ᵥ x) := by rw [← Matrix.dotProduct_mulVec]
        have h := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at h; linarith
      exact Complex.nonneg_iff.mpr ⟨hge x, him.symm⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_herm, fun w hw ↦ ?_⟩
    have hnn := hS_psd.dotProduct_mulVec_nonneg w
    refine lt_of_le_of_ne hnn fun hzero ↦ ?_
    have hSw : S *ᵥ w = 0 := hS_psd.dotProduct_mulVec_zero_iff.mp hzero.symm
    set z : Fin (m + 1) → ℂ := Fin.cons 0 w
    have hQz_eig : M *ᵥ (Q *ᵥ z) = (lam : ℂ) • (Q *ᵥ z) := by
      have hDz : D *ᵥ z = (lam : ℂ) • z := by
        rw [hD_eq]; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, diagBlockHerm, z]
        · have hj : ((B : CMat m) *ᵥ w) j = (lam : ℂ) * w j := by
            have h0 := congrFun hSw j
            simp only [S, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
            exact sub_eq_zero.mp h0
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, diagBlockHerm, z] using hj
      have h := congrArg (Q *ᵥ ·) hDz
      rwa [show D = Q * M * Q from rfl, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hQ2, Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h
    set v := u 0 • (Q *ᵥ z) - (Q *ᵥ z) 0 • u
    have hv_zero : v = 0 := heig_zero_first lam v (by
      rw [show v = u 0 • (Q *ᵥ z) - (Q *ᵥ z) 0 • u from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hQz_eig, hu_eig, smul_sub, smul_comm (u 0), smul_comm ((Q *ᵥ z) 0)])
      (by simp [v, mul_comm])
    have hdot_u : star u ⬝ᵥ (Q *ᵥ z) = 0 := by
      calc star u ⬝ᵥ (Q *ᵥ z)
          = (star u ᵥ* Q) ⬝ᵥ z := by rw [Matrix.dotProduct_mulVec]
        _ = star (Q *ᵥ u) ⬝ᵥ z := by rw [Matrix.star_mulVec, hQh]
        _ = 0 := by
            rw [← hu_eq, cHouseRefl_mulVec_unit, star_neg, neg_dotProduct, Pi.star_single,
              star_one, single_dotProduct, one_mul, show z 0 = 0 from rfl, neg_zero]
    have huu_one : star u ⬝ᵥ u = 1 := by
      rw [← hu_eq]; exact cHouseUnit_dotProduct_self y
    have hQz0 : (Q *ᵥ z) 0 = 0 := by
      simpa only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_u, mul_zero, zero_sub,
        huu_one, mul_one, dotProduct_zero, neg_eq_zero] using congrArg (star u ⬝ᵥ ·) hv_zero
    have hu0_ne : u 0 ≠ 0 := fun h0 ↦ by simp [h0] at hu0_re
    have hQz_zero : Q *ᵥ z = 0 :=
      (smul_eq_zero.mp (by simpa [v, hQz0] using hv_zero : u 0 • (Q *ᵥ z) = 0)).resolve_left hu0_ne
    have hz_zero : z = 0 := by
      have h := congrArg (Q *ᵥ ·) hQz_zero
      rwa [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact hw (funext fun j ↦ congrFun hz_zero j.succ)
  refine ⟨(lam, y, B), ⟨hlam, hB_pos⟩, Subtype.ext ?_⟩
  rw [coe_cHouseChart, ← hD_eq]
  change Q * (Q * M * Q) * Q = M
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ2, Matrix.one_mul, Matrix.mul_assoc, hQ2,
    Matrix.mul_one]

theorem hermitianLebesgue_posDef_diff_cHouseImage_eq_zero (m : ℕ) :
    hermitianLebesgue (m + 1)
      ({A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) |
          (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).PosDef} \
        cHouseChart '' cHouseDomain m) = 0 := by
  refine measure_mono_null (t := (hermRealCoords (m + 1)) ⁻¹'
      {x : hermRealIdx (m + 1) → ℝ | MvPolynomial.eval x (cKrylovRealPoly m) = 0})
    (fun A ⟨hA, hnot⟩ ↦ by
      by_contra hne; exact hnot (posDef_mem_cHouseImage_of_krylov_ne_zero hA hne)) ?_
  rw [(measurePreserving_hermRealCoords (m + 1)).measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero (cKrylovRealPoly m)).nullMeasurableSet]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero (cKrylovRealPoly m) (cKrylovRealPoly_ne_zero m)

end ProbabilityTheory
