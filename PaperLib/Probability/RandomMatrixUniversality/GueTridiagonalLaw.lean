module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import TauCeti.Probability.Distributions.Chi.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Dumitriu--Edelman Tridiagonal Law for the Complex GUE

This module proves that the eigenvalues of the `N × N` Gaussian Unitary Ensemble
(`TauCeti.Probability.gaussianEnsemble 2 N` under `ProbabilityTheory.gaussianMatrixMeasure N`)
have the exact same joint distribution as the eigenvalues of the real symmetric tridiagonal
Dumitriu--Edelman matrix `T_N(a, b)` with independent standard Gaussian diagonal entries and
independent `χ_{2(N-1-j)} / √2` subdiagonal entries (rescaled by `1 / √N`).

## Main declarations

* `ProbabilityTheory.unscaledGueMatrix`: unscaled `n × n` complex GUE matrix `√n · GUE_n`.
* `ProbabilityTheory.realTridiagMatrixReal`, `ProbabilityTheory.realTridiagMatrix`: real
  symmetric tridiagonal matrix determined by diagonal `a : Fin n → ℝ` and subdiagonal
  `b : Fin (n - 1) → ℝ`.
* `ProbabilityTheory.tridiagMeasure`: product law of independent `N(0, 1)` diagonals and
  `χ_{2(n - 1 - j)} / √2` subdiagonals.
* `ProbabilityTheory.map_unscaledGueMatrix_conj_unitary`: unitary invariance of the unscaled GUE.
* `ProbabilityTheory.map_eigenvalues₀_unscaledGueMatrix_eq_tridiag` and
  `ProbabilityTheory.map_eigenvalues₀_gaussianEnsemble_two_eq_tridiag`: equality of joint ordered
  eigenvalue distributions between GUE and the Dumitriu--Edelman tridiagonal ensemble.
-/

public section
noncomputable section
open Complex MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal
namespace ProbabilityTheory
/-! ### Unscaled GUE and real symmetric tridiagonal matrices -/

/-- Unscaled `n × n` complex GUE matrix: diagonal entries `g (i, i)` and strictly upper entries
`(g (i, j) + I * g (j, i)) / √2`, conjugated below the diagonal. -/
def unscaledGueMatrix (n : ℕ) (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (g (i, i) : ℂ)
    else if i < j then ((g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)) / (Real.sqrt 2 : ℝ)
    else ((g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ)) / (Real.sqrt 2 : ℝ)

/-- Every realization of `unscaledGueMatrix` is Hermitian. -/
theorem isHermitian_unscaledGueMatrix (n : ℕ) (g : Fin n × Fin n → ℝ) :
    (unscaledGueMatrix n g).IsHermitian := by
  ext i j
  simp only [unscaledGueMatrix, conjTranspose_apply, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.ne', h.not_gt, sub_eq_add_neg]
  · simp
  · simp [h, h.ne, h.ne', h.not_gt, sub_eq_add_neg]

/-- `gaussianEnsemble 2 n g` equals `(√n)⁻¹ • unscaledGueMatrix n g`. -/
theorem gaussianEnsemble_two_eq_smul_unscaled (n : ℕ) (g : Fin n × Fin n → ℝ) :
    gaussianEnsemble 2 n g = ((Real.sqrt n)⁻¹ : ℝ) • unscaledGueMatrix n g := by
  ext i j
  simp only [gaussianEnsemble_apply, Matrix.smul_apply, unscaledGueMatrix, of_apply,
    Complex.real_smul, Complex.ofReal_inv, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]

/-- `unscaledGueMatrix n` is continuous in the Gaussian coordinate array `g`. -/
theorem continuous_unscaledGueMatrix (n : ℕ) : Continuous (unscaledGueMatrix n) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [unscaledGueMatrix, of_apply]
  split_ifs <;> fun_prop

/-- Real symmetric tridiagonal `n × n` matrix with diagonal `a` and subdiagonal `b`. -/
def realTridiagMatrixReal (n : ℕ) (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then a i
    else if h : i.val + 1 = j.val then b ⟨i.val, by omega⟩
    else if h' : j.val + 1 = i.val then b ⟨j.val, by omega⟩
    else 0

/-- Complex-valued real symmetric tridiagonal `n × n` matrix with diagonal `a` and
subdiagonal `b`. -/
def realTridiagMatrix (n : ℕ) (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (realTridiagMatrixReal n a b).map Complex.ofReal
/-- Entrywise formula for `realTridiagMatrixReal`. -/
theorem realTridiagMatrixReal_apply (n : ℕ) (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) (i j : Fin n) :
    realTridiagMatrixReal n a b i j = if i = j then a i
      else if h : i.val + 1 = j.val then b ⟨i.val, by omega⟩
      else if h' : j.val + 1 = i.val then b ⟨j.val, by omega⟩ else 0 := by rfl
/-- Diagonal entries of `realTridiagMatrixReal`. -/
@[simp] theorem realTridiagMatrixReal_diag (n : ℕ) (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ)
    (i : Fin n) : realTridiagMatrixReal n a b i i = a i := by simp [realTridiagMatrixReal]
/-- Entrywise formula for `realTridiagMatrix`. -/
@[simp] theorem realTridiagMatrix_apply (n : ℕ) (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ)
    (i j : Fin n) : realTridiagMatrix n a b i j = (realTridiagMatrixReal n a b i j : ℂ) := by rfl
/-- Every `realTridiagMatrixReal` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_realTridiagMatrixReal (n : ℕ) (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    (realTridiagMatrixReal n a b).IsHermitian := by
  ext i j; simp only [realTridiagMatrixReal, conjTranspose_apply, of_apply, star_trivial]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ j.val + 1 = i.val := by omega
      simp [hij, hji, h1, h2]
    · by_cases h2 : j.val + 1 = i.val <;> simp [hij, hji, h1, h2]
/-- Every `realTridiagMatrix` is Hermitian over `ℂ`. -/
theorem isHermitian_realTridiagMatrix (n : ℕ) (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    (realTridiagMatrix n a b).IsHermitian := by
  ext i j
  have h := congr_fun (congr_fun (isHermitian_realTridiagMatrixReal n a b) i) j
  simp only [conjTranspose_apply, realTridiagMatrix_apply, Complex.star_def, Complex.conj_ofReal]
    at h ⊢
  exact congrArg Complex.ofReal h
/-- `realTridiagMatrix n` is continuous in `(a, b)`. -/
theorem continuous_realTridiagMatrix (n : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ realTridiagMatrix n p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [realTridiagMatrix, realTridiagMatrixReal, map_apply, of_apply]; split_ifs <;> fun_prop
/-- The Dumitriu--Edelman (`β = 2`) product distribution on tridiagonal parameters `(a, b)`. -/
def tridiagMeasure (n : ℕ) : Measure ((Fin n → ℝ) × (Fin (n - 1) → ℝ)) :=
  (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
    (Measure.pi fun j : Fin (n - 1) ↦ chiMeasure (2 * ((n - 1 - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹)
/-- Unfolding formula for `tridiagMeasure`. -/
theorem tridiagMeasure_def (n : ℕ) : tridiagMeasure n =
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod (Measure.pi fun j : Fin (n - 1) ↦
      chiMeasure (2 * ((n - 1 - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) := by rfl
instance isProbabilityMeasure_tridiagMeasure (n : ℕ) : IsProbabilityMeasure (tridiagMeasure n) := by
  unfold tridiagMeasure
  have _ : ∀ j : Fin (n - 1), IsProbabilityMeasure
      (chiMeasure (2 * ((n - 1 - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) :=
    fun j ↦ isProbabilityMeasure_chiMeasure (by positivity) (by positivity)
  infer_instance

/-! ### Eigenvalue invariance under unitary conjugation and positive scaling -/

/-- Two Hermitian matrices with the same characteristic polynomial have identical `eigenvalues₀`. -/
theorem eigenvalues₀_eq_of_charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcp : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  refine List.ofFn_inj.mp ?_
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp]
/-- Unitary conjugation preserves `IsHermitian`. -/
theorem isHermitian_unitary_conj {n : ℕ} (U : unitaryGroup (Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * A * star (U : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
  have h := Matrix.isHermitian_conjTranspose_mul_mul (star (U : Matrix (Fin n) (Fin n) ℂ)) hA
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using h
/-- Unitary conjugation preserves the ordered eigenvalues `eigenvalues₀`. -/
theorem eigenvalues₀_unitary_conj {n : ℕ} (U : unitaryGroup (Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (isHermitian_unitary_conj U hA).eigenvalues₀ = hA.eigenvalues₀ := by
  refine eigenvalues₀_eq_of_charpoly_eq _ hA ?_
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    show star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 from
      Unitary.coe_star_mul_self U, Matrix.one_mul]

/-! ### Unitary invariance of the unscaled GUE -/

/-- Inverse of `unscaledGueMatrix`: read real coordinates from any complex matrix. -/
private def unscaledGueCoord (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n → ℝ :=
  fun p ↦
    if p.1 = p.2 then (A p.1 p.1).re
    else if p.1 < p.2 then Real.sqrt 2 * (A p.1 p.2).re
    else Real.sqrt 2 * (A p.2 p.1).im

private lemma unscaledGueCoord_unscaledGueMatrix (n : ℕ) (g : Fin n × Fin n → ℝ) :
    unscaledGueCoord n (unscaledGueMatrix n g) = g := by
  funext ⟨i, j⟩
  simp only [unscaledGueCoord, unscaledGueMatrix, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h.ne, ↓reduceIte, h, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_mul_re, Complex.ofReal_im]
    field_simp; ring
  · simp
  · simp only [h.ne', ↓reduceIte, h.not_gt, h.ne, h, Complex.div_ofReal_im, Complex.add_im,
      Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re]
    field_simp; ring

private lemma unscaledGueMatrix_unscaledGueCoord {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    unscaledGueMatrix n (unscaledGueCoord n A) = A := by
  ext i j
  simp only [unscaledGueMatrix, unscaledGueCoord, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h.ne, ↓reduceIte, h, h.ne', h.not_gt]
    apply Complex.ext
    · simp only [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
        Complex.ofReal_im]
      field_simp; ring
    · simp only [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
        Complex.ofReal_re]
      field_simp; ring
  · simp only [↓reduceIte]
    have hdiag : (A i i).im = 0 := by
      have h' := congr_fun (congr_fun hA i) i
      simp only [conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at h'
      linarith
    exact Complex.ext rfl (by simp [hdiag])
  · simp only [h.ne', ↓reduceIte, h.not_gt, h, h.ne]
    have hji := congr_fun (congr_fun hA i) j
    simp only [conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_re,
      Complex.conj_im] at hji
    apply Complex.ext
    · simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re,
        Complex.ofReal_im]
      rw [← hji.1]; field_simp; ring
    · simp only [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im,
        Complex.ofReal_re]
      rw [← hji.2]; field_simp; ring

private lemma re_trace_mul_unscaledGueMatrix (n : ℕ) (g₁ g₂ : Fin n × Fin n → ℝ) :
    (unscaledGueMatrix n g₁ * unscaledGueMatrix n g₂).trace.re =
      ∑ p : Fin n × Fin n, g₁ p * g₂ p := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  have hpair (i j : Fin n) :
      ((unscaledGueMatrix n g₁ i j * unscaledGueMatrix n g₂ j i).re +
        (unscaledGueMatrix n g₁ j i * unscaledGueMatrix n g₂ i j).re) =
      g₁ (i, j) * g₂ (i, j) + g₁ (j, i) * g₂ (j, i) := by
    simp only [unscaledGueMatrix, of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h.ne, h.ne', ↓reduceIte, h, h.not_gt, Complex.mul_re, Complex.div_ofReal_re,
        Complex.div_ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.I_mul_im,
        zero_mul, mul_zero, sub_zero, zero_add, zero_sub]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      rw [hs2]; ring
    · simp only [↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    · simp only [h.ne, h.ne', ↓reduceIte, h, h.not_gt, Complex.mul_re, Complex.div_ofReal_re,
        Complex.div_ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.I_mul_im,
        zero_mul, mul_zero, sub_zero, zero_add, zero_sub]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      rw [hs2]; ring
  have hsum_symm :
      (∑ i : Fin n, ∑ j : Fin n, (unscaledGueMatrix n g₁ i j * unscaledGueMatrix n g₂ j i).re) =
      (∑ i : Fin n, ∑ j : Fin n, (unscaledGueMatrix n g₁ j i * unscaledGueMatrix n g₂ i j).re) := by
    rw [Finset.sum_comm]
  have h2 :
      2 * (∑ i : Fin n, ∑ j : Fin n,
        (unscaledGueMatrix n g₁ i j * unscaledGueMatrix n g₂ j i).re) =
      2 * (∑ i : Fin n, ∑ j : Fin n, g₁ (i, j) * g₂ (i, j)) := by
    calc
      2 * (∑ i : Fin n, ∑ j : Fin n,
            (unscaledGueMatrix n g₁ i j * unscaledGueMatrix n g₂ j i).re)
        = (∑ i : Fin n, ∑ j : Fin n,
            (unscaledGueMatrix n g₁ i j * unscaledGueMatrix n g₂ j i).re) +
          (∑ i : Fin n, ∑ j : Fin n,
            (unscaledGueMatrix n g₁ j i * unscaledGueMatrix n g₂ i j).re) := by
            rw [two_mul, ← hsum_symm]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ((unscaledGueMatrix n g₁ i j * unscaledGueMatrix n g₂ j i).re +
             (unscaledGueMatrix n g₁ j i * unscaledGueMatrix n g₂ i j).re) := by
            simp_rw [Finset.sum_add_distrib]
      _ = ∑ i : Fin n, ∑ j : Fin n, (g₁ (i, j) * g₂ (i, j) + g₁ (j, i) * g₂ (j, i)) := by
            simp_rw [hpair]
      _ = (∑ i : Fin n, ∑ j : Fin n, g₁ (i, j) * g₂ (i, j)) +
          (∑ i : Fin n, ∑ j : Fin n, g₁ (j, i) * g₂ (j, i)) := by
            simp_rw [Finset.sum_add_distrib]
      _ = 2 * (∑ i : Fin n, ∑ j : Fin n, g₁ (i, j) * g₂ (i, j)) := by
            rw [two_mul]; congr 1; exact Finset.sum_comm
  linarith

/-- Conjugation by a unitary matrix acts as a linear isometry on `EuclideanSpace ℝ (Fin n × Fin n)`
in the unscaled GUE coordinates. -/
private def unitaryConjLinearIsometryEquiv {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℝ (Fin n × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) := by
  let f : (Fin n × Fin n → ℝ) → (Fin n × Fin n → ℝ) := fun g ↦
    unscaledGueCoord n ((U : Matrix (Fin n) (Fin n) ℂ) * unscaledGueMatrix n g *
      star (U : Matrix (Fin n) (Fin n) ℂ))
  have hadd_mat : ∀ g₁ g₂, unscaledGueMatrix n (g₁ + g₂) =
      unscaledGueMatrix n g₁ + unscaledGueMatrix n g₂ := fun g₁ g₂ ↦ by
    ext i j; simp only [unscaledGueMatrix, of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> push_cast <;> ring
  have hsmul_mat : ∀ (c : ℝ) g, unscaledGueMatrix n (c • g) = c • unscaledGueMatrix n g :=
    fun c g ↦ by
    ext i j
    simp only [unscaledGueMatrix, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul]
    split_ifs <;> push_cast <;> ring
  have hadd_coord : ∀ A B, unscaledGueCoord n (A + B) =
      unscaledGueCoord n A + unscaledGueCoord n B := fun A B ↦ by
    funext ⟨i, j⟩
    simp only [unscaledGueCoord, Pi.add_apply, Matrix.add_apply, Complex.add_re, Complex.add_im]
    split_ifs <;> ring
  have hsmul_coord : ∀ (c : ℝ) A, unscaledGueCoord n (c • A) = c • unscaledGueCoord n A :=
    fun c A ↦ by
    funext ⟨i, j⟩
    simp only [unscaledGueCoord, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    split_ifs <;> ring
  let L : EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (f (WithLp.ofLp x))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        change f (WithLp.ofLp x + WithLp.ofLp y) = f (WithLp.ofLp x) + f (WithLp.ofLp y)
        simp only [f, hadd_mat, Matrix.mul_add, Matrix.add_mul, hadd_coord]
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2
        change f (c • WithLp.ofLp x) = c • f (WithLp.ofLp x)
        simp only [f, hsmul_mat, Matrix.mul_smul, Matrix.smul_mul, hsmul_coord] }
  have hnorm : ∀ x, ‖L x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hfx : unscaledGueMatrix n (f (WithLp.ofLp x)) =
          (U : Matrix (Fin n) (Fin n) ℂ) * unscaledGueMatrix n (WithLp.ofLp x) *
            star (U : Matrix (Fin n) (Fin n) ℂ) :=
        unscaledGueMatrix_unscaledGueCoord
          (isHermitian_unitary_conj U (isHermitian_unscaledGueMatrix n _))
      have htr := re_trace_mul_unscaledGueMatrix n (f (WithLp.ofLp x)) (f (WithLp.ofLp x))
      have htr2 := re_trace_mul_unscaledGueMatrix n (WithLp.ofLp x) (WithLp.ofLp x)
      have hconj_tr :
          (unscaledGueMatrix n (f (WithLp.ofLp x)) *
            unscaledGueMatrix n (f (WithLp.ofLp x))).trace =
          (unscaledGueMatrix n (WithLp.ofLp x) * unscaledGueMatrix n (WithLp.ofLp x)).trace := by
        rw [hfx]
        calc
          ((U : Matrix (Fin n) (Fin n) ℂ) * unscaledGueMatrix n (WithLp.ofLp x) *
              star (U : Matrix (Fin n) (Fin n) ℂ) *
            ((U : Matrix (Fin n) (Fin n) ℂ) * unscaledGueMatrix n (WithLp.ofLp x) *
              star (U : Matrix (Fin n) (Fin n) ℂ))).trace
            = ((U : Matrix (Fin n) (Fin n) ℂ) * (unscaledGueMatrix n (WithLp.ofLp x) *
                (star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)) *
                unscaledGueMatrix n (WithLp.ofLp x)) *
                star (U : Matrix (Fin n) (Fin n) ℂ)).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((U : Matrix (Fin n) (Fin n) ℂ) *
                (unscaledGueMatrix n (WithLp.ofLp x) * unscaledGueMatrix n (WithLp.ofLp x)) *
                star (U : Matrix (Fin n) (Fin n) ℂ)).trace := by
                rw [Unitary.coe_star_mul_self, Matrix.mul_one]
          _ = (unscaledGueMatrix n (WithLp.ofLp x) *
                unscaledGueMatrix n (WithLp.ofLp x)).trace := by
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
                  Matrix.one_mul]
      have hre : (unscaledGueMatrix n (f (WithLp.ofLp x)) *
          unscaledGueMatrix n (f (WithLp.ofLp x))).trace.re =
        (unscaledGueMatrix n (WithLp.ofLp x) * unscaledGueMatrix n (WithLp.ofLp x)).trace.re :=
        congrArg Complex.re hconj_tr
      rw [htr, htr2] at hre
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, sq] using hre
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  exact LinearIsometry.toLinearIsometryEquiv ⟨L, hnorm⟩ rfl

/-- **Unitary invariance of the unscaled complex GUE**: conjugating `unscaledGueMatrix n` by any
deterministic unitary `U ∈ U(n)` preserves its distribution under `gaussianMatrixMeasure n`. -/
theorem map_unscaledGueMatrix_conj_unitary {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    (gaussianMatrixMeasure n).map
        (fun g ↦ (U : Matrix (Fin n) (Fin n) ℂ) * unscaledGueMatrix n g *
          star (U : Matrix (Fin n) (Fin n) ℂ)) =
      (gaussianMatrixMeasure n).map (unscaledGueMatrix n) := by
  let e := unitaryConjLinearIsometryEquiv U
  have hpi : (gaussianMatrixMeasure n).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)) := by
    rw [gaussianMatrixMeasure_def]
    exact map_pi_eq_stdGaussian (ι := Fin n × Fin n)
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin n × Fin n → ℝ) →
      EuclideanSpace ℝ (Fin n × Fin n)) := (PiLp.continuous_toLp 2 _).measurable
  have hmeas_ofLp : Measurable (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
      unscaledGueMatrix n (WithLp.ofLp x)) :=
    (continuous_unscaledGueMatrix n).measurable.comp (PiLp.continuous_ofLp 2 _).measurable
  have hmap_e : (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))).map e =
      stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)) := stdGaussian_map e
  have hcomp :
      (fun g ↦ (U : Matrix (Fin n) (Fin n) ℂ) * unscaledGueMatrix n g *
          star (U : Matrix (Fin n) (Fin n) ℂ)) =
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦ unscaledGueMatrix n (WithLp.ofLp x)) ∘
        e ∘ WithLp.toLp 2 := by
    funext g
    simp only [Function.comp_apply, e, unitaryConjLinearIsometryEquiv,
      LinearIsometry.coe_toLinearIsometryEquiv, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact (unscaledGueMatrix_unscaledGueCoord
      (isHermitian_unitary_conj U (isHermitian_unscaledGueMatrix n g))).symm
  rw [hcomp, ← Measure.map_map hmeas_ofLp (e.continuous.measurable.comp hmeas_toLp),
    ← Measure.map_map e.continuous.measurable hmeas_toLp, hpi, hmap_e, ← hpi,
    Measure.map_map hmeas_ofLp hmeas_toLp]
  rfl

/-! ### Complex Householder unitary and recursive tridiagonalization -/

/-- A measurable unitary matrix `U(v) ∈ U(m)` mapping a vector `v : Fin m → ℂ` to
`‖v‖₂ • e₀`. -/
private def householderUnitary {m : ℕ} (hm : 0 < m) (v : Fin m → ℂ) : unitaryGroup (Fin m) ℂ :=
  let e0 : Fin m := ⟨0, hm⟩
  let r : ℝ := Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2)
  if hr : r = 0 then 1
  else
    let α : ℂ := if v e0 = 0 then 1 else -(v e0 / (‖v e0‖ : ℂ))
    let w : Fin m → ℂ := fun i ↦ v i - if i = e0 then α * (r : ℂ) else 0
    let nw2 : ℝ := ∑ i : Fin m, ‖w i‖ ^ 2
    let H : Matrix (Fin m) (Fin m) ℂ :=
      1 - ((2 / nw2 : ℝ) : ℂ) • Matrix.of (fun i j ↦ w i * star (w j))
    let D : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal (fun i ↦ if i = e0 then star α else 1)
    ⟨D * H, by
      have hα_norm : ‖α‖ = 1 := by
        dsimp only [α]
        split_ifs with hv0
        · simp
        · rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hv0)]
      have hα_mul : star α * α = 1 := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hα_norm]; simp
      have hα_mul' : α * star α = 1 := by rw [mul_comm, hα_mul]
      have hre_αv : star α * v e0 = (-(‖v e0‖ : ℝ) : ℂ) := by
        dsimp only [α]
        split_ifs with hv0
        · simp [hv0]
        · rw [star_neg, star_div₀, Complex.star_def, Complex.conj_ofReal, neg_mul,
            div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow]
          have hne : (‖v e0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
          field_simp [hne]; simp
      have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      have hr_sq : r ^ 2 = ∑ i : Fin m, ‖v i‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hnw2_eq : nw2 = 2 * r * (r + ‖v e0‖) := by
        have hterm (i : Fin m) : ‖w i‖ ^ 2 =
            ‖v i‖ ^ 2 + if i = e0 then r ^ 2 + 2 * r * ‖v e0‖ else 0 := by
          dsimp only [w]
          by_cases hi : i = e0
          · subst hi
            simp only [↓reduceIte, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
              Complex.normSq_ofReal, show Complex.normSq α = 1 by
                rw [← Complex.sq_norm, hα_norm, one_pow], one_mul]
            have hcross : (v e0 * (starRingEnd ℂ) (α * (r : ℂ))).re = -(r * ‖v e0‖) := by
              rw [map_mul, Complex.conj_ofReal]
              have h1 : v e0 * (star α * (r : ℂ)) = (r : ℂ) * (star α * v e0) := by ring
              rw [show starRingEnd ℂ α = star α from rfl, h1, hre_αv]
              simp
            rw [hcross]; ring
          · simp [hi]
        calc
          nw2 = ∑ i : Fin m, (‖v i‖ ^ 2 + if i = e0 then r ^ 2 + 2 * r * ‖v e0‖ else 0) :=
                Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = (∑ i : Fin m, ‖v i‖ ^ 2) + (r ^ 2 + 2 * r * ‖v e0‖) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ e0]
                simp
          _ = 2 * r * (r + ‖v e0‖) := by rw [← hr_sq]; ring
      have hnw2_pos : 0 < nw2 := by rw [hnw2_eq]; positivity
      have hH_herm : star H = H := by
        ext i j
        simp only [H, Matrix.star_eq_conjTranspose, conjTranspose_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.smul_apply, of_apply, smul_eq_mul, star_sub, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        by_cases hij : i = j
        · subst hij; simp [mul_comm]
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji, mul_comm]
      have hH_sq : H * H = 1 := by
        let P : Matrix (Fin m) (Fin m) ℂ := Matrix.of (fun i j ↦ w i * star (w j))
        have hP_sq : P * P = (nw2 : ℂ) • P := by
          ext i j
          simp only [P, Matrix.mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul, nw2,
            Complex.ofReal_sum]
          calc
            ∑ k : Fin m, w i * star (w k) * (w k * star (w j))
              = (∑ k : Fin m, star (w k) * w k) * (w i * star (w j)) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = (∑ k : Fin m, ((‖w k‖ ^ 2 : ℝ) : ℂ)) * (w i * star (w j)) := by
                  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        change (1 - ((2 / nw2 : ℝ) : ℂ) • P) * (1 - ((2 / nw2 : ℝ) : ℂ) • P) = 1
        simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, hP_sq, smul_smul]
        have hcoeff : ((2 / nw2 : ℝ) : ℂ) * (((2 / nw2 : ℝ) : ℂ) * (nw2 : ℂ)) =
            ((2 / nw2 : ℝ) : ℂ) + ((2 / nw2 : ℝ) : ℂ) := by
          push_cast; field_simp [hnw2_pos.ne']; ring
        rw [hcoeff, add_smul]
        abel
      have hD_unit : star D * D = 1 := by
        ext i j
        simp only [D, Matrix.star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            split_ifs
            · simpa [Complex.star_def] using hα_mul'
            · simp
          · intro k _ hki; simp [hki]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_zero]
          · simp [hij]
          · intro k _
            by_cases hki : k = i
            · subst hki; simp [hij]
            · simp [hki]
      rw [Matrix.mem_unitaryGroup_iff']
      rw [star_mul, hH_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (star D), hD_unit,
        Matrix.one_mul, hH_sq]⟩

private lemma householderUnitary_mulVec {m : ℕ} (hm : 0 < m) (v : Fin m → ℂ) :
    (householderUnitary hm v : Matrix (Fin m) (Fin m) ℂ) *ᵥ v =
      ((Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2) : ℝ) : ℂ) • Pi.single ⟨0, hm⟩ 1 := by
  let e0 : Fin m := ⟨0, hm⟩
  let r : ℝ := Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2)
  change (householderUnitary hm v : Matrix (Fin m) (Fin m) ℂ) *ᵥ v = (r : ℂ) • Pi.single e0 1
  by_cases hr : r = 0
  · have hU1 : (householderUnitary hm v : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      unfold householderUnitary; dsimp only; rw [dite_eq_left hr]; rfl
    have hv0 : v = 0 := by
      have hsum : ∑ i : Fin m, ‖v i‖ ^ 2 = 0 := by
        have hsq : r ^ 2 = ∑ i : Fin m, ‖v i‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [hr, zero_pow two_ne_zero] at hsq
        exact hsq.symm
      funext i
      have hi : ‖v i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    rw [hU1, hv0, hr]; simp
  · set α : ℂ := if v e0 = 0 then 1 else -(v e0 / (‖v e0‖ : ℂ))
    set w : Fin m → ℂ := fun i ↦ v i - if i = e0 then α * (r : ℂ) else 0
    set nw2 : ℝ := ∑ i : Fin m, ‖w i‖ ^ 2
    have hU : (householderUnitary hm v : Matrix (Fin m) (Fin m) ℂ) =
        Matrix.diagonal (fun i ↦ if i = e0 then star α else 1) *
          (1 - ((2 / nw2 : ℝ) : ℂ) • Matrix.of (fun i j ↦ w i * star (w j))) := by
      unfold householderUnitary; dsimp only; rw [dite_eq_right hr]
    rw [hU]
    have hα_norm : ‖α‖ = 1 := by
      dsimp only [α]
      split_ifs with hv0
      · simp
      · rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hv0)]
    have hα_mul : star α * α = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hα_norm]; simp
    have hre_αv : star α * v e0 = (-(‖v e0‖ : ℝ) : ℂ) := by
      dsimp only [α]
      split_ifs with hv0
      · simp [hv0]
      · rw [star_neg, star_div₀, Complex.star_def, Complex.conj_ofReal, neg_mul,
          div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow]
        have hne : (‖v e0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
        field_simp [hne]; simp
    have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr_sq : r ^ 2 = ∑ i : Fin m, ‖v i‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnw2_eq : nw2 = 2 * r * (r + ‖v e0‖) := by
      have hterm (i : Fin m) : ‖w i‖ ^ 2 =
          ‖v i‖ ^ 2 + if i = e0 then r ^ 2 + 2 * r * ‖v e0‖ else 0 := by
        dsimp only [w]
        by_cases hi : i = e0
        · subst hi
          simp only [↓reduceIte, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
            Complex.normSq_ofReal, show Complex.normSq α = 1 by
              rw [← Complex.sq_norm, hα_norm, one_pow], one_mul]
          have hcross : (v e0 * (starRingEnd ℂ) (α * (r : ℂ))).re = -(r * ‖v e0‖) := by
            rw [map_mul, Complex.conj_ofReal]
            have h1 : v e0 * (star α * (r : ℂ)) = (r : ℂ) * (star α * v e0) := by ring
            rw [show starRingEnd ℂ α = star α from rfl, h1, hre_αv]; simp
          rw [hcross]; ring
        · simp [hi]
      calc
        nw2 = ∑ i : Fin m, (‖v i‖ ^ 2 + if i = e0 then r ^ 2 + 2 * r * ‖v e0‖ else 0) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (∑ i : Fin m, ‖v i‖ ^ 2) + (r ^ 2 + 2 * r * ‖v e0‖) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ e0]; simp
        _ = 2 * r * (r + ‖v e0‖) := by rw [← hr_sq]; ring
    have hnw2_pos : 0 < nw2 := by rw [hnw2_eq]; positivity
    have hdot : ∑ k : Fin m, star (w k) * v k = ((r * (r + ‖v e0‖) : ℝ) : ℂ) := by
      have hterm (k : Fin m) : star (w k) * v k =
          ((‖v k‖ ^ 2 : ℝ) : ℂ) + if k = e0 then ((r * ‖v e0‖ : ℝ) : ℂ) else 0 := by
        dsimp only [w]
        by_cases hk : k = e0
        · subst hk
          simp only [↓reduceIte, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
            sub_mul]
          rw [Complex.conj_mul', ← Complex.ofReal_pow,
            show (starRingEnd ℂ α) * (r : ℂ) * v e0 = (r : ℂ) * (star α * v e0) by
              change star α * (r : ℂ) * v e0 = _; ring, hre_αv]
          push_cast; ring
        · simp only [hk, ↓reduceIte, sub_zero, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_pow, add_zero]
      calc
        ∑ k : Fin m, star (w k) * v k
          = ∑ k : Fin m, (((‖v k‖ ^ 2 : ℝ) : ℂ) +
              if k = e0 then ((r * ‖v e0‖ : ℝ) : ℂ) else 0) :=
              Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = (∑ k : Fin m, ((‖v k‖ ^ 2 : ℝ) : ℂ)) + ((r * ‖v e0‖ : ℝ) : ℂ) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ e0]; simp
        _ = ((r * (r + ‖v e0‖) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_sum, ← hr_sq]; push_cast; ring
    have hHv : (1 - ((2 / nw2 : ℝ) : ℂ) • Matrix.of (fun i j ↦ w i * star (w j))) *ᵥ v =
        (α * (r : ℂ)) • Pi.single e0 1 := by
      funext i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, of_apply]
      have hsum : ∑ k : Fin m, w i * star (w k) * v k =
          w i * ((r * (r + ‖v e0‖) : ℝ) : ℂ) := by
        rw [← hdot, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      have hcancel : ((2 / nw2 : ℝ) : ℂ) * (w i * ((r * (r + ‖v e0‖) : ℝ) : ℂ)) = w i := by
        rw [hnw2_eq]
        have hne1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        have hne2 : (r : ℂ) + (‖v e0‖ : ℂ) ≠ 0 := by
          have : 0 < r + ‖v e0‖ := by positivity
          exact_mod_cast this.ne'
        push_cast
        field_simp [hne1, hne2]
      rw [hcancel]
      by_cases hi : i = e0
      · subst hi; simp [w]
      · simp [w, hi]
    rw [← Matrix.mulVec_mulVec, hHv]
    funext i
    by_cases hi : i = e0
    · subst hi
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        ↓reduceIte]
      rw [← mul_assoc, hα_mul, one_mul]
    · simp [Matrix.mulVec_diagonal, hi]

private lemma measurable_householderUnitary {m : ℕ} (hm : 0 < m) :
    Measurable (fun v : Fin m → ℂ ↦ (householderUnitary hm v : Matrix (Fin m) (Fin m) ℂ)) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  let e0 : Fin m := ⟨0, hm⟩
  have hr : Measurable (fun v : Fin m → ℂ ↦ Real.sqrt (∑ k : Fin m, ‖v k‖ ^ 2)) := by
    fun_prop
  have hα : Measurable (fun v : Fin m → ℂ ↦
      if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) :=
    Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const (by fun_prop)
  have hw (k : Fin m) : Measurable (fun v : Fin m → ℂ ↦
      v k - if k = e0 then (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) *
        ((Real.sqrt (∑ l : Fin m, ‖v l‖ ^ 2) : ℝ) : ℂ) else 0) := by
    by_cases hk : k = e0
    · simp only [hk, ↓reduceIte]
      exact (by fun_prop : Measurable fun v : Fin m → ℂ ↦ v e0).sub
        (hα.mul (Complex.continuous_ofReal.measurable.comp hr))
    · simp only [hk, ↓reduceIte, sub_zero]; fun_prop
  have hnw2 : Measurable (fun v : Fin m → ℂ ↦
      ∑ k : Fin m, ‖v k - if k = e0 then
        (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) *
        ((Real.sqrt (∑ l : Fin m, ‖v l‖ ^ 2) : ℝ) : ℂ) else 0‖ ^ 2) :=
    Finset.measurable_sum _ fun k _ ↦ (continuous_norm.measurable.comp (hw k)).pow_const 2
  have hbranch : Measurable (fun v : Fin m → ℂ ↦
      ((Matrix.diagonal (fun a : Fin m ↦ if a = e0 then
          star (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) else 1)) *
        (1 - ((2 / (∑ k : Fin m, ‖v k - if k = e0 then
            (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) *
            ((Real.sqrt (∑ l : Fin m, ‖v l‖ ^ 2) : ℝ) : ℂ) else 0‖ ^ 2) : ℝ) : ℂ) •
          Matrix.of (fun a b ↦
            (v a - if a = e0 then (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) *
              ((Real.sqrt (∑ l : Fin m, ‖v l‖ ^ 2) : ℝ) : ℂ) else 0) *
            star (v b - if b = e0 then (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) *
              ((Real.sqrt (∑ l : Fin m, ‖v l‖ ^ 2) : ℝ) : ℂ) else 0)))) i j) := by
    simp_rw [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.mul ?_ ?_
    · by_cases hik : i = k
      · simp only [hik, ↓reduceIte]
        by_cases hk0 : k = e0
        · simp only [hk0, ↓reduceIte]; exact Complex.continuous_conj.measurable.comp hα
        · simp only [hk0, ↓reduceIte]; exact measurable_const
      · simp only [hik, ↓reduceIte]; exact measurable_const
    · refine measurable_const.sub (Measurable.mul ?_ ?_)
      · exact Complex.continuous_ofReal.measurable.comp (measurable_const.div hnw2)
      · exact (hw k).mul (Complex.continuous_conj.measurable.comp (hw j))
  have hfun : (fun v : Fin m → ℂ ↦ (householderUnitary hm v : Matrix (Fin m) (Fin m) ℂ) i j) =
      fun v ↦ if Real.sqrt (∑ k : Fin m, ‖v k‖ ^ 2) = 0 then (1 : Matrix (Fin m) (Fin m) ℂ) i j
      else ((Matrix.diagonal (fun a : Fin m ↦ if a = e0 then
          star (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) else 1)) *
        (1 - ((2 / (∑ k : Fin m, ‖v k - if k = e0 then
            (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) *
            ((Real.sqrt (∑ l : Fin m, ‖v l‖ ^ 2) : ℝ) : ℂ) else 0‖ ^ 2) : ℝ) : ℂ) •
          Matrix.of (fun a b ↦
            (v a - if a = e0 then (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) *
              ((Real.sqrt (∑ l : Fin m, ‖v l‖ ^ 2) : ℝ) : ℂ) else 0) *
            star (v b - if b = e0 then (if v e0 = 0 then (1 : ℂ) else -(v e0 / (‖v e0‖ : ℂ))) *
              ((Real.sqrt (∑ l : Fin m, ‖v l‖ ^ 2) : ℝ) : ℂ) else 0)))) i j := by
    funext v
    unfold householderUnitary
    dsimp only
    split_ifs <;> rfl
  rw [hfun]
  exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const hbranch

/-- Matrix block embedding `A ↦ diag(1, A)`. -/
private def blockMat {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (0 : ℂ) (fun j' ↦ A i' j') j)
      i

private lemma blockMat_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    blockMat A * blockMat B = blockMat (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockMat, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma blockMat_star {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    star (blockMat A) = blockMat (star A) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockMat]

private lemma blockMat_one {m : ℕ} : blockMat (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockMat, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm]

/-- Block-diagonal unitary embedding `U ↦ diag(1, U)` from `U(m)` to `U(m + 1)`. -/
private def blockUnitary {m : ℕ} (U : unitaryGroup (Fin m) ℂ) : unitaryGroup (Fin (m + 1)) ℂ :=
  ⟨blockMat (U : Matrix (Fin m) (Fin m) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff', blockMat_star, blockMat_mul,
      Unitary.coe_star_mul_self, blockMat_one]⟩

private lemma blockUnitary_mul_conj {m : ℕ} (U : unitaryGroup (Fin m) ℂ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    let R := (blockUnitary U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * M *
      star (blockUnitary U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    R 0 0 = M 0 0 ∧
    (∀ i : Fin m, R i.succ 0 = ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ fun k ↦ M k.succ 0) i) ∧
    (∀ j : Fin m, R 0 j.succ =
      ((fun k : Fin m ↦ M 0 k.succ) ᵥ* star (U : Matrix (Fin m) (Fin m) ℂ)) j) ∧
    R.submatrix Fin.succ Fin.succ =
      (U : Matrix (Fin m) (Fin m) ℂ) * M.submatrix Fin.succ Fin.succ *
        star (U : Matrix (Fin m) (Fin m) ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [blockUnitary, blockMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose]
  · intro i
    simp [blockUnitary, blockMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose,
      Matrix.mulVec, dotProduct]
  · intro j
    simp [blockUnitary, blockMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose,
      Matrix.vecMul, dotProduct]
  · ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, blockUnitary, blockMat,
      of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add, Matrix.star_eq_conjTranspose,
      conjTranspose_apply, star_zero, mul_zero]

/-- Recursive Householder tridiagonalizing unitary for an `n × n` matrix, fixing `e₀`
when `n ≥ 1`. -/
private def tridiagUnitary : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ → unitaryGroup (Fin n) ℂ
  | 0, _ => 1
  | 1, _ => 1
  | m + 2, M =>
    let v : Fin (m + 1) → ℂ := fun i ↦ M i.succ 0
    let U₁ : unitaryGroup (Fin (m + 1)) ℂ := householderUnitary (Nat.succ_pos m) v
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * M.submatrix Fin.succ Fin.succ *
        star (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    let U₂ : unitaryGroup (Fin (m + 1)) ℂ := tridiagUnitary (m + 1) M₁
    blockUnitary (U₂ * U₁)

private lemma tridiagUnitary_mulVec_zero :
    ∀ (n : ℕ) (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ),
      (tridiagUnitary n M : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single ⟨0, hn⟩ 1 =
        Pi.single ⟨0, hn⟩ 1
  | 0, hn, _ => absurd hn (lt_irrefl 0)
  | 1, _, _ => by
      funext i; rw [Fin.eq_zero i]; simp [tridiagUnitary]
  | m + 2, _, M => by
      funext i
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
        simp [tridiagUnitary, blockUnitary, blockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma continuous_conjTranspose_mat {n : ℕ} :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦ Aᴴ) :=
  continuous_matrix fun i j ↦
    Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))

private lemma measurable_matrix_mul {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin n) (Fin n) ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x * g x) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp_rw [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    ((Matrix.measurable_apply (i := i) (j := k)).comp hf).mul
      ((Matrix.measurable_apply (i := k) (j := j)).comp hg)

private lemma measurable_matrix_star {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin n) (Fin n) ℂ} (hf : Measurable f) :
    Measurable (fun x ↦ star (f x)) :=
  Matrix.measurable_iff.mpr fun i j ↦
    Complex.continuous_conj.measurable.comp
      ((Matrix.measurable_apply (i := j) (j := i)).comp hf)

private lemma measurable_tridiagUnitary :
    ∀ n : ℕ, Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦
      (tridiagUnitary n M : Matrix (Fin n) (Fin n) ℂ))
  | 0 => measurable_const
  | 1 => measurable_const
  | m + 2 => by
    have hv : Measurable (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ ↦
        fun i : Fin (m + 1) ↦ M i.succ 0) :=
      Measurable.of_eval fun i ↦ Matrix.measurable_apply (i := i.succ) (j := 0)
    have hU₁ : Measurable (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ ↦
        (householderUnitary (Nat.succ_pos m) (fun i : Fin (m + 1) ↦ M i.succ 0) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :=
      (measurable_householderUnitary (Nat.succ_pos m)).comp hv
    have hsub : Measurable (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ ↦
        M.submatrix Fin.succ Fin.succ) :=
      Matrix.measurable_iff.mpr fun i j ↦ Matrix.measurable_apply (i := i.succ) (j := j.succ)
    have hM₁ : Measurable (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ ↦
        (householderUnitary (Nat.succ_pos m) (fun i : Fin (m + 1) ↦ M i.succ 0) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * M.submatrix Fin.succ Fin.succ *
        star (householderUnitary (Nat.succ_pos m) (fun i : Fin (m + 1) ↦ M i.succ 0) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :=
      measurable_matrix_mul (measurable_matrix_mul hU₁ hsub) (measurable_matrix_star hU₁)
    have hU₂ : Measurable (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ ↦
        (tridiagUnitary (m + 1)
          ((householderUnitary (Nat.succ_pos m) (fun i : Fin (m + 1) ↦ M i.succ 0) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * M.submatrix Fin.succ Fin.succ *
            star (householderUnitary (Nat.succ_pos m) (fun i : Fin (m + 1) ↦ M i.succ 0) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :=
      (measurable_tridiagUnitary (m + 1)).comp hM₁
    have hprod : Measurable (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ ↦
        (tridiagUnitary (m + 1)
          ((householderUnitary (Nat.succ_pos m) (fun i : Fin (m + 1) ↦ M i.succ 0) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * M.submatrix Fin.succ Fin.succ *
            star (householderUnitary (Nat.succ_pos m) (fun i : Fin (m + 1) ↦ M i.succ 0) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        (householderUnitary (Nat.succ_pos m) (fun i : Fin (m + 1) ↦ M i.succ 0) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :=
      measurable_matrix_mul hU₂ hU₁
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact (Matrix.measurable_apply (i := i') (j := j')).comp hprod

/-- Recursive Householder tridiagonalization `M ↦ V(M) * M * V(M)ᴴ`. -/
private def tridiagConj (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (tridiagUnitary n M : Matrix (Fin n) (Fin n) ℂ) * M *
    star (tridiagUnitary n M : Matrix (Fin n) (Fin n) ℂ)

private lemma measurable_tridiagConj (n : ℕ) : Measurable (tridiagConj n) := by
  have hU := measurable_tridiagUnitary n
  exact measurable_matrix_mul (measurable_matrix_mul hU measurable_id) (measurable_matrix_star hU)

/-- Bordering an `(m+1) × (m+1)` matrix by top-left entry `a₀` and first subdiagonal `b₀`. -/
private def borderTridiag (m : ℕ) (a₀ b₀ : ℝ)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (a₀ : ℂ) (fun j' ↦ if j' = 0 then (b₀ : ℂ) else 0) j)
      (fun i' ↦ Fin.cases (if i' = 0 then (b₀ : ℂ) else 0) (fun j' ↦ B i' j') j)
      i

private lemma borderTridiag_realTridiagMatrix (m : ℕ) (a₀ b₀ : ℝ)
    (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    borderTridiag m a₀ b₀ (realTridiagMatrix (m + 1) a b) =
      realTridiagMatrix (m + 2) (Fin.cons a₀ a) (Fin.cons b₀ b) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [borderTridiag, realTridiagMatrix, realTridiagMatrixReal]
  · simp only [borderTridiag, of_apply, Fin.cases_zero, Fin.cases_succ, realTridiagMatrix,
      realTridiagMatrixReal, map_apply]
    by_cases hj : j' = 0
    · subst hj; simp
    · have hjne : (0 : Fin (m + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      have hj1 : ¬ (0 : Fin (m + 2)).val + 1 = j'.succ.val := by
        intro h; apply hj; ext; simp at h; omega
      have hj2 : ¬ j'.succ.val + 1 = (0 : Fin (m + 2)).val := by simp
      rw [ite_eq_right hj, ite_eq_right hjne, dite_eq_right hj1, dite_eq_right hj2]
      simp
  · simp only [borderTridiag, of_apply, Fin.cases_zero, Fin.cases_succ, realTridiagMatrix,
      realTridiagMatrixReal, map_apply]
    by_cases hi : i' = 0
    · subst hi; simp
    · have hine : i'.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero i'
      have hi1 : ¬ i'.succ.val + 1 = (0 : Fin (m + 2)).val := by simp
      have hi2 : ¬ (0 : Fin (m + 2)).val + 1 = i'.succ.val := by
        intro h; apply hi; ext; simp at h; omega
      rw [ite_eq_right hi, ite_eq_right hine, dite_eq_right hi1, dite_eq_right hi2]
      simp
  · simp only [borderTridiag, of_apply, Fin.cases_succ, realTridiagMatrix, realTridiagMatrixReal,
      map_apply]
    by_cases hij : i' = j'
    · subst hij; simp
    · have hij' : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_injective _ h)
      rw [ite_eq_right hij, ite_eq_right hij']
      by_cases h1 : i'.val + 1 = j'.val
      · have h1' : i'.succ.val + 1 = j'.succ.val := by simp [h1]
        rw [dite_eq_left h1, dite_eq_left h1']
        have hidx : (⟨i'.succ.val, by omega⟩ : Fin (m + 1)) =
            (⟨i'.val, by omega⟩ : Fin m).succ := by ext; simp
        rw [hidx, Fin.cons_succ]
      · have h1' : ¬ i'.succ.val + 1 = j'.succ.val := by simp [h1]
        rw [dite_eq_right h1, dite_eq_right h1']
        by_cases h2 : j'.val + 1 = i'.val
        · have h2' : j'.succ.val + 1 = i'.succ.val := by simp [h2]
          rw [dite_eq_left h2, dite_eq_left h2']
          have hidx : (⟨j'.succ.val, by omega⟩ : Fin (m + 1)) =
              (⟨j'.val, by omega⟩ : Fin m).succ := by ext; simp
          rw [hidx, Fin.cons_succ]
        · have h2' : ¬ j'.succ.val + 1 = i'.succ.val := by simp [h2]
          rw [dite_eq_right h2, dite_eq_right h2']

private lemma tridiagConj_succ_succ {m : ℕ} {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hM : M.IsHermitian) :
    let v : Fin (m + 1) → ℂ := fun i ↦ M i.succ 0
    let U₁ : unitaryGroup (Fin (m + 1)) ℂ := householderUnitary (Nat.succ_pos m) v
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * M.submatrix Fin.succ Fin.succ *
        star (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    tridiagConj (m + 2) M =
      borderTridiag m (M 0 0).re (Real.sqrt (∑ i : Fin (m + 1), ‖v i‖ ^ 2))
        (tridiagConj (m + 1) M₁) := by
  intro v U₁ M₁
  have hdiag0 : ((M 0 0).re : ℂ) = M 0 0 := by
    have h00 := congr_fun (congr_fun hM 0) 0
    simp only [conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at h00
    exact Complex.ext rfl (by simp; linarith)
  have hrow0 : ∀ k : Fin (m + 1), M 0 k.succ = star (v k) := fun k ↦ by
    have h := congr_fun (congr_fun hM 0) k.succ
    simpa [v, conjTranspose_apply] using h.symm
  let U₂ := tridiagUnitary (m + 1) M₁
  have hU_mul : ((U₂ * U₁ : unitaryGroup (Fin (m + 1)) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      (U₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := rfl
  have hblock := blockUnitary_mul_conj (U₂ * U₁) M
  have hU₁v : (U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ v =
      ((Real.sqrt (∑ i : Fin (m + 1), ‖v i‖ ^ 2) : ℝ) : ℂ) • Pi.single 0 1 :=
    householderUnitary_mulVec (Nat.succ_pos m) v
  have hU₂U₁v :
      ((U₂ * U₁ : unitaryGroup (Fin (m + 1)) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ v =
      ((Real.sqrt (∑ i : Fin (m + 1), ‖v i‖ ^ 2) : ℝ) : ℂ) • Pi.single 0 1 := by
    have h0 : (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := rfl
    rw [hU_mul, ← Matrix.mulVec_mulVec, hU₁v, Matrix.mulVec_smul, h0]
    exact congrArg _ (tridiagUnitary_mulVec_zero (m + 1) (Nat.succ_pos m) M₁)
  ext i j
  change ((blockUnitary (U₂ * U₁) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) * M *
    star (blockUnitary (U₂ * U₁) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)) i j =
    borderTridiag m (M 0 0).re (Real.sqrt (∑ i : Fin (m + 1), ‖v i‖ ^ 2))
      (tridiagConj (m + 1) M₁) i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rw [hblock.1]; simp [borderTridiag, hdiag0]
  · rw [hblock.2.2.1 j']
    have hstar_col :
        (fun k ↦ M 0 k.succ) ᵥ*
          star ((U₂ * U₁ : unitaryGroup (Fin (m + 1)) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
        star (((U₂ * U₁ : unitaryGroup (Fin (m + 1)) ℂ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ v) := by
      funext k
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
        Matrix.star_eq_conjTranspose, conjTranspose_apply, hrow0]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hstar_col, hU₂U₁v]
    simp only [borderTridiag, of_apply, Fin.cases_zero, Fin.cases_succ]
    by_cases hj : j' = 0
    · subst hj
      simp
    · simp [hj]
  · rw [hblock.2.1 i', hU₂U₁v]
    simp only [borderTridiag, of_apply, Fin.cases_zero, Fin.cases_succ]
    by_cases hi : i' = 0
    · subst hi; simp
    · simp [hi]
  · have hsub := congr_fun (congr_fun hblock.2.2.2 i') j'
    simp only [Matrix.submatrix_apply, hU_mul, star_mul] at hsub
    rw [hsub]
    simp only [borderTridiag, of_apply, Fin.cases_succ, tridiagConj, M₁, U₂, Matrix.mul_assoc]

/-! ### Product-measure Fubini invariance and inductive tridiagonal law -/

/-- Pushing a product measure `μ₁ × μ₂` forward by `(x, y) ↦ (f x, T x y)` when `μ₂.map (T x) = ν`
for every `x` yields `(μ₁.map f) × ν`. -/
private lemma map_prod_fiber_eq {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ₁ : Measure α} {μ₂ : Measure β} {ν : Measure δ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    {f : α → γ} {T : α → β → δ} (hf : Measurable f) (hT : Measurable (Function.uncurry T))
    (hfib : ∀ x, μ₂.map (T x) = ν) :
    (μ₁.prod μ₂).map (fun p : α × β ↦ (f p.1, T p.1 p.2)) = (μ₁.map f).prod ν := by
  have hmeas : Measurable (fun p : α × β ↦ (f p.1, T p.1 p.2)) :=
    (hf.comp measurable_fst).prodMk hT
  have _ : IsProbabilityMeasure (μ₁.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht)),
    Measure.prod_prod, Measure.map_apply hf hs]
  have hsec (x : α) :
      μ₂ (Prod.mk x ⁻¹' ((fun p : α × β ↦ (f p.1, T p.1 p.2)) ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ ν t) (f x) := by
    by_cases hfx : f x ∈ s
    · have hTx : Measurable (T x) := hT.comp (measurable_const.prodMk measurable_id)
      rw [Set.indicator_of_mem hfx, ← hfib x, Measure.map_apply hTx ht]
      congr 1; ext y; simp [hfx]
    · rw [Set.indicator_of_notMem hfx]
      have hemp : Prod.mk x ⁻¹' ((fun p : α × β ↦ (f p.1, T p.1 p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y; simp [hfx]
      rw [hemp, measure_empty]
  simp_rw [hsec]
  rw [show (fun x ↦ s.indicator (fun _ ↦ ν t) (f x)) =
      (f ⁻¹' s).indicator (fun _ ↦ ν t) by funext x; by_cases h : f x ∈ s <;> simp [h]]
  rw [lintegral_indicator (hf hs), setLIntegral_const, mul_comm]

/-- Splitting `Fin (m + 2) × Fin (m + 2)` into `(0, 0)`, the `2(m+1)` first-row/column off-diagonal
entries, and the lower-right `(m+1) × (m+1)` block. -/
private def splitGueIndex (m : ℕ) :
    Fin (m + 2) × Fin (m + 2) ≃ Unit ⊕ (Fin (m + 1) × Bool) ⊕ (Fin (m + 1) × Fin (m + 1)) where
  toFun p :=
    Fin.cases
      (Fin.cases (Sum.inl ()) (fun j' ↦ Sum.inr (Sum.inl (j', false))) p.2)
      (fun i' ↦ Fin.cases (Sum.inr (Sum.inl (i', true)))
        (fun j' ↦ Sum.inr (Sum.inr (i', j'))) p.2)
      p.1
  invFun s :=
    match s with
    | Sum.inl () => (0, 0)
    | Sum.inr (Sum.inl (k, false)) => (0, k.succ)
    | Sum.inr (Sum.inl (k, true)) => (k.succ, 0)
    | Sum.inr (Sum.inr (i', j')) => (i'.succ, j'.succ)
  left_inv p := by
    rcases p with ⟨i, j⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> rfl
  right_inv s := by
    rcases s with ⟨⟩ | (⟨k, ⟨⟩ | ⟨⟩⟩ | ⟨i', j'⟩) <;> rfl

/-- Splitting `gaussianMatrixMeasure (m + 2)` into three independent Gaussian blocks:
diagonal `(0, 0)`, first column/row `2(m+1)` entries, and lower-right `(m+1) × (m+1)` block. -/
private def splitGueArray (m : ℕ) (g : Fin (m + 2) × Fin (m + 2) → ℝ) :
    ℝ × (Fin (m + 1) × Bool → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) :=
  (g (0, 0),
   fun p ↦ if p.2 then g (p.1.succ, 0) else g (0, p.1.succ),
   fun p ↦ g (p.1.succ, p.2.succ))

private lemma map_splitGueArray (m : ℕ) :
    (gaussianMatrixMeasure (m + 2)).map (splitGueArray m) =
      (gaussianReal 0 1).prod
        ((Measure.pi fun _ : Fin (m + 1) × Bool ↦ gaussianReal 0 1).prod
          (gaussianMatrixMeasure (m + 1))) := by
  let e := splitGueIndex m
  have h1 :
      (gaussianMatrixMeasure (m + 2)).map (fun g s ↦ g (e.symm s)) =
        Measure.pi (fun _ : Unit ⊕ (Fin (m + 1) × Bool) ⊕ (Fin (m + 1) × Fin (m + 1)) ↦
          gaussianReal 0 1) := by
    rw [gaussianMatrixMeasure_def]
    have hfun : (fun (g : Fin (m + 2) × Fin (m + 2) → ℝ) s ↦ g (e.symm s)) =
        ⇑(MeasurableEquiv.piCongrLeft
          (fun _ : Unit ⊕ (Fin (m + 1) × Bool) ⊕ (Fin (m + 1) × Fin (m + 1)) ↦ ℝ) e) := by
      funext g s
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rw [hfun]
    exact (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Unit ⊕ (Fin (m + 1) × Bool) ⊕ (Fin (m + 1) × Fin (m + 1)) ↦ gaussianReal 0 1)
      e).map_eq
  have h2 := (MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : Unit ⊕ ((Fin (m + 1) × Bool) ⊕ (Fin (m + 1) × Fin (m + 1))) ↦
      gaussianReal 0 1)).map_eq
  have h3 := (MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin (m + 1) × Bool) ⊕ (Fin (m + 1) × Fin (m + 1)) ↦
      gaussianReal 0 1)).map_eq
  have hunit : (Measure.pi fun _ : Unit ↦ gaussianReal 0 1).map (fun f ↦ f ()) =
      gaussianReal 0 1 := by
    simpa using (MeasureTheory.measurePreserving_funUnique
      (gaussianReal 0 1) Unit).map_eq
  let ψ₁ : (Unit ⊕ (Fin (m + 1) × Bool) ⊕ (Fin (m + 1) × Fin (m + 1)) → ℝ) →
      (Unit → ℝ) × ((Fin (m + 1) × Bool) ⊕ (Fin (m + 1) × Fin (m + 1)) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi _
  let ψ₂ : (Unit → ℝ) × ((Fin (m + 1) × Bool) ⊕ (Fin (m + 1) × Fin (m + 1)) → ℝ) →
      ℝ × (Fin (m + 1) × Bool → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) :=
    Prod.map (fun f ↦ f ()) (MeasurableEquiv.sumPiEquivProdPi _)
  have hcomp : splitGueArray m = ψ₂ ∘ ψ₁ ∘ (fun g s ↦ g (e.symm s)) := by
    funext g
    ext
    · rfl
    · rename_i p; rcases p with ⟨k, ⟨⟩ | ⟨⟩⟩ <;> rfl
    · rename_i p; rfl
  have hmeas0 : Measurable (fun g : Fin (m + 2) × Fin (m + 2) → ℝ ↦ fun s ↦ g (e.symm s)) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (e.symm s)
  have hmeas1 : Measurable ψ₁ := (MeasurableEquiv.sumPiEquivProdPi _).measurable
  have hmeas2 : Measurable ψ₂ :=
    (measurable_pi_apply ()).prodMap (MeasurableEquiv.sumPiEquivProdPi _).measurable
  rw [hcomp, ← Measure.map_map hmeas2 (hmeas1.comp hmeas0), ← Measure.map_map hmeas1 hmeas0,
    h1, h2]
  simp only [ψ₂, ← Measure.map_prod_map _ _ (measurable_pi_apply ())
    (MeasurableEquiv.sumPiEquivProdPi _).measurable, hunit, h3, gaussianMatrixMeasure_def]

private lemma map_firstCol_norm (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) × Bool ↦ gaussianReal 0 1).map
        (fun w ↦ Real.sqrt (∑ i : Fin (m + 1),
          ‖(((w (i, false) : ℂ) - Complex.I * (w (i, true) : ℂ)) / (Real.sqrt 2 : ℝ))‖ ^ 2)) =
      chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹ := by
  have hnorm_eq (w : Fin (m + 1) × Bool → ℝ) :
      Real.sqrt (∑ i : Fin (m + 1),
        ‖(((w (i, false) : ℂ) - Complex.I * (w (i, true) : ℂ)) / (Real.sqrt 2 : ℝ))‖ ^ 2) =
      (Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 w‖ := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    have hterm (i : Fin (m + 1)) :
        ‖(((w (i, false) : ℂ) - Complex.I * (w (i, true) : ℂ)) / (Real.sqrt 2 : ℝ))‖ ^ 2 =
        (2 : ℝ)⁻¹ * (‖w (i, false)‖ ^ 2 + ‖w (i, true)‖ ^ 2) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
        Complex.sub_im, Complex.I_mul_im, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_bool, add_comm (‖w (_, true)‖ ^ 2)]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv]
  simp_rw [hnorm_eq]
  change (Measure.pi fun _ : Fin (m + 1) × Bool ↦ gaussianReal 0 1).map
      ((fun x : EuclideanSpace ℝ (Fin (m + 1) × Bool) ↦ (Real.sqrt 2)⁻¹ * ‖x‖) ∘
        WithLp.toLp 2) = _
  rw [← Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable,
    map_pi_eq_stdGaussian, stdGaussian_map_const_mul_norm _ (by positivity)]
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1) × Bool)) = 2 * (m + 1) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  rw [hrank]; push_cast; rfl

/-- **Dumitriu--Edelman tridiagonalization for `GUE`**: the recursive Householder conjugate
`tridiagConj n (unscaledGueMatrix n g)` has the exact distribution of `realTridiagMatrix n a b`
under `tridiagMeasure n`. -/
private theorem map_tridiagConj_unscaledGueMatrix (n : ℕ) (hn : 1 ≤ n) :
    (gaussianMatrixMeasure n).map (fun g ↦ tridiagConj n (unscaledGueMatrix n g)) =
      (tridiagMeasure n).map (fun p ↦ realTridiagMatrix n p.1 p.2) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : (fun g : Fin 1 × Fin 1 → ℝ ↦ tridiagConj 1 (unscaledGueMatrix 1 g)) =
          (fun a : Fin 1 → ℝ ↦ realTridiagMatrix 1 a Fin.elim0) ∘
            (fun g _ ↦ g (0, 0)) := by
        funext g
        ext i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        simp [tridiagConj, tridiagUnitary, unscaledGueMatrix, realTridiagMatrix,
          realTridiagMatrixReal]
      have hmap_a : (gaussianMatrixMeasure 1).map (fun g (_ : Fin 1) ↦ g (0, 0)) =
          Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1 := by
        let e : Fin 1 × Fin 1 ≃ Fin 1 :=
          { toFun := fun _ ↦ 0
            invFun := fun _ ↦ (0, 0)
            left_inv := fun ⟨i, j⟩ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]
            right_inv := fun i ↦ by rw [Fin.eq_zero i] }
        rw [gaussianMatrixMeasure_def]
        have hfun : (fun (g : Fin 1 × Fin 1 → ℝ) (_ : Fin 1) ↦ g (0, 0)) =
            ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 1 ↦ ℝ) e) := by
          funext g s
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, e]
        rw [hfun]
        exact (MeasureTheory.measurePreserving_piCongrLeft
          (fun _ : Fin 1 ↦ gaussianReal 0 1) e).map_eq
      have hmeas_tr1 : Measurable (fun a : Fin 1 → ℝ ↦ realTridiagMatrix 1 a Fin.elim0) :=
        (continuous_realTridiagMatrix 1).measurable.comp
          (measurable_id.prodMk measurable_const)
      rw [h1, ← Measure.map_map hmeas_tr1 (Measurable.of_eval fun _ ↦ measurable_pi_apply (0, 0)),
        hmap_a]
      have h2 : (fun p : (Fin 1 → ℝ) × (Fin 0 → ℝ) ↦ realTridiagMatrix 1 p.1 p.2) =
          (fun a : Fin 1 → ℝ ↦ realTridiagMatrix 1 a Fin.elim0) ∘ Prod.fst := by
        funext ⟨a, b⟩
        congr 1; funext i; exact Fin.elim0 i
      rw [h2, ← Measure.map_map hmeas_tr1 measurable_fst, tridiagMeasure, Measure.map_fst_prod]
      simp
    | succ m =>
      have hih := ih (Nat.succ_pos m)
      let vOf (w : Fin (m + 1) × Bool → ℝ) : Fin (m + 1) → ℂ :=
        fun i ↦ ((w (i, false) : ℂ) - Complex.I * (w (i, true) : ℂ)) / (Real.sqrt 2 : ℝ)
      let rOf (w : Fin (m + 1) × Bool → ℝ) : ℝ :=
        Real.sqrt (∑ i : Fin (m + 1), ‖vOf w i‖ ^ 2)
      let U₁Of (w : Fin (m + 1) × Bool → ℝ) : unitaryGroup (Fin (m + 1)) ℂ :=
        householderUnitary (Nat.succ_pos m) (vOf w)
      let F : ℝ × (Fin (m + 1) × Bool → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) →
          (ℝ × ℝ) × Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        fun q ↦ ((q.1, rOf q.2.1),
          tridiagConj (m + 1)
            ((U₁Of q.2.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
              unscaledGueMatrix (m + 1) q.2.2 *
              star (U₁Of q.2.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)))
      have hfactor :
          (fun g ↦ tridiagConj (m + 2) (unscaledGueMatrix (m + 2) g)) =
          (fun q : (ℝ × ℝ) × Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦
            borderTridiag m q.1.1 q.1.2 q.2) ∘ F ∘ splitGueArray m := by
        funext g
        have hstep := tridiagConj_succ_succ (isHermitian_unscaledGueMatrix (m + 2) g)
        have hv_eq : (fun i : Fin (m + 1) ↦ unscaledGueMatrix (m + 2) g i.succ 0) =
            vOf (splitGueArray m g).2.1 :=
          funext fun i ↦ by simp [unscaledGueMatrix, vOf, splitGueArray, Fin.succ_ne_zero]
        have hsub_eq : (unscaledGueMatrix (m + 2) g).submatrix Fin.succ Fin.succ =
            unscaledGueMatrix (m + 1) (splitGueArray m g).2.2 := by
          ext i j; simp [unscaledGueMatrix, splitGueArray, Fin.succ_inj, Fin.succ_lt_succ_iff]
        have h00_eq : (unscaledGueMatrix (m + 2) g 0 0).re = (splitGueArray m g).1 := by
          simp [unscaledGueMatrix, splitGueArray]
        dsimp only [Function.comp_apply, F]; rw [hstep, h00_eq, hv_eq, hsub_eq]
      have hmeas_border : Measurable (fun q : (ℝ × ℝ) × Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦
          borderTridiag m q.1.1 q.1.2 q.2) := by
        refine Matrix.measurable_iff.mpr fun i j ↦ ?_
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · exact Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_fst)
        · by_cases hj : j' = 0 <;>
            simp only [borderTridiag, of_apply, Fin.cases_zero, Fin.cases_succ, hj, ↓reduceIte]
          · exact Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_fst)
          · exact measurable_const
        · by_cases hi : i' = 0 <;>
            simp only [borderTridiag, of_apply, Fin.cases_zero, Fin.cases_succ, hi, ↓reduceIte]
          · exact Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_fst)
          · exact measurable_const
        · exact (Matrix.measurable_apply (i := i') (j := j')).comp measurable_snd
      have hmeas_vOf : Measurable vOf := Measurable.of_eval fun i ↦ by dsimp only [vOf]; fun_prop
      have hmeas_rOf : Measurable rOf := Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun i _ ↦
          (continuous_norm.measurable.comp ((measurable_pi_apply i).comp hmeas_vOf)).pow_const 2)
      have hmeas_U₁Of : Measurable (fun w ↦ (U₁Of w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :=
        (measurable_householderUnitary (Nat.succ_pos m)).comp hmeas_vOf
      have hmeas_T : Measurable
          (fun p : (Fin (m + 1) × Bool → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) ↦
            tridiagConj (m + 1)
              ((U₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                unscaledGueMatrix (m + 1) p.2 *
                star (U₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))) := by
        have hU₁p : Measurable
            (fun p : (Fin (m + 1) × Bool → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) ↦
              (U₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :=
          hmeas_U₁Of.comp measurable_fst
        have hGp : Measurable
            (fun p : (Fin (m + 1) × Bool → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) ↦
              unscaledGueMatrix (m + 1) p.2) :=
          (continuous_unscaledGueMatrix (m + 1)).measurable.comp measurable_snd
        exact (measurable_tridiagConj (m + 1)).comp
          (measurable_matrix_mul (measurable_matrix_mul hU₁p hGp) (measurable_matrix_star hU₁p))
      have hmeas_F : Measurable F :=
        (measurable_fst.prodMk (hmeas_rOf.comp (measurable_fst.comp measurable_snd))).prodMk
          (hmeas_T.comp measurable_snd)
      have hmeas_split : Measurable (splitGueArray m) := by
        refine (measurable_pi_apply (0, 0)).prodMk (Measurable.prodMk ?_ ?_)
        · refine Measurable.of_eval fun p ↦ ?_
          rcases p with ⟨k, ⟨⟩ | ⟨⟩⟩ <;> exact measurable_pi_apply _
        · exact Measurable.of_eval fun p ↦ measurable_pi_apply _
      rw [hfactor, ← Measure.map_map hmeas_border (hmeas_F.comp hmeas_split),
        ← Measure.map_map hmeas_F hmeas_split, map_splitGueArray m]
      have hfib (w : Fin (m + 1) × Bool → ℝ) :
          (gaussianMatrixMeasure (m + 1)).map
            (fun g' ↦ tridiagConj (m + 1)
              ((U₁Of w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * unscaledGueMatrix (m + 1) g' *
                star (U₁Of w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))) =
          (tridiagMeasure (m + 1)).map (fun p ↦ realTridiagMatrix (m + 1) p.1 p.2) := by
        have hconj_meas : Measurable (fun g' ↦
            (U₁Of w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * unscaledGueMatrix (m + 1) g' *
              star (U₁Of w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :=
          ((continuous_const.mul (continuous_unscaledGueMatrix (m + 1))).mul
            continuous_const).measurable
        change (gaussianMatrixMeasure (m + 1)).map
          (tridiagConj (m + 1) ∘ fun g' ↦
            (U₁Of w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * unscaledGueMatrix (m + 1) g' *
              star (U₁Of w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) = _
        rw [← Measure.map_map (measurable_tridiagConj (m + 1)) hconj_meas,
          map_unscaledGueMatrix_conj_unitary (U₁Of w),
          Measure.map_map (measurable_tridiagConj (m + 1))
            (continuous_unscaledGueMatrix (m + 1)).measurable]
        exact hih
      have hinner :
          ((Measure.pi fun _ : Fin (m + 1) × Bool ↦ gaussianReal 0 1).prod
            (gaussianMatrixMeasure (m + 1))).map
            (fun p ↦ (rOf p.1, tridiagConj (m + 1)
              ((U₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                unscaledGueMatrix (m + 1) p.2 *
                star (U₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)))) =
          (chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹).prod
            ((tridiagMeasure (m + 1)).map (fun p ↦ realTridiagMatrix (m + 1) p.1 p.2)) := by
        have _ : IsProbabilityMeasure
            ((tridiagMeasure (m + 1)).map (fun p ↦ realTridiagMatrix (m + 1) p.1 p.2)) :=
          (Measure.isProbabilityMeasure_map_iff
            (continuous_realTridiagMatrix (m + 1)).measurable.aemeasurable).mpr inferInstance
        rw [map_prod_fiber_eq hmeas_rOf hmeas_T hfib, map_firstCol_norm m]
      have hF_eq :
          F = (fun q : ℝ × (ℝ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ↦ ((q.1, q.2.1), q.2.2)) ∘
            Prod.map id
              (fun p : (Fin (m + 1) × Bool → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) ↦
                (rOf p.1, tridiagConj (m + 1)
                  ((U₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                    unscaledGueMatrix (m + 1) p.2 *
                    star (U₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)))) := rfl
      have hmeas_reassoc : Measurable (fun q : ℝ × (ℝ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ↦
          ((q.1, q.2.1), q.2.2)) := by fun_prop
      have hmeas_inner : Measurable
          (fun p : (Fin (m + 1) × Bool → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) ↦
            (rOf p.1, tridiagConj (m + 1)
              ((U₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
                unscaledGueMatrix (m + 1) p.2 *
                star (U₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)))) :=
        (hmeas_rOf.comp measurable_fst).prodMk hmeas_T
      rw [hF_eq, ← Measure.map_map hmeas_reassoc (measurable_id.prodMap hmeas_inner),
        ← Measure.map_prod_map _ _ measurable_id hmeas_inner, Measure.map_id, hinner]
      have hcons_a :
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1)).map
            (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ Fin.cons p.1 p.2) =
          Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 1 := by
        have hfun : (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ Fin.cons p.1 p.2) =
            ⇑(Fin.consEquiv fun _ : Fin (m + 2) ↦ ℝ) := funext fun ⟨_, _⟩ ↦ rfl
        rw [hfun]
        simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
          Fin.zero_succAbove] using
          (MeasureTheory.measurePreserving_piFinSuccAbove
            (fun _ : Fin (m + 2) ↦ gaussianReal 0 1) 0).symm.map_eq
      have hcons_b :
          ((chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹).prod
            (Measure.pi fun j : Fin m ↦
              chiMeasure (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹)).map
            (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons p.1 p.2) =
          Measure.pi fun j : Fin (m + 1) ↦
            chiMeasure (2 * ((m + 1 - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹ := by
        have _ : ∀ j : Fin (m + 1),
            IsProbabilityMeasure
              (chiMeasure (2 * ((m + 1 - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) :=
          fun j ↦ isProbabilityMeasure_chiMeasure (by positivity) (by positivity)
        have hfun : (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons p.1 p.2) =
            ⇑(Fin.consEquiv fun _ : Fin (m + 1) ↦ ℝ) := funext fun ⟨_, _⟩ ↦ rfl
        rw [hfun]
        have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun j : Fin (m + 1) ↦ chiMeasure (2 * ((m + 1 - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹)
          0).symm.map_eq
        simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
          Fin.zero_succAbove, Nat.succ_sub_succ_eq_sub] using hmp
      have _ : IsProbabilityMeasure
          (chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) :=
        isProbabilityMeasure_chiMeasure (by positivity) (by positivity)
      have htrid_split :
          tridiagMeasure (m + 2) =
          ((gaussianReal 0 1).prod
            ((chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹).prod
              (tridiagMeasure (m + 1)))).map
            (fun q : ℝ × ℝ × ((Fin (m + 1) → ℝ) × (Fin (m + 1 - 1) → ℝ)) ↦
              (Fin.cons q.1 q.2.2.1, Fin.cons q.2.1 q.2.2.2)) := by
        change (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 1).prod
          (Measure.pi fun j : Fin (m + 1) ↦
            chiMeasure (2 * ((m + 1 - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) = _
        have _ : ∀ j : Fin m,
            IsProbabilityMeasure (chiMeasure (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) :=
          fun j ↦ isProbabilityMeasure_chiMeasure (by positivity) (by positivity)
        have hmc1 : Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
            Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
          Measurable.of_eval fun i ↦ Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
            (fun j ↦ by simp only [Fin.cons_succ]; fun_prop) i
        have hmc2 : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
            Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
          Measurable.of_eval fun i ↦ Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
            (fun j ↦ by simp only [Fin.cons_succ]; fun_prop) i
        rw [← hcons_a, ← hcons_b, Measure.map_prod_map _ _ hmc1 hmc2]
        set μa₀ := gaussianReal 0 1
        set μa := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
        set μb₀ := chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹
        set μb := Measure.pi fun j : Fin m ↦
          chiMeasure (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹
        have hstep1 : MeasurePreserving
            (fun r : ℝ × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦ (r.2.1, (r.1, r.2.2)))
            (μb₀.prod (μa.prod μb)) (μa.prod (μb₀.prod μb)) :=
          (MeasureTheory.measurePreserving_prodAssoc μa μb₀ μb).comp
            (((Measure.measurePreserving_swap (μ := μb₀) (ν := μa)).prod
              (MeasurePreserving.id μb)).comp
              (MeasureTheory.measurePreserving_prodAssoc μb₀ μa μb).symm)
        have hre : (μa₀.prod (μb₀.prod (μa.prod μb))).map
            (fun q : ℝ × ℝ × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦
              ((q.1, q.2.2.1), (q.2.1, q.2.2.2))) =
            (μa₀.prod μa).prod (μb₀.prod μb) :=
          ((MeasureTheory.measurePreserving_prodAssoc μa₀ μa (μb₀.prod μb)).symm.comp
            ((MeasurePreserving.id μa₀).prod hstep1)).map_eq
        rw [← hre, Measure.map_map (hmc1.prodMap hmc2) (by fun_prop)]
        rfl
      have hmeas_trid : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1 - 1) → ℝ) ↦
          realTridiagMatrix (m + 1) p.1 p.2) := (continuous_realTridiagMatrix (m + 1)).measurable
      have hmeas_qcons : Measurable
          (fun q : ℝ × ℝ × ((Fin (m + 1) → ℝ) × (Fin (m + 1 - 1) → ℝ)) ↦
            (Fin.cons (α := fun _ ↦ ℝ) q.1 q.2.2.1,
              Fin.cons (α := fun _ : Fin (m + 1) ↦ ℝ) q.2.1 q.2.2.2)) :=
        Measurable.prodMk
          (Measurable.of_eval fun i ↦ Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
            (fun j ↦ by simp only [Fin.cons_succ]; fun_prop) i)
          (Measurable.of_eval fun i ↦ Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
            (fun j ↦ by simp only [Fin.cons_succ]; fun_prop) i)
      rw [htrid_split,
        Measure.map_map (continuous_realTridiagMatrix (m + 2)).measurable hmeas_qcons]
      have hlift1 :
          (chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹).prod
            ((tridiagMeasure (m + 1)).map (fun p ↦ realTridiagMatrix (m + 1) p.1 p.2)) =
          ((chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹).prod (tridiagMeasure (m + 1))).map
            (Prod.map id (fun p ↦ realTridiagMatrix (m + 1) p.1 p.2)) := by
        rw [← Measure.map_prod_map _ _ measurable_id hmeas_trid, Measure.map_id]
      have hlift2 :
          (gaussianReal 0 1).prod
            (((chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹).prod
              (tridiagMeasure (m + 1))).map
                (Prod.map id (fun p ↦ realTridiagMatrix (m + 1) p.1 p.2))) =
          ((gaussianReal 0 1).prod
            ((chiMeasure (2 * ((m + 1 : ℕ) : ℝ)) (Real.sqrt 2)⁻¹).prod
              (tridiagMeasure (m + 1)))).map
            (Prod.map id (Prod.map id (fun p ↦ realTridiagMatrix (m + 1) p.1 p.2))) := by
        rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hmeas_trid),
          Measure.map_id]
      rw [hlift1, hlift2, Measure.map_map hmeas_border hmeas_reassoc,
        Measure.map_map (hmeas_border.comp hmeas_reassoc)
          (measurable_id.prodMap (measurable_id.prodMap hmeas_trid))]
      congr 1; funext ⟨a₀, b₀, a, b⟩
      exact borderTridiag_realTridiagMatrix m a₀ b₀ a b

/-- Continuous projection onto the Hermitian subspace, fixing every Hermitian matrix. -/
private def hermPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    {A : Matrix (Fin n) (Fin n) ℂ // A.IsHermitian} :=
  ⟨(((2 : ℝ)⁻¹ : ℝ) : ℂ) • (M + Mᴴ), by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal ((2 : ℝ)⁻¹), Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]⟩

private lemma eigenvalues₀_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

private lemma hermPart_eq_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    (hermPart M).val = M := by
  ext i j
  have hij := congr_fun (congr_fun hM.eq i) j
  simp only [hermPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hij]
  push_cast; ring

private lemma eigenvalues₀_hermPart {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    (hermPart M).property.eigenvalues₀ = hM.eigenvalues₀ :=
  eigenvalues₀_congr (hermPart M).property hM (hermPart_eq_self hM)

private lemma measurable_hermEv (n : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (hermPart M).property.eigenvalues₀) := by
  have hcont : Continuous (hermPart (n := n)) := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin n) ℂ ↦
      (((2 : ℝ)⁻¹ : ℝ) : ℂ)).smul (continuous_id.add continuous_conjTranspose_mat)
  exact (Matrix.continuous_eigenvalues₀.comp hcont).measurable

/-- Joint ordered eigenvalues of `unscaledGueMatrix n` equal those of `realTridiagMatrix n`
under `tridiagMeasure n`. -/
theorem map_eigenvalues₀_unscaledGueMatrix_eq_tridiag (n : ℕ) (hn : 1 ≤ n) :
    (gaussianMatrixMeasure n).map (fun g ↦ (isHermitian_unscaledGueMatrix n g).eigenvalues₀) =
      (tridiagMeasure n).map (fun p ↦ (isHermitian_realTridiagMatrix n p.1 p.2).eigenvalues₀) := by
  let ev := fun M : Matrix (Fin n) (Fin n) ℂ ↦ (hermPart M).property.eigenvalues₀
  have hmeas_ev : Measurable ev := measurable_hermEv n
  have hmeas_g : Measurable (fun g ↦ tridiagConj n (unscaledGueMatrix n g)) :=
    (measurable_tridiagConj n).comp (continuous_unscaledGueMatrix n).measurable
  have hGue : (fun g ↦ (isHermitian_unscaledGueMatrix n g).eigenvalues₀) =
      ev ∘ (fun g ↦ tridiagConj n (unscaledGueMatrix n g)) := funext fun g ↦ by
    dsimp only [Function.comp_apply, ev]
    have hT : (tridiagConj n (unscaledGueMatrix n g)).IsHermitian :=
      isHermitian_unitary_conj (tridiagUnitary n (unscaledGueMatrix n g))
        (isHermitian_unscaledGueMatrix n g)
    rw [eigenvalues₀_hermPart hT]
    exact (eigenvalues₀_unitary_conj (tridiagUnitary n (unscaledGueMatrix n g))
      (isHermitian_unscaledGueMatrix n g)).symm
  have hTrid : (fun p : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
        (isHermitian_realTridiagMatrix n p.1 p.2).eigenvalues₀) =
      ev ∘ (fun p ↦ realTridiagMatrix n p.1 p.2) :=
    funext fun p ↦ (eigenvalues₀_hermPart (isHermitian_realTridiagMatrix n p.1 p.2)).symm
  rw [hGue, hTrid, ← Measure.map_map hmeas_ev hmeas_g,
    ← Measure.map_map hmeas_ev (continuous_realTridiagMatrix n).measurable,
    map_tridiagConj_unscaledGueMatrix n hn]

/-- Joint ordered eigenvalues of `gaussianEnsemble 2 n` equal `(√n)⁻¹` times those of
`realTridiagMatrix n` under `tridiagMeasure n`. -/
theorem map_eigenvalues₀_gaussianEnsemble_two_eq_tridiag (n : ℕ) (hn : 1 ≤ n) :
    (gaussianMatrixMeasure n).map (fun g ↦ (isHermitian_gaussianEnsemble 2 n g).eigenvalues₀) =
      (tridiagMeasure n).map (fun p i ↦
        (Real.sqrt n)⁻¹ * (isHermitian_realTridiagMatrix n p.1 p.2).eigenvalues₀ i) := by
  have hpos : (0 : ℝ) < (Real.sqrt n)⁻¹ := by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  have hscale : (fun g ↦ (isHermitian_gaussianEnsemble 2 n g).eigenvalues₀) =
      (fun v i ↦ (Real.sqrt n)⁻¹ * v i) ∘
        (fun g ↦ (isHermitian_unscaledGueMatrix n g).eigenvalues₀) := by
    funext g i
    have hsmul : gaussianEnsemble 2 n g =
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) • unscaledGueMatrix n g := by
      rw [gaussianEnsemble_two_eq_smul_unscaled n g]; ext a b; simp [Complex.real_smul]
    rw [Function.comp_apply, eigenvalues₀_congr (isHermitian_gaussianEnsemble 2 n g)
      ((isHermitian_unscaledGueMatrix n g).smul (Complex.conj_ofReal _)) hsmul]
    exact Matrix.IsHermitian.eigenvalues₀_smul_of_pos (isHermitian_unscaledGueMatrix n g) hpos i
  have hmeas_sc : Measurable (fun v : Fin (Fintype.card (Fin n)) → ℝ ↦
      fun i ↦ (Real.sqrt n)⁻¹ * v i) := by fun_prop
  have hmeas_un : Measurable (fun g ↦ (isHermitian_unscaledGueMatrix n g).eigenvalues₀) := by
    rw [show (fun g ↦ (isHermitian_unscaledGueMatrix n g).eigenvalues₀) =
        (fun M ↦ (hermPart M).property.eigenvalues₀) ∘ unscaledGueMatrix n from
      funext fun g ↦ (eigenvalues₀_hermPart (isHermitian_unscaledGueMatrix n g)).symm]
    exact (measurable_hermEv n).comp (continuous_unscaledGueMatrix n).measurable
  have hmeas_tr : Measurable (fun p : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
      (isHermitian_realTridiagMatrix n p.1 p.2).eigenvalues₀) := by
    rw [show (fun p : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
          (isHermitian_realTridiagMatrix n p.1 p.2).eigenvalues₀) =
        (fun M ↦ (hermPart M).property.eigenvalues₀) ∘ (fun p ↦ realTridiagMatrix n p.1 p.2) from
      funext fun p ↦ (eigenvalues₀_hermPart (isHermitian_realTridiagMatrix n p.1 p.2)).symm]
    exact (measurable_hermEv n).comp (continuous_realTridiagMatrix n).measurable
  rw [hscale, ← Measure.map_map hmeas_sc hmeas_un,
    map_eigenvalues₀_unscaledGueMatrix_eq_tridiag n hn, Measure.map_map hmeas_sc hmeas_tr]
  congr 1

end ProbabilityTheory
