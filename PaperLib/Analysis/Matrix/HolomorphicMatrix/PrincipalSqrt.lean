module

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Sqrt

/-!
# Principal Matrix Square Root and Binomial Power Series

For finite complex square matrices `A : Matrix n n ℂ`, this module defines the **principal matrix
square root**
`PaperLib.Matrix.principalSqrt A := PaperLib.Matrix.holoCalc Complex.slitPlane Complex.sqrt A`
using the Riesz–Dunford holomorphic functional calculus on the slit plane `Complex.slitPlane`.

When `spectrum ℂ A ⊆ Complex.slitPlane`, we establish:
1. Invertibility (`PaperLib.Matrix.isUnit_det_of_spectrum_subset_slitPlane`,
   `PaperLib.Matrix.isUnit_principalSqrt_det`), the defining square equation
   `A.principalSqrt ^ 2 = A`, spectral mapping into the open right half-plane
   (`PaperLib.Matrix.re_pos_of_mem_spectrum_principalSqrt` via
   `PaperLib.Complex.sqrt_re_pos_of_mem_slitPlane`), commutation, similarity equivariance, diagonal
   and diagonalizable formulas, and the spectral uniqueness theorem
   `PaperLib.Matrix.eq_principalSqrt_of_sq_eq`.
2. Identification with the continuous functional calculus square root `CFC.sqrt A` on positive
   definite matrices (`PaperLib.Matrix.PosDef.principalSqrt_eq_cfc_sqrt`) and the submultiplicative
   norm lower bound `Real.sqrt ‖A‖ ≤ ‖A.principalSqrt‖`
   (`PaperLib.Matrix.sqrt_norm_le_norm_principalSqrt`).
3. The binomial series `∑' j, PaperLib.Matrix.sqrtHalfCoeff j • (-Y) ^ j` for
   `(1 - Y).principalSqrt` (and corresponding inverse-square-root series for
   `(1 - Y).principalSqrt⁻¹`), scalar absolute coefficient bounds
   `∑' j, |PaperLib.Matrix.sqrtHalfCoeff j| * r ^ j = 2 - Real.sqrt (1 - r)` for `0 ≤ r ≤ 1`,
   convergence for `‖Y‖ < 1` (and `spectralRadius ℂ Y < 1`) and summability for `‖Y‖ ≤ 1`, and norm
   upper bounds.

## Main definitions

* `PaperLib.Matrix.principalSqrt`, `PaperLib.Matrix.sqrtHalfCoeff`.

## Main results

* `PaperLib.Complex.sqrt_re_pos_of_mem_slitPlane`, `PaperLib.Matrix.principalSqrt_def`,
  `PaperLib.Matrix.principalSqrt_eq_analyticCalc`.
* `PaperLib.Matrix.isUnit_det_of_spectrum_subset_slitPlane`,
  `PaperLib.Matrix.isUnit_principalSqrt_det`, `PaperLib.Matrix.principalSqrt_sq`,
  `PaperLib.Matrix.principalSqrt_mul_self`, `PaperLib.Matrix.spectrum_principalSqrt`,
  `PaperLib.Matrix.re_pos_of_mem_spectrum_principalSqrt`, `PaperLib.Matrix.principalSqrt_comm`,
  `PaperLib.Matrix.principalSqrt_conj`, `PaperLib.Matrix.principalSqrt_one`,
  `PaperLib.Matrix.principalSqrt_diagonal`, `PaperLib.Matrix.principalSqrt_eq_of_diagonalizable`,
  `PaperLib.Matrix.eq_principalSqrt_of_sq_eq`, `PaperLib.Matrix.PosDef.principalSqrt_eq_cfc_sqrt`,
  `PaperLib.Matrix.sqrt_norm_le_norm_principalSqrt`.
* `PaperLib.Matrix.sqrtHalfCoeff_def`, `PaperLib.Matrix.sqrtHalfCoeff_zero`,
  `PaperLib.Matrix.sqrtHalfCoeff_one`,
  `PaperLib.Matrix.sqrtHalfCoeff_eq_descPochhammer_div_factorial`,
  `PaperLib.Matrix.sqrtHalfCoeff_succ`, `PaperLib.Matrix.neg_one_pow_mul_sqrtHalfCoeff_neg`,
  `PaperLib.Matrix.neg_one_pow_mul_sqrtHalfCoeff_nonpos`,
  `PaperLib.Matrix.abs_sqrtHalfCoeff_eq`, `PaperLib.Matrix.hasSum_sqrtHalfCoeff_mul_neg_pow`,
  `PaperLib.Matrix.hasSum_abs_sqrtHalfCoeff_mul_pow`,
  `PaperLib.Matrix.tsum_abs_sqrtHalfCoeff_mul_pow_lt_one`,
  `PaperLib.Matrix.summable_abs_sqrtHalfCoeff`, `PaperLib.Matrix.tsum_abs_sqrtHalfCoeff`,
  `PaperLib.Matrix.summable_abs_sqrtHalfCoeff_mul_pow`,
  `PaperLib.Matrix.tsum_abs_sqrtHalfCoeff_mul_pow`.
* `PaperLib.Matrix.spectrum_one_sub_subset_slitPlane_of_spectralRadius_lt_one`,
  `PaperLib.Matrix.principalSqrt_one_sub_hasSum_of_spectralRadius_lt_one`,
  `PaperLib.Matrix.summable_sqrtHalfCoeff_smul_neg_pow`,
  `PaperLib.Matrix.spectrum_one_sub_subset_slitPlane_of_norm_lt_one`,
  `PaperLib.Matrix.principalSqrt_one_sub_hasSum`, `PaperLib.Matrix.principalSqrt_inv_eq_holoCalc`,
  `PaperLib.Matrix.principalSqrt_inv_one_sub_hasSum`,
  `PaperLib.Matrix.norm_principalSqrt_one_sub_le_norm_one_add`,
  `PaperLib.Matrix.norm_principalSqrt_one_sub_le`,
  `PaperLib.Matrix.norm_principalSqrt_mul_principalSqrt_one_sub_le`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer-Verlag, Berlin, 1995.
  DOI: `10.1007/978-3-642-66282-9`.
* R. Mathias, *A Chain Rule for Matrix Functions and Applications*, SIAM J. Matrix Anal. Appl.,
  1996. DOI: `10.1137/s0895479895283409`.
* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008.
  DOI: `10.1137/1.9780898717778`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991.
  DOI: `10.1017/cbo9780511840371`.
* Li Zhu, Keqi Ye, Yuelin Zhao, Feng Wu, Jiqiang Hu, et al., *A new stable and avoiding
  inversion iteration for computing matrix square root*, arXiv:2206.10346 (2022) (source
  licensed under CC0 1.0).
-/

public section

open Complex Filter Matrix Metric Set Topology
open scoped MatrixOrder

namespace PaperLib.Complex

open _root_.Complex

/-- For any `z` in the slit plane `Complex.slitPlane`, the principal square root `Complex.sqrt z`
has strictly positive real part. -/
theorem sqrt_re_pos_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (Complex.sqrt z).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  refine Real.sqrt_pos.mpr (div_pos ?_ two_pos)
  rcases hz with hre | him
  · exact add_pos_of_nonneg_of_pos (norm_nonneg z) hre
  · have hlt : |z.re| < ‖z‖ := by
      rw [← Real.sqrt_sq_eq_abs, Complex.norm_eq_sqrt_sq_add_sq]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_ne_zero him))
    linarith [neg_le_abs z.re]

end PaperLib.Complex

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Principal matrix square root and spectral uniqueness -/

section PrincipalSqrt

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **principal matrix square root** of `A : Matrix n n ℂ`, defined via the Riesz–Dunford
holomorphic functional calculus of `Complex.sqrt` on `Complex.slitPlane`. Returns `0` when
`spectrum ℂ A` is not contained in `Complex.slitPlane`. -/
noncomputable def principalSqrt (A : Matrix n n ℂ) : Matrix n n ℂ :=
  holoCalc Complex.slitPlane Complex.sqrt A

/-- Unfolding lemma for `PaperLib.Matrix.principalSqrt`. -/
theorem principalSqrt_def (A : Matrix n n ℂ) :
    principalSqrt A = holoCalc Complex.slitPlane Complex.sqrt A := by
  rw [principalSqrt]

/-- When `spectrum ℂ A ⊆ Complex.slitPlane`, `principalSqrt A` agrees with
`analyticCalc Complex.sqrt A`. -/
theorem principalSqrt_eq_analyticCalc {A : Matrix n n ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) :
    principalSqrt A = analyticCalc Complex.sqrt A := by
  rw [principalSqrt_def]
  exact (analyticCalc_eq_holoCalc Complex.isOpen_slitPlane hA Complex.differentiableOn_sqrt).symm

/-- Every matrix whose spectrum lies in `Complex.slitPlane` has unit determinant. -/
theorem isUnit_det_of_spectrum_subset_slitPlane {A : Matrix n n ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) : IsUnit A.det :=
  (holoCalc_inv Complex.isOpen_slitPlane hA Complex.zero_notMem_slitPlane).1

/-- The principal square root satisfies `principalSqrt A ^ 2 = A` whenever
`spectrum ℂ A ⊆ Complex.slitPlane`. -/
theorem principalSqrt_sq {A : Matrix n n ℂ} (hA : spectrum ℂ A ⊆ Complex.slitPlane) :
    principalSqrt A ^ 2 = A := by
  rw [principalSqrt_def, ← holoCalc_fun_pow Complex.isOpen_slitPlane hA
    Complex.differentiableOn_sqrt 2]
  have hcongr : Set.EqOn (fun z : ℂ ↦ Complex.sqrt z ^ 2) id Complex.slitPlane := fun z _ ↦ by
    change (z ^ (2⁻¹ : ℂ)) ^ 2 = z
    exact Complex.cpow_nat_inv_pow z two_ne_zero
  rw [holoCalc_congr Complex.isOpen_slitPlane hA hcongr,
    holoCalc_id Complex.isOpen_slitPlane hA]

/-- Multiplication form `principalSqrt A * principalSqrt A = A` of `principalSqrt_sq`. -/
theorem principalSqrt_mul_self {A : Matrix n n ℂ} (hA : spectrum ℂ A ⊆ Complex.slitPlane) :
    principalSqrt A * principalSqrt A = A := by
  simpa only [sq] using principalSqrt_sq hA

/-- **Spectral mapping** for `PaperLib.Matrix.principalSqrt`. -/
theorem spectrum_principalSqrt {A : Matrix n n ℂ} (hA : spectrum ℂ A ⊆ Complex.slitPlane) :
    spectrum ℂ (principalSqrt A) = Complex.sqrt '' spectrum ℂ A := by
  rw [principalSqrt_def]
  exact spectrum_holoCalc Complex.isOpen_slitPlane hA Complex.differentiableOn_sqrt

/-- Every eigenvalue of `principalSqrt A` has strictly positive real part when
`spectrum ℂ A ⊆ Complex.slitPlane`. -/
theorem re_pos_of_mem_spectrum_principalSqrt {A : Matrix n n ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) :
    ∀ μ ∈ spectrum ℂ (principalSqrt A), 0 < μ.re := by
  rw [spectrum_principalSqrt hA]
  rintro _ ⟨z, hz, rfl⟩
  exact PaperLib.Complex.sqrt_re_pos_of_mem_slitPlane (hA hz)

/-- The principal square root `principalSqrt A` has unit determinant whenever
`spectrum ℂ A ⊆ Complex.slitPlane`. -/
theorem isUnit_principalSqrt_det {A : Matrix n n ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) : IsUnit (principalSqrt A).det :=
  isUnit_det_of_spectrum_subset_slitPlane fun μ hμ ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (re_pos_of_mem_spectrum_principalSqrt hA μ hμ))

/-- Any matrix commuting with `A` commutes with `principalSqrt A`. -/
theorem principalSqrt_comm {A B : Matrix n n ℂ} (hA : spectrum ℂ A ⊆ Complex.slitPlane)
    (hBA : B * A = A * B) : B * principalSqrt A = principalSqrt A * B := by
  rw [principalSqrt_def]
  exact holoCalc_comm Complex.isOpen_slitPlane hA Complex.differentiableOn_sqrt hBA

/-- **Similarity equivariance** for `PaperLib.Matrix.principalSqrt`. -/
theorem principalSqrt_conj {A P : Matrix n n ℂ} (hA : spectrum ℂ A ⊆ Complex.slitPlane)
    (hP : IsUnit P.det) : principalSqrt (P * A * P⁻¹) = P * principalSqrt A * P⁻¹ := by
  rw [principalSqrt_def, principalSqrt_def]
  exact holoCalc_conj hP Complex.isOpen_slitPlane hA Complex.differentiableOn_sqrt

/-- The principal square root of the identity matrix is the identity matrix. -/
@[simp]
theorem principalSqrt_one : principalSqrt (1 : Matrix n n ℂ) = 1 := by
  rw [principalSqrt_def, ← _root_.Matrix.diagonal_one]
  simpa only [Function.comp_def, Complex.sqrt_one, _root_.Matrix.diagonal_one] using
    holoCalc_diagonal (n := n) Complex.isOpen_slitPlane (fun _ ↦ Complex.one_mem_slitPlane)
      Complex.differentiableOn_sqrt

/-- Evaluation of `PaperLib.Matrix.principalSqrt` on a diagonal matrix whose diagonal entries lie
in `Complex.slitPlane`. -/
theorem principalSqrt_diagonal {d : n → ℂ} (hd : ∀ i, d i ∈ Complex.slitPlane) :
    principalSqrt (diagonal d) = diagonal (fun i ↦ Complex.sqrt (d i)) := by
  rw [principalSqrt_def]
  exact holoCalc_diagonal Complex.isOpen_slitPlane hd Complex.differentiableOn_sqrt

/-- Evaluation of `PaperLib.Matrix.principalSqrt` on a diagonalizable matrix
`A = P * diagonal d * P⁻¹` whose eigenvalues lie in `Complex.slitPlane`. -/
theorem principalSqrt_eq_of_diagonalizable {A P : Matrix n n ℂ} {d : n → ℂ}
    (hP : IsUnit P.det) (hA : A = P * diagonal d * P⁻¹)
    (hd : ∀ i, d i ∈ Complex.slitPlane) :
    principalSqrt A = P * diagonal (fun i ↦ Complex.sqrt (d i)) * P⁻¹ := by
  rw [principalSqrt_def]
  exact holoCalc_eq_of_diagonalizable Complex.isOpen_slitPlane hP hA hd
    Complex.differentiableOn_sqrt

/-- **Spectral uniqueness of the principal square root:** if `X ^ 2 = A` and every eigenvalue of
`X` lies in the open right half-plane `{z : ℂ | 0 < z.re}`, then
`spectrum ℂ A ⊆ Complex.slitPlane` and `X = principalSqrt A`. -/
theorem eq_principalSqrt_of_sq_eq {A X : Matrix n n ℂ} (hXsq : X ^ 2 = A)
    (hXre : ∀ μ ∈ spectrum ℂ X, 0 < μ.re) :
    spectrum ℂ A ⊆ Complex.slitPlane ∧ X = principalSqrt A := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hXU : spectrum ℂ X ⊆ U := hXre
  have hsq_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) U :=
    (differentiable_pow 2).differentiableOn
  have hUV : Set.MapsTo (fun z : ℂ ↦ z ^ 2) U Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    have him0 : z.im = 0 := by
      have him : (z ^ 2).im = 2 * z.re * z.im := by simp [sq]; ring
      have hmul : 2 * z.re * z.im = 0 := by linarith [hnot.2]
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero (ne_of_gt hz))
    have hre_pos : 0 < (z ^ 2).re := by
      have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq]
      have hz_re : (0 : ℝ) < z.re := hz
      rw [hre, him0]
      nlinarith [sq_pos_of_pos hz_re]
    linarith [hnot.1]
  obtain ⟨hspec, hcomp⟩ := holoCalc_comp hU Complex.isOpen_slitPlane hXU hsq_diff hUV
    Complex.differentiableOn_sqrt
  have hcalc_sq : holoCalc U (fun z : ℂ ↦ z ^ 2) X = A := by
    rw [holoCalc_pow hU hXU 2, hXsq]
  rw [hcalc_sq] at hspec hcomp
  refine ⟨hspec, ?_⟩
  have hcongr : Set.EqOn (Complex.sqrt ∘ fun z : ℂ ↦ z ^ 2) id U := fun z hz ↦ by
    change Complex.sqrt (z ^ 2) = z
    rw [Complex.sqrt]
    exact Complex.sq_cpow_two_inv hz
  rw [holoCalc_congr hU hXU hcongr, holoCalc_id hU hXU] at hcomp
  simpa only [principalSqrt_def] using hcomp

section PosDefAgreement

open scoped ComplexOrder

/-- For any positive-definite complex matrix `A`, `principalSqrt A` coincides with the
continuous functional calculus square root `CFC.sqrt A`. -/
theorem PosDef.principalSqrt_eq_cfc_sqrt {A : Matrix n n ℂ} (hA : A.PosDef) :
    principalSqrt A = CFC.sqrt A := by
  let X : Matrix n n ℂ := CFC.sqrt A
  have hX_psd : X.PosSemidef := _root_.Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hX_sq : X ^ 2 = A := by
    rw [sq]
    exact CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hX_unit : IsUnit X := by
    have hA_unit : IsUnit A := hA.isUnit
    rw [← hX_sq, sq] at hA_unit
    exact isUnit_of_mul_isUnit_left hA_unit
  have h0_notMem : (0 : ℂ) ∉ spectrum ℂ X := (spectrum.zero_notMem_iff ℂ).mpr hX_unit
  have hX_spec := (_root_.Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hX_psd).2
  have hX_re : ∀ μ ∈ spectrum ℂ X, 0 < μ.re := by
    intro μ hμ
    have h0le : (0 : ℂ) ≤ μ := hX_spec hμ
    rw [RCLike.nonneg_iff] at h0le
    rcases eq_or_lt_of_le h0le.1 with hre0 | hre_pos
    · exfalso
      apply h0_notMem
      have him0 : μ.im = 0 := h0le.2
      have hμ0 : μ = 0 := Complex.ext hre0.symm him0
      exact hμ0 ▸ hμ
    · exact hre_pos
  exact (eq_principalSqrt_of_sq_eq hX_sq hX_re).2.symm

end PosDefAgreement

/-- For any submultiplicative matrix norm `[NormedRing (Matrix n n ℂ)]` compatible with the matrix
ring structure, `Real.sqrt ‖A‖ ≤ ‖principalSqrt A‖` whenever
`spectrum ℂ A ⊆ Complex.slitPlane`. -/
theorem sqrt_norm_le_norm_principalSqrt [inst : NormedRing (Matrix n n ℂ)]
    {A : Matrix n n ℂ} (hA : spectrum ℂ A ⊆ Complex.slitPlane)
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl) :
    Real.sqrt ‖A‖ ≤ ‖principalSqrt A‖ := by
  have hmul : @HMul.hMul _ _ _ (@instHMul _ inst.toRing.toMul)
      (principalSqrt A) (principalSqrt A) = principalSqrt A * principalSqrt A :=
    congrArg (fun r : Ring (Matrix n n ℂ) ↦
      @HMul.hMul _ _ _ (@instHMul _ r.toMul) (principalSqrt A) (principalSqrt A)) hRing
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  calc
    ‖A‖ = ‖principalSqrt A * principalSqrt A‖ := by rw [principalSqrt_mul_self hA]
    _ = ‖@HMul.hMul _ _ _ (@instHMul _ inst.toRing.toMul)
        (principalSqrt A) (principalSqrt A)‖ := by rw [hmul]
    _ ≤ ‖principalSqrt A‖ * ‖principalSqrt A‖ := inst.norm_mul_le _ _
    _ = ‖principalSqrt A‖ ^ 2 := (sq _).symm

end PrincipalSqrt

/-! ### Binomial series coefficients and scalar identities -/

section BinomialCoefficients

/-- The generalized binomial coefficient `Ring.choose (1 / 2 : ℝ) j` appearing in the Taylor
expansion of `(1 - z) ^ (1 / 2)` around `z = 0`. -/
noncomputable def sqrtHalfCoeff (j : ℕ) : ℝ := Ring.choose (1 / 2 : ℝ) j

/-- Unfolding lemma for `PaperLib.Matrix.sqrtHalfCoeff`. -/
theorem sqrtHalfCoeff_def (j : ℕ) : sqrtHalfCoeff j = Ring.choose (1 / 2 : ℝ) j := by
  rw [sqrtHalfCoeff]

@[simp]
theorem sqrtHalfCoeff_zero : sqrtHalfCoeff 0 = 1 :=
  Ring.choose_zero_right (1 / 2 : ℝ)

@[simp]
theorem sqrtHalfCoeff_one : sqrtHalfCoeff 1 = 1 / 2 :=
  Ring.choose_one_right (1 / 2 : ℝ)

/-- Descending Pochhammer representation of `sqrtHalfCoeff j`. -/
theorem sqrtHalfCoeff_eq_descPochhammer_div_factorial (j : ℕ) :
    sqrtHalfCoeff j = (_root_.descPochhammer ℤ j).smeval (1 / 2 : ℝ) / j.factorial := by
  rw [sqrtHalfCoeff_def, Ring.choose_eq_smul, smul_eq_mul, inv_mul_eq_div]

/-- One-step recurrence for `sqrtHalfCoeff`. -/
theorem sqrtHalfCoeff_succ (j : ℕ) :
    sqrtHalfCoeff (j + 1) = sqrtHalfCoeff j * ((1 / 2 - j) / (j + 1)) := by
  rw [sqrtHalfCoeff_eq_descPochhammer_div_factorial,
    sqrtHalfCoeff_eq_descPochhammer_div_factorial, _root_.descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, Nat.factorial_succ]
  push_cast
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- For `j ≥ 1`, `(-1 : ℝ) ^ j * sqrtHalfCoeff j < 0`. -/
theorem neg_one_pow_mul_sqrtHalfCoeff_neg {j : ℕ} (hj : 1 ≤ j) :
    (-1 : ℝ) ^ j * sqrtHalfCoeff j < 0 := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [pow_one, sqrtHalfCoeff_one]
    norm_num
  | succ k hk ih =>
    rw [pow_succ, sqrtHalfCoeff_succ]
    have heq : (-1 : ℝ) ^ k * -1 * (sqrtHalfCoeff k * ((1 / 2 - k) / (k + 1))) =
        ((-1 : ℝ) ^ k * sqrtHalfCoeff k) * (((k : ℝ) - 1 / 2) / (k + 1)) := by
      ring
    rw [heq]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hfac : 0 < ((k : ℝ) - 1 / 2) / (k + 1) := div_pos (by linarith) (by positivity)
    exact mul_neg_of_neg_of_pos ih hfac

/-- For `j ≥ 1`, `(-1 : ℝ) ^ j * sqrtHalfCoeff j ≤ 0`. -/
theorem neg_one_pow_mul_sqrtHalfCoeff_nonpos {j : ℕ} (hj : 1 ≤ j) :
    (-1 : ℝ) ^ j * sqrtHalfCoeff j ≤ 0 :=
  (neg_one_pow_mul_sqrtHalfCoeff_neg hj).le

/-- For `j ≥ 1`, `|sqrtHalfCoeff j| = -((-1 : ℝ) ^ j * sqrtHalfCoeff j)`. -/
theorem abs_sqrtHalfCoeff_eq {j : ℕ} (hj : 1 ≤ j) :
    |sqrtHalfCoeff j| = -((-1 : ℝ) ^ j * sqrtHalfCoeff j) := by
  have hnonpos := neg_one_pow_mul_sqrtHalfCoeff_nonpos hj
  rw [← abs_of_nonpos hnonpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Scalar complex binomial series for `Complex.sqrt (1 - z)` on the open unit disk
`Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_sqrtHalfCoeff_mul_neg_pow {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun j : ℕ ↦ ((sqrtHalfCoeff j : ℝ) : ℂ) * (-z) ^ j) (Complex.sqrt (1 - z)) := by
  have hfps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (2⁻¹ : ℂ))
  have hmem : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, eNorm_neg, ← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr hz
  have hs := hfps.hasSum hmem
  rw [zero_add, ← sub_eq_add_neg] at hs
  change HasSum (fun j : ℕ ↦ binomialSeries ℂ (2⁻¹ : ℂ) j fun _ ↦ -z) (Complex.sqrt (1 - z))
    at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sqrtHalfCoeff_def, show (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_choose]

/-- For `0 ≤ r < 1`, the absolute binomial series `∑ |sqrtHalfCoeff j| * r ^ j` sums to
`2 - Real.sqrt (1 - r)`. -/
theorem hasSum_abs_sqrtHalfCoeff_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun j : ℕ ↦ |sqrtHalfCoeff j| * r ^ j) (2 - Real.sqrt (1 - r)) := by
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hC := hasSum_sqrtHalfCoeff_mul_neg_pow hr_ball
  have hre := Complex.reCLM.hasSum hC
  have hr_eq : (Complex.sqrt (1 - (r : ℂ))).re = Real.sqrt (1 - r) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_sqrt_ofReal]
  have hR : HasSum (fun j : ℕ ↦ sqrtHalfCoeff j * (-r) ^ j) (Real.sqrt (1 - r)) := by
    refine hr_eq ▸ hre.congr_fun fun j ↦ ?_
    rw [Complex.reCLM_apply]
    norm_cast
  have h2 : HasSum (fun j : ℕ ↦ if j = 0 then (2 : ℝ) else 0) 2 := hasSum_ite_eq 0 2
  refine (h2.sub hR).congr_fun fun j ↦ ?_
  cases j with
  | zero =>
    simp [sqrtHalfCoeff_zero]
    norm_num
  | succ k =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hneg : (-r) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * r ^ (k + 1) := by
      rw [← mul_pow, neg_one_mul]
    rw [ite_eq_right (Nat.succ_ne_zero k), zero_sub, hneg, ← mul_assoc,
      mul_comm (sqrtHalfCoeff (k + 1)), ← neg_mul, abs_sqrtHalfCoeff_eq hk]

/-- For `0 ≤ r < 1`, `∑' j : ℕ, |sqrtHalfCoeff j| * r ^ j = 2 - Real.sqrt (1 - r)`. -/
theorem tsum_abs_sqrtHalfCoeff_mul_pow_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' j : ℕ, |sqrtHalfCoeff j| * r ^ j = 2 - Real.sqrt (1 - r) :=
  (hasSum_abs_sqrtHalfCoeff_mul_pow hr0 hr1).tsum_eq

/-- The sequence `j ↦ |sqrtHalfCoeff j|` is summable (endpoint `r = 1` of the binomial series). -/
theorem summable_abs_sqrtHalfCoeff : Summable (fun j : ℕ ↦ |sqrtHalfCoeff j|) := by
  refine summable_of_sum_range_le (c := 2) (fun j ↦ abs_nonneg _) fun N ↦ ?_
  have hle : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ∑ j ∈ Finset.range N, |sqrtHalfCoeff j| * s ^ j ≤ 2 := fun s hs ↦ by
    have hsum := hasSum_abs_sqrtHalfCoeff_mul_pow hs.1 hs.2
    have hpt : ∑ j ∈ Finset.range N, |sqrtHalfCoeff j| * s ^ j ≤ 2 - Real.sqrt (1 - s) := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum (Finset.range N) fun j _ ↦
        mul_nonneg (abs_nonneg _) (pow_nonneg hs.1 j)
    linarith [Real.sqrt_nonneg (1 - s)]
  have htend : Filter.Tendsto (fun s : ℝ ↦ ∑ j ∈ Finset.range N, |sqrtHalfCoeff j| * s ^ j)
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ j ∈ Finset.range N, |sqrtHalfCoeff j| * (1 : ℝ) ^ j)) := by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    exact (continuous_const.mul (continuous_pow j)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
  have hlim := le_of_tendsto htend (Filter.eventually_of_mem hmem hle)
  simpa only [one_pow, mul_one] using hlim

/-- Endpoint identity `∑' j : ℕ, |sqrtHalfCoeff j| = 2`. -/
theorem tsum_abs_sqrtHalfCoeff : ∑' j : ℕ, |sqrtHalfCoeff j| = 2 := by
  refine le_antisymm ?_ ?_
  · refine Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    have hle : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∑ j ∈ Finset.range N, |sqrtHalfCoeff j| * s ^ j ≤ 2 := fun s hs ↦ by
      have hsum := hasSum_abs_sqrtHalfCoeff_mul_pow hs.1 hs.2
      have hpt : ∑ j ∈ Finset.range N, |sqrtHalfCoeff j| * s ^ j ≤ 2 - Real.sqrt (1 - s) := by
        rw [← hsum.tsum_eq]
        exact hsum.summable.sum_le_tsum (Finset.range N) fun j _ ↦
          mul_nonneg (abs_nonneg _) (pow_nonneg hs.1 j)
      linarith [Real.sqrt_nonneg (1 - s)]
    have htend : Filter.Tendsto (fun s : ℝ ↦ ∑ j ∈ Finset.range N, |sqrtHalfCoeff j| * s ^ j)
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ j ∈ Finset.range N, |sqrtHalfCoeff j| * (1 : ℝ) ^ j)) :=
      tendsto_finsetSum _ fun j _ ↦
        (continuous_const.mul (continuous_pow j)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    have hlim := le_of_tendsto htend
      (Filter.eventually_of_mem (Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)) hle)
    simpa only [one_pow, mul_one] using hlim
  · have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        2 - Real.sqrt (1 - s) ≤ ∑' j : ℕ, |sqrtHalfCoeff j| := fun s hs ↦ by
      rw [← tsum_abs_sqrtHalfCoeff_mul_pow_lt_one hs.1 hs.2]
      refine (hasSum_abs_sqrtHalfCoeff_mul_pow hs.1 hs.2).summable.tsum_le_tsum (fun j ↦ ?_)
        summable_abs_sqrtHalfCoeff
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs.1 hs.2.le)
    have htend : Filter.Tendsto (fun s : ℝ ↦ 2 - Real.sqrt (1 - s))
        (𝓝[<] (1 : ℝ)) (𝓝 (2 - Real.sqrt (1 - 1))) :=
      (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
        |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := le_of_tendsto htend
      (Filter.eventually_of_mem (Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)) hbound)
    simpa only [sub_self, Real.sqrt_zero, sub_zero] using hlim

/-- For all `0 ≤ r ≤ 1`, `j ↦ |sqrtHalfCoeff j| * r ^ j` is summable. -/
theorem summable_abs_sqrtHalfCoeff_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Summable (fun j : ℕ ↦ |sqrtHalfCoeff j| * r ^ j) :=
  summable_abs_sqrtHalfCoeff.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
    fun _ ↦ mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr0 hr1)

/-- For all `0 ≤ r ≤ 1`, `∑' j : ℕ, |sqrtHalfCoeff j| * r ^ j = 2 - Real.sqrt (1 - r)`. -/
theorem tsum_abs_sqrtHalfCoeff_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑' j : ℕ, |sqrtHalfCoeff j| * r ^ j = 2 - Real.sqrt (1 - r) := by
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · simpa only [one_pow, mul_one, sub_self, Real.sqrt_zero, sub_zero] using
      tsum_abs_sqrtHalfCoeff
  · exact tsum_abs_sqrtHalfCoeff_mul_pow_lt_one hr0 hr_lt

end BinomialCoefficients

/-! ### Matrix binomial series for `(1 - Y).principalSqrt` and `(1 - Y).principalSqrt⁻¹` -/

section MatrixBinomialSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mem_spectrum_one_sub_iff {Y : Matrix n n ℂ} {lam : ℂ} :
    lam ∈ spectrum ℂ (1 - Y) ↔ 1 - lam ∈ spectrum ℂ Y := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hEq : lam • (1 : Matrix n n ℂ) - (1 - Y) = -((1 - lam) • (1 : Matrix n n ℂ) - Y) := by
    rw [sub_smul, one_smul]; abel
  rw [hEq, IsUnit.neg_iff]

/-- If `spectralRadius ℂ Y < 1`, then `spectrum ℂ (1 - Y) ⊆ Complex.slitPlane`. -/
theorem spectrum_one_sub_subset_slitPlane_of_spectralRadius_lt_one {Y : Matrix n n ℂ}
    (hY : spectralRadius ℂ Y < 1) : spectrum ℂ (1 - Y) ⊆ Complex.slitPlane := by
  intro lam hlam
  have h1 : 1 - lam ∈ spectrum ℂ Y := mem_spectrum_one_sub_iff.mp hlam
  have hrad : (‖1 - lam‖₊ : ENNReal) < 1 := by
    have hle : (‖1 - lam‖₊ : ENNReal) ≤ spectralRadius ℂ Y := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ENNReal)) (1 - lam) h1
    exact hle.trans_lt hY
  have hnorm : ‖lam - 1‖ < 1 := by
    rw [norm_sub_rev]
    exact ENNReal.coe_lt_one_iff.mp hrad
  exact Complex.ball_one_subset_slitPlane (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)

/-- **Spectral-radius binomial series:** if `spectralRadius ℂ Y < 1`, then
`∑' j, ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j = principalSqrt (1 - Y)` in the matrix topology. -/
theorem principalSqrt_one_sub_hasSum_of_spectralRadius_lt_one {Y : Matrix n n ℂ}
    (hY : spectralRadius ℂ Y < 1) :
    HasSum (fun j : ℕ ↦ ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j) (principalSqrt (1 - Y)) := by
  have hYball : spectrum ℂ Y ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    have hle : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ Y := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ENNReal)) z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact ENNReal.coe_lt_one_iff.mp (hle.trans_lt hY)
  have hsum_scalar : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ (((sqrtHalfCoeff j : ℝ) : ℂ) * (-1 : ℂ) ^ j) * z ^ j)
        (Complex.sqrt (1 - z)) := fun z hz ↦ by
    refine (hasSum_sqrtHalfCoeff_mul_neg_pow hz).congr_fun fun j ↦ ?_
    rw [show (-z) ^ j = (-1 : ℂ) ^ j * z ^ j by rw [← mul_pow, neg_one_mul], mul_assoc]
  have hcalc := analyticCalc_hasSum_pow hYball hsum_scalar
  have hcomp_eq : analyticCalc (fun z : ℂ ↦ Complex.sqrt (1 - z)) Y = principalSqrt (1 - Y) := by
    have hψ : ∀ μ ∈ spectrum ℂ Y, AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) μ := fun _ _ ↦
      analyticAt_const.sub analyticAt_id
    have hφ : ∀ μ ∈ spectrum ℂ Y, AnalyticAt ℂ Complex.sqrt (1 - μ) := fun μ hμ ↦ by
      have hμ_lt : ‖μ‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hYball hμ
      have hslit : 1 - μ ∈ Complex.slitPlane :=
        Complex.ball_one_subset_slitPlane
          (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hμ_lt)
      exact Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hslit)
    have h1Y : analyticCalc (fun z : ℂ ↦ 1 - z) Y = 1 - Y := by
      change analyticCalc (fun z : ℂ ↦ (fun _ ↦ (1 : ℂ)) z - id z) Y = 1 - Y
      rw [analyticCalc_sub (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_id),
        analyticCalc_const, one_smul, analyticCalc_id]
    rw [show (fun z : ℂ ↦ Complex.sqrt (1 - z)) = Complex.sqrt ∘ (fun z : ℂ ↦ 1 - z) from rfl,
      analyticCalc_comp hψ hφ, h1Y,
      principalSqrt_eq_analyticCalc (spectrum_one_sub_subset_slitPlane_of_spectralRadius_lt_one hY)]
  rw [hcomp_eq] at hcalc
  refine hcalc.congr_fun fun j ↦ ?_
  rw [mul_smul, ← neg_one_smul ℂ Y, smul_pow]

private lemma ring_eq_toStd [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)]
    (hRing : inst.toRing = _root_.Matrix.instRing)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul) :
    (∀ x y : Matrix n n ℂ, inst.toRing.add x y = x + y) ∧
    (∀ x y : Matrix n n ℂ, inst.toRing.sub x y = x - y) ∧
    (∀ x : Matrix n n ℂ, inst.toRing.neg x = -x) ∧
    (∀ x y : Matrix n n ℂ, inst.toRing.mul x y = x * y) ∧
    (inst.toRing.one = (1 : Matrix n n ℂ)) ∧
    (inst.toRing.zero = (0 : Matrix n n ℂ)) ∧
    (∀ (c : ℂ) (x : Matrix n n ℂ), instAlg.toSMul.smul c x = c • x) ∧
    (∀ (x : Matrix n n ℂ) (j : ℕ), inst.toRing.npow j x = x ^ j) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, ?_, ?_, fun c x ↦ ?_, fun x j ↦ ?_⟩
  · exact congrArg (fun r : Ring (Matrix n n ℂ) ↦ r.add x y) hRing
  · exact congrArg (fun r : Ring (Matrix n n ℂ) ↦ r.sub x y) hRing
  · exact congrArg (fun r : Ring (Matrix n n ℂ) ↦ r.neg x) hRing
  · exact congrArg (fun r : Ring (Matrix n n ℂ) ↦ r.mul x y) hRing
  · exact congrArg (fun r : Ring (Matrix n n ℂ) ↦ r.one) hRing
  · exact congrArg (fun r : Ring (Matrix n n ℂ) ↦ r.zero) hRing
  · exact congrArg (fun s : SMul ℂ (Matrix n n ℂ) ↦ s.smul c x) hSMul
  · exact congrArg (fun r : Ring (Matrix n n ℂ) ↦ r.npow j x) hRing

private lemma norm_le_norm_of_mem_spectrum [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)] {Y : Matrix n n ℂ} {μ : ℂ}
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl)
    (hμ : μ ∈ @spectrum ℂ (Matrix n n ℂ) _ inst.toRing instAlg.toAlgebra Y) :
    ‖μ‖ ≤ ‖Y‖ := by
  have hstd := ring_eq_toStd hRing hSMul
  have hnot : ¬ @IsUnit (Matrix n n ℂ) inst.toRing.toMonoid
      (inst.toRing.sub
        (@algebraMap ℂ (Matrix n n ℂ) _ inst.toRing.toSemiring instAlg.toAlgebra μ) Y) :=
    (@spectrum.mem_iff ℂ (Matrix n n ℂ) _ inst.toRing instAlg.toAlgebra μ Y).mp hμ
  have halg_eq : @algebraMap ℂ (Matrix n n ℂ) _ inst.toRing.toSemiring instAlg.toAlgebra μ =
      μ • (1 : Matrix n n ℂ) := by
    have h1 := @Algebra.algebraMap_eq_smul_one ℂ (Matrix n n ℂ) _
      inst.toRing.toSemiring instAlg.toAlgebra μ
    have h1' : instAlg.toSMul.smul μ inst.toRing.one =
        @algebraMap ℂ (Matrix n n ℂ) _ inst.toRing.toSemiring instAlg.toAlgebra μ := h1.symm
    rw [← h1', hstd.2.2.2.2.1, hstd.2.2.2.2.2.2.1]
  have hnot' : ¬ IsUnit (μ • (1 : Matrix n n ℂ) - Y) := by
    rw [halg_eq, hstd.2.1] at hnot
    intro hu
    apply hnot
    rw [hRing]
    exact hu
  rw [← _root_.Matrix.mulVec_injective_iff_isUnit] at hnot'
  have hker : ∃ v : n → ℂ, v ≠ 0 ∧ Y *ᵥ v = μ • v := by
    by_contra! hall
    apply hnot'
    intro u v huv
    by_contra huv_ne
    have hsub : (μ • (1 : Matrix n n ℂ) - Y) *ᵥ (u - v) = 0 := by
      rw [_root_.Matrix.mulVec_sub, huv, sub_self]
    rw [_root_.Matrix.sub_mulVec, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec,
      sub_eq_zero] at hsub
    exact hall (u - v) (sub_ne_zero.mpr huv_ne) hsub.symm
  obtain ⟨v, hv_ne, hv_eig⟩ := hker
  let B : Matrix n n ℂ := _root_.Matrix.of fun i _ ↦ v i
  have hB_ne : B ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    exact fun h0 ↦ hi (by simpa [B] using congrArg (fun M : Matrix n n ℂ ↦ M i i) h0)
  have hB_ne' : @Ne (Matrix n n ℂ) B inst.toRing.zero := by
    rw [hstd.2.2.2.2.2.1]
    exact hB_ne
  have hB_pos : 0 < ‖B‖ :=
    @norm_pos_iff _ inst.toNonUnitalNormedRing.toNormedAddCommGroup.toNormedAddGroup B |>.mpr hB_ne'
  have hYB : Y * B = μ • B := by
    ext i j
    simpa [B, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct, mul_comm] using
      congrFun hv_eig i
  have hmul_le : ‖μ • B‖ ≤ ‖Y‖ * ‖B‖ := by
    have hsm : μ • B = inst.toRing.mul Y B := by
      rw [hstd.2.2.2.1, hYB]
    rw [hsm]
    exact inst.norm_mul_le Y B
  have hlower : ‖μ‖ * ‖B‖ ≤ ‖μ • B‖ := by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · have hinv := instAlg.norm_smul_le μ⁻¹ (instAlg.toSMul.smul μ B)
      have hid : @HSMul.hSMul _ _ _ (@instHSMul _ _ instAlg.toSMul) μ⁻¹
          (@HSMul.hSMul _ _ _ (@instHSMul _ _ instAlg.toSMul) μ B) = B := by
        change instAlg.toSMul.smul μ⁻¹ (instAlg.toSMul.smul μ B) = B
        rw [hstd.2.2.2.2.2.2.1, hstd.2.2.2.2.2.2.1, inv_smul_smul₀ hμ0]
      have hsm_eq : @HSMul.hSMul _ _ _ (@instHSMul _ _ instAlg.toSMul) μ B = μ • B :=
        hstd.2.2.2.2.2.2.1 μ B
      change ‖@HSMul.hSMul _ _ _ (@instHSMul _ _ instAlg.toSMul) μ⁻¹
          (@HSMul.hSMul _ _ _ (@instHSMul _ _ instAlg.toSMul) μ B)‖ ≤
          ‖μ⁻¹‖ * ‖@HSMul.hSMul _ _ _ (@instHSMul _ _ instAlg.toSMul) μ B‖ at hinv
      rw [hid, hsm_eq, norm_inv] at hinv
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hμ0)).mp hinv
  exact le_of_mul_le_mul_right (hlower.trans hmul_le) hB_pos

private lemma finset_sum_inst_eq [inst : NormedRing (Matrix n n ℂ)]
    (hRing : inst.toRing = _root_.Matrix.instRing) {ι : Type*} (s : Finset ι)
    (g : ι → Matrix n n ℂ) :
    @Finset.sum ι (Matrix n n ℂ) inst.toRing.toAddCommMonoid s g = ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change inst.toRing.zero = (0 : Matrix n n ℂ)
    exact congrArg (fun r : Ring (Matrix n n ℂ) ↦ r.zero) hRing
  | @insert a s ha ih =>
    rw [@Finset.sum_insert ι (Matrix n n ℂ) s a inst.toRing.toAddCommMonoid g _ ha,
      Finset.sum_insert ha, ih]
    exact congrArg (fun r : Ring (Matrix n n ℂ) ↦ r.add _ _) hRing

private lemma matrix_decomp_inst [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)]
    (hRing : inst.toRing = _root_.Matrix.instRing)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul)
    (M : Matrix n n ℂ) :
    M = @Finset.sum n (Matrix n n ℂ) inst.toRing.toAddCommMonoid Finset.univ
      (fun i ↦ @Finset.sum n (Matrix n n ℂ) inst.toRing.toAddCommMonoid Finset.univ
        (fun j ↦ instAlg.toSMul.smul (M i j) (_root_.Matrix.single i j (1 : ℂ)))) := by
  have hstd := ring_eq_toStd hRing hSMul
  have h1 : M = ∑ i : n, ∑ j : n, M i j • _root_.Matrix.single i j (1 : ℂ) := by
    simpa [_root_.Matrix.smul_single, smul_eq_mul, mul_one] using
      _root_.Matrix.matrix_eq_sum_single M
  have hsm : ∀ i j : n,
      instAlg.toSMul.smul (M i j) (_root_.Matrix.single i j (1 : ℂ)) =
        M i j • _root_.Matrix.single i j (1 : ℂ) := fun i j ↦ hstd.2.2.2.2.2.2.1 _ _
  have hrow : ∀ i : n,
      @Finset.sum n (Matrix n n ℂ) inst.toRing.toAddCommMonoid Finset.univ
        (fun j ↦ instAlg.toSMul.smul (M i j) (_root_.Matrix.single i j (1 : ℂ))) =
      ∑ j : n, M i j • _root_.Matrix.single i j (1 : ℂ) := fun i ↦ by
    rw [finset_sum_inst_eq hRing]
    exact Finset.sum_congr rfl fun j _ ↦ hsm i j
  rw [finset_sum_inst_eq hRing]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
  exact h1

private lemma completeSpace_of_finiteDimensional_normedRing {E : Type*} [NormedRing E]
    [NormedAlgebra ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E := by
  have hprop : ProperSpace E := FiniteDimensional.proper ℂ E
  exact @complete_of_proper E _ hprop

private lemma norm_le_of_tendsto_sum {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    {g : ℕ → ℝ} {a : E} {b : ℝ}
    (hf : Filter.Tendsto (fun s : Finset ℕ ↦ ∑ j ∈ s, f j)
      (SummationFilter.unconditional ℕ).filter (𝓝 a))
    (hg : HasSum g b) (h : ∀ j, ‖f j‖ ≤ g j) : ‖a‖ ≤ b :=
  le_of_tendsto_of_tendsto' hf.norm hg fun _s ↦ norm_sum_le_of_le _ fun i _hi ↦ h i

private lemma continuous_comp_tendsto {E : Type*} [TopologicalSpace E] {β : Type*}
    {l : Filter β} {u : β → E} {a : E} (φ : E → ℂ) (hφ : Continuous φ)
    (hu : Filter.Tendsto u l (𝓝 a)) : Filter.Tendsto (fun b ↦ φ (u b)) l (𝓝 (φ a)) :=
  (hφ.continuousAt.tendsto).comp hu

private lemma finite_of_linearEquiv {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup E] [Module ℂ E]
    (toFun : V → E) (invFun : E → V)
    (left_inv : Function.LeftInverse invFun toFun)
    (right_inv : Function.RightInverse invFun toFun)
    (map_add : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul : ∀ (c : ℂ) x, toFun (c • x) = c • toFun x) :
    Module.Finite ℂ E :=
  let e : V ≃ₗ[ℂ] E :=
    { toFun := toFun, invFun := invFun, left_inv := left_inv, right_inv := right_inv,
      map_add' := map_add, map_smul' := map_smul }
  LinearEquiv.finiteDimensional e

private lemma continuous_entry_of_normedRing {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [FiniteDimensional ℂ E] (f : E → ℂ)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ) x, f (c • x) = c * f x) :
    Continuous f :=
  let φ : E →ₗ[ℂ] ℂ := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  LinearMap.continuous_of_finiteDimensional φ

private lemma finite_module_of_normedAlgebra [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)]
    (hRing : inst.toRing = _root_.Matrix.instRing)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul) :
    @Module.Finite ℂ (Matrix n n ℂ) _ inst.toRing.toAddCommMonoid
      instAlg.toAlgebra.toModule := by
  have hstd := ring_eq_toStd hRing hSMul
  exact @finite_of_linearEquiv (n → n → ℂ) (Matrix n n ℂ) _ _ _
    inst.toRing.toAddCommGroup instAlg.toAlgebra.toModule
    (fun M ↦ M) (fun M ↦ M) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x y ↦ (hstd.1 x y).symm) (fun c x ↦ (hstd.2.2.2.2.2.2.1 c x).symm)

private lemma completeSpace_of_normedAlgebra [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)]
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl) :
    @CompleteSpace (Matrix n n ℂ) inst.toMetricSpace.toUniformSpace :=
  @completeSpace_of_finiteDimensional_normedRing (Matrix n n ℂ) inst instAlg
    (finite_module_of_normedAlgebra hRing hSMul)

private lemma hasSum_transport_of_normedAlgebra [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)]
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl)
    {f : ℕ → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hsum : HasSum f S) :
    Filter.Tendsto
      (fun s : Finset ℕ ↦ @Finset.sum ℕ (Matrix n n ℂ) inst.toRing.toAddCommMonoid s f)
      (SummationFilter.unconditional ℕ).filter
      (@nhds (Matrix n n ℂ) inst.toMetricSpace.toUniformSpace.toTopologicalSpace S) := by
  have hstd := ring_eq_toStd hRing hSMul
  let SACG : SeminormedAddCommGroup (Matrix n n ℂ) :=
    inst.toNonUnitalNormedRing.toNormedAddCommGroup.toSeminormedAddCommGroup
  have hnorm_bound : ∀ M : Matrix n n ℂ,
      ‖M‖ ≤ ∑ i : n, ∑ j : n, ‖M i j‖ * ‖_root_.Matrix.single i j (1 : ℂ)‖ := by
    intro M
    conv_lhs => rw [matrix_decomp_inst hRing hSMul M]
    refine (@norm_sum_le n (Matrix n n ℂ) SACG _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (@norm_sum_le n (Matrix n n ℂ) SACG _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact instAlg.norm_smul_le (M i j) (_root_.Matrix.single i j (1 : ℂ))
  rw [@Metric.tendsto_nhds (Matrix n n ℂ) (Finset ℕ) inst.toMetricSpace.toPseudoMetricSpace]
  intro ε hε
  let C : ℝ := (∑ i : n, ∑ j : n, ‖_root_.Matrix.single i j (1 : ℂ)‖) + 1
  have hC : 0 < C := by positivity
  have hcomp : ∀ i j : n,
      Filter.Tendsto (fun s : Finset ℕ ↦ (∑ b ∈ s, f b) i j)
        Filter.atTop (𝓝 (S i j)) := fun i j ↦ by
    have hcont : Continuous (fun M : Matrix n n ℂ ↦ M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hcont.tendsto S).comp hsum
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      ∀ i j : n, ‖(∑ b ∈ s, f b) i j - S i j‖ < ε / C := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (hcomp i j)) (ε / C) (div_pos hε hC)
  refine hev.mono fun s hs ↦ ?_
  rw [finset_sum_inst_eq hRing]
  have hdist : @dist (Matrix n n ℂ) inst.toMetricSpace.toPseudoMetricSpace.toDist
      (∑ b ∈ s, f b) S = ‖(∑ b ∈ s, f b) - S‖ := by
    have hd := @dist_eq_norm_sub (Matrix n n ℂ) SACG (∑ b ∈ s, f b) S
    refine hd.trans (congrArg norm ?_)
    exact hstd.2.1 (∑ b ∈ s, f b) S
  rw [hdist]
  have hle := hnorm_bound ((∑ b ∈ s, f b) - S)
  have hsum_le :
      ∑ i : n, ∑ j : n, ‖((∑ b ∈ s, f b) - S) i j‖ * ‖_root_.Matrix.single i j (1 : ℂ)‖ ≤
      (ε / C) * ∑ i : n, ∑ j : n, ‖_root_.Matrix.single i j (1 : ℂ)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hs i j).le (norm_nonneg _)
  refine (hle.trans hsum_le).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
  have hC_lt : ∑ i : n, ∑ j : n, ‖_root_.Matrix.single i j (1 : ℂ)‖ < C := by
    simp only [C, lt_add_iff_pos_right, zero_lt_one]
  exact mul_lt_mul_of_pos_left hC_lt hε

private lemma hasSum_entrywise_of_normedAlgebra [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)]
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl)
    {f : ℕ → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hsum : @HasSum (Matrix n n ℂ) ℕ inst.toRing.toAddCommMonoid
      inst.toMetricSpace.toUniformSpace.toTopologicalSpace f S
      (SummationFilter.unconditional ℕ)) :
    HasSum f S := by
  have hstd := ring_eq_toStd hRing hSMul
  have hfin := finite_module_of_normedAlgebra hRing hSMul
  have ht_entry : ∀ i j : n,
      Filter.Tendsto (fun s : Finset ℕ ↦ (∑ b ∈ s, f b) i j)
        (SummationFilter.unconditional ℕ).filter (𝓝 (S i j)) := fun i j ↦ by
    have hcont : @Continuous (Matrix n n ℂ) ℂ
        inst.toMetricSpace.toUniformSpace.toTopologicalSpace _ (fun M : Matrix n n ℂ ↦ M i j) :=
      @continuous_entry_of_normedRing (Matrix n n ℂ) inst instAlg hfin
        (fun M ↦ M i j)
        (fun x y ↦ by change (inst.toRing.add x y) i j = x i j + y i j; rw [hstd.1]; rfl)
        (fun c x ↦ by
          change (instAlg.toSMul.smul c x) i j = c * x i j
          rw [hstd.2.2.2.2.2.2.1]; rfl)
    have hcomp := @continuous_comp_tendsto (Matrix n n ℂ)
      inst.toMetricSpace.toUniformSpace.toTopologicalSpace (Finset ℕ)
      (SummationFilter.unconditional ℕ).filter
      (fun s : Finset ℕ ↦ @Finset.sum ℕ (Matrix n n ℂ) inst.toRing.toAddCommMonoid s f)
      S (fun M ↦ M i j) hcont hsum
    refine hcomp.congr fun s ↦ ?_
    rw [finset_sum_inst_eq hRing]
  change Filter.Tendsto (fun s : Finset ℕ ↦ fun i j ↦ (∑ b ∈ s, f b) i j)
    (SummationFilter.unconditional ℕ).filter
    (@nhds (n → n → ℂ) Pi.topologicalSpace (fun i j ↦ S i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  exact ht_entry i j

private lemma mem_spectrum_inst_iff [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)]
    (hRing : inst.toRing = _root_.Matrix.instRing)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul)
    (Y : Matrix n n ℂ) (μ : ℂ) :
    μ ∈ @spectrum ℂ (Matrix n n ℂ) _ inst.toRing instAlg.toAlgebra Y ↔
      μ ∈ @spectrum ℂ (Matrix n n ℂ) _ _root_.Matrix.instRing _root_.Matrix.instAlgebra Y := by
  have hstd := ring_eq_toStd hRing hSMul
  have h2 : @algebraMap ℂ (Matrix n n ℂ) _ inst.toRing.toSemiring instAlg.toAlgebra μ =
      μ • (1 : Matrix n n ℂ) := by
    have h := @Algebra.algebraMap_eq_smul_one ℂ (Matrix n n ℂ) _
      inst.toRing.toSemiring instAlg.toAlgebra μ
    have h' : instAlg.toSMul.smul μ inst.toRing.one =
        @algebraMap ℂ (Matrix n n ℂ) _ inst.toRing.toSemiring instAlg.toAlgebra μ := h.symm
    rw [← h', hstd.2.2.2.2.1, hstd.2.2.2.2.2.2.1]
  rw [@spectrum.mem_iff ℂ (Matrix n n ℂ) _ inst.toRing instAlg.toAlgebra,
    @spectrum.mem_iff ℂ (Matrix n n ℂ) _ _root_.Matrix.instRing _root_.Matrix.instAlgebra,
    @Algebra.algebraMap_eq_smul_one ℂ (Matrix n n ℂ) _
      _root_.Matrix.instRing.toSemiring _root_.Matrix.instAlgebra]
  change (¬ @IsUnit _ inst.toRing.toMonoid (inst.toRing.sub _ Y)) ↔
    ¬ IsUnit (μ • (1 : Matrix n n ℂ) - Y)
  rw [h2, hstd.2.1]
  constructor <;> intro h hu <;> apply h
  · have h' : @IsUnit _ _root_.Matrix.instRing.toMonoid (μ • (1 : Matrix n n ℂ) - Y) := hu
    exact congrArg (fun r : Ring (Matrix n n ℂ) ↦
      @IsUnit _ r.toMonoid (μ • (1 : Matrix n n ℂ) - Y)) hRing |>.mpr h'
  · exact congrArg (fun r : Ring (Matrix n n ℂ) ↦
      @IsUnit _ r.toMonoid (μ • (1 : Matrix n n ℂ) - Y)) hRing |>.mp hu

/-- Under any compatible submultiplicative `ℂ`-algebra matrix norm, if `‖Y‖ ≤ 1`, then the
binomial series `j ↦ ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j` is summable. -/
theorem summable_sqrtHalfCoeff_smul_neg_pow [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)] {Y : Matrix n n ℂ} (hY : ‖Y‖ ≤ 1)
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl) :
    Summable (fun j : ℕ ↦ ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j) := by
  have hcs : @CompleteSpace (Matrix n n ℂ) inst.toMetricSpace.toUniformSpace :=
    completeSpace_of_normedAlgebra hRing hSMul
  have hstd := ring_eq_toStd hRing hSMul
  let SACG : SeminormedAddCommGroup (Matrix n n ℂ) :=
    inst.toNonUnitalNormedRing.toNormedAddCommGroup.toSeminormedAddCommGroup
  let SR : SeminormedRing (Matrix n n ℂ) := inst.toSeminormedRing
  have hsm : ∀ j : ℕ, ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j =
      instAlg.toSMul.smul ((sqrtHalfCoeff j : ℝ) : ℂ) (inst.toRing.npow j (inst.toRing.neg Y)) :=
    fun j ↦ by rw [hstd.2.2.1, hstd.2.2.2.2.2.2.2, hstd.2.2.2.2.2.2.1]
  have hsum_inst : @Summable (Matrix n n ℂ) ℕ inst.toRing.toAddCommMonoid
      inst.toMetricSpace.toUniformSpace.toTopologicalSpace
      (fun j : ℕ ↦ ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j)
      (SummationFilter.unconditional ℕ) := by
    refine @Summable.of_norm_bounded_eventually_nat (Matrix n n ℂ)
      SACG hcs _ _ summable_abs_sqrtHalfCoeff ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    rw [hsm j]
    refine (instAlg.norm_smul_le ((sqrtHalfCoeff j : ℝ) : ℂ)
      (inst.toRing.npow j (inst.toRing.neg Y))).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    change ‖@HPow.hPow _ _ _ (@instHPow _ _ inst.toRing.toMonoid.toPow)
        (inst.toRing.neg Y) j‖ ≤ 1
    calc
      ‖@HPow.hPow _ _ _ (@instHPow _ _ inst.toRing.toMonoid.toPow) (inst.toRing.neg Y) j‖
        ≤ ‖inst.toRing.neg Y‖ ^ j := @norm_pow_le' _ SR _ _ hj
      _ = ‖Y‖ ^ j := by rw [@norm_neg _ SACG.toSeminormedAddGroup]
      _ ≤ 1 := pow_le_one₀ (norm_nonneg Y) hY
  obtain ⟨S, hS⟩ := hsum_inst
  exact ⟨S, hasSum_entrywise_of_normedAlgebra hRing hSMul hS⟩

/-- Under any compatible submultiplicative `ℂ`-algebra matrix norm, `‖Y‖ < 1` implies
`spectrum ℂ (1 - Y) ⊆ Complex.slitPlane`. -/
theorem spectrum_one_sub_subset_slitPlane_of_norm_lt_one [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)] {Y : Matrix n n ℂ} (hY : ‖Y‖ < 1)
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl) :
    spectrum ℂ (1 - Y) ⊆ Complex.slitPlane := by
  intro lam hlam
  have h1lam : 1 - lam ∈ spectrum ℂ Y := mem_spectrum_one_sub_iff.mp hlam
  have h1lam_inst : 1 - lam ∈ @spectrum ℂ (Matrix n n ℂ) _ inst.toRing instAlg.toAlgebra Y :=
    (mem_spectrum_inst_iff hRing hSMul Y (1 - lam)).mpr h1lam
  have hnorm : ‖lam - 1‖ < 1 := by
    rw [norm_sub_rev]
    exact (norm_le_norm_of_mem_spectrum hRing hSMul h1lam_inst).trans_lt hY
  exact Complex.ball_one_subset_slitPlane (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)

/-- **Binomial series for `principalSqrt (1 - Y)`:** under any compatible submultiplicative
`ℂ`-algebra matrix norm, if `‖Y‖ < 1`, then
`HasSum (fun j : ℕ ↦ ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j) (principalSqrt (1 - Y))`. -/
theorem principalSqrt_one_sub_hasSum [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)] {Y : Matrix n n ℂ} (hY : ‖Y‖ < 1)
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl) :
    HasSum (fun j : ℕ ↦ ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j) (principalSqrt (1 - Y)) := by
  have hrad : spectralRadius ℂ Y < 1 := by
    rw [spectralRadius_eq_of_unital]
    have hnn : (⟨‖Y‖, norm_nonneg Y⟩ : NNReal) < 1 := NNReal.coe_lt_coe.mp hY
    refine (iSup₂_le fun μ hμ ↦ ?_).trans_lt (ENNReal.coe_lt_coe.mpr hnn)
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (norm_le_norm_of_mem_spectrum hRing hSMul
      ((mem_spectrum_inst_iff hRing hSMul Y μ).mpr hμ)))
  exact principalSqrt_one_sub_hasSum_of_spectralRadius_lt_one hrad

/-- Holomorphic functional calculus representation of `(principalSqrt A)⁻¹` when
`spectrum ℂ A ⊆ Complex.slitPlane`. -/
theorem principalSqrt_inv_eq_holoCalc {A : Matrix n n ℂ}
    (hA : spectrum ℂ A ⊆ Complex.slitPlane) :
    (principalSqrt A)⁻¹ = holoCalc Complex.slitPlane (fun z : ℂ ↦ (Complex.sqrt z)⁻¹) A := by
  have hdiff_inv : DifferentiableOn ℂ (fun z : ℂ ↦ (Complex.sqrt z)⁻¹) Complex.slitPlane :=
    Complex.differentiableOn_sqrt.fun_inv fun z hz h0 ↦ by
      have hre := PaperLib.Complex.sqrt_re_pos_of_mem_slitPlane hz
      rw [h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
  have hmul : principalSqrt A *
      holoCalc Complex.slitPlane (fun z : ℂ ↦ (Complex.sqrt z)⁻¹) A = 1 := by
    rw [principalSqrt_def, ← holoCalc_mul Complex.isOpen_slitPlane hA
      Complex.differentiableOn_sqrt hdiff_inv]
    have hcongr : Set.EqOn (fun z : ℂ ↦ Complex.sqrt z * (Complex.sqrt z)⁻¹)
        (fun _ ↦ 1) Complex.slitPlane := fun z hz ↦ by
      refine mul_inv_cancel₀ fun h0 ↦ ?_
      have hre := PaperLib.Complex.sqrt_re_pos_of_mem_slitPlane hz
      rw [h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    rw [holoCalc_congr Complex.isOpen_slitPlane hA hcongr,
      holoCalc_one Complex.isOpen_slitPlane hA]
  exact _root_.Matrix.inv_eq_right_inv hmul

/-- **Binomial series for `(principalSqrt (1 - Y))⁻¹`:** under any compatible submultiplicative
`ℂ`-algebra matrix norm, if `‖Y‖ < 1`, then
`HasSum (fun j : ℕ ↦ (Ring.choose (1 / 2 + j - 1 : ℝ) j : ℂ) • Y ^ j) (principalSqrt (1 - Y))⁻¹`.
-/
theorem principalSqrt_inv_one_sub_hasSum [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)] {Y : Matrix n n ℂ} (hY : ‖Y‖ < 1)
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl) :
    HasSum (fun j : ℕ ↦ (Ring.choose (1 / 2 + j - 1 : ℝ) j : ℂ) • Y ^ j)
      (principalSqrt (1 - Y))⁻¹ := by
  have hY_spec : spectrum ℂ Y ⊆ Metric.ball (0 : ℂ) 1 := fun μ hμ ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_le_norm_of_mem_spectrum hRing hSMul
      ((mem_spectrum_inst_iff hRing hSMul Y μ).mpr hμ)).trans_lt hY
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a := (2⁻¹ : ℂ))
  have hsum_scalar : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ (Ring.choose (1 / 2 + j - 1 : ℝ) j : ℂ) * z ^ j)
        ((Complex.sqrt (1 - z))⁻¹) := fun z hz ↦ by
    have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ENNReal.ofReal_lt_one.mpr hz
    have hs := hfps.hasSum hmem
    rw [zero_add, one_div] at hs
    refine hs.congr_fun fun j ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
    congr 1
    rw [show (2⁻¹ : ℂ) + (j : ℂ) - 1 = (((1 / 2 + j - 1 : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_choose]
  have hcalc := analyticCalc_hasSum_pow hY_spec hsum_scalar
  have hslit_std : spectrum ℂ (1 - Y) ⊆ Complex.slitPlane :=
    spectrum_one_sub_subset_slitPlane_of_norm_lt_one hY hRing hSMul
  have hcomp_eq : analyticCalc (fun z : ℂ ↦ (Complex.sqrt (1 - z))⁻¹) Y =
      (principalSqrt (1 - Y))⁻¹ := by
    have hψ : ∀ μ ∈ spectrum ℂ Y, AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) μ := fun _ _ ↦
      analyticAt_const.sub analyticAt_id
    have hφ : ∀ μ ∈ spectrum ℂ Y, AnalyticAt ℂ (fun w : ℂ ↦ (Complex.sqrt w)⁻¹) (1 - μ) :=
      fun μ hμ ↦ by
        have hμ_lt : ‖μ‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hY_spec hμ
        have hslit : 1 - μ ∈ Complex.slitPlane :=
          Complex.ball_one_subset_slitPlane
            (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hμ_lt)
        have hsqrt_ne : Complex.sqrt (1 - μ) ≠ 0 := fun h0 ↦ by
          have hre := PaperLib.Complex.sqrt_re_pos_of_mem_slitPlane hslit
          rw [h0, Complex.zero_re] at hre
          exact lt_irrefl 0 hre
        exact (Complex.differentiableOn_sqrt.analyticAt
          (Complex.isOpen_slitPlane.mem_nhds hslit)).inv hsqrt_ne
    have hdiff_inv : DifferentiableOn ℂ (fun w : ℂ ↦ (Complex.sqrt w)⁻¹) Complex.slitPlane :=
      Complex.differentiableOn_sqrt.fun_inv fun w hw h0 ↦ by
        have hre := PaperLib.Complex.sqrt_re_pos_of_mem_slitPlane hw
        rw [h0, Complex.zero_re] at hre
        exact lt_irrefl 0 hre
    have h1Y : analyticCalc (fun z : ℂ ↦ 1 - z) Y = 1 - Y := by
      change analyticCalc (fun z : ℂ ↦ (fun _ ↦ (1 : ℂ)) z - id z) Y = 1 - Y
      rw [analyticCalc_sub (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_id),
        analyticCalc_const, one_smul, analyticCalc_id]
    rw [show (fun z : ℂ ↦ (Complex.sqrt (1 - z))⁻¹) =
        (fun w : ℂ ↦ (Complex.sqrt w)⁻¹) ∘ (fun z : ℂ ↦ 1 - z) from rfl,
      analyticCalc_comp hψ hφ, h1Y,
      analyticCalc_eq_holoCalc Complex.isOpen_slitPlane hslit_std hdiff_inv,
      ← principalSqrt_inv_eq_holoCalc hslit_std]
  rw [hcomp_eq] at hcalc
  exact hcalc

/-- General norm upper bound for `principalSqrt (1 - Y)` under any compatible submultiplicative
`ℂ`-algebra matrix norm with `‖Y‖ < 1`, without assuming `‖1‖ ≤ 1`. -/
theorem norm_principalSqrt_one_sub_le_norm_one_add [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)] {Y : Matrix n n ℂ} (hY : ‖Y‖ < 1)
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl) :
    ‖principalSqrt (1 - Y)‖ ≤ ‖(1 : Matrix n n ℂ)‖ + (1 - Real.sqrt (1 - ‖Y‖)) := by
  have hstd := ring_eq_toStd hRing hSMul
  have hsum_M := principalSqrt_one_sub_hasSum hY hRing hSMul
  have hsum_R := hasSum_abs_sqrtHalfCoeff_mul_pow (norm_nonneg Y) hY
  let g : ℕ → ℝ := fun j ↦ if j = 0 then ‖(1 : Matrix n n ℂ)‖ else |sqrtHalfCoeff j| * ‖Y‖ ^ j
  have h1_sum : HasSum (fun j : ℕ ↦ if j = 0 then ‖(1 : Matrix n n ℂ)‖ - 1 else 0)
      (‖(1 : Matrix n n ℂ)‖ - 1) := hasSum_ite_eq 0 _
  have hg_sum : HasSum g (‖(1 : Matrix n n ℂ)‖ + (1 - Real.sqrt (1 - ‖Y‖))) := by
    have hadd := hsum_R.add h1_sum
    have heq_val : 2 - Real.sqrt (1 - ‖Y‖) + (‖(1 : Matrix n n ℂ)‖ - 1) =
        ‖(1 : Matrix n n ℂ)‖ + (1 - Real.sqrt (1 - ‖Y‖)) := by ring
    rw [heq_val] at hadd
    refine hadd.congr_fun fun j ↦ ?_
    cases j with
    | zero => simp [g, sqrtHalfCoeff_zero]
    | succ k => simp [g]
  let NACG : NormedAddCommGroup (Matrix n n ℂ) := inst.toNonUnitalNormedRing.toNormedAddCommGroup
  let SR : SeminormedRing (Matrix n n ℂ) := inst.toSeminormedRing
  have ht_M : Filter.Tendsto
      (fun s : Finset ℕ ↦ @Finset.sum ℕ (Matrix n n ℂ) NACG.toAddCommGroup.toAddCommMonoid s
        (fun j : ℕ ↦ ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j))
      (SummationFilter.unconditional ℕ).filter
      (@nhds (Matrix n n ℂ) NACG.toUniformSpace.toTopologicalSpace (principalSqrt (1 - Y))) :=
    hasSum_transport_of_normedAlgebra hRing hSMul hsum_M
  refine @norm_le_of_tendsto_sum (Matrix n n ℂ) NACG
      (fun j : ℕ ↦ ((sqrtHalfCoeff j : ℝ) : ℂ) • (-Y) ^ j) g
      (principalSqrt (1 - Y)) _ ht_M hg_sum fun j ↦ ?_
  cases j with
  | zero =>
    simp [g, sqrtHalfCoeff_zero]
  | succ k =>
    simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hsm : ((sqrtHalfCoeff (k + 1) : ℝ) : ℂ) • (-Y) ^ (k + 1) =
        instAlg.toSMul.smul ((sqrtHalfCoeff (k + 1) : ℝ) : ℂ)
          (inst.toRing.npow (k + 1) (inst.toRing.neg Y)) := by
      rw [hstd.2.2.1, hstd.2.2.2.2.2.2.2, hstd.2.2.2.2.2.2.1]
    rw [hsm]
    refine (instAlg.norm_smul_le ((sqrtHalfCoeff (k + 1) : ℝ) : ℂ)
      (inst.toRing.npow (k + 1) (inst.toRing.neg Y))).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    change ‖@HPow.hPow _ _ _ (@instHPow _ _ inst.toRing.toMonoid.toPow)
        (inst.toRing.neg Y) (k + 1)‖ ≤ ‖Y‖ ^ (k + 1)
    calc
      ‖@HPow.hPow _ _ _ (@instHPow _ _ inst.toRing.toMonoid.toPow)
          (inst.toRing.neg Y) (k + 1)‖
        ≤ ‖inst.toRing.neg Y‖ ^ (k + 1) := @norm_pow_le' _ SR _ _ (Nat.succ_pos k)
      _ = ‖Y‖ ^ (k + 1) := by rw [@norm_neg _ NACG.toSeminormedAddCommGroup.toSeminormedAddGroup]

/-- Norm upper bound `‖principalSqrt (1 - Y)‖ ≤ 2 - Real.sqrt (1 - ‖Y‖)` for `‖Y‖ < 1`
whenever `‖(1 : Matrix n n ℂ)‖ ≤ 1`. -/
theorem norm_principalSqrt_one_sub_le [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)] {Y : Matrix n n ℂ} (hY : ‖Y‖ < 1)
    (h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1)
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl) :
    ‖principalSqrt (1 - Y)‖ ≤ 2 - Real.sqrt (1 - ‖Y‖) :=
  (norm_principalSqrt_one_sub_le_norm_one_add hY hRing hSMul).trans (by linarith)

/-- Norm upper bound for `principalSqrt A * principalSqrt (1 - Y)` when `‖Y‖ < 1` and
`‖(1 : Matrix n n ℂ)‖ ≤ 1`. -/
theorem norm_principalSqrt_mul_principalSqrt_one_sub_le [inst : NormedRing (Matrix n n ℂ)]
    [instAlg : NormedAlgebra ℂ (Matrix n n ℂ)] (A : Matrix n n ℂ) {Y : Matrix n n ℂ}
    (hY : ‖Y‖ < 1) (h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1)
    (hRing : inst.toRing = _root_.Matrix.instRing := by rfl)
    (hSMul : instAlg.toSMul = _root_.Matrix.instAlgebra.toSMul := by rfl) :
    ‖principalSqrt A * principalSqrt (1 - Y)‖ ≤
      ‖principalSqrt A‖ * (2 - Real.sqrt (1 - ‖Y‖)) := by
  have hstd := ring_eq_toStd hRing hSMul
  have hmul : ‖principalSqrt A * principalSqrt (1 - Y)‖ ≤
      ‖principalSqrt A‖ * ‖principalSqrt (1 - Y)‖ := by
    rw [← hstd.2.2.2.1]
    exact inst.norm_mul_le (principalSqrt A) (principalSqrt (1 - Y))
  exact hmul.trans (mul_le_mul_of_nonneg_left
    (norm_principalSqrt_one_sub_le hY h1 hRing hSMul) (norm_nonneg _))

end MatrixBinomialSeries

/-! ### Private non-Hermitian `Fin 2` witnesses -/

section Witnesses

-- Non-Hermitian principal square root witness: for `M = [[1, 1], [0, 4]]`,
-- `principalSqrt M = [[1, 1/3], [0, 2]]`, `principalSqrt M ^ 2 = M`, and every eigenvalue of
-- `principalSqrt M` has positive real part.
private theorem principalSqrt_nonHermitian_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, 1], ![0, 4]]
    let S : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, 1 / 3], ![0, 2]]
    ¬ M.IsHermitian ∧ spectrum ℂ M ⊆ Complex.slitPlane ∧
      principalSqrt M = S ∧ S ^ 2 = M ∧ ∀ μ ∈ spectrum ℂ S, 0 < μ.re := by
  intro M S
  have hnotH : ¬ M.IsHermitian := by
    intro hH
    have h01 := congrFun (congrFun hH.eq 1) 0
    simp [M] at h01
  have hSsq : S ^ 2 = M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, M, sq, _root_.Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS_spec : spectrum ℂ S = {1, 2} := by
    ext μ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, _root_.Matrix.isUnit_iff_isUnit_det]
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S).det = (μ - 1) * (μ - 2) := by
      rw [_root_.Matrix.det_fin_two]; simp [S]
    rw [hdet, isUnit_iff_ne_zero, ne_eq, not_not, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hSre : ∀ μ ∈ spectrum ℂ S, 0 < μ.re := by
    intro μ hμ
    rw [hS_spec] at hμ
    rcases hμ with rfl | rfl <;> norm_num
  obtain ⟨hspecM, huniq⟩ := eq_principalSqrt_of_sq_eq hSsq hSre
  exact ⟨hnotH, hspecM, huniq.symm, hSsq, hSre⟩

-- Uniqueness and right-half-plane sharpness witness: for `M = [[1, 1], [0, 4]]`,
-- `N = [[1, -1], [0, -2]]` satisfies `N ^ 2 = M` and `N ≠ principalSqrt M` (`-2 ∈ spectrum ℂ N`).
private theorem principalSqrt_uniqueness_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, 1], ![0, 4]]
    let S : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, 1 / 3], ![0, 2]]
    let N : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, -1], ![0, -2]]
    S ^ 2 = M ∧ (∀ μ ∈ spectrum ℂ S, 0 < μ.re) ∧ S = principalSqrt M ∧
      N ^ 2 = M ∧ (-2 : ℂ) ∈ spectrum ℂ N ∧ N ≠ principalSqrt M := by
  intro M S N
  obtain ⟨_, _, hMS, hSsq, hSre⟩ := principalSqrt_nonHermitian_witness
  have hNsq : N ^ 2 = M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, M, sq, _root_.Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hNmem : (-2 : ℂ) ∈ spectrum ℂ N := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, _root_.Matrix.isUnit_iff_isUnit_det]
    have hdet : ((-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - N).det = 0 := by
      rw [_root_.Matrix.det_fin_two]; simp [N]
    rw [hdet]
    exact not_isUnit_zero
  have hNne : N ≠ principalSqrt M := by
    rw [hMS]
    intro heq
    have h11 := congrFun (congrFun heq 1) 1
    simp [N] at h11
    norm_num at h11
  exact ⟨hSsq, hSre, hMS.symm, hNsq, hNmem, hNne⟩

end Witnesses

end PaperLib.Matrix
