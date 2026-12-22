module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal

import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

/-!
# Orthonormal Polynomial Systems and Moment Projection

This module develops the general theory of orthonormal polynomial sequences $\{p_j\}_{j \ge 0}$
with respect to a real weight function $w : \mathbb{R} \to \mathbb{R}$ on a subset
$s \subseteq \mathbb{R}$, normalization from monic orthogonal polynomial systems
`Polynomial.IsMonicOrthogonalOn`, the orthonormal three-term recurrence relation, orthogonal
projection coefficients `Polynomial.orthoProjCoeff`, finite polynomial expansion identities,
Bessel's inequality and coefficient decay, Parseval's identity via moment determinacy on
weighted $L^2$ spaces, and the quasi-exactly solvable (QES) projection-vanishing and recursive
moment identities.

## Main declarations

* `Polynomial.IsOrthonormalOn`, `Polynomial.isOrthonormalOn_def`,
  `Polynomial.isOrthonormalOn_iff`: predicate characterizing an orthonormal polynomial system
  $\{p_j\}_{j \ge 0}$ on $s$ with respect to $w$.
* `Polynomial.orthonormalPoly`, `Polynomial.orthonormalLeadingCoeff`,
  `Polynomial.orthonormalNormRatio`: normalization $p_j = h_j^{-1/2} P_j$, leading coefficients
  $k_j = h_j^{-1/2}$, and consecutive leading-coefficient ratios $k_{j+1} / k_j$.
* `Polynomial.IsMonicOrthogonalOn.isOrthonormalOn_orthonormalPoly`,
  `Polynomial.IsMonicOrthogonalOn.orthonormal_three_term_recurrence`,
  `Polynomial.IsMonicOrthogonalOn.orthonormal_three_term_recurrence_eval`: orthonormality and
  three-term recurrence for normalized monic orthogonal polynomials.
* `Polynomial.orthoProjCoeff`, `Polynomial.orthoProjCoeff_def`, `Polynomial.orthoProjCoeff_apply`,
  `Polynomial.orthoProjCoeff_eq_sum_coeff_mul_integral`: orthogonal projection coefficients
  $c_j(\Psi) = \int_s p_j(x) \Psi(x)\, dx$ and their moment expansion.
* `Polynomial.IsOrthonormalOn.eq_sum_orthoProjCoeff`,
  `Polynomial.IsOrthonormalOn.integral_sq_sub_sum_orthoProjCoeff`: finite polynomial expansion
  and partial-sum weighted $L^2$ error identity.
* `Polynomial.IsOrthonormalOn.tsum_orthoProjCoeff_sq_le`,
  `Polynomial.IsOrthonormalOn.tendsto_orthoProjCoeff_zero`,
  `Polynomial.IsOrthonormalOn.tsum_orthoProjCoeff_sq_eq`: Bessel's inequality, coefficient decay
  $c_j(\Psi) \to 0$, and Parseval's identity
  $\sum_{j=0}^\infty c_j(\Psi)^2 = \int_s \Psi(x)^2 / w(x)\, dx$.
* `Polynomial.IsOrthonormalOn.orthoProjCoeff_eq_zero_of_mul_weight`,
  `Polynomial.moment_eq_neg_div_sum_of_orthoProjCoeff_eq_zero`: QES projection vanishing for
  $\Psi(x) = Q(x) w(x)$ with $\deg Q \le d$ and recursive moment relation for vanishing modes.
* `Polynomial.isOrthonormalOn_Ioo_zero_one_const_one`,
  `Polynomial.not_isOrthonormalOn_zero_weight`,
  `Polynomial.orthoProjCoeff_qes_vanishing_witness`: positive, negative, and QES vanishing
  non-vacuity witnesses.

## References

* Carlos R. Handy, Daniel Vrinceanu, Rahul Gupta, *A Moments' Analysis of Quasi-Exactly Solvable
  Systems: A New Perspective on the Sextic Anharmonic and Bender-Dunne Potentials*,
  arXiv:1402.5868 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Polynomial Topology

namespace Polynomial

/-! ### Orthonormal polynomial systems -/

/-- A sequence `P : ℕ → ℝ[X]` is an *orthonormal polynomial system* on `s : Set ℝ` with respect to
a weight `w : ℝ → ℝ` if each `P n` has degree `n` and strictly positive leading coefficient,
all weighted products `(P m)(x) (P n)(x) w(x)` are integrable on `s`, and
`∫ x in s, (P m).eval x * (P n).eval x * w x = if m = n then 1 else 0`. -/
def IsOrthonormalOn (s : Set ℝ) (w : ℝ → ℝ) (P : ℕ → ℝ[X]) : Prop :=
  (∀ n, (P n).natDegree = n ∧ 0 < (P n).leadingCoeff) ∧
  (∀ m n, MeasureTheory.IntegrableOn (fun x ↦ (P m).eval x * (P n).eval x * w x) s) ∧
  (∀ m n, ∫ x in s, (P m).eval x * (P n).eval x * w x = if m = n then 1 else 0)

/-- Definitional unfolding of `Polynomial.IsOrthonormalOn`. -/
theorem isOrthonormalOn_def (s : Set ℝ) (w : ℝ → ℝ) (P : ℕ → ℝ[X]) :
    IsOrthonormalOn s w P =
      ((∀ n, (P n).natDegree = n ∧ 0 < (P n).leadingCoeff) ∧
      (∀ m n, MeasureTheory.IntegrableOn (fun x ↦ (P m).eval x * (P n).eval x * w x) s) ∧
      (∀ m n, ∫ x in s, (P m).eval x * (P n).eval x * w x = if m = n then 1 else 0)) :=
  rfl

/-- Characterization of `Polynomial.IsOrthonormalOn`. -/
@[simp, grind =]
theorem isOrthonormalOn_iff {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} :
    IsOrthonormalOn s w P ↔
      ((∀ n, (P n).natDegree = n ∧ 0 < (P n).leadingCoeff) ∧
      (∀ m n, MeasureTheory.IntegrableOn (fun x ↦ (P m).eval x * (P n).eval x * w x) s) ∧
      (∀ m n, ∫ x in s, (P m).eval x * (P n).eval x * w x = if m = n then 1 else 0)) :=
  Iff.rfl

/-! ### Normalization of monic orthogonal polynomials -/

/-- The `j`-th normalized orthogonal polynomial `C ((Real.sqrt (h j))⁻¹) * P j` associated with a
monic orthogonal sequence `P` and squared-norm sequence `h`. -/
noncomputable def orthonormalPoly (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  C ((Real.sqrt (h j))⁻¹) * P j

/-- Definitional unfolding of `Polynomial.orthonormalPoly`. -/
theorem orthonormalPoly_def (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (j : ℕ) :
    orthonormalPoly P h j = C ((Real.sqrt (h j))⁻¹) * P j :=
  rfl

/-- Pointwise application of `Polynomial.orthonormalPoly`. -/
@[simp, grind =]
theorem orthonormalPoly_apply (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (j : ℕ) :
    orthonormalPoly P h j = C ((Real.sqrt (h j))⁻¹) * P j :=
  rfl

/-- The leading coefficient `(Real.sqrt (h j))⁻¹` of the `j`-th normalized monic orthogonal
polynomial. -/
noncomputable def orthonormalLeadingCoeff (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Real.sqrt (h j))⁻¹

/-- Definitional unfolding of `Polynomial.orthonormalLeadingCoeff`. -/
theorem orthonormalLeadingCoeff_def (h : ℕ → ℝ) (j : ℕ) :
    orthonormalLeadingCoeff h j = (Real.sqrt (h j))⁻¹ :=
  rfl

/-- Application of `Polynomial.orthonormalLeadingCoeff`. -/
@[simp, grind =]
theorem orthonormalLeadingCoeff_apply (h : ℕ → ℝ) (j : ℕ) :
    orthonormalLeadingCoeff h j = (Real.sqrt (h j))⁻¹ :=
  rfl

/-- The consecutive leading-coefficient ratio
`orthonormalLeadingCoeff h (j + 1) / orthonormalLeadingCoeff h j` for normalized orthogonal
polynomials. -/
noncomputable def orthonormalNormRatio (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  orthonormalLeadingCoeff h (j + 1) / orthonormalLeadingCoeff h j

/-- Definitional unfolding of `Polynomial.orthonormalNormRatio`. -/
theorem orthonormalNormRatio_def (h : ℕ → ℝ) (j : ℕ) :
    orthonormalNormRatio h j = orthonormalLeadingCoeff h (j + 1) / orthonormalLeadingCoeff h j :=
  rfl

/-- Application of `Polynomial.orthonormalNormRatio`. -/
@[simp, grind =]
theorem orthonormalNormRatio_apply (h : ℕ → ℝ) (j : ℕ) :
    orthonormalNormRatio h j = (Real.sqrt (h (j + 1)))⁻¹ / (Real.sqrt (h j))⁻¹ :=
  rfl

/-- Strict positivity of `orthonormalLeadingCoeff h j` when every `h k` is strictly positive. -/
theorem orthonormalLeadingCoeff_pos {h : ℕ → ℝ} (hh : ∀ k, 0 < h k) (j : ℕ) :
    0 < orthonormalLeadingCoeff h j :=
  inv_pos.mpr (Real.sqrt_pos.mpr (hh j))

/-- Strict positivity of `orthonormalNormRatio h j` when every `h k` is strictly positive. -/
theorem orthonormalNormRatio_pos {h : ℕ → ℝ} (hh : ∀ k, 0 < h k) (j : ℕ) :
    0 < orthonormalNormRatio h j :=
  div_pos (orthonormalLeadingCoeff_pos hh (j + 1)) (orthonormalLeadingCoeff_pos hh j)

/-- Exact degree of `orthonormalPoly P h j` when `(P k).natDegree = k` and `0 < h k`. -/
theorem natDegree_orthonormalPoly {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hdeg : ∀ k, (P k).natDegree = k) (hh : ∀ k, 0 < h k) (j : ℕ) :
    (orthonormalPoly P h j).natDegree = j := by
  have hc : (Real.sqrt (h j))⁻¹ ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr (hh j))).ne'
  rw [orthonormalPoly_def, natDegree_C_mul hc, hdeg j]

/-- Leading coefficient of `orthonormalPoly P h j` when every `P k` is monic. -/
theorem leadingCoeff_orthonormalPoly {P : ℕ → ℝ[X]} (hP : ∀ k, (P k).Monic)
    (h : ℕ → ℝ) (j : ℕ) :
    (orthonormalPoly P h j).leadingCoeff = orthonormalLeadingCoeff h j := by
  rw [orthonormalPoly_def, leadingCoeff_mul, leadingCoeff_C, (hP j).leadingCoeff, mul_one,
    orthonormalLeadingCoeff_def]

namespace IsMonicOrthogonalOn

variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
  (hO : IsMonicOrthogonalOn s w P h)

include hO

/-- Normalizing a monic orthogonal polynomial sequence `P` on `s` with respect to `w` and `h`
yields an orthonormal polynomial system `IsOrthonormalOn s w (orthonormalPoly P h)`. -/
theorem isOrthonormalOn_orthonormalPoly :
    IsOrthonormalOn s w (orthonormalPoly P h) := by
  refine ⟨fun n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · refine ⟨natDegree_orthonormalPoly hO.natDegree hO.normSq_pos n, ?_⟩
    rw [leadingCoeff_orthonormalPoly hO.monic h n]
    exact orthonormalLeadingCoeff_pos hO.normSq_pos n
  · have hfun :
        (fun x ↦ (orthonormalPoly P h m).eval x * (orthonormalPoly P h n).eval x * w x) =
          fun x ↦ ((Real.sqrt (h m))⁻¹ * (Real.sqrt (h n))⁻¹) *
            ((P m).eval x * (P n).eval x * w x) := by
      ext x
      simp only [orthonormalPoly_def, eval_mul, eval_C]
      ring
    rw [hfun]
    exact (hO.integrable m n).const_mul _
  · have hfun :
        (fun x ↦ (orthonormalPoly P h m).eval x * (orthonormalPoly P h n).eval x * w x) =
          fun x ↦ ((Real.sqrt (h m))⁻¹ * (Real.sqrt (h n))⁻¹) *
            ((P m).eval x * (P n).eval x * w x) := by
      ext x
      simp only [orthonormalPoly_def, eval_mul, eval_C]
      ring
    rw [hfun, MeasureTheory.integral_const_mul, hO.ortho m n]
    split_ifs with hmn
    · subst hmn
      have hn : 0 < h m := hO.normSq_pos m
      rw [← mul_inv, Real.mul_self_sqrt hn.le, inv_mul_cancel₀ hn.ne']
    · rw [mul_zero]

/-- Three-term recurrence relation for the normalized orthonormal polynomials `orthonormalPoly P h`.
-/
theorem orthonormal_three_term_recurrence (j : ℕ) :
    orthonormalPoly P h (j + 1) =
      (X - C (monicRecAlpha s w P h j)) * C (orthonormalNormRatio h j) * orthonormalPoly P h j -
        C (monicRecBeta h j * orthonormalNormRatio h j * orthonormalNormRatio h (j - 1)) *
          orthonormalPoly P h (j - 1) := by
  have hrec := hO.three_term_recurrence j
  have hsj : Real.sqrt (h j) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos j)).ne'
  have hsj1 : Real.sqrt (h (j + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos (j + 1))).ne'
  have hfirst :
      (X - C (monicRecAlpha s w P h j)) * C (orthonormalNormRatio h j) * orthonormalPoly P h j =
        C ((Real.sqrt (h (j + 1)))⁻¹) * ((X - C (monicRecAlpha s w P h j)) * P j) := by
    rw [orthonormalPoly_def, orthonormalNormRatio_apply]
    have hcoeff :
        ((Real.sqrt (h (j + 1)))⁻¹ / (Real.sqrt (h j))⁻¹) * (Real.sqrt (h j))⁻¹ =
          (Real.sqrt (h (j + 1)))⁻¹ :=
      div_mul_cancel₀ _ (inv_ne_zero hsj)
    calc
      (X - C (monicRecAlpha s w P h j)) *
          C ((Real.sqrt (h (j + 1)))⁻¹ / (Real.sqrt (h j))⁻¹) *
          (C ((Real.sqrt (h j))⁻¹) * P j)
          = C (((Real.sqrt (h (j + 1)))⁻¹ / (Real.sqrt (h j))⁻¹) * (Real.sqrt (h j))⁻¹) *
              ((X - C (monicRecAlpha s w P h j)) * P j) := by
            rw [map_mul]
            ring
      _ = C ((Real.sqrt (h (j + 1)))⁻¹) * ((X - C (monicRecAlpha s w P h j)) * P j) := by
            rw [hcoeff]
  have hsecond :
      C (monicRecBeta h j * orthonormalNormRatio h j * orthonormalNormRatio h (j - 1)) *
          orthonormalPoly P h (j - 1) =
        C ((Real.sqrt (h (j + 1)))⁻¹) * (C (monicRecBeta h j) * P (j - 1)) := by
    cases j with
    | zero =>
      simp only [monicRecBeta_zero, zero_mul, map_zero, mul_zero]
    | succ m =>
      rw [Nat.add_sub_cancel, orthonormalPoly_def, orthonormalNormRatio_apply,
        orthonormalNormRatio_apply]
      have hsm : Real.sqrt (h m) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos m)).ne'
      have hsm1 : Real.sqrt (h (m + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos (m + 1))).ne'
      have hsm2 : Real.sqrt (h (m + 2)) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos (m + 2))).ne'
      have hcoeff :
          monicRecBeta h (m + 1) *
              ((Real.sqrt (h (m + 2)))⁻¹ / (Real.sqrt (h (m + 1)))⁻¹) *
              ((Real.sqrt (h (m + 1)))⁻¹ / (Real.sqrt (h m))⁻¹) *
              (Real.sqrt (h m))⁻¹ =
            (Real.sqrt (h (m + 2)))⁻¹ * monicRecBeta h (m + 1) := by
        field_simp [hsm, hsm1, hsm2]
      calc
        C (monicRecBeta h (m + 1) *
            ((Real.sqrt (h (m + 2)))⁻¹ / (Real.sqrt (h (m + 1)))⁻¹) *
            ((Real.sqrt (h (m + 1)))⁻¹ / (Real.sqrt (h m))⁻¹)) *
            (C ((Real.sqrt (h m))⁻¹) * P m)
            = C (monicRecBeta h (m + 1) *
                ((Real.sqrt (h (m + 2)))⁻¹ / (Real.sqrt (h (m + 1)))⁻¹) *
                ((Real.sqrt (h (m + 1)))⁻¹ / (Real.sqrt (h m))⁻¹) *
                (Real.sqrt (h m))⁻¹) * P m := by
              rw [← mul_assoc, ← map_mul]
        _ = C ((Real.sqrt (h (m + 2)))⁻¹ * monicRecBeta h (m + 1)) * P m := by
              rw [hcoeff]
        _ = C ((Real.sqrt (h (m + 2)))⁻¹) * (C (monicRecBeta h (m + 1)) * P m) := by
              rw [map_mul, mul_assoc]
  rw [hfirst, hsecond, orthonormalPoly_def, ← mul_sub]
  congr 1
  linear_combination -hrec

/-- Pointwise evaluation of the orthonormal three-term recurrence relation at `x : ℝ`. -/
theorem orthonormal_three_term_recurrence_eval (j : ℕ) (x : ℝ) :
    (orthonormalPoly P h (j + 1)).eval x =
      (x - monicRecAlpha s w P h j) * orthonormalNormRatio h j * (orthonormalPoly P h j).eval x -
        (monicRecBeta h j * orthonormalNormRatio h j * orthonormalNormRatio h (j - 1)) *
          (orthonormalPoly P h (j - 1)).eval x := by
  have hrec := congrArg (Polynomial.eval x) (hO.orthonormal_three_term_recurrence j)
  simpa only [eval_sub, eval_mul, eval_X, eval_C] using hrec

end IsMonicOrthogonalOn

/-! ### Orthogonal projection coefficients and finite polynomial expansion -/

/-- The `j`-th orthogonal projection coefficient `∫ x in s, (P j).eval x * Ψ x` of a function
`Ψ : ℝ → ℝ` against a polynomial sequence `P : ℕ → ℝ[X]` on `s : Set ℝ`. -/
noncomputable def orthoProjCoeff (s : Set ℝ) (P : ℕ → ℝ[X]) (Ψ : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ x in s, (P j).eval x * Ψ x

/-- Definitional unfolding of `Polynomial.orthoProjCoeff`. -/
theorem orthoProjCoeff_def (s : Set ℝ) (P : ℕ → ℝ[X]) (Ψ : ℝ → ℝ) (j : ℕ) :
    orthoProjCoeff s P Ψ j = ∫ x in s, (P j).eval x * Ψ x :=
  rfl

/-- Application of `Polynomial.orthoProjCoeff`. -/
theorem orthoProjCoeff_apply (s : Set ℝ) (P : ℕ → ℝ[X]) (Ψ : ℝ → ℝ) (j : ℕ) :
    orthoProjCoeff s P Ψ j = ∫ x in s, (P j).eval x * Ψ x :=
  rfl

/-- Moment expansion of `orthoProjCoeff s P Ψ j`: if every monomial product `x ^ i * Ψ x` for
`i ≤ (P j).natDegree` is integrable on `s`, then `orthoProjCoeff s P Ψ j` expands as
`∑ i ∈ Finset.range ((P j).natDegree + 1), (P j).coeff i * ∫ x in s, x ^ i * Ψ x`. -/
theorem orthoProjCoeff_eq_sum_coeff_mul_integral {s : Set ℝ} {P : ℕ → ℝ[X]}
    {Ψ : ℝ → ℝ} {j : ℕ}
    (hInt : ∀ i ≤ (P j).natDegree, MeasureTheory.IntegrableOn (fun x ↦ x ^ i * Ψ x) s) :
    orthoProjCoeff s P Ψ j =
      ∑ i ∈ Finset.range ((P j).natDegree + 1), (P j).coeff i * ∫ x in s, x ^ i * Ψ x := by
  rw [orthoProjCoeff_def]
  have hfun : (fun x ↦ (P j).eval x * Ψ x) =
      fun x ↦ ∑ i ∈ Finset.range ((P j).natDegree + 1), (P j).coeff i * (x ^ i * Ψ x) := by
    ext x
    rw [(P j).eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
  · intro i hi
    exact (hInt i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_mul ((P j).coeff i)

namespace IsOrthonormalOn

section FiniteExpansion

variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} (hO : IsOrthonormalOn s w P)

include hO

/-- Every polynomial `P n` in an orthonormal system has degree `n`. -/
theorem natDegree (n : ℕ) : (P n).natDegree = n :=
  (hO.1 n).1

/-- Every polynomial `P n` in an orthonormal system has strictly positive leading coefficient. -/
theorem leadingCoeff_pos (n : ℕ) : 0 < (P n).leadingCoeff :=
  (hO.1 n).2

/-- Every polynomial `P n` in an orthonormal system has nonzero `n`-th coefficient. -/
theorem coeff_self_ne_zero (n : ℕ) : (P n).coeff n ≠ 0 := by
  have hlc : (P n).leadingCoeff ≠ 0 := (hO.leadingCoeff_pos n).ne'
  rwa [leadingCoeff, hO.natDegree n] at hlc

/-- Every polynomial `P n` in an orthonormal system is nonzero. -/
theorem ne_zero (n : ℕ) : P n ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp (hO.leadingCoeff_pos n).ne'

/-- Exact degree of `P n` in `WithBot ℕ`. -/
theorem degree_eq (n : ℕ) : (P n).degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree (hO.ne_zero n), hO.natDegree n]

/-- Integrability of `(P m)(x) (P n)(x) w(x)` on `s`. -/
theorem integrable (m n : ℕ) :
    MeasureTheory.IntegrableOn (fun x ↦ (P m).eval x * (P n).eval x * w x) s :=
  hO.2.1 m n

/-- Orthonormality relation on `s` with respect to `w`. -/
theorem ortho (m n : ℕ) :
    ∫ x in s, (P m).eval x * (P n).eval x * w x = if m = n then 1 else 0 :=
  hO.2.2 m n

/-- Weighted `L²` normalization `∫ x in s, (P n)(x)^2 w(x) = 1`. -/
theorem integral_sq_eq (n : ℕ) :
    ∫ x in s, ((P n).eval x) ^ 2 * w x = 1 := by
  simp_rw [sq]
  simpa using hO.ortho n n

/-- Orthogonality of distinct members `P m` and `P n` (`m ≠ n`) on `s` with respect to `w`. -/
theorem integral_mul_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in s, (P m).eval x * (P n).eval x * w x = 0 := by
  simpa [hmn] using hO.ortho m n

private lemma exists_sum_repr (Q : ℝ[X]) (d : ℕ) (hd : Q.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, Q = ∑ j ∈ Finset.range (d + 1), C (c j) * P j := by
  induction d generalizing Q with
  | zero =>
    have hP0 : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (hO.natDegree 0)
    have hQ0 : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd)
    refine ⟨fun _ ↦ Q.coeff 0 / (P 0).coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    dsimp only
    conv_rhs => arg 2; rw [hP0]
    rw [← map_mul, div_mul_cancel₀ _ (hO.coeff_self_ne_zero 0), ← hQ0]
  | succ d ih =>
    let a : ℝ := Q.coeff (d + 1) / (P (d + 1)).coeff (d + 1)
    let R : ℝ[X] := Q - C a * P (d + 1)
    have hR : R.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [R, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · simp [a, div_mul_cancel₀ _ (hO.coeff_self_ne_zero (d + 1))]
      · have hQk : Q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hlt)
        have hPk : (P (d + 1)).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree (d + 1)]; exact hlt)
        simp [hQk, hPk]
    obtain ⟨c', hc'⟩ := ih R hR
    refine ⟨fun j ↦ if j = d + 1 then a else c' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range (d + 1), C (if j = d + 1 then a else c' j) * P j = R := by
      rw [hc']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ d + 1 := Nat.ne_of_lt (Finset.mem_range.mp hj)
      simp [hne]
    rw [hsum]
    simp [R]

private lemma integrableOn_eval_mul_eval_mul_weight (Q R : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun x ↦ Q.eval x * R.eval x * w x) s := by
  obtain ⟨a, ha⟩ := hO.exists_sum_repr Q Q.natDegree le_rfl
  obtain ⟨b, hb⟩ := hO.exists_sum_repr R R.natDegree le_rfl
  have hfun : (fun x ↦ Q.eval x * R.eval x * w x) =
      fun x ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), ∑ j ∈ Finset.range (R.natDegree + 1),
        (a i * b j) * ((P i).eval x * (P j).eval x * w x) := by
    ext x
    conv_lhs => rw [ha, hb]
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun]
  refine MeasureTheory.integrable_finsetSum _ fun i _ ↦ ?_
  refine MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
  exact (hO.integrable i j).const_mul (a i * b j)

/-- Finite orthogonal polynomial expansion: every polynomial `Q` of degree at most `d` equals
`∑ j ∈ Finset.range (d + 1), C (orthoProjCoeff s P (fun x ↦ Q.eval x * w x) j) * P j`. -/
theorem eq_sum_orthoProjCoeff (Q : ℝ[X]) (d : ℕ) (hd : Q.natDegree ≤ d) :
    Q = ∑ j ∈ Finset.range (d + 1),
      C (orthoProjCoeff s P (fun x ↦ Q.eval x * w x) j) * P j := by
  obtain ⟨c, hc⟩ := hO.exists_sum_repr Q d hd
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 2
  rw [orthoProjCoeff_def]
  have hfun : (fun x ↦ (P j).eval x * (Q.eval x * w x)) =
      fun x ↦ ∑ i ∈ Finset.range (d + 1), c i * ((P i).eval x * (P j).eval x * w x) := by
    ext x
    conv_lhs => rw [hc]
    simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun, MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, hO.ortho]
    simp [hj]
  · intro i _
    exact (hO.integrable i j).const_mul (c i)

/-- Partial-sum weighted `L²` residual identity for a polynomial `Q`:
`∫ x in s, (Q.eval x - ∑ j ∈ Finset.range N, c_j (P j).eval x)^2 * w x =`
`(∫ x in s, Q.eval x ^ 2 * w x) - ∑ j ∈ Finset.range N, c_j ^ 2`, where
`c_j = orthoProjCoeff s P (fun y ↦ Q.eval y * w y) j`. -/
theorem integral_sq_sub_sum_orthoProjCoeff (Q : ℝ[X]) (N : ℕ) :
    ∫ x in s, (Q.eval x - ∑ j ∈ Finset.range N,
        orthoProjCoeff s P (fun y ↦ Q.eval y * w y) j * (P j).eval x) ^ 2 * w x =
      (∫ x in s, Q.eval x ^ 2 * w x) -
        ∑ j ∈ Finset.range N, orthoProjCoeff s P (fun y ↦ Q.eval y * w y) j ^ 2 := by
  let c : ℕ → ℝ := fun j ↦ orthoProjCoeff s P (fun y ↦ Q.eval y * w y) j
  let S : ℝ[X] := ∑ j ∈ Finset.range N, C (c j) * P j
  have hS : ∀ x : ℝ, S.eval x = ∑ j ∈ Finset.range N, c j * (P j).eval x := fun x ↦ by
    simp only [S, eval_finsetSum, eval_mul, eval_C]
  have hfun :
      (fun x ↦ (Q.eval x - ∑ j ∈ Finset.range N, c j * (P j).eval x) ^ 2 * w x) =
        fun x ↦ Q.eval x ^ 2 * w x -
          (2 * (S.eval x * Q.eval x * w x) - S.eval x * S.eval x * w x) := by
    ext x
    rw [hS x]
    ring
  have hintQQ : MeasureTheory.IntegrableOn (fun x ↦ Q.eval x ^ 2 * w x) s := by
    simpa only [sq] using hO.integrableOn_eval_mul_eval_mul_weight Q Q
  have hintSQ : MeasureTheory.IntegrableOn (fun x ↦ S.eval x * Q.eval x * w x) s :=
    hO.integrableOn_eval_mul_eval_mul_weight S Q
  have hint2SQ : MeasureTheory.IntegrableOn (fun x ↦ 2 * (S.eval x * Q.eval x * w x)) s :=
    hintSQ.const_mul 2
  have hintSS : MeasureTheory.IntegrableOn (fun x ↦ S.eval x * S.eval x * w x) s :=
    hO.integrableOn_eval_mul_eval_mul_weight S S
  have hintRHS :
      MeasureTheory.IntegrableOn
        (fun x ↦ 2 * (S.eval x * Q.eval x * w x) - S.eval x * S.eval x * w x) s :=
    hint2SQ.sub hintSS
  have hcross : ∫ x in s, S.eval x * Q.eval x * w x = ∑ j ∈ Finset.range N, c j ^ 2 := by
    have h1 : (fun x ↦ S.eval x * Q.eval x * w x) =
        fun x ↦ ∑ j ∈ Finset.range N, c j * ((P j).eval x * (Q.eval x * w x)) := by
      ext x
      rw [hS x, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_const_mul, ← orthoProjCoeff_def, sq]
    · intro j _
      have h2 : (fun x ↦ c j * ((P j).eval x * (Q.eval x * w x))) =
          fun x ↦ c j * ((P j).eval x * Q.eval x * w x) := by
        ext x; ring
      rw [h2]
      exact (hO.integrableOn_eval_mul_eval_mul_weight (P j) Q).const_mul (c j)
  have hdiag : ∫ x in s, S.eval x * S.eval x * w x = ∑ j ∈ Finset.range N, c j ^ 2 := by
    have h1 : (fun x ↦ S.eval x * S.eval x * w x) =
        fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (c j * c k) * ((P j).eval x * (P k).eval x * w x) := by
      ext x
      rw [hS x, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h1, MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hO.integrable j k).const_mul (c j * c k)]
      simp_rw [MeasureTheory.integral_const_mul, hO.ortho]
      rw [Finset.sum_eq_single j]
      · simp [sq]
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro hnj
        exact absurd hj hnj
    · intro j _
      exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
        (hO.integrable j k).const_mul (c j * c k)
  rw [hfun, MeasureTheory.integral_sub hintQQ hintRHS,
    MeasureTheory.integral_sub hint2SQ hintSS, MeasureTheory.integral_const_mul,
    hcross, hdiag]
  ring

end FiniteExpansion

/-! ### Bessel's inequality, coefficient decay, and Parseval's identity -/

section BesselParseval

private lemma aemeasurable_weight {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : IsOrthonormalOn s w P) :
    AEMeasurable w (MeasureTheory.volume.restrict s) := by
  let c₀ : ℝ := (P 0).leadingCoeff
  have hc₀ : 0 < c₀ := hO.leadingCoeff_pos 0
  have hP0 : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (hO.natDegree 0)
  have hcoeff0 : (P 0).coeff 0 = c₀ := by
    change (P 0).coeff 0 = (P 0).leadingCoeff
    rw [leadingCoeff, hO.natDegree 0]
  have hint : MeasureTheory.Integrable w (MeasureTheory.volume.restrict s) := by
    have h0 := (hO.integrable 0 0).const_mul (c₀ * c₀)⁻¹
    have hfun : (fun x ↦ (c₀ * c₀)⁻¹ * ((P 0).eval x * (P 0).eval x * w x)) = w := by
      ext x
      conv_lhs => rw [hP0, eval_C, hcoeff0]
      calc
        (c₀ * c₀)⁻¹ * (c₀ * c₀ * w x)
            = ((c₀ * c₀)⁻¹ * (c₀ * c₀)) * w x := by ring
        _ = w x := by rw [inv_mul_cancel₀ (mul_pos hc₀ hc₀).ne', one_mul]
    rwa [hfun] at h0
  exact hint.aestronglyMeasurable.aemeasurable

private lemma memLp_poly_withDensity {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : IsOrthonormalOn s w P) (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 < w x)
    (hwm : AEMeasurable w (MeasureTheory.volume.restrict s)) (n : ℕ) :
    MeasureTheory.MemLp
      (fun x : ℝ ↦ (algebraMap ℝ ℝ) ((P n).eval x / Real.sqrt (1 : ℝ))) 2
      ((MeasureTheory.volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict s
  set ν : MeasureTheory.Measure ℝ := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hfun :
      (fun x : ℝ ↦ (algebraMap ℝ ℝ) ((P n).eval x / Real.sqrt (1 : ℝ))) =
        fun x ↦ (P n).eval x := by
    ext x
    simp
  rw [hfun]
  have hg_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ (P n).eval x) μ :=
    (P n).continuous.aestronglyMeasurable
  have hg_meas_ν : MeasureTheory.AEStronglyMeasurable (fun x ↦ (P n).eval x) ν :=
    hg_meas.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
  have hsqrt_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ √(w x) * (P n).eval x) μ :=
    hwm.sqrt.aestronglyMeasurable.mul hg_meas
  have hsq_int : MeasureTheory.Integrable (fun x ↦ (√(w x) * (P n).eval x) ^ 2) μ := by
    refine (hO.integrable n n).congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
    rw [mul_pow, Real.sq_sqrt (hw x hx).le]
    ring
  have hmem_μ : MeasureTheory.MemLp (fun x ↦ √(w x) * (P n).eval x) 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hsqrt_meas).2 hsq_int
  refine (MeasureTheory.memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
  rw [← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity μ w hwm hg_meas]
  exact hmem_μ.eLpNorm_lt_top

private lemma memLp_div_weight_withDensity {s : Set ℝ} {w : ℝ → ℝ}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 < w x)
    (hwm : AEMeasurable w (MeasureTheory.volume.restrict s))
    {Ψ : ℝ → ℝ}
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s))
    (hΨ2 : MeasureTheory.IntegrableOn (fun x ↦ Ψ x ^ 2 / w x) s) :
    MeasureTheory.MemLp (fun x ↦ Ψ x / w x) 2
      ((MeasureTheory.volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict s
  set ν : MeasureTheory.Measure ℝ := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hf_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ Ψ x / w x) μ := by
    have hmul : MeasureTheory.AEStronglyMeasurable (fun x ↦ Ψ x * (w x)⁻¹) μ :=
      hΨm.mul hwm.inv.aestronglyMeasurable
    simpa only [← div_eq_mul_inv] using hmul
  have hf_meas_ν : MeasureTheory.AEStronglyMeasurable (fun x ↦ Ψ x / w x) ν :=
    hf_meas.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
  have hsqrt_meas :
      MeasureTheory.AEStronglyMeasurable (fun x ↦ √(w x) * (Ψ x / w x)) μ :=
    hwm.sqrt.aestronglyMeasurable.mul hf_meas
  have hsq_int : MeasureTheory.Integrable (fun x ↦ (√(w x) * (Ψ x / w x)) ^ 2) μ := by
    refine hΨ2.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
    have hwx : w x ≠ 0 := (hw x hx).ne'
    rw [mul_pow, div_pow, Real.sq_sqrt (hw x hx).le]
    field_simp [hwx]
  have hmem_μ : MeasureTheory.MemLp (fun x ↦ √(w x) * (Ψ x / w x)) 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hsqrt_meas).2 hsq_int
  refine (MeasureTheory.memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
  rw [← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity μ w hwm hf_meas]
  exact hmem_μ.eLpNorm_lt_top

private lemma inner_bareNormalizedLp_eq_orthoProjCoeff {s : Set ℝ} {w : ℝ → ℝ}
    {P : ℕ → ℝ[X]} (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 < w x)
    (hwm : AEMeasurable w (MeasureTheory.volume.restrict s))
    {Ψ : ℝ → ℝ}
    (hmem : ∀ n, MeasureTheory.MemLp
      (fun x : ℝ ↦ (algebraMap ℝ ℝ) ((P n).eval x / Real.sqrt (1 : ℝ))) 2
      ((MeasureTheory.volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (w x)))
    (hf : MeasureTheory.MemLp (fun x ↦ Ψ x / w x) 2
      ((MeasureTheory.volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (w x)))
    (j : ℕ) :
    inner ℝ
      (TauCeti.bareNormalizedLp (𝕜 := ℝ) (fun n x ↦ (P n).eval x) w (fun _ ↦ 1) hmem j)
      (hf.toLp (fun x ↦ Ψ x / w x)) =
      orthoProjCoeff s P Ψ j := by
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict s
  set ν : MeasureTheory.Measure ℝ := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  rw [MeasureTheory.L2.inner_def]
  have h1 :
      (fun x ↦ inner ℝ
        (TauCeti.bareNormalizedLp (𝕜 := ℝ) (fun n x ↦ (P n).eval x) w (fun _ ↦ 1) hmem j x)
        (hf.toLp (fun x ↦ Ψ x / w x) x)) =ᵐ[ν]
      fun x ↦ (P j).eval x * (Ψ x / w x) := by
    filter_upwards
      [TauCeti.coeFn_bareNormalizedLp (𝕜 := ℝ) (fun n x ↦ (P n).eval x) w (fun _ ↦ 1) hmem j,
       hf.coeFn_toLp] with x hbj hF
    rw [hbj, hF, RCLike.inner_apply, RCLike.conj_to_real, Algebra.algebraMap_self,
      RingHom.id_apply, Real.sqrt_one, div_one, mul_comm]
  rw [integral_congr_ae h1,
    integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    orthoProjCoeff_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
  rw [ENNReal.toReal_ofReal (hw x hx).le, smul_eq_mul]
  have hwx : w x ≠ 0 := (hw x hx).ne'
  field_simp [hwx]

private lemma inner_self_toLp_div_weight {s : Set ℝ} {w : ℝ → ℝ}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 < w x)
    (hwm : AEMeasurable w (MeasureTheory.volume.restrict s))
    {Ψ : ℝ → ℝ}
    (hf : MeasureTheory.MemLp (fun x ↦ Ψ x / w x) 2
      ((MeasureTheory.volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (w x))) :
    inner ℝ (hf.toLp (fun x ↦ Ψ x / w x)) (hf.toLp (fun x ↦ Ψ x / w x)) =
      ∫ x in s, Ψ x ^ 2 / w x := by
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict s
  set ν : MeasureTheory.Measure ℝ := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  rw [MeasureTheory.L2.inner_def]
  have h1 :
      (fun x ↦ inner ℝ (hf.toLp (fun x ↦ Ψ x / w x) x) (hf.toLp (fun x ↦ Ψ x / w x) x)) =ᵐ[ν]
      fun x ↦ (Ψ x / w x) ^ 2 := by
    filter_upwards [hf.coeFn_toLp] with x hF
    rw [hF, RCLike.inner_apply, RCLike.conj_to_real, sq]
  rw [integral_congr_ae h1,
    integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
  rw [ENNReal.toReal_ofReal (hw x hx).le, smul_eq_mul]
  have hwx : w x ≠ 0 := (hw x hx).ne'
  field_simp [hwx]

private lemma summable_orthoProjCoeff_sq_and_le {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : IsOrthonormalOn s w P) {Ψ : ℝ → ℝ} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, 0 < w x)
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s))
    (hΨ2 : MeasureTheory.IntegrableOn (fun x ↦ Ψ x ^ 2 / w x) s) :
    Summable (fun j ↦ orthoProjCoeff s P Ψ j ^ 2) ∧
      ∑' j, orthoProjCoeff s P Ψ j ^ 2 ≤ ∫ x in s, Ψ x ^ 2 / w x := by
  have hwm : AEMeasurable w (MeasureTheory.volume.restrict s) :=
    aemeasurable_weight hO
  have hwpos : ∀ᵐ x ∂(MeasureTheory.volume.restrict s), 0 < w x :=
    MeasureTheory.ae_restrict_of_forall_mem hs hw
  have hmem := memLp_poly_withDensity hO hs hw hwm
  have hf := memLp_div_weight_withDensity hs hw hwm hΨm hΨ2
  have hb :
      Orthonormal ℝ
        (TauCeti.bareNormalizedLp (𝕜 := ℝ) (fun n x ↦ (P n).eval x) w (fun _ ↦ 1) hmem) :=
    TauCeti.orthonormal_bareNormalizedLp (𝕜 := ℝ) (fun n x ↦ (P n).eval x) w (fun _ ↦ 1)
      (hwpos.mono fun _ hx ↦ hx.le) hwm (fun _ ↦ one_pos)
      (fun m n ↦ by simpa using hO.ortho m n) hmem
  have hinner :
      ∀ j, inner ℝ
          (TauCeti.bareNormalizedLp (𝕜 := ℝ) (fun n x ↦ (P n).eval x) w (fun _ ↦ 1) hmem j)
          (hf.toLp (fun x ↦ Ψ x / w x)) =
        orthoProjCoeff s P Ψ j :=
    inner_bareNormalizedLp_eq_orthoProjCoeff hs hw hwm hmem hf
  have hsum : Summable (fun j ↦ orthoProjCoeff s P Ψ j ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs, hinner] using
      hb.inner_products_summable (hf.toLp (fun x ↦ Ψ x / w x))
  have hbes := hb.tsum_inner_products_le (hf.toLp (fun x ↦ Ψ x / w x))
  have hself :
      ‖hf.toLp (fun x ↦ Ψ x / w x)‖ ^ 2 = ∫ x in s, Ψ x ^ 2 / w x := by
    rw [← real_inner_self_eq_norm_sq]
    exact inner_self_toLp_div_weight hs hw hwm hf
  have hle : ∑' j, orthoProjCoeff s P Ψ j ^ 2 ≤ ∫ x in s, Ψ x ^ 2 / w x := by
    simpa only [Real.norm_eq_abs, sq_abs, hinner, hself] using hbes
  exact ⟨hsum, hle⟩

variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} (hO : IsOrthonormalOn s w P)

include hO

/-- **Bessel's inequality** for an orthonormal polynomial system `P` on `s` with respect to a
positive weight `w`: for every `Ψ` with `Ψ^2 / w` integrable on `s`,
`∑' j, orthoProjCoeff s P Ψ j ^ 2 ≤ ∫ x in s, Ψ x ^ 2 / w x`. -/
theorem tsum_orthoProjCoeff_sq_le {Ψ : ℝ → ℝ} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, 0 < w x)
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s))
    (hΨ2 : MeasureTheory.IntegrableOn (fun x ↦ Ψ x ^ 2 / w x) s) :
    ∑' j, orthoProjCoeff s P Ψ j ^ 2 ≤ ∫ x in s, Ψ x ^ 2 / w x :=
  (summable_orthoProjCoeff_sq_and_le hO hs hw hΨm hΨ2).2

/-- **Decay of orthogonal projection coefficients**: under the hypotheses of Bessel's inequality,
`orthoProjCoeff s P Ψ j → 0` as `j → ∞`. -/
theorem tendsto_orthoProjCoeff_zero {Ψ : ℝ → ℝ} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, 0 < w x)
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s))
    (hΨ2 : MeasureTheory.IntegrableOn (fun x ↦ Ψ x ^ 2 / w x) s) :
    Filter.Tendsto (orthoProjCoeff s P Ψ) Filter.atTop (𝓝 0) := by
  have hsum : Summable (fun j ↦ orthoProjCoeff s P Ψ j ^ 2) :=
    (summable_orthoProjCoeff_sq_and_le hO hs hw hΨm hΨ2).1
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have habs :
      (fun j ↦ |orthoProjCoeff s P Ψ j|) =
        fun j ↦ Real.sqrt (orthoProjCoeff s P Ψ j ^ 2) := by
    ext j
    rw [Real.sqrt_sq_eq_abs]
  have htend : Filter.Tendsto (fun j ↦ Real.sqrt (orthoProjCoeff s P Ψ j ^ 2))
      Filter.atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  simpa only [Function.comp_def, habs] using htend

/-- **Parseval's identity** for an orthonormal polynomial system `P` on `s` with respect to a
positive weight `w` carrying one finite exponential moment `∫ x in s, exp (a * |x|) * w x < ∞`
(`a > 0`): for every `Ψ` with `Ψ^2 / w` integrable on `s`,
`∑' j, orthoProjCoeff s P Ψ j ^ 2 = ∫ x in s, Ψ x ^ 2 / w x`. -/
theorem tsum_orthoProjCoeff_sq_eq {Ψ : ℝ → ℝ} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, 0 < w x)
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s))
    (hΨ2 : MeasureTheory.IntegrableOn (fun x ↦ Ψ x ^ 2 / w x) s)
    (hexp : ∃ a : ℝ, 0 < a ∧ MeasureTheory.IntegrableOn (fun x ↦ Real.exp (a * |x|) * w x) s) :
    ∑' j, orthoProjCoeff s P Ψ j ^ 2 = ∫ x in s, Ψ x ^ 2 / w x := by
  have hwm : AEMeasurable w (MeasureTheory.volume.restrict s) :=
    aemeasurable_weight hO
  have hwpos : ∀ᵐ x ∂(MeasureTheory.volume.restrict s), 0 < w x :=
    MeasureTheory.ae_restrict_of_forall_mem hs hw
  have hmem := memLp_poly_withDensity hO hs hw hwm
  have hf := memLp_div_weight_withDensity hs hw hwm hΨm hΨ2
  obtain ⟨a, ha, hexpa⟩ := hexp
  have hexp_ν :
      ∃ a : ℝ, 0 < a ∧ MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
        ((MeasureTheory.volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    refine ⟨a, ha, (MeasureTheory.integrable_withDensity_iff_integrable_smul₀'
      hwm.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_⟩
    refine hexpa.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
    rw [ENNReal.toReal_ofReal (hw x hx).le, smul_eq_mul, mul_comm]
  have hcomplete :
      (Submodule.span ℝ (Set.range
        (TauCeti.bareNormalizedLp (𝕜 := ℝ) (fun n x ↦ (P n).eval x) w (fun _ ↦ 1) hmem)))ᗮ =
        ⊥ :=
    TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ) P w (fun _ ↦ 1)
      hO.degree_eq (fun _ ↦ one_pos) hexp_ν hmem
  let B := TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := ℝ)
    (fun n x ↦ (P n).eval x) w (fun _ ↦ 1)
    (hwpos.mono fun _ hx ↦ hx.le) hwm (fun _ ↦ one_pos)
    (fun m n ↦ by simpa using hO.ortho m n) hmem hcomplete
  have hpars := B.tsum_inner_mul_inner
    (hf.toLp (fun x ↦ Ψ x / w x)) (hf.toLp (fun x ↦ Ψ x / w x))
  have hB :
      ⇑B = TauCeti.bareNormalizedLp (𝕜 := ℝ) (fun n x ↦ (P n).eval x) w (fun _ ↦ 1) hmem :=
    TauCeti.coe_hilbertBasisOfWeightedMeasure _ _ _ _ _ _ _ _ _
  have hterm :
      (fun i ↦ inner ℝ (hf.toLp (fun x ↦ Ψ x / w x)) (B i) *
          inner ℝ (B i) (hf.toLp (fun x ↦ Ψ x / w x))) =
        fun i ↦ orthoProjCoeff s P Ψ i ^ 2 := by
    ext i
    rw [hB]
    conv_lhs =>
      arg 1
      rw [real_inner_comm]
    rw [inner_bareNormalizedLp_eq_orthoProjCoeff hs hw hwm hmem hf i, sq]
  rw [hterm, inner_self_toLp_div_weight hs hw hwm hf] at hpars
  exact hpars

end BesselParseval

/-! ### QES projection vanishing and recursive moment identity -/

section QESMomentRecursion

private lemma setIntegral_eq_zero_of_eqOn {s : Set ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ s, f x = g x) (hg : MeasureTheory.IntegrableOn g s)
    (hint : ∫ x in s, g x = 0) :
    ∫ x in s, f x = 0 := by
  by_cases hf : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict s)
  · have hnull :
        MeasureTheory.NullMeasurableSet {x | f x ≠ g x} (MeasureTheory.volume.restrict s) :=
      (hf.nullMeasurableSet_eq_fun hg.aestronglyMeasurable).compl
    have hae : f =ᵐ[MeasureTheory.volume.restrict s] g := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply₀ hnull]
      have hempty : {x | f x ≠ g x} ∩ s = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun hx hxs ↦ hx (hfg x hxs)
      rw [hempty, MeasureTheory.measure_empty]
    rw [MeasureTheory.integral_congr_ae hae, hint]
  · exact MeasureTheory.integral_undef fun hfi ↦ hf hfi.aestronglyMeasurable

variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} (hO : IsOrthonormalOn s w P)

include hO

/-- **Quasi-exact solvability (QES) projection vanishing**: if `Ψ x = Q.eval x * w x` on `s`
for a polynomial `Q` that is zero or satisfies `Q.natDegree ≤ d`, then every orthogonal
projection coefficient `orthoProjCoeff s P Ψ j` with `d < j` vanishes. -/
theorem orthoProjCoeff_eq_zero_of_mul_weight {Ψ : ℝ → ℝ} {Q : ℝ[X]} {d : ℕ}
    (hΨ : ∀ x ∈ s, Ψ x = Q.eval x * w x) (hQ : Q = 0 ∨ Q.natDegree ≤ d)
    {j : ℕ} (hj : d < j) :
    orthoProjCoeff s P Ψ j = 0 := by
  rw [orthoProjCoeff_def]
  have hint_zero : ∫ x in s, (P j).eval x * (Q.eval x * w x) = 0 := by
    rcases hQ with rfl | hdeg
    · simp
    · obtain ⟨c, hc⟩ := hO.exists_sum_repr Q d hdeg
      have hfun : (fun x ↦ (P j).eval x * (Q.eval x * w x)) =
          fun x ↦ ∑ i ∈ Finset.range (d + 1), c i * ((P i).eval x * (P j).eval x * w x) := by
        ext x
        conv_lhs => rw [hc]
        simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfun, MeasureTheory.integral_finsetSum]
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hij : i ≠ j := by
          have hlt : i < d + 1 := Finset.mem_range.mp hi
          omega
        rw [MeasureTheory.integral_const_mul, hO.integral_mul_eq_zero hij, mul_zero]
      · intro i _
        exact (hO.integrable i j).const_mul (c i)
  have hint_g : MeasureTheory.IntegrableOn (fun x ↦ (P j).eval x * (Q.eval x * w x)) s := by
    have hfun : (fun x ↦ (P j).eval x * (Q.eval x * w x)) =
        fun x ↦ (P j).eval x * Q.eval x * w x := by
      ext x; ring
    rw [hfun]
    exact hO.integrableOn_eval_mul_eval_mul_weight (P j) Q
  exact setIntegral_eq_zero_of_eqOn
    (fun x hx ↦ by rw [hΨ x hx]) hint_g hint_zero

end QESMomentRecursion

end IsOrthonormalOn

/-- **Recursive moment identity**: whenever `orthoProjCoeff s P Ψ j = 0` with
`(P j).natDegree ≤ j`, `(P j).coeff j ≠ 0`, and `x ^ i * Ψ x` integrable on `s` for all `i ≤ j`,
the `j`-th moment `∫ x in s, x ^ j * Ψ x` is determined recursively by the lower moments:
`∫ x in s, x ^ j * Ψ x =`
`-((P j).coeff j)⁻¹ * ∑ i ∈ Finset.range j, (P j).coeff i * ∫ x in s, x ^ i * Ψ x`. -/
theorem moment_eq_neg_div_sum_of_orthoProjCoeff_eq_zero {s : Set ℝ} {P : ℕ → ℝ[X]}
    {Ψ : ℝ → ℝ} {j : ℕ}
    (h0 : orthoProjCoeff s P Ψ j = 0) (hdeg : (P j).natDegree ≤ j)
    (hcoeff : (P j).coeff j ≠ 0)
    (hInt : ∀ i ≤ j, MeasureTheory.IntegrableOn (fun x ↦ x ^ i * Ψ x) s) :
    ∫ x in s, x ^ j * Ψ x =
      -((P j).coeff j)⁻¹ * ∑ i ∈ Finset.range j, (P j).coeff i * ∫ x in s, x ^ i * Ψ x := by
  have hdeg_eq : (P j).natDegree = j :=
    le_antisymm hdeg (le_natDegree_of_ne_zero hcoeff)
  have hexp := orthoProjCoeff_eq_sum_coeff_mul_integral
    (fun i hi ↦ hInt i (hi.trans hdeg))
  rw [h0, hdeg_eq, Finset.sum_range_succ] at hexp
  have hmul :
      (P j).coeff j * ∫ x in s, x ^ j * Ψ x =
        -(∑ i ∈ Finset.range j, (P j).coeff i * ∫ x in s, x ^ i * Ψ x) := by
    linarith
  calc
    ∫ x in s, x ^ j * Ψ x
        = ((P j).coeff j)⁻¹ * ((P j).coeff j * ∫ x in s, x ^ j * Ψ x) := by
          rw [inv_mul_cancel_left₀ hcoeff]
    _ = -((P j).coeff j)⁻¹ * ∑ i ∈ Finset.range j, (P j).coeff i * ∫ x in s, x ^ i * Ψ x := by
          rw [hmul]
          ring

/-! ### Non-vacuity witnesses -/

/-- Positive non-vacuity witness for `IsOrthonormalOn`: the normalized Gram--Schmidt orthogonal
polynomials for the constant weight `w = 1` on `Set.Ioo (0 : ℝ) 1`. -/
theorem isOrthonormalOn_Ioo_zero_one_const_one :
    IsOrthonormalOn (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1)
      (orthonormalPoly
        (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
        (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))) :=
  isMonicOrthogonalOn_Ioo_zero_one_const_one.isOrthonormalOn_orthonormalPoly

/-- Negative non-vacuity witness for `IsOrthonormalOn`: the identically zero weight admits no
orthonormal polynomial system on any set `s`. -/
theorem not_isOrthonormalOn_zero_weight (s : Set ℝ) (P : ℕ → ℝ[X]) :
    ¬ IsOrthonormalOn s (fun _ ↦ 0) P := by
  intro hO
  have h0 := hO.ortho 0 0
  simp at h0

/-- Concrete QES projection-vanishing witness on `(0, 1)` for `d = 1` and `j = 2`: the degree-`1`
polynomial `Q(x) = x + 1` against the constant weight `w = 1` has vanishing projection coefficient
against the degree-`2` orthonormal polynomial. -/
theorem orthoProjCoeff_qes_vanishing_witness :
    orthoProjCoeff (Set.Ioo (0 : ℝ) 1)
      (orthonormalPoly
        (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
        (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1)))
      (fun x ↦ x + 1) 2 = 0 :=
  isOrthonormalOn_Ioo_zero_one_const_one.orthoProjCoeff_eq_zero_of_mul_weight
    (Q := X + 1) (d := 1) (fun x _ ↦ by simp) (Or.inr (by simp)) (by decide)

end Polynomial

end
