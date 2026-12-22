/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import PaperLib.Analysis.ODE.RouthHurwitz

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Exponential.EuclideanCLM
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed

/-!
# Planar Matrix Exponentials, Continuous-Time Kreiss Theorem, and Exact `2 × 2` Reactivity

For $2 \times 2$ complex and real matrices (`Matrix (Fin 2) (Fin 2)`), this module specializes the
general transient-growth and pseudospectral theory from
`PaperLib.Analysis.Matrix.TransientGrowth.{Basic, Pseudospectrum}` into exact closed-form
formulas and sharp finite-dimensional bounds:

- `Matrix.upperTriangularFinTwo`: algebraic normal form, spectrum, exact exponentials in both
  distinct-diagonal (`exp_smul_upperTriangularFinTwo_of_ne`) and repeated-diagonal
  (`exp_smul_upperTriangularFinTwo_eq`) cases, and a unified Duhamel integral formula for the
  off-diagonal entry.
- **Continuous-time $2 \times 2$ Kreiss Matrix Theorem**
  (`Matrix.l2_opNorm_exp_le_two_mul_exp_one_mul_kreissConst`): via Schur unitary
  triangularization and an explicit single-point resolvent estimate, every $2 \times 2$ complex
  matrix with bounded Kreiss ratio (and in particular every Hurwitz-stable $2 \times 2$ matrix)
  satisfies $\|e^{t A}\|_{2 \to 2} \le 2 e \, \mathcal{K}(A)$ for all $t \ge 0$.
- **Exact closed-form real $2 \times 2$ reactivity**:
  `Matrix.reactivity_finTwo_real` establishes
  $$r(M) = \frac{M_{00} + M_{11} + \sqrt{(M_{00} - M_{11})^2 + (M_{01} + M_{10})^2}}{2},$$
  together with `Matrix.isReactive_finTwo_real_iff` and the joint Hurwitz-reactive criterion
  `Matrix.isHurwitzStable_and_isReactive_finTwo_iff`.

## Main declarations

- `Matrix.upperTriangularFinTwo`, `Matrix.exp_smul_upperTriangularFinTwo_of_ne`,
  `Matrix.exp_smul_upperTriangularFinTwo_eq`, `Matrix.exp_real_smul_upperTriangularFinTwo_zero_one`.
- `Matrix.l2_opNorm_exp_le_two_mul_exp_one_mul_kreissConst_of_hurwitz`,
  `Matrix.l2_opNorm_exp_le_two_mul_exp_one_mul_kreissConst`,
  `Matrix.l2_opNorm_exp_real_le_two_mul_exp_one_mul_kreissConst_of_hurwitz`.
- `Matrix.reactivity_finTwo_real`, `Matrix.isReactive_finTwo_real_iff`,
  `Matrix.isReactive_finTwo_real_iff_det_lt_of_trace_nonpos`,
  `Matrix.isHurwitzStable_and_isReactive_finTwo_iff`,
  `Matrix.exists_hurwitz_reactive_and_non_reactive_finTwo`.

## References

* Fasma Diele, Andrew L. Krause, Deborah Lacitignola, Carmela Marangi, Angela Monti, et al.,
  *Transient Instability and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon
  Dynamics*, arXiv:2501.08757 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter NormedSpace Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Matrix

/-! ### `2 × 2` Upper-Triangular Matrices and Exact Exponentials -/

section UpperTriangularFinTwo

/-- The $2 \times 2$ upper-triangular matrix `[[a, b], [0, d]]`. -/
def upperTriangularFinTwo {R : Type*} [Zero R] (a b d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun | 0, 0 => a | 0, 1 => b | 1, 0 => 0 | 1, 1 => d

theorem upperTriangularFinTwo_def {R : Type*} [Zero R] (a b d : R) :
    upperTriangularFinTwo a b d =
      Matrix.of fun | 0, 0 => a | 0, 1 => b | 1, 0 => 0 | 1, 1 => d := by rfl

@[simp, grind =] theorem upperTriangularFinTwo_zero_zero {R : Type*} [Zero R] (a b d : R) :
    upperTriangularFinTwo a b d 0 0 = a := by rfl

@[simp, grind =] theorem upperTriangularFinTwo_zero_one {R : Type*} [Zero R] (a b d : R) :
    upperTriangularFinTwo a b d 0 1 = b := by rfl

@[simp, grind =] theorem upperTriangularFinTwo_one_zero {R : Type*} [Zero R] (a b d : R) :
    upperTriangularFinTwo a b d 1 0 = 0 := by rfl

@[simp, grind =] theorem upperTriangularFinTwo_one_one {R : Type*} [Zero R] (a b d : R) :
    upperTriangularFinTwo a b d 1 1 = d := by rfl

@[simp]
theorem upperTriangularFinTwo_zero {R : Type*} [Zero R] :
    upperTriangularFinTwo (0 : R) 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem upperTriangularFinTwo_one {R : Type*} [Zero R] [One R] :
    upperTriangularFinTwo (1 : R) 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem smul_upperTriangularFinTwo {S R : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) (a b d : R) :
    c • upperTriangularFinTwo a b d = upperTriangularFinTwo (c • a) (c • b) (c • d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem upperTriangularFinTwo_add {R : Type*} [AddMonoid R] (a₁ b₁ d₁ a₂ b₂ d₂ : R) :
    upperTriangularFinTwo a₁ b₁ d₁ + upperTriangularFinTwo a₂ b₂ d₂ =
      upperTriangularFinTwo (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem upperTriangularFinTwo_mul {R : Type*} [NonUnitalSemiring R] (a₁ b₁ d₁ a₂ b₂ d₂ : R) :
    upperTriangularFinTwo a₁ b₁ d₁ * upperTriangularFinTwo a₂ b₂ d₂ =
      upperTriangularFinTwo (a₁ * a₂) (a₁ * b₂ + b₁ * d₂) (d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem isUpperTriangular_upperTriangularFinTwo {R : Type*} [Zero R] (a b d : R) :
    (upperTriangularFinTwo a b d).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · simp at hij
  · simp at hij
  · rfl
  · simp at hij

theorem eq_upperTriangularFinTwo_of_isUpperTriangular {R : Type*} [Zero R]
    {T : Matrix (Fin 2) (Fin 2) R} (hT : T.IsUpperTriangular) :
    T = upperTriangularFinTwo (T 0 0) (T 0 1) (T 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact hT (by decide : (1 : Fin 2) > 0)
  · rfl

@[simp]
theorem det_upperTriangularFinTwo {R : Type*} [CommRing R] (a b d : R) :
    (upperTriangularFinTwo a b d).det = a * d := by
  rw [Matrix.det_fin_two]; simp

@[simp]
theorem trace_upperTriangularFinTwo {R : Type*} [AddCommMonoid R] (a b d : R) :
    (upperTriangularFinTwo a b d).trace = a + d := by
  rw [Matrix.trace_fin_two]; simp

theorem mem_spectrum_upperTriangularFinTwo_iff (a b d z : ℂ) :
    z ∈ spectrum ℂ (upperTriangularFinTwo a b d) ↔ z = a ∨ z = d := by
  have heq : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - upperTriangularFinTwo a b d =
      upperTriangularFinTwo (z - a) (-b) (z - d) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, heq, det_upperTriangularFinTwo, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]

private lemma l2_opNorm_single_zero_one_le (q : ℂ) :
    ‖Matrix.single (0 : Fin 2) (1 : Fin 2) q‖ ≤ ‖q‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q) fun x ↦ ?_
  rw [toEuclideanCLM_apply]
  have hsq : ‖(Matrix.single (0 : Fin 2) (1 : Fin 2) q).toEuclideanLin x‖ ^ 2 ≤
      (‖q‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, mul_pow]
    nlinarith only [sq_nonneg ‖q‖, sq_nonneg ‖x.ofLp 0‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Elementary `ℓ²` operator-norm bound for a $2 \times 2$ upper-triangular complex matrix. -/
theorem l2_opNorm_upperTriangularFinTwo_le (p q r : ℂ) :
    ‖upperTriangularFinTwo p q r‖ ≤ max ‖p‖ ‖r‖ + ‖q‖ := by
  have hsplit : upperTriangularFinTwo p q r =
      Matrix.diagonal ![p, r] + Matrix.single (0 : Fin 2) (1 : Fin 2) q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdiag : ‖Matrix.diagonal ![p, r]‖ ≤ max ‖p‖ ‖r‖ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i <;> simp
  calc ‖upperTriangularFinTwo p q r‖
    _ = ‖Matrix.diagonal ![p, r] + Matrix.single (0 : Fin 2) (1 : Fin 2) q‖ := by rw [hsplit]
    _ ≤ ‖Matrix.diagonal ![p, r]‖ + ‖Matrix.single (0 : Fin 2) (1 : Fin 2) q‖ := norm_add_le _ _
    _ ≤ max ‖p‖ ‖r‖ + ‖q‖ := add_le_add hdiag (l2_opNorm_single_zero_one_le q)

private lemma exp_complex_smul_one (z : ℂ) :
    exp (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Complex.exp z • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective <|
    show toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ = toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ by
      rw [toEuclideanCLM_exp, map_smul, map_one,
        ← Algebra.algebraMap_eq_smul_one (R := ℂ),
        ← NormedSpace.algebraMap_exp_comm (𝕂 := ℂ), Complex.exp_eq_exp_ℂ,
        Algebra.algebraMap_eq_smul_one, map_smul, map_one]

private lemma exp_smul_nilpotentShiftFinTwo_complex (c : ℂ) :
    exp (c • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) =
      1 + c • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hsq : N ^ 2 = 0 := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  open scoped Matrix.Norms.Operator in rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, smul_pow, hsq, smul_zero, zero_mul, smul_zero]]
  simp [Finset.sum_range_succ, Nat.factorial]

/-- **Exact exponential of a $2 \times 2$ upper-triangular complex matrix** with distinct diagonal
entries (`a ≠ d`). -/
theorem exp_smul_upperTriangularFinTwo_of_ne (a b d : ℂ) (had : a ≠ d) (t : ℂ) :
    exp (t • upperTriangularFinTwo a b d) =
      upperTriangularFinTwo (Complex.exp (t * a))
        (b * (Complex.exp (t * a) - Complex.exp (t * d)) / (a - d)) (Complex.exp (t * d)) := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := upperTriangularFinTwo 1 (b / (d - a)) 1
  let Q : Matrix (Fin 2) (Fin 2) ℂ := upperTriangularFinTwo 1 (-b / (d - a)) 1
  have hPQ : P * Q = 1 := by
    simp only [P, Q, upperTriangularFinTwo_mul, mul_one, one_mul, ← upperTriangularFinTwo_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have hQP : Q * P = 1 := by
    simp only [P, Q, upperTriangularFinTwo_mul, mul_one, one_mul, ← upperTriangularFinTwo_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  have hconj : t • upperTriangularFinTwo a b d =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![t * a, t * d] *
        ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [sub_ne_zero.mpr had.symm]
    ring
  rw [hconj, Matrix.exp_units_conj, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, P, Q, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_eq_exp_ℂ]
  field_simp [sub_ne_zero.mpr had]
  ring

/-- **Exact exponential of a $2 \times 2$ Jordan / repeated-eigenvalue upper-triangular matrix**
(`a = d`). -/
theorem exp_smul_upperTriangularFinTwo_eq (a b : ℂ) (t : ℂ) :
    exp (t • upperTriangularFinTwo a b a) =
      upperTriangularFinTwo (Complex.exp (t * a)) (t * b * Complex.exp (t * a))
        (Complex.exp (t * a)) := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hsplit : t • upperTriangularFinTwo a b a =
      (t * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (t * b) • N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    exp_complex_smul_one, exp_smul_nilpotentShiftFinTwo_complex, smul_mul_assoc, one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

theorem exp_smul_upperTriangularFinTwo_zero_zero (a b d : ℂ) (t : ℂ) :
    exp (t • upperTriangularFinTwo a b d) 0 0 = Complex.exp (t * a) := by
  by_cases had : a = d
  · subst had; rw [exp_smul_upperTriangularFinTwo_eq]; simp
  · rw [exp_smul_upperTriangularFinTwo_of_ne a b d had]; simp

theorem exp_smul_upperTriangularFinTwo_one_zero (a b d : ℂ) (t : ℂ) :
    exp (t • upperTriangularFinTwo a b d) 1 0 = 0 := by
  by_cases had : a = d
  · subst had; rw [exp_smul_upperTriangularFinTwo_eq]; simp
  · rw [exp_smul_upperTriangularFinTwo_of_ne a b d had]; simp

theorem exp_smul_upperTriangularFinTwo_one_one (a b d : ℂ) (t : ℂ) :
    exp (t • upperTriangularFinTwo a b d) 1 1 = Complex.exp (t * d) := by
  by_cases had : a = d
  · subst had; rw [exp_smul_upperTriangularFinTwo_eq]; simp
  · rw [exp_smul_upperTriangularFinTwo_of_ne a b d had]; simp

/-- Unified Duhamel-integral formula for the `(0, 1)` entry of
`exp ((t : ℂ) • upperTriangularFinTwo a b d)`, valid uniformly for both `a = d` and `a ≠ d`. -/
theorem exp_real_smul_upperTriangularFinTwo_zero_one (a b d : ℂ) (t : ℝ) :
    exp ((t : ℂ) • upperTriangularFinTwo a b d) 0 1 =
      b * ∫ s in (0 : ℝ)..t, Complex.exp ((s : ℂ) * a + ((t - s : ℝ) : ℂ) * d) := by
  by_cases had : a = d
  · subst had
    rw [exp_smul_upperTriangularFinTwo_eq, upperTriangularFinTwo_zero_one]
    have hconst : (fun s : ℝ ↦ Complex.exp ((s : ℂ) * a + ((t - s : ℝ) : ℂ) * a)) =
        fun _ ↦ Complex.exp ((t : ℂ) * a) := by
      ext s
      rw [Complex.ofReal_sub]
      congr 1; ring
    rw [hconst, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    ring
  · rw [exp_smul_upperTriangularFinTwo_of_ne a b d had, upperTriangularFinTwo_zero_one]
    simp_rw [Complex.ofReal_sub]
    have hderiv : ∀ s : ℝ, HasDerivAt
        (fun u : ℝ ↦ Complex.exp ((u : ℂ) * a + ((t : ℂ) - (u : ℂ)) * d) / (a - d))
        (Complex.exp ((s : ℂ) * a + ((t : ℂ) - (s : ℂ)) * d)) s := fun s ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * a + ((t : ℂ) - (u : ℂ)) * d) (a - d) s := by
        have hd1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
        have hd2 : HasDerivAt (fun u : ℝ ↦ (t : ℂ) - (u : ℂ)) (-1 : ℂ) s :=
          ((hasDerivAt_const s (t : ℂ)).fun_sub hd1).congr_deriv (zero_sub (1 : ℂ))
        refine ((hd1.mul_const a).add (hd2.mul_const d)).congr_deriv ?_
        ring
      have hd := ((Complex.hasDerivAt_exp _).comp s hlin).div_const (a - d)
      refine hd.congr_deriv ?_
      field_simp [sub_ne_zero.mpr had]
    have hcont : Continuous fun s : ℝ ↦ Complex.exp ((s : ℂ) * a + ((t : ℂ) - (s : ℂ)) * d) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).add
          ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) (hcont.intervalIntegrable 0 t)
    rw [hftc]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, zero_add]
    ring

private lemma real_mul_exp_neg_mul_le_inv_exp_one {m t : ℝ} (hm : 0 < m) :
    t * Real.exp (-m * t) ≤ (Real.exp 1 * m)⁻¹ := by
  have hexp : m * t ≤ Real.exp (m * t - 1) := by simpa using Real.add_one_le_exp (m * t - 1)
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg] at hexp
  have hmul :
      (m * t) * Real.exp (-m * t) ≤ (Real.exp (m * t) * (Real.exp 1)⁻¹) * Real.exp (-m * t) :=
    mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  have h1 : (Real.exp (m * t) * (Real.exp 1)⁻¹) * Real.exp (-m * t) = (Real.exp 1)⁻¹ := by
    rw [mul_right_comm, ← Real.exp_add, show m * t + -m * t = 0 by ring, Real.exp_zero, one_mul]
  rw [h1] at hmul
  have h2 : t * Real.exp (-m * t) ≤ m⁻¹ * (Real.exp 1)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hm).le
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul] at this
  exact h2.trans_eq (by rw [mul_inv, mul_comm])

private lemma norm_exp_real_smul_upperTriangularFinTwo_zero_one_le_inv_exp_one
    {a b d : ℂ} {t : ℝ} (ht : 0 ≤ t) (ha : a.re < 0) (hd : d.re < 0) :
    ‖exp ((t : ℂ) • upperTriangularFinTwo a b d) 0 1‖ ≤
      ‖b‖ * (Real.exp 1 * min (-a.re) (-d.re))⁻¹ := by
  set m := min (-a.re) (-d.re)
  have hm : 0 < m := lt_min (neg_pos.mpr ha) (neg_pos.mpr hd)
  rw [exp_real_smul_upperTriangularFinTwo_zero_one, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg b)
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-m * t)) MeasureTheory.volume 0 t :=
    continuous_const.intervalIntegrable 0 t
  have hnorm : ‖∫ s in (0 : ℝ)..t, Complex.exp ((s : ℂ) * a + ((t - s : ℝ) : ℂ) * d)‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-m * t) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun s hs ↦ ?_) hint_const
    rw [Complex.norm_exp]
    have hre : ((s : ℂ) * a + ((t - s : ℝ) : ℂ) * d).re = s * a.re + (t - s) * d.re := by simp
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    have ha_le : a.re ≤ -m := by linarith [min_le_left (-a.re) (-d.re)]
    have hd_le : d.re ≤ -m := by linarith [min_le_right (-a.re) (-d.re)]
    nlinarith [hs.1, hs.2]
  have hval : ∫ _ in (0 : ℝ)..t, Real.exp (-m * t) = t * Real.exp (-m * t) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact hnorm.trans (hval ▸ real_mul_exp_neg_mul_le_inv_exp_one hm)

private lemma norm_exp_real_smul_upperTriangularFinTwo_zero_one_le_inv_gap
    {a b d : ℂ} {t : ℝ} (ht : 0 ≤ t) (ha : a.re < 0) (hd : d.re < 0)
    (hgap : min (-a.re) (-d.re) < max (-a.re) (-d.re)) :
    ‖exp ((t : ℂ) • upperTriangularFinTwo a b d) 0 1‖ ≤
      ‖b‖ / (max (-a.re) (-d.re) - min (-a.re) (-d.re)) := by
  set m := min (-a.re) (-d.re)
  set M := max (-a.re) (-d.re)
  have hne_re : a.re ≠ d.re := by
    intro h
    simp only [m, M, h, min_self, max_self] at hgap
    exact lt_irrefl _ hgap
  have had : a ≠ d := fun h ↦ hne_re (congrArg Complex.re h)
  rw [exp_smul_upperTriangularFinTwo_of_ne a b d had, upperTriangularFinTwo_zero_one, norm_div,
    norm_mul]
  have hsub_le : ‖a.re - d.re‖ ≤ ‖a - d‖ := by
    rw [Real.norm_eq_abs, show a.re - d.re = (a - d).re by simp]
    exact Complex.abs_re_le_norm (a - d)
  have hgap_pos : 0 < M - m := sub_pos.mpr hgap
  have hgap_eq : |a.re - d.re| = M - m := by
    rcases le_total a.re d.re with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      have h1 : m = -d.re := min_eq_right (by linarith)
      have h2 : M = -a.re := max_eq_left (by linarith)
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have h1 : m = -a.re := min_eq_left (by linarith)
      have h2 : M = -d.re := max_eq_right (by linarith)
      linarith
  have hnum : ‖Complex.exp ((t : ℂ) * a) - Complex.exp ((t : ℂ) * d)‖ ≤ 2 := by
    have h1 : ‖Complex.exp ((t : ℂ) * a)‖ ≤ 1 := by
      rw [Complex.norm_exp, show ((t : ℂ) * a).re = t * a.re by simp, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos ht ha.le
    have h2 : ‖Complex.exp ((t : ℂ) * d)‖ ≤ 1 := by
      rw [Complex.norm_exp, show ((t : ℂ) * d).re = t * d.re by simp, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos ht hd.le
    exact (norm_sub_le _ _).trans (by linarith)
  have hnum_sharp : ‖Complex.exp ((t : ℂ) * a) - Complex.exp ((t : ℂ) * d)‖ / ‖a - d‖ ≤
      1 / (M - m) := by
    have h_int : ‖∫ s in (0 : ℝ)..t, Complex.exp ((s : ℂ) * a + ((t - s : ℝ) : ℂ) * d)‖ ≤
        (1 / (M - m)) := by
      have hint_scalar : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s * a.re + (t - s) * d.re))
          MeasureTheory.volume 0 t :=
        (Real.continuous_exp.comp ((continuous_id.mul continuous_const).add
          ((continuous_const.sub continuous_id).mul continuous_const))).intervalIntegrable 0 t
      have hnorm : ‖∫ s in (0 : ℝ)..t, Complex.exp ((s : ℂ) * a + ((t - s : ℝ) : ℂ) * d)‖ ≤
          ∫ s in (0 : ℝ)..t, Real.exp (s * a.re + (t - s) * d.re) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun s _ ↦ ?_) hint_scalar
        rw [Complex.norm_exp]
        simp
      have hval : ∫ s in (0 : ℝ)..t, Real.exp (s * a.re + (t - s) * d.re) =
          (Real.exp (t * a.re) - Real.exp (t * d.re)) / (a.re - d.re) := by
        have hderiv : ∀ s : ℝ, HasDerivAt
            (fun u : ℝ ↦ Real.exp (u * a.re + (t - u) * d.re) / (a.re - d.re))
            (Real.exp (s * a.re + (t - s) * d.re)) s := fun s ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ u * a.re + (t - u) * d.re) (a.re - d.re) s := by
            have hd1 := (hasDerivAt_id s).mul_const a.re
            have hd2 := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).mul_const d.re
            refine (hd1.add hd2).congr_deriv ?_
            ring
          have hd := (hlin.exp).div_const (a.re - d.re)
          refine hd.congr_deriv ?_
          field_simp [sub_ne_zero.mpr hne_re]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint_scalar]
        simp only [sub_self, zero_mul, add_zero, sub_zero, zero_add]
        ring
      have hle : (Real.exp (t * a.re) - Real.exp (t * d.re)) / (a.re - d.re) ≤ 1 / (M - m) := by
        rcases lt_or_gt_of_ne hne_re with hlt | hlt
        · have hmM : M - m = d.re - a.re := by linarith [hgap_eq, abs_of_neg (sub_neg.mpr hlt)]
          rw [hmM, show (Real.exp (t * a.re) - Real.exp (t * d.re)) / (a.re - d.re) =
              (Real.exp (t * d.re) - Real.exp (t * a.re)) / (d.re - a.re) by
                field_simp [(sub_ne_zero.mpr hlt.ne), (sub_ne_zero.mpr hlt.ne')]; ring]
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          linarith [Real.exp_pos (t * a.re),
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hd.le)]
        · have hmM : M - m = a.re - d.re := by linarith [hgap_eq, abs_of_pos (sub_pos.mpr hlt)]
          rw [hmM]
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          linarith [Real.exp_pos (t * d.re),
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht ha.le)]
      exact hnorm.trans (hval ▸ hle)
    have hid : (Complex.exp ((t : ℂ) * a) - Complex.exp ((t : ℂ) * d)) / (a - d) =
        ∫ s in (0 : ℝ)..t, Complex.exp ((s : ℂ) * a + ((t - s : ℝ) : ℂ) * d) := by
      have h1 := exp_real_smul_upperTriangularFinTwo_zero_one a 1 d t
      rw [exp_smul_upperTriangularFinTwo_of_ne a 1 d had, upperTriangularFinTwo_zero_one,
        one_mul, one_mul] at h1
      exact h1
    rwa [← norm_div, hid]
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hnum_sharp (norm_nonneg b)).trans_eq (mul_one_div ‖b‖ _)

private lemma norm_exp_real_smul_upperTriangularFinTwo_zero_one_le_two_div_norm
    {a b d : ℂ} {t : ℝ} (ht : 0 ≤ t) (ha : a.re < 0) (hd : d.re < 0) (had : a ≠ d) :
    ‖exp ((t : ℂ) • upperTriangularFinTwo a b d) 0 1‖ ≤ 2 * ‖b‖ / ‖a - d‖ := by
  rw [exp_smul_upperTriangularFinTwo_of_ne a b d had, upperTriangularFinTwo_zero_one, norm_div,
    norm_mul]
  have h1 : ‖Complex.exp ((t : ℂ) * a)‖ ≤ 1 := by
    rw [Complex.norm_exp, show ((t : ℂ) * a).re = t * a.re by simp, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos ht ha.le
  have h2 : ‖Complex.exp ((t : ℂ) * d)‖ ≤ 1 := by
    rw [Complex.norm_exp, show ((t : ℂ) * d).re = t * d.re by simp, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos ht hd.le
  have hnum : ‖Complex.exp ((t : ℂ) * a) - Complex.exp ((t : ℂ) * d)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  rw [show 2 * ‖b‖ = ‖b‖ * 2 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (norm_nonneg b)) (norm_nonneg _)

end UpperTriangularFinTwo

/-! ### Continuous-Time `2 × 2` Kreiss Matrix Theorem -/

section PlanarKreiss

private lemma exp_real_smul_upperTriangularFinTwo_norm_le_one_add
    {a b d : ℂ} {t : ℝ} (ht : 0 ≤ t) (ha : a.re < 0) (hd : d.re < 0) :
    ‖exp ((t : ℂ) • upperTriangularFinTwo a b d)‖ ≤
      1 + ‖exp ((t : ℂ) • upperTriangularFinTwo a b d) 0 1‖ := by
  have heq : exp ((t : ℂ) • upperTriangularFinTwo a b d) =
      upperTriangularFinTwo (Complex.exp ((t : ℂ) * a))
        (exp ((t : ℂ) • upperTriangularFinTwo a b d) 0 1) (Complex.exp ((t : ℂ) * d)) := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact exp_smul_upperTriangularFinTwo_zero_zero a b d t
    · rfl
    · exact exp_smul_upperTriangularFinTwo_one_zero a b d t
    · exact exp_smul_upperTriangularFinTwo_one_one a b d t
  have ha1 : ‖Complex.exp ((t : ℂ) * a)‖ ≤ 1 := by
    rw [Complex.norm_exp, show ((t : ℂ) * a).re = t * a.re by simp, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos ht ha.le
  have hd1 : ‖Complex.exp ((t : ℂ) * d)‖ ≤ 1 := by
    rw [Complex.norm_exp, show ((t : ℂ) * d).re = t * d.re by simp, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos ht hd.le
  have hnorm := l2_opNorm_upperTriangularFinTwo_le (Complex.exp ((t : ℂ) * a))
    (exp ((t : ℂ) • upperTriangularFinTwo a b d) 0 1) (Complex.exp ((t : ℂ) * d))
  rw [← heq] at hnorm
  exact hnorm.trans (add_le_add (max_le ha1 hd1) le_rfl)

private lemma norm_inv_sub_upperTriangular_zero_one
    (a b d z : ℂ) (hza : z ≠ a) (hzd : z ≠ d) :
    ((z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - upperTriangularFinTwo a b d)⁻¹) 0 1 =
      b / ((z - a) * (z - d)) := by
  have hmat : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - upperTriangularFinTwo a b d =
      upperTriangularFinTwo (z - a) (-b) (z - d) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinv_eq : (upperTriangularFinTwo (z - a) (-b) (z - d))⁻¹ =
      upperTriangularFinTwo (z - a)⁻¹ (b / ((z - a) * (z - d))) (z - d)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [upperTriangularFinTwo_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hza),
      mul_inv_cancel₀ (sub_ne_zero.mpr hzd), ← upperTriangularFinTwo_one]
    congr 1
    field_simp [sub_ne_zero.mpr hza, sub_ne_zero.mpr hzd]
    ring
  rw [hmat, hinv_eq, upperTriangularFinTwo_zero_one]

private lemma upperTriangularFinTwo_hurwitz_single_point_kreiss_lb
    {a b d : ℂ} (ha : a.re < 0) (hd : d.re < 0) :
    let m := min (-a.re) (-d.re)
    let M := max (-a.re) (-d.re)
    let η := |a.im - d.im| / 2
    let x₀ := Real.sqrt (m * M + η ^ 2)
    x₀ * ‖b‖ / Real.sqrt (((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2)) ≤
      (upperTriangularFinTwo a b d).kreissConst := by
  intro m M η x₀
  have hm : 0 < m := lt_min (neg_pos.mpr ha) (neg_pos.mpr hd)
  have hmM : m ≤ M := min_le_max
  have hM : 0 < M := hm.trans_le hmM
  have hx₀_sq : x₀ ^ 2 = m * M + η ^ 2 := Real.sq_sqrt (by positivity)
  have hx₀ : 0 < x₀ := Real.sqrt_pos.mpr (by positivity)
  let z₀ : ℂ := ⟨x₀, (a.im + d.im) / 2⟩
  have hz₀_re : 0 < z₀.re := hx₀
  have hspec : ∀ μ ∈ spectrum ℂ (upperTriangularFinTwo a b d), μ.re < 0 := fun μ hμ ↦ by
    rcases (mem_spectrum_upperTriangularFinTwo_iff a b d μ).mp hμ with rfl | rfl <;> assumption
  have hkreiss := re_mul_l2_opNorm_inv_le_kreissConst_of_hurwitz _ hspec hz₀_re
  have hza : z₀ ≠ a := fun h ↦ by
    have := congrArg Complex.re h
    simp only [z₀] at this
    linarith
  have hzd : z₀ ≠ d := fun h ↦ by
    have := congrArg Complex.re h
    simp only [z₀] at this
    linarith
  have hentry := norm_apply_le_l2_opNorm
    ((z₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - upperTriangularFinTwo a b d)⁻¹) 0 1
  rw [norm_inv_sub_upperTriangular_zero_one a b d z₀ hza hzd, norm_div, norm_mul] at hentry
  have hnorm_prod : ‖z₀ - a‖ * ‖z₀ - d‖ =
      Real.sqrt (((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2)) := by
    have hnsq_a : ‖z₀ - a‖ ^ 2 = (x₀ - a.re) ^ 2 + η ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (z₀ - a).re = x₀ - a.re := by simp [z₀]
      have him : (z₀ - a).im = (d.im - a.im) / 2 := by simp [z₀]; ring
      rw [hre, him, show η ^ 2 = |a.im - d.im| ^ 2 / 4 by dsimp [η]; ring, sq_abs]
      ring
    have hnsq_d : ‖z₀ - d‖ ^ 2 = (x₀ - d.re) ^ 2 + η ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (z₀ - d).re = x₀ - d.re := by simp [z₀]
      have him : (z₀ - d).im = (a.im - d.im) / 2 := by simp [z₀]; ring
      rw [hre, him, show η ^ 2 = |a.im - d.im| ^ 2 / 4 by dsimp [η]; ring, sq_abs]
      ring
    have hswap : ((x₀ - a.re) ^ 2 + η ^ 2) * ((x₀ - d.re) ^ 2 + η ^ 2) =
        ((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2) := by
      rcases le_total (-a.re) (-d.re) with hle | hle
      · have h1 : m = -a.re := min_eq_left hle
        have h2 : M = -d.re := max_eq_right hle
        rw [h1, h2]; ring
      · have h1 : m = -d.re := min_eq_right hle
        have h2 : M = -a.re := max_eq_left hle
        rw [h1, h2]; ring
    have hprod_sq : (‖z₀ - a‖ * ‖z₀ - d‖) ^ 2 =
        ((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2) := by
      rw [mul_pow, hnsq_a, hnsq_d, hswap]
    rw [← hprod_sq, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [hnorm_prod] at hentry
  calc x₀ * ‖b‖ / Real.sqrt (((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2))
    _ = z₀.re * (‖b‖ / Real.sqrt (((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2))) := by
        simp [z₀, mul_div_assoc']
    _ ≤ z₀.re * ‖(z₀ • 1 - upperTriangularFinTwo a b d)⁻¹‖ :=
        mul_le_mul_of_nonneg_left hentry hx₀.le
    _ ≤ (upperTriangularFinTwo a b d).kreissConst := hkreiss

private lemma upperTriangularFinTwo_hurwitz_offdiag_kreiss_bound
    {a b d : ℂ} {t : ℝ} (ht : 0 ≤ t) (ha : a.re < 0) (hd : d.re < 0) :
    ‖exp ((t : ℂ) • upperTriangularFinTwo a b d) 0 1‖ ≤
      (2 * Real.exp 1 - 1) * (upperTriangularFinTwo a b d).kreissConst := by
  set U := upperTriangularFinTwo a b d
  set m := min (-a.re) (-d.re)
  set M := max (-a.re) (-d.re)
  set η := |a.im - d.im| / 2
  set x₀ := Real.sqrt (m * M + η ^ 2)
  have hm : 0 < m := lt_min (neg_pos.mpr ha) (neg_pos.mpr hd)
  have hmM : m ≤ M := min_le_max
  have hM : 0 < M := hm.trans_le hmM
  have hη : 0 ≤ η := by positivity
  have hx₀_sq : x₀ ^ 2 = m * M + η ^ 2 := Real.sq_sqrt (by positivity)
  have hx₀ : 0 < x₀ := Real.sqrt_pos.mpr (by positivity)
  have hkreiss_lb := upperTriangularFinTwo_hurwitz_single_point_kreiss_lb ha hd (b := b)
  change x₀ * ‖b‖ / Real.sqrt (((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2)) ≤ U.kreissConst
    at hkreiss_lb
  set Q := (2 * x₀ + m + M) ^ 2 + (M - m) ^ 2
  have hden_le : ((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2) ≤ x₀ ^ 2 * Q := by
    have hid : ((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2) =
        x₀ ^ 2 * (2 * x₀ + m + M) ^ 2 + η ^ 2 * (M - m) ^ 2 := by
      have hid_gen : ∀ x m' M' η' : ℝ, x ^ 2 = m' * M' + η' ^ 2 →
          ((x + m') ^ 2 + η' ^ 2) * ((x + M') ^ 2 + η' ^ 2) =
            x ^ 2 * (2 * x + m' + M') ^ 2 + η' ^ 2 * (M' - m') ^ 2 := fun x m' M' η' h ↦ by
        have hr : x ^ 2 - (m' * M' + η' ^ 2) = 0 := sub_eq_zero.mpr h
        linear_combination -(3 * x ^ 2 + 2 * (m' + M') * x + m' * M' + η' ^ 2) * hr
      exact hid_gen x₀ m M η hx₀_sq
    have hη_le : η ^ 2 ≤ x₀ ^ 2 := by nlinarith only [hx₀_sq, mul_pos hm hM]
    rw [hid]
    dsimp only [Q]
    nlinarith only [hη_le, sq_nonneg (M - m)]
  have hsqrt_le : Real.sqrt (((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2)) ≤
      x₀ * Real.sqrt Q := by
    conv_rhs => rw [← Real.sqrt_sq hx₀.le, ← Real.sqrt_mul (sq_nonneg x₀)]
    exact Real.sqrt_le_sqrt hden_le
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hsqrtQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
  have hdiv_K : ‖b‖ / Real.sqrt Q ≤ U.kreissConst := by
    have hxsqrt_pos : 0 < x₀ * Real.sqrt Q := mul_pos hx₀ hsqrtQ_pos
    have h1 : ‖b‖ / Real.sqrt Q = (x₀ * ‖b‖) / (x₀ * Real.sqrt Q) := by
      field_simp [hx₀.ne', hsqrtQ_pos.ne']
    have hden_pos : 0 < Real.sqrt (((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    have h2 : (x₀ * ‖b‖) / (x₀ * Real.sqrt Q) ≤
        (x₀ * ‖b‖) / Real.sqrt (((x₀ + m) ^ 2 + η ^ 2) * ((x₀ + M) ^ 2 + η ^ 2)) :=
      div_le_div_of_nonneg_left (mul_nonneg hx₀.le (norm_nonneg b)) hden_pos hsqrt_le
    exact h1.trans_le (h2.trans hkreiss_lb)
  have he_gt : (2.718281828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hC_gt : (4.436563656 : ℝ) < 2 * Real.exp 1 - 1 := by linarith only [he_gt]
  by_cases hCase3 : (M ≤ 4 * m ∧ 5 / 2 * m < η) ∨ (4 * m < M ∧ M - m < η)
  · have hη_and_Q : 0 < η ∧ Q ≤ 49 / 10 * ((M - m) ^ 2 + 4 * η ^ 2) := by
      rcases hCase3 with ⟨hM4, hη5⟩ | ⟨hM4, hηd⟩
      · have hη_pos : 0 < η := by linarith only [hm, hη5]
        have hx₀_le : x₀ ≤ 13 / 10 * η := by
          refine (sq_le_sq₀ hx₀.le (by positivity)).mp ?_
          have hmul : m * M ≤ (2 / 5 * η) * (4 * (2 / 5 * η)) :=
            mul_le_mul (by linarith only [hη5])
              (by linarith only [hM4, hη5]) hM.le (by positivity)
          nlinarith only [hx₀_sq, hmul, sq_nonneg η]
        have hlin : 2 * x₀ + m + M ≤ 17 / 5 * η + (M - m) := by linarith only [hx₀_le, hη5]
        refine ⟨hη_pos, ?_⟩
        dsimp only [Q]
        have hsq1 : (2 * x₀ + m + M) ^ 2 ≤ (17 / 5 * η + (M - m)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        have hsos := sq_nonneg ((M - m) - 17 / 10 * η)
        linarith only [hsq1, hsos, sq_nonneg (M - m), sq_nonneg η]
      · have hη_pos : 0 < η := by linarith only [hm, hmM, hηd]
        have hm_lt : m < η / 3 := by linarith only [hM4, hηd]
        have hM_lt : M < 4 / 3 * η := by linarith only [hm_lt, hηd]
        have hx₀_le : x₀ ≤ 5 / 4 * η := by
          refine (sq_le_sq₀ hx₀.le (by positivity)).mp ?_
          have hmul : m * M ≤ (η / 3) * (4 / 3 * η) :=
            mul_le_mul hm_lt.le hM_lt.le hM.le (by positivity)
          nlinarith only [hx₀_sq, hmul, sq_nonneg η]
        have hlin : 2 * x₀ + m + M ≤ 25 / 6 * η := by linarith only [hx₀_le, hm_lt, hM_lt]
        refine ⟨hη_pos, ?_⟩
        dsimp only [Q]
        have hsq1 : (2 * x₀ + m + M) ^ 2 ≤ (25 / 6 * η) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        nlinarith only [hsq1, sq_nonneg (M - m), sq_nonneg η]
    obtain ⟨hη_pos, hQ_le⟩ := hη_and_Q
    have ha_ne_d : a ≠ d := fun h ↦ by
      simp only [η, h, sub_self, abs_zero, zero_div] at hη_pos
      exact lt_irrefl 0 hη_pos
    have hw3 :=
      norm_exp_real_smul_upperTriangularFinTwo_zero_one_le_two_div_norm ht ha hd ha_ne_d (b := b)
    change ‖exp ((t : ℂ) • U) 0 1‖ ≤ 2 * ‖b‖ / ‖a - d‖ at hw3
    have hnorm_sq : ‖a - d‖ ^ 2 = (M - m) ^ 2 + 4 * η ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (a.re - d.re) ^ 2 = (M - m) ^ 2 := by
        rcases le_total (-a.re) (-d.re) with hle | hle
        · rw [show m = -a.re from min_eq_left hle, show M = -d.re from max_eq_right hle]; ring
        · rw [show m = -d.re from min_eq_right hle, show M = -a.re from max_eq_left hle]; ring
      have h2 : (a.im - d.im) ^ 2 = 4 * η ^ 2 := by
        dsimp only [η]; rw [div_pow, sq_abs]; ring
      change (a.re - d.re) * (a.re - d.re) + (a.im - d.im) * (a.im - d.im) =
        (M - m) ^ 2 + 4 * η ^ 2
      linarith only [h1, h2, show (a.re - d.re) * (a.re - d.re) = (a.re - d.re) ^ 2 by ring,
        show (a.im - d.im) * (a.im - d.im) = (a.im - d.im) ^ 2 by ring]
    have hnorm_pos : 0 < ‖a - d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha_ne_d)
    have hsqrtQ : 2 * Real.sqrt Q ≤ (2 * Real.exp 1 - 1) * ‖a - d‖ := by
      have h49 : (4 * (49 / 10) : ℝ) ≤ (2 * Real.exp 1 - 1) ^ 2 := by nlinarith only [hC_gt]
      have hsq : (2 * Real.sqrt Q) ^ 2 ≤ ((2 * Real.exp 1 - 1) * ‖a - d‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hQ_pos.le, hnorm_sq]
        nlinarith only [hQ_le, h49, sq_nonneg (M - m), sq_nonneg η]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    calc ‖exp ((t : ℂ) • U) 0 1‖
      _ ≤ 2 * ‖b‖ / ‖a - d‖ := hw3
      _ ≤ (2 * Real.exp 1 - 1) * (‖b‖ / Real.sqrt Q) := by
          rw [mul_div_assoc', div_le_div_iff₀ hnorm_pos hsqrtQ_pos]
          calc 2 * ‖b‖ * Real.sqrt Q
            _ = ‖b‖ * (2 * Real.sqrt Q) := by ring
            _ ≤ ‖b‖ * ((2 * Real.exp 1 - 1) * ‖a - d‖) :=
                mul_le_mul_of_nonneg_left hsqrtQ (norm_nonneg b)
            _ = (2 * Real.exp 1 - 1) * ‖b‖ * ‖a - d‖ := by ring
      _ ≤ (2 * Real.exp 1 - 1) * U.kreissConst :=
          mul_le_mul_of_nonneg_left hdiv_K (by linarith only [hC_gt])
  · rw [not_or] at hCase3
    by_cases hM4 : M ≤ 4 * m
    · have hη5 : η ≤ 5 / 2 * m := not_lt.mp fun hlt ↦ hCase3.1 ⟨hM4, hlt⟩
      have hw1 :=
        norm_exp_real_smul_upperTriangularFinTwo_zero_one_le_inv_exp_one ht ha hd (b := b)
      change ‖exp ((t : ℂ) • U) 0 1‖ ≤ ‖b‖ * (Real.exp 1 * m)⁻¹ at hw1
      have hx₀_le : x₀ ≤ 13 / 4 * m := by
        refine (sq_le_sq₀ hx₀.le (by positivity)).mp ?_
        have hmM_le : m * M ≤ 4 * m ^ 2 := by nlinarith only [hM4, hm.le]
        have hη_sq : η ^ 2 ≤ (5 / 2 * m) ^ 2 := pow_le_pow_left₀ hη hη5 2
        nlinarith only [hx₀_sq, hmM_le, hη_sq, sq_nonneg m]
      have hQ_le : Q ≤ 565 / 4 * m ^ 2 := by
        have h1 : 2 * x₀ + m + M ≤ 23 / 2 * m := by linarith only [hx₀_le, hM4]
        have h2 : M - m ≤ 3 * m := by linarith only [hM4]
        have h1_sq : (2 * x₀ + m + M) ^ 2 ≤ (23 / 2 * m) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hx₀, hm, hM]) h1 2
        have h2_sq : (M - m) ^ 2 ≤ (3 * m) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hmM) h2 2
        dsimp only [Q]
        linarith only [h1_sq, h2_sq]
      have hsq_num : Q ≤ ((2 * Real.exp 1 - 1) * Real.exp 1 * m) ^ 2 := by
        have h12 : (12 : ℝ) ≤ (2 * Real.exp 1 - 1) * Real.exp 1 := by nlinarith only [he_gt, hC_gt]
        have h145 : (565 / 4 : ℝ) ≤ ((2 * Real.exp 1 - 1) * Real.exp 1) ^ 2 := by
          nlinarith only [h12]
        nlinarith only [hQ_le, h145, sq_nonneg m]
      have hsqrtQ : Real.sqrt Q ≤ (2 * Real.exp 1 - 1) * (Real.exp 1 * m) := by
        have hr := Real.sqrt_le_sqrt hsq_num
        rwa [Real.sqrt_sq (by positivity), mul_assoc] at hr
      calc ‖exp ((t : ℂ) • U) 0 1‖
        _ ≤ ‖b‖ * (Real.exp 1 * m)⁻¹ := hw1
        _ = ‖b‖ / (Real.exp 1 * m) := by rw [div_eq_mul_inv]
        _ ≤ (2 * Real.exp 1 - 1) * (‖b‖ / Real.sqrt Q) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hsqrtQ_pos,
              mul_assoc (2 * Real.exp 1 - 1) ‖b‖]
            nlinarith [norm_nonneg b, hsqrtQ]
        _ ≤ (2 * Real.exp 1 - 1) * U.kreissConst :=
            mul_le_mul_of_nonneg_left hdiv_K (by linarith only [hC_gt])
    · have hM4_gt : 4 * m < M := lt_of_not_ge hM4
      have hηd : η ≤ M - m := not_lt.mp fun hlt ↦ hCase3.2 ⟨hM4_gt, hlt⟩
      have hgap : m < M := by linarith only [hm, hM4_gt]
      set d_re : ℝ := M - m
      have hd_pos : 0 < d_re := sub_pos.mpr hgap
      have hm_lt : m < d_re / 3 := by dsimp only [d_re]; linarith only [hM4_gt]
      have hM_lt : M < 4 / 3 * d_re := by dsimp only [d_re]; linarith only [hm_lt]
      have hx₀_le : x₀ ≤ 5 / 4 * d_re := by
        refine (sq_le_sq₀ hx₀.le (by positivity)).mp ?_
        have hmul1 : m * M ≤ (d_re / 3) * (4 / 3 * d_re) :=
          mul_le_mul hm_lt.le hM_lt.le hM.le (by positivity)
        have hmul2 : η ^ 2 ≤ d_re ^ 2 := pow_le_pow_left₀ hη hηd 2
        nlinarith only [hx₀_sq, hmul1, hmul2, sq_nonneg d_re]
      have hQ_le : Q ≤ 661 / 36 * d_re ^ 2 := by
        have hlin : 2 * x₀ + m + M ≤ 25 / 6 * d_re := by linarith only [hx₀_le, hm_lt, hM_lt]
        dsimp only [Q]
        have hsq1 : (2 * x₀ + m + M) ^ 2 ≤ (25 / 6 * d_re) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        change (2 * x₀ + m + M) ^ 2 + d_re ^ 2 ≤ 661 / 36 * d_re ^ 2
        linarith only [hsq1]
      have hsq_num : Q ≤ ((2 * Real.exp 1 - 1) * d_re) ^ 2 := by
        have h19 : (661 / 36 : ℝ) ≤ (2 * Real.exp 1 - 1) ^ 2 := by nlinarith only [hC_gt]
        nlinarith only [hQ_le, h19, sq_nonneg d_re]
      have hsqrtQ : Real.sqrt Q ≤ (2 * Real.exp 1 - 1) * d_re := by
        have hr := Real.sqrt_le_sqrt hsq_num
        rwa [Real.sqrt_sq (by positivity)] at hr
      have hw2 :=
        norm_exp_real_smul_upperTriangularFinTwo_zero_one_le_inv_gap ht ha hd hgap (b := b)
      change ‖exp ((t : ℂ) • U) 0 1‖ ≤ ‖b‖ / d_re at hw2
      calc ‖exp ((t : ℂ) • U) 0 1‖
        _ ≤ ‖b‖ / d_re := hw2
        _ ≤ (2 * Real.exp 1 - 1) * (‖b‖ / Real.sqrt Q) := by
            rw [mul_div_assoc', div_le_div_iff₀ hd_pos hsqrtQ_pos,
              mul_assoc (2 * Real.exp 1 - 1) ‖b‖]
            nlinarith [norm_nonneg b, hsqrtQ]
        _ ≤ (2 * Real.exp 1 - 1) * U.kreissConst :=
            mul_le_mul_of_nonneg_left hdiv_K (by linarith only [hC_gt])

private lemma l2_opNorm_exp_upperTriangularFinTwo_le_of_hurwitz
    {a b d : ℂ} {t : ℝ} (ht : 0 ≤ t) (ha : a.re < 0) (hd : d.re < 0) :
    ‖exp ((t : ℂ) • upperTriangularFinTwo a b d)‖ ≤
      2 * Real.exp 1 * (upperTriangularFinTwo a b d).kreissConst := by
  set U := upperTriangularFinTwo a b d
  have hspec : ∀ μ ∈ spectrum ℂ U, μ.re < 0 := fun μ hμ ↦ by
    rcases (mem_spectrum_upperTriangularFinTwo_iff a b d μ).mp hμ with rfl | rfl <;> assumption
  have h1K : 1 ≤ U.kreissConst := one_le_kreissConst_of_hurwitz U hspec
  have hnorm := exp_real_smul_upperTriangularFinTwo_norm_le_one_add ht ha hd (b := b)
  have hoff := upperTriangularFinTwo_hurwitz_offdiag_kreiss_bound ht ha hd (b := b)
  calc ‖exp ((t : ℂ) • U)‖
    _ ≤ 1 + ‖exp ((t : ℂ) • U) 0 1‖ := hnorm
    _ ≤ U.kreissConst + (2 * Real.exp 1 - 1) * U.kreissConst := add_le_add h1K hoff
    _ = 2 * Real.exp 1 * U.kreissConst := by ring

/-- **Continuous-time $2 \times 2$ Kreiss Matrix Theorem (Hurwitz-stable complex matrices)**:
for every `A : Matrix (Fin 2) (Fin 2) ℂ` whose spectrum lies in the open left half-plane and
every `t ≥ 0`, `‖exp ((t : ℂ) • A)‖ ≤ 2 * Real.exp 1 * A.kreissConst`. -/
theorem l2_opNorm_exp_le_two_mul_exp_one_mul_kreissConst_of_hurwitz (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • A)‖ ≤ 2 * Real.exp 1 * A.kreissConst := by
  obtain ⟨U, hU, htri⟩ := exists_mem_unitaryGroup_isUpperTriangular A
  let u : unitaryGroup (Fin 2) ℂ := ⟨U, hU⟩
  let T : Matrix (Fin 2) (Fin 2) ℂ := star U * A * U
  have hT_eq : T = upperTriangularFinTwo (T 0 0) (T 0 1) (T 1 1) :=
    eq_upperTriangularFinTwo_of_isUpperTriangular htri
  have hunit_U : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * U = 1 := u.prop.1
  have hunit_U' : U * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := u.prop.2
  have hT_conj : ((star u : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * A *
      ((star u : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = T := by
    simp [T, u, Matrix.star_eq_conjTranspose]
  have hK_eq : T.kreissConst = A.kreissConst := by
    rw [← hT_conj, kreissConst_conj_unitary]
  have hspec_T : spectrum ℂ T = spectrum ℂ A := by
    ext z
    rw [mem_spectrum_iff_charpoly_eval_eq_zero, mem_spectrum_iff_charpoly_eval_eq_zero]
    have hcp : T.charpoly = A.charpoly := by
      rw [show T = star U * A * U by rfl, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Unitary.mul_star_self_of_mem hU, Matrix.one_mul]
    rw [hcp]
  have ha0 : (T 0 0).re < 0 := hspec (T 0 0) <| by
    rw [← hspec_T, hT_eq, mem_spectrum_upperTriangularFinTwo_iff]
    exact Or.inl rfl
  have hd0 : (T 1 1).re < 0 := hspec (T 1 1) <| by
    rw [← hspec_T, hT_eq, mem_spectrum_upperTriangularFinTwo_iff]
    exact Or.inr rfl
  have hexp_norm : ‖exp ((t : ℂ) • T)‖ = ‖exp ((t : ℂ) • A)‖ := by
    let P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨star U, U, hunit_U, hunit_U'⟩
    have hconj : (t : ℂ) • T = (P : Matrix (Fin 2) (Fin 2) ℂ) * ((t : ℂ) • A) *
        ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      change (t : ℂ) • (star U * A * U) = star U * ((t : ℂ) • A) * U
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, Matrix.exp_units_conj]
    change ‖((star u : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * exp ((t : ℂ) • A) *
        (u : Matrix (Fin 2) (Fin 2) ℂ)‖ = ‖exp ((t : ℂ) • A)‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [← hexp_norm, ← hK_eq, hT_eq]
  exact l2_opNorm_exp_upperTriangularFinTwo_le_of_hurwitz ht ha0 hd0

/-- **Continuous-time $2 \times 2$ Kreiss Matrix Theorem**: for every complex $2 \times 2$ matrix
with bounded Kreiss ratio (`BddAbove`), `‖exp ((t : ℂ) • A)‖ ≤ 2 * Real.exp 1 * A.kreissConst` for
all `t ≥ 0`. -/
theorem l2_opNorm_exp_le_two_mul_exp_one_mul_kreissConst (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • A)‖ ≤ 2 * Real.exp 1 * A.kreissConst := by
  have hspec_res := (forall_pseudospectralAbscissa_div_le_iff A A.kreissConst_nonneg).mp
    fun ε hε ↦ by rw [kreissConst_def]; exact le_csSup hbdd ⟨ε, hε, rfl⟩
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      ‖exp ((t : ℂ) • A)‖ ≤ Real.exp (t * δ) * (2 * Real.exp 1 * A.kreissConst) := fun δ hδ ↦ by
    let Aδ : Matrix (Fin 2) (Fin 2) ℂ := A - (δ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hspec_δ : ∀ μ ∈ spectrum ℂ Aδ, μ.re < 0 := fun μ hμ ↦ by
      have hmem : μ + (δ : ℂ) ∈ spectrum ℂ A := by
        have heq : (μ + (δ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A = μ • 1 - Aδ := by
          simp only [Aδ]; rw [add_smul]; abel
        rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq,
          ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
      have hre := hspec_res.1 (μ + (δ : ℂ)) hmem
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      linarith
    have hK_δ : Aδ.kreissConst ≤ A.kreissConst := by
      rw [kreissConst_def]
      refine csSup_le ⟨Aδ.pseudospectralAbscissa 1 / 1, 1, zero_lt_one, rfl⟩ ?_
      rintro _ ⟨ε, hε, rfl⟩
      refine (forall_pseudospectralAbscissa_div_le_iff Aδ A.kreissConst_nonneg).mpr
        ⟨fun μ hμ ↦ (hspec_δ μ hμ).le, fun z hzre ↦ ?_⟩ ε hε
      have hzeq : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aδ =
          (z + (δ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A := by
        simp only [Aδ]; rw [add_smul]; abel
      have hzδ_re : 0 < (z + (δ : ℂ)).re := by simp; linarith
      have hres := hspec_res.2 (z + (δ : ℂ)) hzδ_re
      rw [hzeq]
      calc z.re * ‖((z + (δ : ℂ)) • 1 - A)⁻¹‖
        _ ≤ (z + (δ : ℂ)).re * ‖((z + (δ : ℂ)) • 1 - A)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (by simp; linarith) (norm_nonneg _)
        _ ≤ A.kreissConst := hres
    have hexp_δ : ‖exp ((t : ℂ) • Aδ)‖ ≤ 2 * Real.exp 1 * Aδ.kreissConst :=
      l2_opNorm_exp_le_two_mul_exp_one_mul_kreissConst_of_hurwitz Aδ hspec_δ ht
    have hsplit : (t : ℂ) • A = ((t * δ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (t : ℂ) • Aδ := by
      simp only [Aδ, smul_sub, smul_smul, ← Complex.ofReal_mul, add_sub_cancel]
    have hcomm : Commute (((t * δ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ((t : ℂ) • Aδ) :=
      ((Commute.one_left _).smul_left _).smul_right _
    have hfactor : ‖exp ((t : ℂ) • A)‖ = Real.exp (t * δ) * ‖exp ((t : ℂ) • Aδ)‖ := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_complex_smul_one,
        show Complex.exp ((t * δ : ℝ) : ℂ) = ((Real.exp (t * δ) : ℝ) : ℂ) from
          (Complex.ofReal_exp (t * δ)).symm,
        smul_mul_assoc, Matrix.one_mul, ← l2_opNorm_toEuclideanCLM, map_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, l2_opNorm_toEuclideanCLM]
    rw [hfactor]
    have hexp_le : ‖exp ((t : ℂ) • Aδ)‖ ≤ 2 * Real.exp 1 * A.kreissConst :=
      hexp_δ.trans (mul_le_mul_of_nonneg_left hK_δ (by positivity))
    exact mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
  have htend : Tendsto (fun δ : ℝ ↦ Real.exp (t * δ) * (2 * Real.exp 1 * A.kreissConst))
      (𝓝[>] 0) (𝓝 (2 * Real.exp 1 * A.kreissConst)) := by
    have hc : Continuous fun δ : ℝ ↦ Real.exp (t * δ) * (2 * Real.exp 1 * A.kreissConst) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    simpa [mul_zero, Real.exp_zero, one_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hδ_bound δ hδ)

/-- **Real continuous-time $2 \times 2$ Kreiss Matrix Theorem (Hurwitz-stable case)**: for every
Hurwitz-stable `M : Matrix (Fin 2) (Fin 2) ℝ` and every `t ≥ 0`,
`‖exp (t • M)‖ ≤ 2 * Real.exp 1 * M.toComplex.kreissConst`. -/
theorem l2_opNorm_exp_real_le_two_mul_exp_one_mul_kreissConst_of_hurwitz
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsHurwitzStable) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • M)‖ ≤ 2 * Real.exp 1 * M.toComplex.kreissConst := by
  have hspec : ∀ μ ∈ spectrum ℂ M.toComplex, μ.re < 0 := fun μ hμ ↦
    isHurwitzStable_iff.mp hM μ ((mem_spectrum_toComplex_iff_aeval_eq_zero M μ).mp hμ)
  rw [← l2_opNorm_toComplex, toComplex_exp,
    show (t • M).toComplex = (t : ℂ) • M.toComplex from toComplex_smul_real t M]
  exact l2_opNorm_exp_le_two_mul_exp_one_mul_kreissConst_of_hurwitz M.toComplex hspec ht

end PlanarKreiss

/-! ### Exact Closed-Form Reactivity for `2 × 2` Real Matrices -/

section PlanarReactivity

/-- **Exact closed-form reactivity of a real `2 × 2` matrix**:
`M.reactivity = ((M 0 0 + M 1 1) + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2)) / 2`. -/
theorem reactivity_finTwo_real (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.reactivity =
      ((M 0 0 + M 1 1) + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2)) / 2 := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  set s := Real.sqrt ((a - d) ^ 2 + (b + c) ^ 2)
  have hs_sq : s ^ 2 = (a - d) ^ 2 + (b + c) ^ 2 := Real.sq_sqrt (by positivity)
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 →
      ⟪x, M.toEuclideanLin x⟫_ℝ =
        (a + d) / 2 + ((a - d) * (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) +
          (b + c) * (2 * x.ofLp 0 * x.ofLp 1)) / 2 := fun x hx ↦ by
    have hnorm : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow, Fin.sum_univ_two] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    have hmul : ⟪x, M.toEuclideanLin x⟫_ℝ =
        (a * x.ofLp 0 + b * x.ofLp 1) * x.ofLp 0 + (c * x.ofLp 0 + d * x.ofLp 1) * x.ofLp 1 := by
      simp [PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, a, b, c, d]
    rw [hmul]
    linear_combination ((a + d) / 2) * hnorm
  refine le_antisymm ?_ ?_
  · rw [reactivity_def]
    refine csSup_le ((numericalRange_nonempty_iff (A := M).mpr inferInstance).image _) ?_
    rintro _ ⟨_, hmem_nr, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hmem_nr
    change ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ((a + d) + s) / 2
    rw [hquad x hx]
    have hnorm : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow, Fin.sum_univ_two] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    have hunit : (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) ^ 2 + (2 * x.ofLp 0 * x.ofLp 1) ^ 2 = 1 := by
      linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + 1) * hnorm
    have hcs : ((a - d) * (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) +
        (b + c) * (2 * x.ofLp 0 * x.ofLp 1)) ^ 2 ≤ s ^ 2 := by
      rw [hs_sq]
      nlinarith only [sq_nonneg ((a - d) * (2 * x.ofLp 0 * x.ofLp 1) -
        (b + c) * (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2)), hunit]
    have hle : (a - d) * (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) + (b + c) * (2 * x.ofLp 0 * x.ofLp 1) ≤ s :=
      le_of_sq_le_sq hcs (Real.sqrt_nonneg _)
    linarith only [hle]
  · by_cases hs0 : s = 0
    · have had : a = d := by
        have h1 : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by nlinarith only [hs_sq, hs0]
        nlinarith only [h1, sq_nonneg (a - d), sq_nonneg (b + c)]
      have hmem : ((a + d + s) / 2 : ℝ) ∈ RCLike.re '' M.numericalRange := by
        refine ⟨a, mem_numericalRange_iff.mpr ⟨EuclideanSpace.single 0 1, by simp, ?_⟩, ?_⟩
        · simp [PiLp.inner_apply, toLpLin_apply, a]
        · simp only [RCLike.re_to_real]; linarith only [had, hs0]
      rw [reactivity_def]
      exact le_csSup (bddAbove_re_image_numericalRange M) hmem
    · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have hbad : |a - d| ≤ s :=
        abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith only [hs_sq, sq_nonneg (b + c)]) hs_pos.le)
      have hp0 : 0 ≤ (1 + (a - d) / s) / 2 := by
        have : -1 ≤ (a - d) / s := (le_div_iff₀ hs_pos).mpr (by linarith only [abs_le.mp hbad])
        linarith only [this]
      have hq0 : 0 ≤ (1 - (a - d) / s) / 2 := by
        have : (a - d) / s ≤ 1 := (div_le_iff₀ hs_pos).mpr (by linarith only [abs_le.mp hbad])
        linarith only [this]
      set x0 : ℝ := Real.sqrt ((1 + (a - d) / s) / 2)
      set sgn : ℝ := if 0 ≤ b + c then 1 else -1
      set x1 : ℝ := sgn * Real.sqrt ((1 - (a - d) / s) / 2)
      let x : EuclideanSpace ℝ (Fin 2) := !₂[x0, x1]
      have hx0_sq : x0 ^ 2 = (1 + (a - d) / s) / 2 := Real.sq_sqrt hp0
      have hx1_sq : x1 ^ 2 = (1 - (a - d) / s) / 2 := by
        have hsgn_sq : sgn ^ 2 = 1 := by by_cases h : 0 ≤ b + c <;> simp [sgn, h]
        rw [show x1 ^ 2 = sgn ^ 2 * (Real.sqrt ((1 - (a - d) / s) / 2)) ^ 2 by dsimp [x1]; ring,
          hsgn_sq, one_mul, Real.sq_sqrt hq0]
      have hx_norm : ‖x‖ = 1 := by
        have hsq : ‖x‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          change ‖x0‖ ^ 2 + ‖x1‖ ^ 2 = 1
          simp only [Real.norm_eq_abs, sq_abs]
          linarith only [hx0_sq, hx1_sq]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
      have hx_diff : x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 = (a - d) / s := by
        change x0 ^ 2 - x1 ^ 2 = (a - d) / s
        linarith only [hx0_sq, hx1_sq]
      have hx_prod : 2 * x.ofLp 0 * x.ofLp 1 = (b + c) / s := by
        have hsq_p : (2 * x0 * x1) ^ 2 = ((b + c) / s) ^ 2 := by
          have hs_ne : s ≠ 0 := hs_pos.ne'
          calc (2 * x0 * x1) ^ 2
            _ = 4 * x0 ^ 2 * x1 ^ 2 := by ring
            _ = 4 * ((1 + (a - d) / s) / 2) * ((1 - (a - d) / s) / 2) := by rw [hx0_sq, hx1_sq]
            _ = 1 - ((a - d) / s) ^ 2 := by ring
            _ = (s ^ 2 - (a - d) ^ 2) / s ^ 2 := by field_simp [hs_ne]
            _ = (b + c) ^ 2 / s ^ 2 := by rw [hs_sq]; ring
            _ = ((b + c) / s) ^ 2 := by rw [div_pow]
        change 2 * x0 * x1 = (b + c) / s
        by_cases hbc : 0 ≤ b + c
        · have h1 : 0 ≤ 2 * x0 * x1 := by
            have : sgn = 1 := by simp [sgn, hbc]
            dsimp only [x1]; rw [this, one_mul]
            exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
          have h2 : 0 ≤ (b + c) / s := div_nonneg hbc hs_pos.le
          exact (sq_eq_sq₀ h1 h2).mp hsq_p
        · have hbc' : b + c < 0 := lt_of_not_ge hbc
          have h1 : 0 ≤ -(2 * x0 * x1) := by
            have : sgn = -1 := by simp [sgn, hbc]
            dsimp only [x1]; rw [this]
            have : -(2 * x0 * (-1 * Real.sqrt ((1 - (a - d) / s) / 2))) =
                2 * x0 * Real.sqrt ((1 - (a - d) / s) / 2) := by ring
            rw [this]
            exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
          have h2 : 0 ≤ -((b + c) / s) := by
            rw [← neg_div]
            exact div_nonneg (by linarith only [hbc']) hs_pos.le
          have heq := (sq_eq_sq₀ h1 h2).mp (by rw [neg_sq, neg_sq]; exact hsq_p)
          linarith only [heq]
      have hval : ⟪x, M.toEuclideanLin x⟫_ℝ = ((a + d) + s) / 2 := by
        rw [hquad x hx_norm, hx_diff, hx_prod]
        have hsum : (a - d) * ((a - d) / s) + (b + c) * ((b + c) / s) = s := by
          have hs_ne : s ≠ 0 := hs_pos.ne'
          calc (a - d) * ((a - d) / s) + (b + c) * ((b + c) / s)
            _ = ((a - d) ^ 2 + (b + c) ^ 2) / s := by ring
            _ = s ^ 2 / s := by rw [hs_sq]
            _ = s := by field_simp [hs_ne]
        rw [hsum]
        ring
      have hmem : ((a + d + s) / 2 : ℝ) ∈ RCLike.re '' M.numericalRange :=
        ⟨⟪x, M.toEuclideanLin x⟫_ℝ, mem_numericalRange_iff.mpr ⟨x, hx_norm, rfl⟩, by simp [hval]⟩
      rw [reactivity_def]
      exact le_csSup (bddAbove_re_image_numericalRange M) hmem

/-- **Closed-form reactivity equivalence for real `2 × 2` matrices**: `M` is reactive iff
`0 < M.trace ∨ M 0 0 * M 1 1 - (M 0 1 + M 1 0) ^ 2 / 4 < 0`. -/
theorem isReactive_finTwo_real_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsReactive ↔ 0 < M.trace ∨ M 0 0 * M 1 1 - (M 0 1 + M 1 0) ^ 2 / 4 < 0 := by
  rw [isReactive_iff, reactivity_finTwo_real, Matrix.trace_fin_two]
  set s := Real.sqrt ((M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2)
  have hs_sq : s ^ 2 = (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 := Real.sq_sqrt (by positivity)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  constructor
  · intro h
    by_cases htr : 0 < M 0 0 + M 1 1
    · exact Or.inl htr
    · right
      have htr_le : M 0 0 + M 1 1 ≤ 0 := not_lt.mp htr
      have hneg : -(M 0 0 + M 1 1) < s := by linarith only [h]
      have hsq : (-(M 0 0 + M 1 1)) ^ 2 < s ^ 2 :=
        (sq_lt_sq₀ (by linarith only [htr_le]) hs_nn).mpr hneg
      rw [hs_sq] at hsq
      linarith only [hsq]
  · rintro (htr | hdet)
    · linarith only [htr, hs_nn]
    · by_cases htr : 0 < M 0 0 + M 1 1
      · linarith only [htr, hs_nn]
      · have htr_le : M 0 0 + M 1 1 ≤ 0 := not_lt.mp htr
        have hsq : (-(M 0 0 + M 1 1)) ^ 2 < s ^ 2 := by rw [hs_sq]; linarith only [hdet]
        have hlt : -(M 0 0 + M 1 1) < s := (sq_lt_sq₀ (by linarith only [htr_le]) hs_nn).mp hsq
        linarith only [hlt]

/-- **Reactivity criterion under nonpositive trace**: if `M.trace ≤ 0`, then `M` is reactive iff
`M 0 0 * M 1 1 - (M 0 1 + M 1 0) ^ 2 / 4 < 0`. -/
theorem isReactive_finTwo_real_iff_det_lt_of_trace_nonpos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace ≤ 0) :
    M.IsReactive ↔ M 0 0 * M 1 1 - (M 0 1 + M 1 0) ^ 2 / 4 < 0 := by
  rw [isReactive_finTwo_real_iff, or_iff_right htr.not_gt]

/-- **Joint Hurwitz-stability and reactivity criterion** for `2 × 2` real matrices:
`M.IsHurwitzStable ∧ M.IsReactive` iff `M.trace < 0`, `0 < M.det`, and
`M 0 0 * M 1 1 - (M 0 1 + M 1 0) ^ 2 / 4 < 0`. -/
theorem isHurwitzStable_and_isReactive_finTwo_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHurwitzStable ∧ M.IsReactive ↔
      M.trace < 0 ∧ 0 < M.det ∧ M 0 0 * M 1 1 - (M 0 1 + M 1 0) ^ 2 / 4 < 0 := by
  rw [isHurwitzStable_fin_two_iff]
  exact ⟨fun ⟨⟨htr, hdet⟩, hr⟩ ↦
      ⟨htr, hdet, (isReactive_finTwo_real_iff_det_lt_of_trace_nonpos htr.le).mp hr⟩,
    fun ⟨htr, hdet, hr⟩ ↦
      ⟨⟨htr, hdet⟩, (isReactive_finTwo_real_iff_det_lt_of_trace_nonpos htr.le).mpr hr⟩⟩

/-- Concrete `2 × 2` real matrices separating Hurwitz-stable reactive matrices from Hurwitz-stable
non-reactive matrices. -/
theorem exists_hurwitz_reactive_and_non_reactive_finTwo :
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsHurwitzStable ∧ M.IsReactive) ∧
      (∃ N : Matrix (Fin 2) (Fin 2) ℝ, N.IsHurwitzStable ∧ ¬ N.IsReactive) := by
  refine ⟨⟨upperTriangularFinTwo (-1) 3 (-1), ?_⟩,
    ⟨upperTriangularFinTwo (-1) 0 (-1), ?_⟩⟩
  · rw [isHurwitzStable_and_isReactive_finTwo_iff]
    norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]
  · rw [isHurwitzStable_fin_two_iff, isReactive_finTwo_real_iff]
    norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]

end PlanarReactivity

end Matrix
