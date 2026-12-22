module

public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lambert Continued-Fraction and Padé Polynomials for the Cotangent Function

Algebraic, continued-fraction, Hermite-integral, formal-power-series Padé-order, and locally
uniform convergence theory of the Lambert–Padé numerator and denominator polynomials
$P_m(w)$ and $Q_m(w)$ in $w = z^2$ approximating $z \cot z$.

## Main declarations

* `Polynomial.padeCotNum`, `Polynomial.padeCotDen`, `Polynomial.lambertCotContFract`,
  `Polynomial.lambertTanContFract`: three-term recurrence polynomials $P_m, Q_m \in \mathbb{R}[X]$
  and Lambert generalized continued fractions for $z \cot z$ and $z \tan z$.
* `Polynomial.nums_lambertCotContFract`, `Polynomial.dens_lambertCotContFract`,
  `Polynomial.nums_lambertTanContFract_succ`, `Polynomial.dens_lambertTanContFract_succ`,
  `Polynomial.coeff_padeCotDen`, `Polynomial.coeff_padeCotNum`,
  `Polynomial.natDegree_padeCotDen`, `Polynomial.natDegree_padeCotNum`:
  continued-fraction convergent evaluations, double-factorial closed-form coefficients, and exact
  polynomial degrees.
* `Polynomial.padeCotConstTerm`, `Polynomial.padeCotRem`, `Polynomial.padeCotNum_two_mul_eq`,
  `Polynomial.degree_padeCotRem_lt`, `Polynomial.padeCotNum_succ_mul_padeCotDen_sub`,
  `Polynomial.isCoprime_padeCotDen_padeCotNum`, `Polynomial.isCoprime_padeCotDen_succ`:
  diagonal Euclidean division $P_{2N} = \widetilde{C}_0 Q_{2N} + R_N$, the Wronskian identity
  $P_{m+1} Q_m - P_m Q_{m+1} = -X^{m+1}$, and coprimality / absence of common real or complex
  roots.
* `Polynomial.padeCotNum_eval_sq_mul_sin_sub`, `Polynomial.abs_padeCotNum_eval_sq_mul_sin_sub_le`,
  `Polynomial.evenSincSeries`, `Polynomial.evenCosSeries`,
  `Polynomial.isBakerPadeApprox_padeCotNum_padeCotDen`:
  Hermite's exact integral remainder for $P_m(z^2) \sin z - Q_m(z^2) z \cos z$ and the formal
  Baker $[ \lfloor (m+1)/2 \rfloor / \lfloor m/2 \rfloor ]$-Padé order property.
* `Polynomial.evenSinc`, `Polynomial.evenSincDeriv`, `Polynomial.hasDerivAt_evenSinc`,
  `Polynomial.evenSinc_mul_pi_sq`, `Polynomial.evenSincDeriv_mul_pi_sq`,
  `Polynomial.tendstoUniformlyOn_padeCotDen_div`,
  `Polynomial.tendstoUniformlyOn_derivative_padeCotDen_div`,
  `Polynomial.tendstoUniformlyOn_padeCotNum_eval_sq_div`:
  the entire even sinc series, its derivative and simple zeros at $((j + 1)\pi)^2$, and locally
  uniform convergence of normalized Padé polynomials and derivatives on $[-R, R]$.

## References

* Nicolas Marsic, Christophe Geuzaine, Herbert De Gersem, *Transmission operators for the
  non-overlapping Schwarz method for solving Helmholtz problems in rectangular cavities*,
  arXiv:2205.06518 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Nat Polynomial PowerSeries Topology

namespace Polynomial

/-! ### 1. Cotangent Padé polynomials and Lambert continued fractions -/

/-- Numerator polynomial $P_m(w) \in \mathbb{R}[X]$ (in $w = z^2$) of the $m$-th Lambert
continued-fraction convergent to $z \cot z$, defined by $P_0 = 1$, $P_1 = 3 - X$, and
$P_{m+2} = (2m + 5) P_{m+1} - X P_m$. -/
noncomputable def padeCotNum : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 3 - X
  | m + 2 => C (2 * (m : ℝ) + 5) * padeCotNum (m + 1) - X * padeCotNum m

/-- Denominator polynomial $Q_m(w) \in \mathbb{R}[X]$ (in $w = z^2$) of the $m$-th Lambert
continued-fraction convergent to $z \cot z$, defined by $Q_0 = 1$, $Q_1 = 3$, and
$Q_{m+2} = (2m + 5) Q_{m+1} - X Q_m$. -/
noncomputable def padeCotDen : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 3
  | m + 2 => C (2 * (m : ℝ) + 5) * padeCotDen (m + 1) - X * padeCotDen m

theorem padeCotNum_zero_def : padeCotNum 0 = 1 := by rfl

theorem padeCotNum_one_def : padeCotNum 1 = 3 - X := by rfl

theorem padeCotNum_add_two_def (m : ℕ) :
    padeCotNum (m + 2) = C (2 * (m : ℝ) + 5) * padeCotNum (m + 1) - X * padeCotNum m := by rfl

@[simp, grind =] theorem padeCotNum_zero : padeCotNum 0 = 1 := by rfl

@[simp, grind =] theorem padeCotNum_one : padeCotNum 1 = 3 - X := by rfl

@[simp, grind =] theorem padeCotNum_add_two (m : ℕ) :
    padeCotNum (m + 2) = C (2 * (m : ℝ) + 5) * padeCotNum (m + 1) - X * padeCotNum m := by rfl

theorem padeCotDen_zero_def : padeCotDen 0 = 1 := by rfl

theorem padeCotDen_one_def : padeCotDen 1 = 3 := by rfl

theorem padeCotDen_add_two_def (m : ℕ) :
    padeCotDen (m + 2) = C (2 * (m : ℝ) + 5) * padeCotDen (m + 1) - X * padeCotDen m := by rfl

@[simp, grind =] theorem padeCotDen_zero : padeCotDen 0 = 1 := by rfl

@[simp, grind =] theorem padeCotDen_one : padeCotDen 1 = 3 := by rfl

@[simp, grind =] theorem padeCotDen_add_two (m : ℕ) :
    padeCotDen (m + 2) = C (2 * (m : ℝ) + 5) * padeCotDen (m + 1) - X * padeCotDen m := by rfl

/-- Evaluation recurrence for `Polynomial.padeCotNum` at any `w : ℝ`. -/
theorem eval_padeCotNum_add_two (m : ℕ) (w : ℝ) :
    (padeCotNum (m + 2)).eval w =
      (2 * (m : ℝ) + 5) * (padeCotNum (m + 1)).eval w - w * (padeCotNum m).eval w := by simp

/-- Evaluation recurrence for `Polynomial.padeCotDen` at any `w : ℝ`. -/
theorem eval_padeCotDen_add_two (m : ℕ) (w : ℝ) :
    (padeCotDen (m + 2)).eval w =
      (2 * (m : ℝ) + 5) * (padeCotDen (m + 1)).eval w - w * (padeCotDen m).eval w := by simp

/-- Explicit formula $P_2(X) = 15 - 6 X$. -/
theorem padeCotNum_two : padeCotNum 2 = 15 - C 6 * X := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, padeCotNum_add_two, padeCotNum_one, padeCotNum_zero,
    show (2 * ((0 : ℕ) : ℝ) + 5) = 5 by norm_num, map_ofNat C 5, map_ofNat C 6]
  ring

/-- Explicit formula $Q_2(X) = 15 - X$. -/
theorem padeCotDen_two : padeCotDen 2 = 15 - X := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, padeCotDen_add_two, padeCotDen_one, padeCotDen_zero,
    show (2 * ((0 : ℕ) : ℝ) + 5) = 5 by norm_num, map_ofNat C 5]
  ring

/-- Explicit formula $P_3(X) = 105 - 45 X + X^2$. -/
theorem padeCotNum_three : padeCotNum 3 = 105 - C 45 * X + X ^ 2 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, padeCotNum_add_two, padeCotNum_two, padeCotNum_one,
    show (2 * ((1 : ℕ) : ℝ) + 5) = 7 by norm_num, map_ofNat C 7, map_ofNat C 6, map_ofNat C 45]
  ring

/-- Explicit formula $Q_3(X) = 105 - 10 X$. -/
theorem padeCotDen_three : padeCotDen 3 = 105 - C 10 * X := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, padeCotDen_add_two, padeCotDen_two, padeCotDen_one,
    show (2 * ((1 : ℕ) : ℝ) + 5) = 7 by norm_num, map_ofNat C 7, map_ofNat C 10]
  ring

/-- Explicit formula $P_4(X) = 945 - 420 X + 15 X^2$. -/
theorem padeCotNum_four : padeCotNum 4 = 945 - C 420 * X + C 15 * X ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, padeCotNum_add_two, padeCotNum_three, padeCotNum_two,
    show (2 * ((2 : ℕ) : ℝ) + 5) = 9 by norm_num, map_ofNat C 9, map_ofNat C 45, map_ofNat C 6,
    map_ofNat C 420, map_ofNat C 15]
  ring

/-- Explicit formula $Q_4(X) = 945 - 105 X + X^2$. -/
theorem padeCotDen_four : padeCotDen 4 = 945 - C 105 * X + X ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, padeCotDen_add_two, padeCotDen_three, padeCotDen_two,
    show (2 * ((2 : ℕ) : ℝ) + 5) = 9 by norm_num, map_ofNat C 9, map_ofNat C 10, map_ofNat C 105]
  ring

/-- Lambert's generalized continued fraction
$1 + \cfrac{-z^2}{3 + \cfrac{-z^2}{5 + \dots}}$ for $z \cot z$. -/
noncomputable def lambertCotContFract (z : ℝ) : GenContFract ℝ where
  h := 1
  s := Stream'.Seq.ofStream fun n : ℕ ↦ ⟨-z ^ 2, 2 * (n : ℝ) + 3⟩

theorem lambertCotContFract_def (z : ℝ) :
    lambertCotContFract z =
      ⟨1, Stream'.Seq.ofStream fun n : ℕ ↦ ⟨-z ^ 2, 2 * (n : ℝ) + 3⟩⟩ := by rfl

@[simp, grind =]
theorem lambertCotContFract_h (z : ℝ) : (lambertCotContFract z).h = 1 := by rfl

@[simp, grind =]
theorem lambertCotContFract_s_get? (z : ℝ) (n : ℕ) :
    (lambertCotContFract z).s.get? n = some ⟨-z ^ 2, 2 * (n : ℝ) + 3⟩ := by rfl

/-- Lambert's generalized continued fraction
$0 + \cfrac{z^2}{1 + \cfrac{-z^2}{3 + \cfrac{-z^2}{5 + \dots}}}$ for $z \tan z$. -/
noncomputable def lambertTanContFract (z : ℝ) : GenContFract ℝ where
  h := 0
  s := Stream'.Seq.ofStream fun
    | 0 => ⟨z ^ 2, 1⟩
    | n + 1 => ⟨-z ^ 2, 2 * (n : ℝ) + 3⟩

theorem lambertTanContFract_def (z : ℝ) :
    lambertTanContFract z =
      ⟨0, Stream'.Seq.ofStream fun
        | 0 => ⟨z ^ 2, 1⟩
        | n + 1 => ⟨-z ^ 2, 2 * (n : ℝ) + 3⟩⟩ := by rfl

@[simp, grind =]
theorem lambertTanContFract_h (z : ℝ) : (lambertTanContFract z).h = 0 := by rfl

@[simp, grind =]
theorem lambertTanContFract_s_get?_zero (z : ℝ) :
    (lambertTanContFract z).s.get? 0 = some ⟨z ^ 2, 1⟩ := by rfl

@[simp, grind =]
theorem lambertTanContFract_s_get?_succ (z : ℝ) (n : ℕ) :
    (lambertTanContFract z).s.get? (n + 1) = some ⟨-z ^ 2, 2 * (n : ℝ) + 3⟩ := by rfl

/-! ### 2. Continued-fraction convergents, closed-form coefficients, division, and Wronskian -/

private lemma nat_two_step_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ m, P m → P (m + 1) → P (m + 2)) : ∀ m, P m := by
  suffices ∀ m, P m ∧ P (m + 1) from fun m ↦ (this m).1
  intro m; induction m with
  | zero => exact ⟨h0, h1⟩
  | succ m ih => exact ⟨ih.2, hstep m ih.1 ih.2⟩

/-- The $m$-th numerator continuant of `Polynomial.lambertCotContFract z` equals `P_m(z^2)`. -/
@[simp, grind =]
theorem nums_lambertCotContFract (z : ℝ) (m : ℕ) :
    (lambertCotContFract z).nums m = (padeCotNum m).eval (z ^ 2) := by
  induction m using nat_two_step_induction with
  | h0 => simp
  | h1 => rw [GenContFract.first_num_eq (lambertCotContFract_s_get? z 0)]; simp [sub_eq_add_neg]
  | hstep m ihm ihm1 =>
    have hs : (lambertCotContFract z).s.get? (m + 1) = some ⟨-z ^ 2, 2 * (m : ℝ) + 5⟩ := by
      rw [lambertCotContFract_s_get?]; congr 2; push_cast; ring
    rw [GenContFract.nums_recurrence hs ihm ihm1, eval_padeCotNum_add_two]; ring

/-- The $m$-th denominator continuant of `Polynomial.lambertCotContFract z` equals `Q_m(z^2)`. -/
@[simp, grind =]
theorem dens_lambertCotContFract (z : ℝ) (m : ℕ) :
    (lambertCotContFract z).dens m = (padeCotDen m).eval (z ^ 2) := by
  induction m using nat_two_step_induction with
  | h0 => simp
  | h1 => rw [GenContFract.first_den_eq (lambertCotContFract_s_get? z 0)]; simp
  | hstep m ihm ihm1 =>
    have hs : (lambertCotContFract z).s.get? (m + 1) = some ⟨-z ^ 2, 2 * (m : ℝ) + 5⟩ := by
      rw [lambertCotContFract_s_get?]; congr 2; push_cast; ring
    rw [GenContFract.dens_recurrence hs ihm ihm1, eval_padeCotDen_add_two]; ring

/-- The $(m + 1)$-st numerator continuant of `Polynomial.lambertTanContFract z` equals
`z^2 * Q_m(z^2)`. -/
@[simp, grind =]
theorem nums_lambertTanContFract_succ (z : ℝ) (m : ℕ) :
    (lambertTanContFract z).nums (m + 1) = z ^ 2 * (padeCotDen m).eval (z ^ 2) := by
  induction m using nat_two_step_induction with
  | h0 => rw [GenContFract.first_num_eq (lambertTanContFract_s_get?_zero z)]; simp
  | h1 =>
    have h0 : (lambertTanContFract z).nums 0 = 0 := by simp
    have h1 : (lambertTanContFract z).nums 1 = z ^ 2 := by
      rw [GenContFract.first_num_eq (lambertTanContFract_s_get?_zero z)]; simp
    rw [GenContFract.nums_recurrence (lambertTanContFract_s_get?_succ z 0) h0 h1]; simp; ring
  | hstep m ihm ihm1 =>
    have hs : (lambertTanContFract z).s.get? ((m + 1) + 1) = some ⟨-z ^ 2, 2 * (m : ℝ) + 5⟩ := by
      rw [lambertTanContFract_s_get?_succ]; congr 2; push_cast; ring
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl,
      GenContFract.nums_recurrence hs ihm ihm1, eval_padeCotDen_add_two]; ring

/-- The $(m + 1)$-st denominator continuant of `Polynomial.lambertTanContFract z` equals
`P_m(z^2)`. -/
@[simp, grind =]
theorem dens_lambertTanContFract_succ (z : ℝ) (m : ℕ) :
    (lambertTanContFract z).dens (m + 1) = (padeCotNum m).eval (z ^ 2) := by
  induction m using nat_two_step_induction with
  | h0 => rw [GenContFract.first_den_eq (lambertTanContFract_s_get?_zero z)]; simp
  | h1 =>
    have h0 : (lambertTanContFract z).dens 0 = 1 := by simp
    have h1 : (lambertTanContFract z).dens 1 = 1 :=
      GenContFract.first_den_eq (lambertTanContFract_s_get?_zero z)
    rw [GenContFract.dens_recurrence (lambertTanContFract_s_get?_succ z 0) h0 h1]; simp; ring
  | hstep m ihm ihm1 =>
    have hs : (lambertTanContFract z).s.get? ((m + 1) + 1) = some ⟨-z ^ 2, 2 * (m : ℝ) + 5⟩ := by
      rw [lambertTanContFract_s_get?_succ]; congr 2; push_cast; ring
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl,
      GenContFract.dens_recurrence hs ihm ihm1, eval_padeCotNum_add_two]; ring

private lemma choose_recurrence_identity {r k : ℕ} (hkr : k ≤ r) (a : ℝ) :
    (2 * (r : ℝ) + 2 * (k : ℝ) + a + 2) * (r.choose (k + 1) : ℝ) +
      (2 * (k : ℝ) + a) * (r.choose k : ℝ) =
      (2 * (r : ℝ) + a) * ((r + 1).choose (k + 1) : ℝ) := by
  have h1 : (r.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (r.choose k : ℝ) * ((r : ℝ) - (k : ℝ)) := by
    have hcast : ((r.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
        ((r.choose k * (r - k) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq r k
    simpa [Nat.cast_sub hkr] using hcast
  have h2 : ((r + 1).choose (k + 1) : ℝ) = (r.choose k : ℝ) + (r.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ r k
  apply mul_right_cancel₀ (by positivity : ((k : ℝ) + 1) ≠ 0)
  rw [h2]; linear_combination (2 * (k : ℝ) + 2) * h1

/-- Closed-form double-factorial coefficients of `Polynomial.padeCotDen`:
`coeff (Q_m) k = (-1)^k * choose(m - k, k) * (2m + 1 - 2k)‼ / (2k + 1)‼` for `2k ≤ m`,
and `0` otherwise. -/
theorem coeff_padeCotDen (m : ℕ) : ∀ k : ℕ,
    (padeCotDen m).coeff k =
      if 2 * k ≤ m then
        (-1 : ℝ) ^ k * ((m - k).choose k : ℝ) *
          (((2 * m + 1 - 2 * k)‼ : ℕ) : ℝ) / (((2 * k + 1)‼ : ℕ) : ℝ)
      else 0 := by
  induction m using nat_two_step_induction with
  | h0 =>
    rintro (_ | k); · simp
    rw [padeCotDen_zero, coeff_one, ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (by omega)]
  | h1 =>
    rintro (_ | k); · simp
    rw [padeCotDen_one, show (3 : ℝ[X]) = C 3 from rfl, coeff_C_succ, ite_eq_right (by omega)]
  | hstep m ihm ihm1 =>
    rintro (_ | k)
    · rw [padeCotDen_add_two, coeff_sub, coeff_C_mul, coeff_X_mul_zero, ihm1 0]
      have hdf : (2 * (m + 2) + 1)‼ = (2 * m + 5) * (2 * (m + 1) + 1)‼ := by
        rw [show 2 * (m + 2) + 1 = (2 * (m + 1) + 1) + 2 by omega, Nat.doubleFactorial_add_two]
        ring
      simp only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, pow_zero, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add, Nat.doubleFactorial.eq_2,
        div_one, hdf]
      push_cast; ring
    · rw [padeCotDen_add_two, coeff_sub, coeff_C_mul, coeff_X_mul, ihm1 (k + 1), ihm k]
      by_cases hkm : 2 * k ≤ m
      · rw [ite_eq_left hkm, ite_eq_left (by omega : 2 * (k + 1) ≤ m + 2)]
        have hterm1 : (if 2 * (k + 1) ≤ m + 1 then
            (-1 : ℝ) ^ (k + 1) * (((m + 1) - (k + 1)).choose (k + 1) : ℝ) *
              (((2 * (m + 1) + 1 - 2 * (k + 1))‼ : ℕ) : ℝ) / (((2 * (k + 1) + 1)‼ : ℕ) : ℝ)
          else 0) = (-1 : ℝ) ^ (k + 1) * ((m - k).choose (k + 1) : ℝ) *
              (((2 * m + 1 - 2 * k)‼ : ℕ) : ℝ) / (((2 * k + 3)‼ : ℕ) : ℝ) := by
          split_ifs with hk1
          · rw [show (m + 1) - (k + 1) = m - k by omega,
              show 2 * (m + 1) + 1 - 2 * (k + 1) = 2 * m + 1 - 2 * k by omega,
              show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
          · simp [Nat.choose_eq_zero_of_lt (by omega : m - k < k + 1)]
        have hdf_num : (((2 * (m + 2) + 1 - 2 * (k + 1))‼ : ℕ) : ℝ) =
            (2 * ((m - k : ℕ) : ℝ) + 3) * (((2 * m + 1 - 2 * k)‼ : ℕ) : ℝ) := by
          rw [show 2 * (m + 2) + 1 - 2 * (k + 1) = (2 * m + 1 - 2 * k) + 2 by omega,
            Nat.doubleFactorial_add_two, show (2 * m + 1 - 2 * k) + 2 = 2 * (m - k) + 3 by omega]
          push_cast; ring
        have hdf_den : (((2 * k + 3)‼ : ℕ) : ℝ) =
            (2 * (k : ℝ) + 3) * (((2 * k + 1)‼ : ℕ) : ℝ) := by
          rw [show 2 * k + 3 = (2 * k + 1) + 2 from rfl, Nat.doubleFactorial_add_two]
          push_cast; ring
        have hm5 : 2 * (m : ℝ) + 5 = 2 * ((m - k : ℕ) : ℝ) + 2 * (k : ℝ) + 3 + 2 := by
          rw [Nat.cast_sub (by omega : k ≤ m)]; ring
        have hstep := choose_recurrence_identity (by omega : k ≤ m - k) 3
        have hden1 : (((2 * k + 1)‼ : ℕ) : ℝ) ≠ 0 := by positivity
        have hden3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
        rw [hterm1, show m + 2 - (k + 1) = (m - k) + 1 by omega,
          show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hdf_num, hdf_den, hm5, pow_succ (-1 : ℝ)]
        calc _ = (-1 : ℝ) ^ k * -1 * (((2 * m + 1 - 2 * k)‼ : ℕ) : ℝ) *
              ((2 * ((m - k : ℕ) : ℝ) + 2 * (k : ℝ) + 3 + 2) * ((m - k).choose (k + 1) : ℝ) +
                (2 * (k : ℝ) + 3) * ((m - k).choose k : ℝ)) /
              ((2 * (k : ℝ) + 3) * (((2 * k + 1)‼ : ℕ) : ℝ)) := by
              field_simp [hden1, hden3]; ring
          _ = _ := by rw [hstep]; ring
      · rw [ite_eq_right (by omega), ite_eq_right hkm, ite_eq_right (by omega)]; ring

/-- Closed-form double-factorial coefficients of `Polynomial.padeCotNum`:
`coeff (P_m) k = (-1)^k * choose(m + 1 - k, k) * (2m + 1 - 2k)‼ / (2k - 1)‼` for
`2k ≤ m + 1`, and `0` otherwise. -/
theorem coeff_padeCotNum (m : ℕ) : ∀ k : ℕ,
    (padeCotNum m).coeff k =
      if 2 * k ≤ m + 1 then
        (-1 : ℝ) ^ k * ((m + 1 - k).choose k : ℝ) *
          (((2 * m + 1 - 2 * k)‼ : ℕ) : ℝ) / (((2 * k - 1)‼ : ℕ) : ℝ)
      else 0 := by
  induction m using nat_two_step_induction with
  | h0 =>
    rintro (_ | k); · simp
    rw [padeCotNum_zero, coeff_one, ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (by omega)]
  | h1 =>
    rintro (_ | _ | k)
    · rw [padeCotNum_one, coeff_sub, show (3 : ℝ[X]) = C 3 from rfl, coeff_C_zero, coeff_X_zero]
      simp
    · rw [padeCotNum_one, coeff_sub, show (3 : ℝ[X]) = C 3 from rfl, coeff_C_succ, coeff_X_one]
      simp
    · rw [padeCotNum_one, coeff_sub, show (3 : ℝ[X]) = C 3 from rfl, coeff_C_succ, coeff_X,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  | hstep m ihm ihm1 =>
    rintro (_ | k)
    · rw [padeCotNum_add_two, coeff_sub, coeff_C_mul, coeff_X_mul_zero, ihm1 0]
      have hdf : (2 * (m + 2) + 1)‼ = (2 * m + 5) * (2 * (m + 1) + 1)‼ := by
        rw [show 2 * (m + 2) + 1 = (2 * (m + 1) + 1) + 2 by omega, Nat.doubleFactorial_add_two]
        ring
      simp only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, pow_zero, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_sub, Nat.doubleFactorial.eq_1,
        div_one, hdf]
      push_cast; ring
    · rw [padeCotNum_add_two, coeff_sub, coeff_C_mul, coeff_X_mul, ihm1 (k + 1), ihm k]
      by_cases hkm : 2 * k ≤ m + 1
      · rw [ite_eq_left hkm, ite_eq_left (by omega : 2 * (k + 1) ≤ (m + 2) + 1)]
        have hterm1 : (if 2 * (k + 1) ≤ (m + 1) + 1 then
            (-1 : ℝ) ^ (k + 1) * (((m + 1) + 1 - (k + 1)).choose (k + 1) : ℝ) *
              (((2 * (m + 1) + 1 - 2 * (k + 1))‼ : ℕ) : ℝ) / (((2 * (k + 1) - 1)‼ : ℕ) : ℝ)
          else 0) = (-1 : ℝ) ^ (k + 1) * ((m + 1 - k).choose (k + 1) : ℝ) *
              (((2 * m + 1 - 2 * k)‼ : ℕ) : ℝ) / (((2 * k + 1)‼ : ℕ) : ℝ) := by
          split_ifs with hk1
          · rw [show (m + 1) + 1 - (k + 1) = m + 1 - k by omega,
              show 2 * (m + 1) + 1 - 2 * (k + 1) = 2 * m + 1 - 2 * k by omega,
              show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
          · simp [Nat.choose_eq_zero_of_lt (by omega : m + 1 - k < k + 1)]
        have hdf_num : (((2 * (m + 2) + 1 - 2 * (k + 1))‼ : ℕ) : ℝ) =
            (2 * ((m + 1 - k : ℕ) : ℝ) + 1) * (((2 * m + 1 - 2 * k)‼ : ℕ) : ℝ) := by
          rw [show 2 * (m + 2) + 1 - 2 * (k + 1) = (2 * m + 1 - 2 * k) + 2 by omega,
            Nat.doubleFactorial_add_two,
            show (2 * m + 1 - 2 * k) + 2 = 2 * (m + 1 - k) + 1 by omega]
          push_cast; ring
        have hdf_den : (((2 * k + 1)‼ : ℕ) : ℝ) =
            (2 * (k : ℝ) + 1) * (((2 * k - 1)‼ : ℕ) : ℝ) := by
          rw [Nat.doubleFactorial_add_one (2 * k)]; push_cast; ring
        have hm5 : 2 * (m : ℝ) + 5 = 2 * ((m + 1 - k : ℕ) : ℝ) + 2 * (k : ℝ) + 1 + 2 := by
          rw [Nat.cast_sub (by omega : k ≤ m + 1), Nat.cast_add, Nat.cast_one]; ring
        have hstep := choose_recurrence_identity (by omega : k ≤ m + 1 - k) 1
        have hden0 : (((2 * k - 1)‼ : ℕ) : ℝ) ≠ 0 := by positivity
        have hden1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        rw [hterm1, show (m + 2) + 1 - (k + 1) = (m + 1 - k) + 1 by omega,
          show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hdf_num, hdf_den, hm5, pow_succ (-1 : ℝ)]
        calc _ = (-1 : ℝ) ^ k * -1 * (((2 * m + 1 - 2 * k)‼ : ℕ) : ℝ) *
              ((2 * ((m + 1 - k : ℕ) : ℝ) + 2 * (k : ℝ) + 1 + 2) *
                ((m + 1 - k).choose (k + 1) : ℝ) +
                  (2 * (k : ℝ) + 1) * ((m + 1 - k).choose k : ℝ)) /
              ((2 * (k : ℝ) + 1) * (((2 * k - 1)‼ : ℕ) : ℝ)) := by
              field_simp [hden0, hden1]; ring
          _ = _ := by rw [hstep]; ring
      · rw [ite_eq_right (by omega), ite_eq_right hkm, ite_eq_right (by omega)]; ring

/-- Evaluation of `Q_m` at `0` equals `(2m + 1)‼`. -/
@[simp, grind =]
theorem eval_zero_padeCotDen (m : ℕ) : (padeCotDen m).eval 0 = ((2 * m + 1)‼ : ℝ) := by
  rw [← coeff_zero_eq_eval_zero, coeff_padeCotDen]; simp

/-- Strict positivity of `Q_m(0) = (2m + 1)‼`. -/
theorem eval_zero_padeCotDen_pos (m : ℕ) : 0 < (padeCotDen m).eval 0 := by
  rw [eval_zero_padeCotDen]; positivity

/-- Evaluation of `P_m` at `0` equals `(2m + 1)‼`. -/
@[simp, grind =]
theorem eval_zero_padeCotNum (m : ℕ) : (padeCotNum m).eval 0 = ((2 * m + 1)‼ : ℝ) := by
  rw [← coeff_zero_eq_eval_zero, coeff_padeCotNum]; simp

/-- Strict positivity of `P_m(0) = (2m + 1)‼`. -/
theorem eval_zero_padeCotNum_pos (m : ℕ) : 0 < (padeCotNum m).eval 0 := by
  rw [eval_zero_padeCotNum]; positivity

/-- Top degree-`N` coefficient of the even-index denominator `Q_{2N}` is `(-1)^N`. -/
theorem coeff_padeCotDen_self (N : ℕ) : (padeCotDen (2 * N)).coeff N = (-1 : ℝ) ^ N := by
  rw [coeff_padeCotDen, ite_eq_left le_rfl, show 2 * N - N = N by omega,
    show 2 * (2 * N) + 1 - 2 * N = 2 * N + 1 by omega, Nat.choose_self, Nat.cast_one, mul_one,
    mul_div_cancel_right₀ _ (by positivity)]

/-- Top degree-`N` coefficient of the even-index numerator `P_{2N}` is
`(-1)^N * (N + 1) * (2N + 1)`. -/
theorem coeff_padeCotNum_even_top (N : ℕ) :
    (padeCotNum (2 * N)).coeff N = (-1 : ℝ) ^ N * (((N + 1) * (2 * N + 1) : ℕ) : ℝ) := by
  rw [coeff_padeCotNum, ite_eq_left (Nat.le_succ (2 * N)), show 2 * N + 1 - N = N + 1 by omega,
    show 2 * (2 * N) + 1 - 2 * N = 2 * N + 1 by omega, Nat.choose_succ_self_right]
  have hdf : (((2 * N + 1)‼ : ℕ) : ℝ) =
      ((2 * N + 1 : ℕ) : ℝ) * (((2 * N - 1)‼ : ℕ) : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_add_one (2 * N)
  have hden : (((2 * N - 1)‼ : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hdf]; push_cast; field_simp [hden]

/-- Nonvanishing of `Q_m` for every `m : ℕ`. -/
theorem padeCotDen_ne_zero (m : ℕ) : padeCotDen m ≠ 0 := fun h ↦
  (eval_zero_padeCotDen_pos m).ne' (by simp [h])

/-- Exact degree `natDegree (Q_m) = m / 2`. -/
@[simp, grind =]
theorem natDegree_padeCotDen (m : ℕ) : (padeCotDen m).natDegree = m / 2 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_padeCotDen, ite_eq_right (by omega)]
  · rw [coeff_padeCotDen, ite_eq_left (by omega : 2 * (m / 2) ≤ m)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')) (by positivity)) (by positivity)

/-- Nonvanishing of `P_m` for every `m : ℕ`. -/
theorem padeCotNum_ne_zero (m : ℕ) : padeCotNum m ≠ 0 := fun h ↦
  (eval_zero_padeCotNum_pos m).ne' (by simp [h])

/-- Exact degree `natDegree (P_m) = (m + 1) / 2`. -/
@[simp, grind =]
theorem natDegree_padeCotNum (m : ℕ) : (padeCotNum m).natDegree = (m + 1) / 2 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_padeCotNum, ite_eq_right (by omega)]
  · rw [coeff_padeCotNum, ite_eq_left (by omega : 2 * ((m + 1) / 2) ≤ m + 1)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')) (by positivity)) (by positivity)

/-- Polynomial-division quotient scalar $\widetilde{C}_0(N) = (N + 1)(2N + 1)$ of the diagonal
$[N/N]$ Padé convergent $P_{2N}(w) / Q_{2N}(w)$. -/
noncomputable def padeCotConstTerm (N : ℕ) : ℝ := ((N + 1) * (2 * N + 1) : ℝ)

theorem padeCotConstTerm_def (N : ℕ) :
    padeCotConstTerm N = ((N + 1) * (2 * N + 1) : ℝ) := by rfl

@[simp, grind =] theorem padeCotConstTerm_zero : padeCotConstTerm 0 = 1 := by
  norm_num [padeCotConstTerm]

@[simp, grind =] theorem padeCotConstTerm_one : padeCotConstTerm 1 = 6 := by
  norm_num [padeCotConstTerm]

@[simp, grind =] theorem padeCotConstTerm_two : padeCotConstTerm 2 = 15 := by
  norm_num [padeCotConstTerm]

@[simp, grind =] theorem padeCotConstTerm_three : padeCotConstTerm 3 = 28 := by
  norm_num [padeCotConstTerm]

@[simp, grind =] theorem padeCotConstTerm_four : padeCotConstTerm 4 = 45 := by
  norm_num [padeCotConstTerm]

/-- Polynomial remainder $R_N(X) = P_{2N}(X) - \widetilde{C}_0(N) Q_{2N}(X)$ of the diagonal
$[N/N]$ cotangent Padé approximant. -/
noncomputable def padeCotRem (N : ℕ) : ℝ[X] :=
  padeCotNum (2 * N) - C (padeCotConstTerm N) * padeCotDen (2 * N)

theorem padeCotRem_def (N : ℕ) :
    padeCotRem N = padeCotNum (2 * N) - C (padeCotConstTerm N) * padeCotDen (2 * N) := by rfl

@[simp, grind =]
theorem padeCotRem_zero : padeCotRem 0 = 0 := by simp [padeCotRem_def]

/-- Euclidean division decomposition $P_{2N} = \widetilde{C}_0(N) Q_{2N} + R_N$. -/
theorem padeCotNum_two_mul_eq (N : ℕ) :
    padeCotNum (2 * N) = C (padeCotConstTerm N) * padeCotDen (2 * N) + padeCotRem N := by
  rw [padeCotRem_def]; ring

/-- For `1 ≤ N`, the remainder `padeCotRem N` has `natDegree < N`. -/
theorem natDegree_padeCotRem_lt {N : ℕ} (hN : 1 ≤ N) : (padeCotRem N).natDegree < N := by
  refine Nat.lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (by omega : N - 1 < N)
  rw [padeCotRem_def, coeff_sub, coeff_C_mul]
  rcases eq_or_lt_of_le (by omega : N ≤ k) with rfl | hlt
  · rw [coeff_padeCotNum_even_top, coeff_padeCotDen_self, padeCotConstTerm_def]
    push_cast; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_padeCotNum]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_padeCotDen]; omega), mul_zero, sub_self]

/-- For `1 ≤ N`, the remainder `padeCotRem N` has `degree < N`. -/
theorem degree_padeCotRem_lt {N : ℕ} (hN : 1 ≤ N) :
    (padeCotRem N).degree < (N : WithBot ℕ) :=
  degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (natDegree_padeCotRem_lt hN))

/-- Exact Wronskian / Cassini determinant identity
$P_{m+1}(X) Q_m(X) - P_m(X) Q_{m+1}(X) = -X^{m+1}$ in $\mathbb{R}[X]$. -/
theorem padeCotNum_succ_mul_padeCotDen_sub (m : ℕ) :
    padeCotNum (m + 1) * padeCotDen m - padeCotNum m * padeCotDen (m + 1) = -X ^ (m + 1) := by
  induction m with
  | zero => rw [padeCotNum_one, padeCotDen_zero, padeCotNum_zero, padeCotDen_one]; ring
  | succ m ih =>
    rw [padeCotNum_add_two, padeCotDen_add_two]
    linear_combination X * ih

private lemma isCoprime_padeCotDen_X_pow (m : ℕ) : IsCoprime (padeCotDen m) (X ^ (m + 1)) := by
  refine IsCoprime.pow_right ?_
  rw [isCoprime_comm, Irreducible.coprime_iff_not_dvd irreducible_X]
  rintro ⟨q, hq⟩
  have h0 := congrArg (eval 0) hq
  simp only [eval_mul, eval_X, zero_mul] at h0
  exact (eval_zero_padeCotDen_pos m).ne' h0

/-- Polynomial coprimality of `padeCotDen m` and `padeCotNum m` in `ℝ[X]`. -/
theorem isCoprime_padeCotDen_padeCotNum (m : ℕ) :
    IsCoprime (padeCotDen m) (padeCotNum m) := by
  rcases isCoprime_padeCotDen_X_pow m with ⟨u, v, huv⟩
  refine ⟨u - v * padeCotNum (m + 1), v * padeCotDen (m + 1), ?_⟩
  linear_combination huv - v * padeCotNum_succ_mul_padeCotDen_sub m

/-- Polynomial coprimality of `padeCotDen m` and `padeCotDen (m + 1)` in `ℝ[X]`. -/
theorem isCoprime_padeCotDen_succ (m : ℕ) :
    IsCoprime (padeCotDen m) (padeCotDen (m + 1)) := by
  rcases isCoprime_padeCotDen_X_pow m with ⟨u, v, huv⟩
  refine ⟨u - v * padeCotNum (m + 1), v * padeCotNum m, ?_⟩
  linear_combination huv - v * padeCotNum_succ_mul_padeCotDen_sub m

/-- `padeCotDen m` and `padeCotNum m` have no common complex root. -/
theorem aeval_padeCotNum_ne_zero_of_aeval_padeCotDen_eq_zero {m : ℕ} {z : ℂ}
    (hz : aeval z (padeCotDen m) = 0) : aeval z (padeCotNum m) ≠ 0 := by
  rcases isCoprime_padeCotDen_padeCotNum m with ⟨u, v, huv⟩
  intro hnum; have h1 := congrArg (aeval z) huv; simp [hz, hnum] at h1

/-- `padeCotDen m` and `padeCotDen (m + 1)` have no common complex root. -/
theorem aeval_padeCotDen_succ_ne_zero_of_aeval_padeCotDen_eq_zero {m : ℕ} {z : ℂ}
    (hz : aeval z (padeCotDen m) = 0) : aeval z (padeCotDen (m + 1)) ≠ 0 := by
  rcases isCoprime_padeCotDen_succ m with ⟨u, v, huv⟩
  intro hden1; have h1 := congrArg (aeval z) huv; simp [hz, hden1] at h1

/-- `padeCotDen m` and `padeCotNum m` have no common real root. -/
theorem eval_padeCotNum_ne_zero_of_eval_padeCotDen_eq_zero {m : ℕ} {w : ℝ}
    (hw : (padeCotDen m).eval w = 0) : (padeCotNum m).eval w ≠ 0 := by
  rcases isCoprime_padeCotDen_padeCotNum m with ⟨u, v, huv⟩
  intro hnum; have h1 := congrArg (eval w) huv; simp [hw, hnum] at h1

/-- `padeCotDen m` and `padeCotDen (m + 1)` have no common real root. -/
theorem eval_padeCotDen_succ_ne_zero_of_eval_padeCotDen_eq_zero {m : ℕ} {w : ℝ}
    (hw : (padeCotDen m).eval w = 0) : (padeCotDen (m + 1)).eval w ≠ 0 := by
  rcases isCoprime_padeCotDen_succ m with ⟨u, v, huv⟩
  intro hden1; have h1 := congrArg (eval w) huv; simp [hw, hden1] at h1

/-! ### 3. Hermite integral remainder, Baker Padé order, and locally uniform convergence -/

private noncomputable def hermiteCosInt (k : ℕ) (z : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ k * Real.cos (z * u)

private lemma hasDerivAt_sin_const_mul (z u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (z * t)) (z * Real.cos (z * u)) u := by
  convert ((hasDerivAt_id' u).const_mul z).sin using 1; ring

private lemma hasDerivAt_cos_const_mul (z u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (z * t)) (-(z * Real.sin (z * u))) u := by
  convert ((hasDerivAt_id' u).const_mul z).cos using 1; ring

private lemma hasDerivAt_one_sub_sq_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ n) ((n : ℝ) * (1 - u ^ 2) ^ (n - 1) * (-2 * u)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).fun_pow 2) using 1; ring
  convert h1.fun_pow n using 1

private lemma mul_hermiteCosInt_zero (z : ℝ) : z * hermiteCosInt 0 z = Real.sin z := by
  rw [hermiteCosInt]
  simp_rw [pow_zero, one_mul, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_sin_const_mul z u) (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp

private lemma mul_hermiteCosInt_succ (k : ℕ) (z : ℝ) :
    z * hermiteCosInt (k + 1) z =
      2 * ((k : ℝ) + 1) * ∫ u in (0 : ℝ)..1, u * (1 - u ^ 2) ^ k * Real.sin (z * u) := by
  let F : ℝ → ℝ := fun u ↦ (1 - u ^ 2) ^ (k + 1) * Real.sin (z * u)
  let F' : ℝ → ℝ := fun u ↦
    -2 * ((k : ℝ) + 1) * (u * (1 - u ^ 2) ^ k * Real.sin (z * u)) +
      z * ((1 - u ^ 2) ^ (k + 1) * Real.cos (z * u))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' u) u := fun u _ ↦ by
    convert (hasDerivAt_one_sub_sq_pow (k + 1) u).fun_mul (hasDerivAt_sin_const_mul z u) using 1
    simp only [F', Nat.add_sub_cancel]; push_cast; ring
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ -2 * ((k : ℝ) + 1) * (u * (1 - u ^ 2) ^ k * Real.sin (z * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ z * ((1 - u ^ 2) ^ (k + 1) * Real.cos (z * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  have hF : F 1 - F 0 = 0 := by simp [F]
  rw [hF, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← hermiteCosInt] at hftc
  linarith

private lemma pow_three_mul_hermiteCosInt_one (z : ℝ) :
    z ^ 3 * hermiteCosInt 1 z = 2 * (Real.sin z - z * Real.cos z) := by
  let G : ℝ → ℝ := fun u ↦ -u * Real.cos (z * u)
  let G' : ℝ → ℝ := fun u ↦ -Real.cos (z * u) + z * (u * Real.sin (z * u))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (G' u) u := fun u _ ↦ by
    convert (hasDerivAt_id' u).fun_neg.fun_mul (hasDerivAt_cos_const_mul z u) using 1
    simp only [G']; ring
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ -Real.cos (z * u)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ z * (u * Real.sin (z * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at hftc
  have hG : G 1 - G 0 = -Real.cos z := by simp [G]
  have hI0 : ∫ u in (0 : ℝ)..1, Real.cos (z * u) = hermiteCosInt 0 z := by simp [hermiteCosInt]
  have hstep1 : z * ∫ u in (0 : ℝ)..1, u * Real.sin (z * u) = hermiteCosInt 0 z - Real.cos z := by
    linarith
  have hstep2 := mul_hermiteCosInt_succ 0 z
  simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at hstep2
  linear_combination z ^ 2 * hstep2 + 2 * z * hstep1 + 2 * mul_hermiteCosInt_zero z

private lemma sq_mul_hermiteCosInt_add_two (k : ℕ) (z : ℝ) :
    z ^ 2 * hermiteCosInt (k + 2) z =
      2 * ((k : ℝ) + 2) *
        ((2 * (k : ℝ) + 3) * hermiteCosInt (k + 1) z -
          2 * ((k : ℝ) + 1) * hermiteCosInt k z) := by
  let H : ℝ → ℝ := fun u ↦ -u * (1 - u ^ 2) ^ (k + 1) * Real.cos (z * u)
  let H' : ℝ → ℝ := fun u ↦
    -(2 * (k : ℝ) + 3) * ((1 - u ^ 2) ^ (k + 1) * Real.cos (z * u)) +
      2 * ((k : ℝ) + 1) * ((1 - u ^ 2) ^ k * Real.cos (z * u)) +
      z * (u * (1 - u ^ 2) ^ (k + 1) * Real.sin (z * u))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (H' u) u := fun u _ ↦ by
    convert ((hasDerivAt_id' u).fun_neg.fun_mul (hasDerivAt_one_sub_sq_pow (k + 1) u)).fun_mul
      (hasDerivAt_cos_const_mul z u) using 1
    simp only [H', Nat.add_sub_cancel]; push_cast; ring
  have hintP1 : IntervalIntegrable
      (fun u : ℝ ↦ -(2 * (k : ℝ) + 3) * ((1 - u ^ 2) ^ (k + 1) * Real.cos (z * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hintP2 : IntervalIntegrable
      (fun u : ℝ ↦ 2 * ((k : ℝ) + 1) * ((1 - u ^ 2) ^ k * Real.cos (z * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hintS : IntervalIntegrable
      (fun u : ℝ ↦ z * (u * (1 - u ^ 2) ^ (k + 1) * Real.sin (z * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hintP1.add hintP2).add hintS)
  have hH : H 1 - H 0 = 0 := by simp [H]
  rw [hH, intervalIntegral.integral_add (hintP1.add hintP2) hintS,
    intervalIntegral.integral_add hintP1 hintP2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← hermiteCosInt, ← hermiteCosInt] at hftc
  have hsucc := mul_hermiteCosInt_succ (k + 1) z
  push_cast at hsucc
  linear_combination z * hsucc + 2 * ((k : ℝ) + 2) * hftc

/-- **Hermite's exact integral remainder** for the cotangent Padé polynomials:
for all `m : ℕ` and `z : ℝ`,
`P_m(z^2) sin z - Q_m(z^2) (z cos z) = z^(2m + 3) / (2^(m + 1) (m + 1)!) *
∫ u in 0..1, (1 - u^2)^(m + 1) cos(z u)`. -/
theorem padeCotNum_eval_sq_mul_sin_sub (m : ℕ) (z : ℝ) :
    (padeCotNum m).eval (z ^ 2) * Real.sin z -
        (padeCotDen m).eval (z ^ 2) * (z * Real.cos z) =
      z ^ (2 * m + 3) / (2 ^ (m + 1) * ((m + 1).factorial : ℝ)) *
        ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (m + 1) * Real.cos (z * u) := by
  change _ = z ^ (2 * m + 3) / (2 ^ (m + 1) * ((m + 1).factorial : ℝ)) * hermiteCosInt (m + 1) z
  induction m using nat_two_step_induction with
  | h0 =>
    simp only [padeCotNum_zero, eval_one, one_mul, padeCotDen_zero, Nat.mul_zero, zero_add,
      pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
    linarith [pow_three_mul_hermiteCosInt_one z]
  | h1 =>
    simp only [padeCotNum_one, eval_sub, eval_ofNat, eval_X, padeCotDen_one,
      show 2 * 1 + 3 = 5 from rfl, show (1 + 1 : ℕ) = 2 from rfl, Nat.factorial_two,
      Nat.cast_ofNat]
    have h2 := sq_mul_hermiteCosInt_add_two 0 z
    simp only [Nat.cast_zero, zero_add, mul_zero] at h2
    linear_combination -(3 : ℝ) / 2 * pow_three_mul_hermiteCosInt_one z +
      z ^ 2 * mul_hermiteCosInt_zero z - z ^ 3 / 8 * h2
  | hstep m ihm ihm1 =>
    rw [eval_padeCotNum_add_two, eval_padeCotDen_add_two]
    have hrec := sq_mul_hermiteCosInt_add_two (m + 1) z
    push_cast at hrec
    have hfac1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hm3 : ((m : ℝ) + 3) ≠ 0 := by positivity
    have h2pow : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hfac_m2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    have hfac_m3 : ((m + 3).factorial : ℝ) =
        ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
      rw [show m + 3 = (m + 2) + 1 from rfl, Nat.factorial_succ, Nat.cast_mul, hfac_m2]
      push_cast; ring
    calc ((2 * (m : ℝ) + 5) * (padeCotNum (m + 1)).eval (z ^ 2) -
            z ^ 2 * (padeCotNum m).eval (z ^ 2)) * Real.sin z -
          ((2 * (m : ℝ) + 5) * (padeCotDen (m + 1)).eval (z ^ 2) -
            z ^ 2 * (padeCotDen m).eval (z ^ 2)) * (z * Real.cos z)
      _ = (2 * (m : ℝ) + 5) *
            (z ^ (2 * (m + 1) + 3) / (2 ^ (m + 2) * ((m + 2).factorial : ℝ)) *
              hermiteCosInt (m + 2) z) -
          z ^ 2 *
            (z ^ (2 * m + 3) / (2 ^ (m + 1) * ((m + 1).factorial : ℝ)) *
              hermiteCosInt (m + 1) z) := by
          linear_combination (2 * (m : ℝ) + 5) * ihm1 - z ^ 2 * ihm
      _ = z ^ (2 * m + 5) / (2 ^ (m + 3) * ((m + 3).factorial : ℝ)) *
            (2 * ((m : ℝ) + 1 + 2) *
              ((2 * ((m : ℝ) + 1) + 3) * hermiteCosInt (m + 2) z -
                2 * ((m : ℝ) + 1 + 1) * hermiteCosInt (m + 1) z)) := by
          rw [show 2 * (m + 1) + 3 = 2 * m + 5 by omega,
            show 2 ^ (m + 2) = (2 : ℝ) * 2 ^ (m + 1) by ring,
            show 2 ^ (m + 3) = (4 : ℝ) * 2 ^ (m + 1) by ring, hfac_m2, hfac_m3]
          field_simp [h2pow, hfac1, hm2, hm3]; ring
      _ = z ^ (2 * (m + 2) + 3) / (2 ^ (m + 3) * ((m + 3).factorial : ℝ)) *
            hermiteCosInt (m + 3) z := by
          rw [← hrec, show 2 * (m + 2) + 3 = (2 * m + 5) + 2 by omega]; ring

/-- Pointwise remainder bound
`|P_m(z^2) sin z - Q_m(z^2) (z cos z)| ≤ |z|^(2m + 3) / (2^(m + 1) (m + 1)!)`. -/
theorem abs_padeCotNum_eval_sq_mul_sin_sub_le (m : ℕ) (z : ℝ) :
    |(padeCotNum m).eval (z ^ 2) * Real.sin z -
        (padeCotDen m).eval (z ^ 2) * (z * Real.cos z)| ≤
      |z| ^ (2 * m + 3) / (2 ^ (m + 1) * ((m + 1).factorial : ℝ)) := by
  rw [padeCotNum_eval_sq_mul_sin_sub, abs_mul, abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (m + 1) * ((m + 1).factorial : ℝ))]
  refine mul_le_of_le_one_right (by positivity) ?_
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 1) (f := fun u ↦ (1 - u ^ 2) ^ (m + 1) * Real.cos (z * u)) fun u hu ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hu
    have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1.le, hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h1 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ h1 (by nlinarith))).trans (Real.abs_cos_le_one _)
  simpa [Real.norm_eq_abs] using hnorm

/-- Formal power series $\sum_{k \ge 0} \frac{(-1)^k}{(2k + 1)!} X^k \in
\mathbb{R}\llbracket X \rrbracket$ representing $\mathrm{sinc}(\sqrt{X})$. -/
noncomputable def evenSincSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)

theorem evenSincSeries_def :
    evenSincSeries = PowerSeries.mk fun k ↦ (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) := by rfl

@[simp, grind =]
theorem coeff_evenSincSeries (k : ℕ) :
    evenSincSeries.coeff k = (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) :=
  PowerSeries.coeff_mk k _

@[simp]
theorem constantCoeff_evenSincSeries : PowerSeries.constantCoeff evenSincSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evenSincSeries]; simp

/-- `Polynomial.evenSincSeries` is a unit in `ℝ⟦X⟧` since its constant coefficient is `1`. -/
theorem isUnit_evenSincSeries : IsUnit evenSincSeries := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-- Equality between field-style `evenSincSeries⁻¹` and `Ring.inverse evenSincSeries` in `ℝ⟦X⟧`. -/
theorem evenSincSeries_inv_eq_ringInverse :
    evenSincSeries⁻¹ = Ring.inverse evenSincSeries := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), mul_comm]
  exact Ring.mul_inverse_cancel _ isUnit_evenSincSeries

/-- Formal power series $\sum_{k \ge 0} \frac{(-1)^k}{(2k)!} X^k \in
\mathbb{R}\llbracket X \rrbracket$ representing $\cos(\sqrt{X})$. -/
noncomputable def evenCosSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)

theorem evenCosSeries_def :
    evenCosSeries = PowerSeries.mk fun k ↦ (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) := by rfl

@[simp, grind =]
theorem coeff_evenCosSeries (k : ℕ) :
    evenCosSeries.coeff k = (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) :=
  PowerSeries.coeff_mk k _

@[simp]
theorem constantCoeff_evenCosSeries : PowerSeries.constantCoeff evenCosSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evenCosSeries]; simp

private noncomputable def hermiteRemSeries (n : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun j ↦ (-1 : ℝ) ^ j / (2 ^ j * (j.factorial : ℝ) * ((2 * j + 2 * n + 1)‼ : ℝ))

private lemma factorial_two_mul_add_one_eq (j : ℕ) :
    ((2 * j + 1).factorial : ℝ) = 2 ^ j * (j.factorial : ℝ) * ((2 * j + 1)‼ : ℝ) := by
  have h := Nat.factorial_eq_mul_doubleFactorial (2 * j)
  rw [Nat.doubleFactorial_two_mul] at h
  have hcast : ((2 * j + 1).factorial : ℝ) = (((2 * j + 1)‼ * (2 ^ j * j.factorial) : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [hcast]; push_cast; ring

private lemma factorial_two_mul_eq (k : ℕ) :
    ((2 * k).factorial : ℝ) = 2 ^ k * (k.factorial : ℝ) * ((2 * k - 1)‼ : ℝ) := by
  rcases k with _ | k; · simp
  have h := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul] at h
  have hcast : ((2 * (k + 1)).factorial : ℝ) =
      (((2 ^ (k + 1) * (k + 1).factorial * (2 * k + 1)‼ : ℕ)) : ℝ) := by exact_mod_cast h
  simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hcast

private lemma hermiteRemSeries_zero : hermiteRemSeries 0 = evenSincSeries := by
  ext j; simp [hermiteRemSeries, factorial_two_mul_add_one_eq]

private lemma hermiteRemSeries_zero_sub_evenCosSeries :
    hermiteRemSeries 0 - evenCosSeries = PowerSeries.X * hermiteRemSeries 1 := by
  rw [hermiteRemSeries_zero]; ext j
  rcases j with _ | j; · simp
  rw [map_sub, coeff_evenSincSeries, coeff_evenCosSeries, PowerSeries.coeff_succ_X_mul,
    hermiteRemSeries, PowerSeries.coeff_mk]
  have hfac_even := factorial_two_mul_eq (j + 1)
  have hfac_odd : ((2 * (j + 1) + 1).factorial : ℝ) =
      2 ^ (j + 1) * ((j + 1).factorial : ℝ) * ((2 * j + 3)‼ : ℝ) := by
    simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by omega] using factorial_two_mul_add_one_eq (j + 1)
  have hdf3 : ((2 * j + 3)‼ : ℝ) = (2 * (j : ℝ) + 3) * ((2 * j + 1)‼ : ℝ) := by
    rw [show 2 * j + 3 = (2 * j + 1) + 2 from rfl, Nat.doubleFactorial_add_two]; push_cast; ring
  have hj1 : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2pow : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj_pos : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hdf1_ne : ((2 * j + 1)‼ : ℝ) ≠ 0 := by positivity
  have hdf3_ne : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 from rfl] at hfac_even
  rw [show 2 * j + 2 * 1 + 1 = 2 * j + 3 by omega, hfac_odd, hfac_even, hdf3, hj1,
    pow_succ (2 : ℝ), pow_succ (-1 : ℝ)]
  field_simp [h2pow, hjf, hj_pos, hdf1_ne, hdf3_ne]; ring

private lemma hermiteRemSeries_recurrence (r : ℕ) :
    PowerSeries.C (2 * (r : ℝ) + 3) * hermiteRemSeries (r + 1) - hermiteRemSeries r =
      PowerSeries.X * hermiteRemSeries (r + 2) := by
  ext (_ | j)
  · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, hermiteRemSeries,
      hermiteRemSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.mul_zero, zero_add]
    have hdf : ((2 * (r + 1) + 1)‼ : ℝ) = (2 * (r : ℝ) + 3) * ((2 * r + 1)‼ : ℝ) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, Nat.doubleFactorial_add_two]
      push_cast; ring
    have hne1 : ((2 * r + 1)‼ : ℝ) ≠ 0 := by positivity
    have hne3 : (2 * (r : ℝ) + 3) ≠ 0 := by positivity
    rw [hdf]; field_simp [hne1, hne3]; ring
  · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hermiteRemSeries,
      hermiteRemSeries, hermiteRemSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    have hdf : ((2 * j + 2 * r + 5)‼ : ℝ) =
        (2 * (j : ℝ) + 2 * (r : ℝ) + 5) * ((2 * j + 2 * r + 3)‼ : ℝ) := by
      rw [show 2 * j + 2 * r + 5 = (2 * j + 2 * r + 3) + 2 from rfl, Nat.doubleFactorial_add_two]
      push_cast; ring
    have hj1 : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2pow : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj_pos : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hdf3_ne : ((2 * j + 2 * r + 3)‼ : ℝ) ≠ 0 := by positivity
    have hdf5_ne : (2 * (j : ℝ) + 2 * (r : ℝ) + 5) ≠ 0 := by positivity
    rw [show 2 * (j + 1) + 2 * (r + 1) + 1 = 2 * j + 2 * r + 5 by omega,
      show 2 * (j + 1) + 2 * r + 1 = 2 * j + 2 * r + 3 by omega,
      show 2 * j + 2 * (r + 2) + 1 = 2 * j + 2 * r + 5 by omega, hdf, hj1,
      pow_succ (2 : ℝ), pow_succ (-1 : ℝ)]
    field_simp [h2pow, hjf, hj_pos, hdf3_ne, hdf5_ne]; ring

private lemma padeCotNum_mul_evenSincSeries_sub (m : ℕ) :
    (padeCotNum m : ℝ⟦X⟧) * evenSincSeries - (padeCotDen m : ℝ⟦X⟧) * evenCosSeries =
      PowerSeries.X ^ (m + 1) * hermiteRemSeries (m + 1) := by
  induction m using nat_two_step_induction with
  | h0 => simp [← hermiteRemSeries_zero, hermiteRemSeries_zero_sub_evenCosSeries]
  | h1 =>
    have hrec := hermiteRemSeries_recurrence 0
    simp only [Nat.cast_zero, mul_zero, zero_add] at hrec
    rw [padeCotNum_one, padeCotDen_one, Polynomial.coe_sub, Polynomial.coe_X,
      show ((3 : ℝ[X]) : ℝ⟦X⟧) = PowerSeries.C 3 by
        rw [show (3 : ℝ[X]) = Polynomial.C 3 from rfl, Polynomial.coe_C],
      ← hermiteRemSeries_zero]
    linear_combination PowerSeries.C (3 : ℝ) * hermiteRemSeries_zero_sub_evenCosSeries +
      PowerSeries.X * hrec
  | hstep m ihm ihm1 =>
    have hrec := hermiteRemSeries_recurrence (m + 1)
    have hc : PowerSeries.C (2 * ((m + 1 : ℕ) : ℝ) + 3) = PowerSeries.C (2 * (m : ℝ) + 5) := by
      congr 1; push_cast; ring
    rw [hc] at hrec
    rw [padeCotNum_add_two, padeCotDen_add_two, Polynomial.coe_sub, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]
    linear_combination PowerSeries.C (2 * (m : ℝ) + 5) * ihm1 - PowerSeries.X * ihm +
      PowerSeries.X ^ (m + 2) * hrec

/-- `(padeCotNum m, padeCotDen m)` is the formal Baker
`$[(m + 1)/2 \, / \, m/2]$`-Padé approximant to `evenCosSeries * evenSincSeries⁻¹`. -/
theorem isBakerPadeApprox_padeCotNum_padeCotDen_inv (m : ℕ) :
    PowerSeries.IsBakerPadeApprox (evenCosSeries * evenSincSeries⁻¹)
      ((m + 1) / 2) (m / 2) (padeCotNum m) (padeCotDen m) := by
  refine ⟨(natDegree_padeCotNum m).le, (natDegree_padeCotDen m).le,
    (eval_zero_padeCotDen_pos m).ne'.isUnit, fun k hk ↦ ?_⟩
  have hunit : evenSincSeries * evenSincSeries⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hid : (padeCotDen m : ℝ⟦X⟧) * (evenCosSeries * evenSincSeries⁻¹) -
      (padeCotNum m : ℝ⟦X⟧) =
      -((PowerSeries.X ^ (m + 1) * hermiteRemSeries (m + 1)) * evenSincSeries⁻¹) := by
    linear_combination (padeCotNum m : ℝ⟦X⟧) * hunit -
      evenSincSeries⁻¹ * padeCotNum_mul_evenSincSeries_sub m
  rw [hid, map_neg, neg_eq_zero, mul_assoc, PowerSeries.coeff_X_pow_mul']
  simp [show ¬ m + 1 ≤ k by omega]

/-- `(padeCotNum m, padeCotDen m)` is the formal Baker
`$[(m + 1)/2 \, / \, m/2]$`-Padé approximant to `evenCosSeries * Ring.inverse evenSincSeries`. -/
theorem isBakerPadeApprox_padeCotNum_padeCotDen (m : ℕ) :
    PowerSeries.IsBakerPadeApprox (evenCosSeries * Ring.inverse evenSincSeries)
      ((m + 1) / 2) (m / 2) (padeCotNum m) (padeCotDen m) := by
  rw [← evenSincSeries_inv_eq_ringInverse]
  exact isBakerPadeApprox_padeCotNum_padeCotDen_inv m

/-- Entire even sinc series $\mathrm{evenSinc}(w) = \sum_{k=0}^\infty \frac{(-1)^k w^k}{(2k+1)!}$.
-/
noncomputable def evenSinc (w : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * w ^ k / ((2 * k + 1).factorial : ℝ)

theorem evenSinc_def (w : ℝ) :
    evenSinc w = ∑' k : ℕ, (-1 : ℝ) ^ k * w ^ k / ((2 * k + 1).factorial : ℝ) := by rfl

/-- Derivative series $\mathrm{evenSincDeriv}(w) =
\sum_{k=0}^\infty \frac{(-1)^{k+1} (k + 1) w^k}{(2k+3)!}$. -/
noncomputable def evenSincDeriv (w : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) * w ^ k / ((2 * k + 3).factorial : ℝ)

theorem evenSincDeriv_def (w : ℝ) :
    evenSincDeriv w =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) * w ^ k / ((2 * k + 3).factorial : ℝ) := by
  rfl

@[simp, grind =]
theorem evenSinc_zero : evenSinc 0 = 1 := by
  rw [evenSinc_def, tsum_eq_single 0]; · simp
  intro k hk; simp [zero_pow hk]

/-- For every `z : ℝ`, `evenSinc (z ^ 2) = Real.sinc z`. -/
@[simp, grind =]
theorem evenSinc_sq (z : ℝ) : evenSinc (z ^ 2) = Real.sinc z := by
  by_cases hz : z = 0; · simp [hz]
  rw [Real.sinc_of_ne_zero hz, evenSinc_def]
  have hsin := (Real.hasSum_sin z).div_const z
  have hterm : (fun k : ℕ ↦ (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) / z) =
      fun k : ℕ ↦ (-1 : ℝ) ^ k * (z ^ 2) ^ k / ((2 * k + 1).factorial : ℝ) := by
    ext k; rw [pow_succ, pow_mul]; field_simp [hz]
  rw [hterm] at hsin; exact hsin.tsum_eq

/-- For `0 ≤ w`, `evenSinc w = Real.sinc (Real.sqrt w)`. -/
theorem evenSinc_eq_sinc_sqrt {w : ℝ} (hw : 0 ≤ w) :
    evenSinc w = Real.sinc (Real.sqrt w) := by
  conv_lhs => rw [← Real.sq_sqrt hw]
  exact evenSinc_sq (Real.sqrt w)

/-! #### Dominated power-series locally uniform convergence -/

private lemma doubleFactorial_eq_mul_prod {m k : ℕ} (hkm : 2 * k ≤ 2 * m + 1) :
    ((2 * m + 1)‼ : ℝ) =
      ((2 * m + 1 - 2 * k)‼ : ℝ) * ∏ i ∈ Finset.range k, (2 * (m : ℝ) + 1 - 2 * (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega), Finset.prod_range_succ]
    have hstep : 2 * m + 1 - 2 * k = (2 * m + 1 - 2 * (k + 1)) + 2 := by omega
    have hdf : ((2 * m + 1 - 2 * k)‼ : ℝ) =
        (2 * (m : ℝ) + 1 - 2 * (k : ℝ)) * ((2 * m + 1 - 2 * (k + 1))‼ : ℝ) := by
      rw [hstep, Nat.doubleFactorial_add_two, Nat.cast_mul, ← hstep,
        Nat.cast_sub (by omega : 2 * k ≤ 2 * m + 1)]
      push_cast; ring
    rw [hdf]; ring

private lemma choose_mul_two_pow_mul_factorial_eq_prod {r k : ℕ} (hkr : k ≤ r) :
    (r.choose k : ℝ) * 2 ^ k * (k.factorial : ℝ) =
      ∏ i ∈ Finset.range k, (2 * (r : ℝ) - 2 * (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hch : (r.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        (r.choose k : ℝ) * ((r : ℝ) - (k : ℝ)) := by
      have hcast : ((r.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
          ((r.choose k * (r - k) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq r k
      simpa [Nat.cast_sub (by omega : k ≤ r)] using hcast
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [Finset.prod_range_succ, ← ih (by omega), hfac, pow_succ]
    linear_combination 2 * 2 ^ k * (k.factorial : ℝ) * hch

private lemma prod_range_unit_bounds {k : ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ i < k, 0 ≤ f i) (hf1 : ∀ i < k, f i ≤ 1) :
    0 ≤ ∏ i ∈ Finset.range k, f i ∧ (∏ i ∈ Finset.range k, f i) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih (fun i hi ↦ hf0 i (by omega)) (fun i hi ↦ hf1 i (by omega))
    rw [Finset.prod_range_succ]
    exact ⟨mul_nonneg h0 (hf0 k (Nat.lt_succ_self k)),
      (mul_le_of_le_one_right h0 (hf1 k (Nat.lt_succ_self k))).trans h1⟩

private lemma padeCotDen_coeff_div_eq (m k : ℕ) :
    (padeCotDen m).coeff k / ((2 * m + 1)‼ : ℝ) =
      if 2 * k ≤ m then
        ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          ∏ i ∈ Finset.range k,
            (2 * ((m - k : ℕ) : ℝ) - 2 * (i : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (i : ℝ))
      else 0 := by
  rw [coeff_padeCotDen]; split_ifs with hkm
  · have hprod_num := choose_mul_two_pow_mul_factorial_eq_prod (by omega : k ≤ m - k)
    have hprod_den := doubleFactorial_eq_mul_prod (by omega : 2 * k ≤ 2 * m + 1)
    have hfac := factorial_two_mul_add_one_eq k
    have hdf_m : ((2 * m + 1 - 2 * k)‼ : ℝ) ≠ 0 := by positivity
    have hdf_k : ((2 * k + 1)‼ : ℝ) ≠ 0 := by positivity
    have h2pow : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod_ne : (∏ i ∈ Finset.range k, (2 * (m : ℝ) + 1 - 2 * (i : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        have : (i : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
        have : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        linarith
    rw [Finset.prod_div_distrib, ← hprod_num, hprod_den, hfac]
    field_simp [hdf_m, hdf_k, h2pow, hkf, hprod_ne]
  · simp

private lemma padeCotNum_coeff_div_eq (m k : ℕ) :
    (padeCotNum m).coeff k / ((2 * m + 1)‼ : ℝ) =
      if 2 * k ≤ m + 1 then
        ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
          ∏ i ∈ Finset.range k,
            (2 * ((m + 1 - k : ℕ) : ℝ) - 2 * (i : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (i : ℝ))
      else 0 := by
  rw [coeff_padeCotNum]; split_ifs with hkm
  · have hprod_num := choose_mul_two_pow_mul_factorial_eq_prod (by omega : k ≤ m + 1 - k)
    have hprod_den := doubleFactorial_eq_mul_prod (by omega : 2 * k ≤ 2 * m + 1)
    have hfac := factorial_two_mul_eq k
    have hdf_m : ((2 * m + 1 - 2 * k)‼ : ℝ) ≠ 0 := by positivity
    have hdf_k : ((2 * k - 1)‼ : ℝ) ≠ 0 := by positivity
    have h2pow : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod_ne : (∏ i ∈ Finset.range k, (2 * (m : ℝ) + 1 - 2 * (i : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        have : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
        have : 2 * (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hkm
        linarith
    rw [Finset.prod_div_distrib, ← hprod_num, hprod_den, hfac]
    field_simp [hdf_m, hdf_k, h2pow, hkf, hprod_ne]
  · simp

private lemma tendsto_prod_ratio_one (k : ℕ) (c : ℝ) :
    Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.range k,
        (2 * (m : ℝ) - c - 2 * (i : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (i : ℝ)))
      atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    suffices Tendsto (fun m : ℕ ↦
        (2 * (m : ℝ) - c - 2 * (k : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (k : ℝ))) atTop (𝓝 1) by
      simpa using ih.mul this
    have hinv : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1 - 2 * (k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_atTop_add_const_right atTop (1 - 2 * (k : ℝ))
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos)).congr fun _ ↦ by ring)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (c + 1))
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k] with m hm
    have hden : 2 * (m : ℝ) + 1 - 2 * (k : ℝ) ≠ 0 := by
      have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hm
      linarith
    field_simp [hden]; ring

private lemma tendsto_padeCotDen_coeff_div (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (padeCotDen m).coeff k / ((2 * m + 1)‼ : ℝ))
      atTop (𝓝 ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ))) := by
  have hprod := (tendsto_prod_ratio_one k (2 * (k : ℝ))).const_mul
    ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ))
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hkm
  rw [padeCotDen_coeff_div_eq, ite_eq_left hkm]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_sub (by omega : k ≤ m)]; ring

private lemma abs_padeCotDen_coeff_div_le (m k : ℕ) :
    |(padeCotDen m).coeff k / ((2 * m + 1)‼ : ℝ)| ≤ 1 / ((2 * k + 1).factorial : ℝ) := by
  rw [padeCotDen_coeff_div_eq]; split_ifs with hkm
  · obtain ⟨hp0, hp1⟩ := prod_range_unit_bounds (k := k)
      (f := fun i ↦ (2 * ((m - k : ℕ) : ℝ) - 2 * (i : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (i : ℝ)))
      (fun i hi ↦ by
        have h1 : (i : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast hi.le.trans (by omega)
        have h2 : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.le.trans (by omega)
        exact div_nonneg (by linarith) (by linarith))
      (fun i hi ↦ by
        have h2 : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.le.trans (by omega)
        have hle : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m k)
        rw [div_le_one (by linarith)]; linarith)
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * k + 1).factorial : ℝ)), abs_of_nonneg hp0]
    exact mul_le_of_le_one_right (by positivity) hp1
  · rw [abs_zero]; positivity

private lemma tendsto_padeCotNum_coeff_div (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (padeCotNum m).coeff k / ((2 * m + 1)‼ : ℝ))
      atTop (𝓝 ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ))) := by
  have hprod := (tendsto_prod_ratio_one k (2 * (k : ℝ) - 2)).const_mul
    ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ))
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hkm
  rw [padeCotNum_coeff_div_eq, ite_eq_left (by omega)]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_sub (by omega : k ≤ m + 1), Nat.cast_add, Nat.cast_one]; ring

private lemma abs_padeCotNum_coeff_div_le (m k : ℕ) :
    |(padeCotNum m).coeff k / ((2 * m + 1)‼ : ℝ)| ≤ 1 / ((2 * k).factorial : ℝ) := by
  rw [padeCotNum_coeff_div_eq]; split_ifs with hkm
  · obtain ⟨hp0, hp1⟩ := prod_range_unit_bounds (k := k)
      (f := fun i ↦ (2 * ((m + 1 - k : ℕ) : ℝ) - 2 * (i : ℝ)) / (2 * (m : ℝ) + 1 - 2 * (i : ℝ)))
      (fun i hi ↦ by
        have h1 : (i : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ) := by exact_mod_cast hi.le.trans (by omega)
        have hi' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi
        have hm' : 2 * (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hkm
        exact div_nonneg (by linarith) (by linarith))
      (fun i hi ↦ by
        have hi' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi
        have hm' : 2 * (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hkm
        have hle : ((m + 1 - k : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        rw [div_le_one (by linarith)]; linarith)
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * k).factorial : ℝ)), abs_of_nonneg hp0]
    exact mul_le_of_le_one_right (by positivity) hp1
  · rw [abs_zero]; positivity

private lemma eval_div_eq_tsum (P : ℝ[X]) (d w : ℝ) :
    P.eval w / d = ∑' k : ℕ, (P.coeff k / d) * w ^ k := by
  rw [eval_eq_sum_range, Finset.sum_div, tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · exact Finset.sum_congr rfl fun k _ ↦ by ring
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div, zero_mul]

private lemma tendsto_range_sum_zero (K : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ k, Tendsto (fun m ↦ f m k) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range K, f m k) atTop (𝓝 0) := by
  induction K with
  | zero => simp
  | succ K ih => simp_rw [Finset.sum_range_succ]; simpa using ih.add (hf K)

private lemma tendstoUniformlyOn_tsum_dominated
    (c : ℕ → ℕ → ℝ) (a M : ℕ → ℝ)
    (hc_le : ∀ m k, |c m k| ≤ M k) (ha_le : ∀ k, |a k| ≤ M k)
    (hc_lim : ∀ k, Tendsto (fun m ↦ c m k) atTop (𝓝 (a k)))
    (hM_sum : ∀ B : ℝ, 0 ≤ B → Summable (fun k ↦ M k * B ^ k)) (R : ℝ) :
    TendstoUniformlyOn (fun m w ↦ ∑' k : ℕ, c m k * w ^ k)
      (fun w ↦ ∑' k : ℕ, a k * w ^ k) atTop (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let B : ℝ := |R|
  have hsum2 : Summable (fun k : ℕ ↦ 2 * (M k * B ^ k)) := (hM_sum B (abs_nonneg R)).mul_left 2
  have htail : Tendsto (fun K : ℕ ↦ ∑' k : ℕ, 2 * (M (k + K) * B ^ (k + K))) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ∑' k : ℕ, 2 * (M k * B ^ k))).sub
      hsum2.hasSum.tendsto_sum_nat
    rw [sub_self] at h1
    exact h1.congr fun K ↦ by linarith [hsum2.sum_add_tsum_nat_add K]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)
  specialize hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ by
    have : 0 ≤ M (k + K) := (abs_nonneg _).trans (ha_le (k + K)); positivity)] at hK
  have hfin_lim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range K, |c m k - a k| * B ^ k)
      atTop (𝓝 0) :=
    tendsto_range_sum_zero K _ fun k ↦ by
      simpa using (((hc_lim k).sub_const (a k)).abs).mul_const (B ^ k)
  filter_upwards [Metric.tendsto_nhds.mp hfin_lim (ε / 2) (half_pos hε)] with m hm w hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)] at hm
  have hwB : |w| ≤ B := abs_le.mpr
    ⟨(neg_le_neg (le_abs_self R)).trans hw.1, hw.2.trans (le_abs_self R)⟩
  have hsum_cm : Summable (fun k : ℕ ↦ c m k * w ^ k) :=
    Summable.of_norm_bounded (hM_sum B (abs_nonneg R)) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (hc_le m k) (pow_le_pow_left₀ (abs_nonneg w) hwB k)
        (pow_nonneg (abs_nonneg w) k) ((abs_nonneg _).trans (hc_le m k))
  have hsum_a : Summable (fun k : ℕ ↦ a k * w ^ k) :=
    Summable.of_norm_bounded (hM_sum B (abs_nonneg R)) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (ha_le k) (pow_le_pow_left₀ (abs_nonneg w) hwB k)
        (pow_nonneg (abs_nonneg w) k) ((abs_nonneg _).trans (ha_le k))
  rw [Real.dist_eq, ← hsum_a.sum_add_tsum_nat_add K, ← hsum_cm.sum_add_tsum_nat_add K,
    add_sub_add_comm, ← Finset.sum_sub_distrib,
    ← ((summable_nat_add_iff K).mpr hsum_a).tsum_sub ((summable_nat_add_iff K).mpr hsum_cm)]
  have hbound_fin : |∑ k ∈ Finset.range K, (a k * w ^ k - c m k * w ^ k)| ≤
      ∑ k ∈ Finset.range K, |c m k - a k| * B ^ k :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
      rw [← sub_mul, abs_mul, abs_sub_comm, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hwB k) (abs_nonneg _)
  have hsum_tail_bound : Summable (fun k : ℕ ↦ 2 * (M (k + K) * B ^ (k + K))) :=
    (summable_nat_add_iff K).mpr hsum2
  have hterm_le : ∀ k : ℕ, ‖a (k + K) * w ^ (k + K) - c m (k + K) * w ^ (k + K)‖ ≤
      2 * (M (k + K) * B ^ (k + K)) := fun k ↦ by
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 : |a (k + K) - c m (k + K)| ≤ 2 * M (k + K) := by
      linarith [abs_sub (a (k + K)) (c m (k + K)), ha_le (k + K), hc_le m (k + K)]
    have h2 : |w| ^ (k + K) ≤ B ^ (k + K) := pow_le_pow_left₀ (abs_nonneg w) hwB _
    nlinarith [abs_nonneg (a (k + K) - c m (k + K)), pow_nonneg (abs_nonneg w) (k + K)]
  have hdiff_sum : Summable (fun k : ℕ ↦ a (k + K) * w ^ (k + K) - c m (k + K) * w ^ (k + K)) :=
    Summable.of_norm_bounded hsum_tail_bound hterm_le
  have hbound_tail : |∑' k : ℕ, (a (k + K) * w ^ (k + K) - c m (k + K) * w ^ (k + K))| ≤
      ∑' k : ℕ, 2 * (M (k + K) * B ^ (k + K)) := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hdiff_sum.norm).trans
      (Summable.tsum_le_tsum hterm_le hdiff_sum.norm hsum_tail_bound)
  linarith [abs_add_le (∑ k ∈ Finset.range K, (a k * w ^ k - c m k * w ^ k))
    (∑' k : ℕ, (a (k + K) * w ^ (k + K) - c m (k + K) * w ^ (k + K)))]

private lemma summable_inv_factorial_bound (B : ℝ) :
    Summable (fun k : ℕ ↦ (1 / (k.factorial : ℝ)) * B ^ k) := by
  simpa [div_eq_inv_mul, mul_comm] using Real.summable_pow_div_factorial B

/-- Locally uniform convergence of `Q_m(w) / (2m + 1)‼` to `evenSinc w` on `[-R, R]`. -/
theorem tendstoUniformlyOn_padeCotDen_div (R : ℝ) :
    TendstoUniformlyOn (fun m : ℕ ↦ fun w : ℝ ↦ (padeCotDen m).eval w / ((2 * m + 1)‼ : ℝ))
      evenSinc atTop (Set.Icc (-R) R) := by
  have h := tendstoUniformlyOn_tsum_dominated
    (c := fun m k ↦ (padeCotDen m).coeff k / ((2 * m + 1)‼ : ℝ))
    (a := fun k ↦ (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ))
    (M := fun k ↦ 1 / ((2 * k + 1).factorial : ℝ))
    abs_padeCotDen_coeff_div_le
    (fun k ↦ by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * k + 1).factorial : ℝ))])
    tendsto_padeCotDen_coeff_div
    (fun B hB ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity)
          (Nat.cast_le.mpr (Nat.factorial_le (by omega : k ≤ 2 * k + 1))))
        (pow_nonneg hB k))
      (summable_inv_factorial_bound B)) R
  refine (h.congr (Eventually.of_forall fun m w _ ↦ (eval_div_eq_tsum _ _ _).symm)).congr_right
    fun w _ ↦ ?_
  simp_rw [evenSinc_def, div_mul_eq_mul_div]

/-- Locally uniform convergence of `Q_m'(w) / (2m + 1)‼` to `evenSincDeriv w` on `[-R, R]`. -/
theorem tendstoUniformlyOn_derivative_padeCotDen_div (R : ℝ) :
    TendstoUniformlyOn
      (fun m : ℕ ↦ fun w : ℝ ↦ (padeCotDen m).derivative.eval w / ((2 * m + 1)‼ : ℝ))
      evenSincDeriv atTop (Set.Icc (-R) R) := by
  have hc_le : ∀ m k : ℕ,
      |(padeCotDen m).derivative.coeff k / ((2 * m + 1)‼ : ℝ)| ≤
        ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) := fun m k ↦ by
    have h1 := mul_le_mul_of_nonneg_left (abs_padeCotDen_coeff_div_le m (k + 1))
      (Nat.cast_nonneg (k + 1))
    have h2 : |(padeCotDen m).derivative.coeff k / ((2 * m + 1)‼ : ℝ)| =
        ((k + 1 : ℕ) : ℝ) * |(padeCotDen m).coeff (k + 1) / ((2 * m + 1)‼ : ℝ)| := by
      rw [coeff_derivative, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
        mul_comm _ ((k + 1 : ℕ) : ℝ), mul_div_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h3 : ((k + 1 : ℕ) : ℝ) * (1 / ((2 * (k + 1) + 1).factorial : ℝ)) =
        ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) := by
      change ((k + 1 : ℕ) : ℝ) * (1 / ((2 * k + 3).factorial : ℝ)) = _; ring
    linarith
  have ha_le : ∀ k : ℕ,
      |(-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ)| ≤
        ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) := fun k ↦ by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * k + 3).factorial : ℝ))]
  have hc_lim : ∀ k : ℕ,
      Tendsto (fun m : ℕ ↦ (padeCotDen m).derivative.coeff k / ((2 * m + 1)‼ : ℝ))
        atTop (𝓝 ((-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ))) :=
    fun k ↦ by
      have h1 := (tendsto_padeCotDen_coeff_div (k + 1)).mul_const ((k + 1 : ℕ) : ℝ)
      have htarget : ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) := by
        change ((-1 : ℝ) ^ (k + 1) / ((2 * k + 3).factorial : ℝ)) * ((k + 1 : ℕ) : ℝ) = _; ring
      rw [htarget] at h1
      exact h1.congr fun m ↦ by rw [coeff_derivative]; push_cast; ring
  have hM_le : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) ≤
      1 / (k.factorial : ℝ) := fun k ↦ by
    have hcast : ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ≤ ((2 * k + 3).factorial : ℝ) := by
      exact_mod_cast (Nat.factorial_succ k ▸ Nat.factorial_le (by omega : k + 1 ≤ 2 * k + 3))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h := tendstoUniformlyOn_tsum_dominated
    (c := fun m k ↦ (padeCotDen m).derivative.coeff k / ((2 * m + 1)‼ : ℝ))
    (a := fun k ↦ (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ))
    (M := fun k ↦ ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ))
    hc_le ha_le hc_lim
    (fun B hB ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_right (hM_le k) (pow_nonneg hB k))
      (summable_inv_factorial_bound B)) R
  refine (h.congr (Eventually.of_forall fun m w _ ↦ (eval_div_eq_tsum _ _ _).symm)).congr_right
    fun w _ ↦ ?_
  simp_rw [evenSincDeriv_def, div_mul_eq_mul_div]

/-- Locally uniform convergence of `P_m(z^2) / (2m + 1)‼` to `Real.cos z` on `[-R, R]`. -/
theorem tendstoUniformlyOn_padeCotNum_eval_sq_div (R : ℝ) :
    TendstoUniformlyOn
      (fun m : ℕ ↦ fun z : ℝ ↦ (padeCotNum m).eval (z ^ 2) / ((2 * m + 1)‼ : ℝ))
      Real.cos atTop (Set.Icc (-R) R) := by
  have hw := tendstoUniformlyOn_tsum_dominated
    (c := fun m k ↦ (padeCotNum m).coeff k / ((2 * m + 1)‼ : ℝ))
    (a := fun k ↦ (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ))
    (M := fun k ↦ 1 / ((2 * k).factorial : ℝ))
    abs_padeCotNum_coeff_div_le
    (fun k ↦ by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * k).factorial : ℝ))])
    tendsto_padeCotNum_coeff_div
    (fun B hB ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity)
          (Nat.cast_le.mpr (Nat.factorial_le (by omega : k ≤ 2 * k))))
        (pow_nonneg hB k))
      (summable_inv_factorial_bound B)) (R ^ 2)
  have hw' : TendstoUniformlyOn
      (fun m : ℕ ↦ fun w : ℝ ↦ (padeCotNum m).eval w / ((2 * m + 1)‼ : ℝ))
      (fun w : ℝ ↦ ∑' k : ℕ, ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * w ^ k)
      atTop (Set.Icc (-(R ^ 2)) (R ^ 2)) :=
    hw.congr (Eventually.of_forall fun m w _ ↦ (eval_div_eq_tsum _ _ _).symm)
  have hsub : Set.Icc (-R) R ⊆ (fun z : ℝ ↦ z ^ 2) ⁻¹' Set.Icc (-(R ^ 2)) (R ^ 2) := fun z hz ↦ by
    change z ^ 2 ∈ Set.Icc (-(R ^ 2)) (R ^ 2)
    exact ⟨by nlinarith [sq_nonneg z, sq_nonneg R], by nlinarith [hz.1, hz.2]⟩
  refine ((hw'.comp (fun z : ℝ ↦ z ^ 2)).mono hsub).congr_right fun z _ ↦ ?_
  rw [Function.comp_apply, Real.cos_eq_tsum]
  exact tsum_congr fun k ↦ by rw [← pow_mul]; ring

/-- Everywhere differentiability of `Polynomial.evenSinc` with derivative
`Polynomial.evenSincDeriv`. -/
theorem hasDerivAt_evenSinc (w : ℝ) : HasDerivAt evenSinc (evenSincDeriv w) w := by
  let R : ℝ := |w| + 1
  have hw_mem : w ∈ Set.Ioo (-R) R := ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩
  have hsub : Set.Ioo (-R) R ⊆ Set.Icc (-R) R := Set.Ioo_subset_Icc_self
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    ((tendstoUniformlyOn_derivative_padeCotDen_div R).mono hsub)
    (Eventually.of_forall fun m y _ ↦ ((padeCotDen m).hasDerivAt y).div_const _)
    (fun y hy ↦ (tendstoUniformlyOn_padeCotDen_div R).tendsto_at (hsub hy)) hw_mem

/-- Continuity of `Polynomial.evenSinc` on `ℝ`. -/
@[fun_prop]
theorem continuous_evenSinc : Continuous evenSinc :=
  continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_evenSinc w).continuousAt

/-- Differential identity `evenSinc (z ^ 2) + 2 * z ^ 2 * evenSincDeriv (z ^ 2) = cos z`. -/
theorem evenSinc_sq_add_two_mul_sq_mul_evenSincDeriv (z : ℝ) :
    evenSinc (z ^ 2) + 2 * z ^ 2 * evenSincDeriv (z ^ 2) = Real.cos z := by
  have h_eq : (fun t : ℝ ↦ t * evenSinc (t ^ 2)) = Real.sin := by
    ext t; by_cases ht : t = 0; · simp [ht]
    rw [evenSinc_sq, Real.sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * evenSinc (t ^ 2)) (Real.cos z) z :=
    h_eq ▸ Real.hasDerivAt_sin z
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
    convert (hasDerivAt_id' z).fun_pow 2 using 1; ring
  have hd_comp : HasDerivAt (fun t : ℝ ↦ evenSinc (t ^ 2))
      (evenSincDeriv (z ^ 2) * (2 * z)) z := by
    convert (hasDerivAt_evenSinc (z ^ 2)).comp z hsq using 1; rfl
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * evenSinc (t ^ 2))
      (1 * evenSinc (z ^ 2) + z * (evenSincDeriv (z ^ 2) * (2 * z))) z :=
    (hasDerivAt_id' z).fun_mul hd_comp
  linarith [hd2.unique hd1]

/-- Zeros of `Polynomial.evenSinc` at $w_j = ((j + 1)\pi)^2$ for every $j \in \mathbb{N}$. -/
theorem evenSinc_mul_pi_sq (j : ℕ) :
    evenSinc (((j + 1 : ℝ) * Real.pi) ^ 2) = 0 := by
  have hz : ((j + 1 : ℝ) * Real.pi) ≠ 0 := mul_ne_zero (by positivity) Real.pi_ne_zero
  rw [evenSinc_sq, Real.sinc_of_ne_zero hz,
    show ((j + 1 : ℝ) * Real.pi) = ((j + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, zero_div]

/-- Exact value of `Polynomial.evenSincDeriv` at $w_j = ((j + 1)\pi)^2$:
`evenSincDeriv (((j + 1) * π)^2) = (-1)^(j + 1) / (2 * ((j + 1) * π)^2)`. -/
theorem evenSincDeriv_mul_pi_sq (j : ℕ) :
    evenSincDeriv (((j + 1 : ℝ) * Real.pi) ^ 2) =
      (-1 : ℝ) ^ (j + 1) / (2 * ((j + 1 : ℝ) * Real.pi) ^ 2) := by
  have hid := evenSinc_sq_add_two_mul_sq_mul_evenSincDeriv ((j + 1 : ℝ) * Real.pi)
  rw [evenSinc_mul_pi_sq, zero_add,
    show ((j + 1 : ℝ) * Real.pi) = ((j + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_nat_mul_pi,
    show (((j + 1 : ℕ) : ℝ) * Real.pi) = (j + 1 : ℝ) * Real.pi by push_cast; ring] at hid
  have hden : 2 * ((j + 1 : ℝ) * Real.pi) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (mul_ne_zero (by positivity) Real.pi_ne_zero))
  exact eq_div_of_mul_eq hden (by linarith)

/-- Nonvanishing of `Polynomial.evenSincDeriv` at $w_j = ((j + 1)\pi)^2$ (simplicity of the
zeros of `Polynomial.evenSinc`). -/
theorem evenSincDeriv_mul_pi_sq_ne_zero (j : ℕ) :
    evenSincDeriv (((j + 1 : ℝ) * Real.pi) ^ 2) ≠ 0 := by
  rw [evenSincDeriv_mul_pi_sq]
  exact div_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 (mul_ne_zero (by positivity) Real.pi_ne_zero)))

end Polynomial
