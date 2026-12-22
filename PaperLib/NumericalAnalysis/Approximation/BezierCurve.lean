module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Polynomial and Rational Bézier Curves

Develops canonical polynomial and rational Bézier curve evaluation on $[0, 1]$ in arbitrary normed
real vector spaces on top of `bernsteinPolynomial`, together with partition-of-unity, endpoint
interpolation, convex-hull norm bounds, exact derivative formulas, the Farouki--Rajan Bernstein
product and degree-elevation identities, and a weighted vector ratio inequality.

## Main declarations

* `NumericalAnalysis.bezierBasis`, `NumericalAnalysis.bezierBasis_def`,
  `NumericalAnalysis.bezierBasis_apply`, `NumericalAnalysis.bezierBasis_nonneg`,
  `NumericalAnalysis.sum_bezierBasis`, `NumericalAnalysis.sum_mul_bezierBasis`,
  `NumericalAnalysis.sum_mul_sub_one_bezierBasis`, `NumericalAnalysis.hasDerivAt_bezierBasis`,
  `NumericalAnalysis.bezierBasis_mul_bezierBasis`, `NumericalAnalysis.bezierBasis_degreeElevate`:
  Bernstein basis functions on $\mathbb{R}$ and their algebraic and differential identities.
* `NumericalAnalysis.bezierEval`, `NumericalAnalysis.bezierEval_def`,
  `NumericalAnalysis.bezierEval_apply`, `NumericalAnalysis.bezierEval_const`,
  `NumericalAnalysis.bezierEval_zero`, `NumericalAnalysis.bezierEval_one`,
  `NumericalAnalysis.norm_bezierEval_le`, `NumericalAnalysis.hasDerivAt_bezierEval`,
  `NumericalAnalysis.deriv_bezierEval`: polynomial Bézier curves and derivatives.
* `NumericalAnalysis.rationalBezierDenom`, `NumericalAnalysis.rationalBezierNumer`,
  `NumericalAnalysis.rationalBezierEval`, `NumericalAnalysis.rationalBezierDenom_pos`,
  `NumericalAnalysis.rationalBezierEval_const`, `NumericalAnalysis.rationalBezierEval_zero`,
  `NumericalAnalysis.rationalBezierEval_one`, `NumericalAnalysis.norm_rationalBezierEval_le`,
  `NumericalAnalysis.hasDerivAt_rationalBezierEval`, `NumericalAnalysis.deriv_rationalBezierEval`:
  rational Bézier curves with positive weights and quotient-rule derivatives.
* `NumericalAnalysis.degreeElevateStep`, `NumericalAnalysis.degreeElevate`,
  `NumericalAnalysis.degreeElevate_zero`, `NumericalAnalysis.degreeElevate_one`,
  `NumericalAnalysis.degreeElevate_add`, `NumericalAnalysis.degreeElevate_pos`,
  `NumericalAnalysis.bezierEval_degreeElevate`,
  `NumericalAnalysis.rationalBezierEval_degreeElevate`: degree elevation for polynomial and
  rational Bézier curves.
* `NumericalAnalysis.norm_sum_smul_div_sum_le_max`: weighted vector ratio bound.

## References

* Mao Shi, *Counterexamples to a Conjecture on First Derivative Bounds of Rational Bézier
  Curves*, arXiv:2510.17300 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### Bernstein Basis Identities -/

/-- The `i`-th Bernstein basis polynomial of degree `n` evaluated at `t : ℝ`. -/
noncomputable def bezierBasis (n i : ℕ) (t : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n i).eval t

theorem bezierBasis_def (n i : ℕ) :
    bezierBasis n i = fun t ↦ (bernsteinPolynomial ℝ n i).eval t := by
  unfold bezierBasis; rfl

@[simp]
theorem bezierBasis_apply (n i : ℕ) (t : ℝ) :
    bezierBasis n i t = (n.choose i : ℝ) * t ^ i * (1 - t) ^ (n - i) := by
  unfold bezierBasis
  simp [bernsteinPolynomial]

theorem bezierBasis_eq_zero_of_lt {n i : ℕ} (h : n < i) (t : ℝ) :
    bezierBasis n i t = 0 := by
  simp [bezierBasis_apply, Nat.choose_eq_zero_of_lt h]

theorem bezierBasis_nonneg {n i : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bezierBasis n i t := by
  rw [bezierBasis_apply]
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  positivity

/-- Partition of unity for the Bernstein basis polynomials on `ℝ`. -/
theorem sum_bezierBasis (n : ℕ) (t : ℝ) :
    (∑ i : Fin (n + 1), bezierBasis n i t) = 1 := by
  have h := congr_arg (Polynomial.evalRingHom t) (bernsteinPolynomial.sum ℝ n)
  rw [map_sum, map_one] at h
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ bezierBasis n x t)]
  simpa [bezierBasis, Polynomial.coe_evalRingHom] using h

/-- First-moment identity `∑ i, i * B^n_i(t) = n * t`. -/
theorem sum_mul_bezierBasis (n : ℕ) (t : ℝ) :
    (∑ i : Fin (n + 1), (i : ℝ) * bezierBasis n i t) = (n : ℝ) * t := by
  have h := congr_arg (Polynomial.evalRingHom t) (bernsteinPolynomial.sum_smul ℝ n)
  rw [map_sum] at h
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (x : ℝ) * bezierBasis n x t)]
  simpa [bezierBasis, Polynomial.coe_evalRingHom] using h

/-- Falling-factorial second-moment identity `∑ i, i * (i - 1) * B^n_i(t) = n * (n - 1) * t^2`. -/
theorem sum_mul_sub_one_bezierBasis (n : ℕ) (t : ℝ) :
    (∑ i : Fin (n + 1), (i : ℝ) * ((i : ℝ) - 1) * bezierBasis n i t) =
      (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 := by
  have h := congr_arg (Polynomial.evalRingHom t) (bernsteinPolynomial.sum_mul_smul ℝ n)
  rw [map_sum] at h
  have h' : (∑ x ∈ Finset.range (n + 1), (x : ℝ) * ((x - 1 : ℕ) : ℝ) * bezierBasis n x t) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * t ^ 2 := by
    simpa [bezierBasis, Polynomial.coe_evalRingHom, mul_assoc] using h
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (x : ℝ) * ((x : ℝ) - 1) * bezierBasis n x t)]
  have hterm : ∀ x ∈ Finset.range (n + 1),
      (x : ℝ) * ((x : ℝ) - 1) * bezierBasis n x t =
        (x : ℝ) * ((x - 1 : ℕ) : ℝ) * bezierBasis n x t := by
    intro x _
    cases x with
    | zero => simp
    | succ k => simp
  rw [Finset.sum_congr rfl hterm, h']
  cases n with
  | zero => simp
  | succ m => simp

/-- Exact derivative formula for a Bernstein basis polynomial. -/
theorem hasDerivAt_bezierBasis (n i : ℕ) (t : ℝ) :
    HasDerivAt (bezierBasis n i)
      ((n : ℝ) * ((if 0 < i then bezierBasis (n - 1) (i - 1) t else 0) -
        bezierBasis (n - 1) i t)) t := by
  have hfn : bezierBasis n i = fun x ↦ (n.choose i : ℝ) * (x ^ i * (1 - x) ^ (n - i)) := by
    ext x; simp [bezierBasis_apply, mul_assoc]
  rw [hfn]
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ i) ((i : ℝ) * t ^ (i - 1)) t := by
    simpa using hasDerivAt_pow i t
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (n - i))
      (((n - i : ℕ) : ℝ) * (1 - t) ^ (n - i - 1) * (-1)) t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    convert hsub.pow (n - i) using 1
  have hmul := (hd1.mul hd2).const_mul (n.choose i : ℝ)
  convert hmul using 1
  cases i with
  | zero =>
    cases n with
    | zero => simp [bezierBasis_apply]
    | succ m =>
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_add, pow_zero, Nat.sub_zero,
        Nat.add_sub_cancel_right, lt_self_iff_false, ↓reduceIte, zero_sub, mul_neg, one_mul,
        bezierBasis_apply]
      ring
  | succ k =>
    rcases lt_or_ge n (k + 1) with hlt | hle
    · have hc0 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt hlt
      cases n with
      | zero => simp [hc0, bezierBasis_apply]
      | succ m =>
        have hc1 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hc2 : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc0, hc1, hc2, bezierBasis_apply]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hsub1 : k + 1 + m - (k + 1) = m := by omega
      have hsub2 : k + 1 + m - 1 = k + m := by omega
      have hsub3 : k + m - k = m := by omega
      have hsub4 : k + m - (k + 1) = m - 1 := by omega
      have hcA : ((k + 1 + m).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((k + 1 + m : ℕ) : ℝ) * ((k + m).choose k : ℝ) := by
        have hnat : (k + 1 + m).choose (k + 1) * (k + 1) = (k + 1 + m) * (k + m).choose k := by
          have h1 := Nat.add_one_mul_choose_eq (k + m) k
          have h2 : k + m + 1 = k + 1 + m := by omega
          rw [h2] at h1
          linarith
        exact_mod_cast hnat
      have hcB : ((k + 1 + m).choose (k + 1) : ℝ) * ((m : ℕ) : ℝ) =
          ((k + 1 + m : ℕ) : ℝ) * ((k + m).choose (k + 1) : ℝ) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hnat : (k + 1 + (m' + 1)).choose (k + 1) * (m' + 1) =
              (k + 1 + (m' + 1)) * (k + (m' + 1)).choose (k + 1) := by
            have h1 := Nat.choose_succ_right_eq (k + 1 + (m' + 1)) (k + 1)
            have h2 := Nat.add_one_mul_choose_eq (k + (m' + 1)) (k + 1)
            have hs1 : k + 1 + (m' + 1) - (k + 1) = m' + 1 := by omega
            have hs2 : k + (m' + 1) + 1 = k + 1 + (m' + 1) := by omega
            rw [hs1] at h1
            rw [hs2] at h2
            exact h1.symm.trans h2.symm
          exact_mod_cast hnat
      simp only [Nat.add_sub_cancel, hsub1, hsub2, hsub3, hsub4, Nat.zero_lt_succ, ↓reduceIte,
        bezierBasis_apply]
      cases m with
      | zero =>
        simp [Nat.choose_self]
      | succ m' =>
        calc
          ((k + 1 + (m' + 1) : ℕ) : ℝ) *
              (((k + (m' + 1)).choose k : ℝ) * t ^ k * (1 - t) ^ (m' + 1) -
                ((k + (m' + 1)).choose (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ m')
            = (((k + 1 + (m' + 1) : ℕ) : ℝ) * ((k + (m' + 1)).choose k : ℝ)) *
                t ^ k * (1 - t) ^ (m' + 1) -
              (((k + 1 + (m' + 1) : ℕ) : ℝ) * ((k + (m' + 1)).choose (k + 1) : ℝ)) *
                t ^ (k + 1) * (1 - t) ^ m' := by ring
          _ = (((k + 1 + (m' + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                t ^ k * (1 - t) ^ (m' + 1) -
              (((k + 1 + (m' + 1)).choose (k + 1) : ℝ) * ((m' + 1 : ℕ) : ℝ)) *
                t ^ (k + 1) * (1 - t) ^ m' := by rw [← hcA, ← hcB]
          _ = ((k + 1 + (m' + 1)).choose (k + 1) : ℝ) *
                (((k + 1 : ℕ) : ℝ) * t ^ k * (1 - t) ^ (m' + 1) +
                  t ^ (k + 1) * (((m' + 1 : ℕ) : ℝ) * (1 - t) ^ m' * (-1))) := by ring

/-- Farouki--Rajan product identity for two Bernstein basis polynomials. -/
theorem bezierBasis_mul_bezierBasis (m n i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) (t : ℝ) :
    bezierBasis m i t * bezierBasis n j t =
      ((m.choose i * n.choose j : ℝ) / ((m + n).choose (i + j) : ℝ)) *
        bezierBasis (m + n) (i + j) t := by
  have hij : i + j ≤ m + n := Nat.add_le_add hi hj
  have hpos : (0 : ℝ) < ((m + n).choose (i + j) : ℝ) := by
    exact_mod_cast Nat.choose_pos hij
  have hsub : m - i + (n - j) = m + n - (i + j) := by omega
  simp only [bezierBasis_apply]
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  calc
    (m.choose i : ℝ) * t ^ i * (1 - t) ^ (m - i) *
        ((n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)) * ((m + n).choose (i + j) : ℝ)
      = (m.choose i : ℝ) * (n.choose j : ℝ) *
          (((m + n).choose (i + j) : ℝ) * (t ^ i * t ^ j) *
            ((1 - t) ^ (m - i) * (1 - t) ^ (n - j))) := by
        ring
    _ = (m.choose i : ℝ) * (n.choose j : ℝ) *
          (((m + n).choose (i + j) : ℝ) * t ^ (i + j) * (1 - t) ^ (m + n - (i + j))) := by
        rw [← pow_add, ← pow_add, hsub]

/-- Farouki--Rajan degree-elevation expansion of a degree-`m` Bernstein basis polynomial
in the degree-`(m + e)` Bernstein basis. -/
theorem bezierBasis_degreeElevate (m e j : ℕ) (hj : j ≤ m) (t : ℝ) :
    bezierBasis m j t =
      ∑ i ∈ Finset.Icc j (j + e),
        ((m.choose j * e.choose (i - j) : ℝ) / ((m + e).choose i : ℝ)) *
          bezierBasis (m + e) i t := by
  calc
    bezierBasis m j t = bezierBasis m j t * ∑ k : Fin (e + 1), bezierBasis e k t := by
      rw [sum_bezierBasis, mul_one]
    _ = ∑ k : Fin (e + 1), bezierBasis m j t * bezierBasis e k t := by
      rw [Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (e + 1), bezierBasis m j t * bezierBasis e k t := by
      rw [← Finset.sum_range fun k ↦ bezierBasis m j t * bezierBasis e k t]
    _ = ∑ i ∈ Finset.Icc j (j + e), bezierBasis m j t * bezierBasis e (i - j) t := by
      refine Finset.sum_nbij' (fun k ↦ j + k) (fun i ↦ i - j) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_right j k, Nat.add_le_add_left hk j⟩
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
        rw [Finset.mem_range, Nat.lt_succ_iff]
        omega
      · intro k _; simp
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨h1, _⟩
        exact Nat.add_sub_of_le h1
      · intro _ _; simp
    _ = ∑ i ∈ Finset.Icc j (j + e),
          ((m.choose j * e.choose (i - j) : ℝ) / ((m + e).choose i : ℝ)) *
            bezierBasis (m + e) i t := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
      have hik : i - j ≤ e := by omega
      have hji : j + (i - j) = i := Nat.add_sub_of_le h1
      rw [bezierBasis_mul_bezierBasis m e j (i - j) hj hik t, hji]

/-! ### Polynomial Bézier Curves -/

section PolynomialBezier

variable {E : Type*}

/-- Evaluation of a degree-`n` polynomial Bézier curve with control points `b` at `t : ℝ`. -/
noncomputable def bezierEval [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) (t : ℝ) : E :=
  ∑ i : Fin (n + 1), bezierBasis n i t • b i

theorem bezierEval_def [AddCommMonoid E] [Module ℝ E] (n : ℕ) (b : Fin (n + 1) → E) :
    bezierEval n b = fun t ↦ ∑ i : Fin (n + 1), bezierBasis n i t • b i := by
  unfold bezierEval; rfl

theorem bezierEval_apply [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) (t : ℝ) :
    bezierEval n b t = ∑ i : Fin (n + 1), bezierBasis n i t • b i := by
  unfold bezierEval; rfl

/-- Constant control points reproduce the constant curve. -/
theorem bezierEval_const [AddCommMonoid E] [Module ℝ E] (n : ℕ) (c : E) (t : ℝ) :
    bezierEval n (fun _ ↦ c) t = c := by
  rw [bezierEval_apply, ← Finset.sum_smul, sum_bezierBasis, one_smul]

/-- Endpoint interpolation at `t = 0`. -/
@[simp]
theorem bezierEval_zero [AddCommMonoid E] [Module ℝ E] (n : ℕ) (b : Fin (n + 1) → E) :
    bezierEval n b 0 = b 0 := by
  rw [bezierEval_apply, Fin.sum_univ_succ]
  simp [bezierBasis_apply]

/-- Endpoint interpolation at `t = 1`. -/
@[simp]
theorem bezierEval_one [AddCommMonoid E] [Module ℝ E] (n : ℕ) (b : Fin (n + 1) → E) :
    bezierEval n b 1 = b (Fin.last n) := by
  rw [bezierEval_apply, Fin.sum_univ_castSucc]
  have hzero : ∀ i : Fin n, bezierBasis n i.castSucc 1 = 0 := by
    intro i
    rw [bezierBasis_apply, Fin.val_castSucc, sub_self, zero_pow (Nat.sub_ne_zero_of_lt i.isLt)]
    ring
  rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hzero i, zero_smul]), zero_add]
  simp [bezierBasis_apply]

/-- Convex-hull norm bound for a polynomial Bézier curve on `[0, 1]`. -/
theorem norm_bezierEval_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖bezierEval n b t‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖b i‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖b i‖)
  calc
    ‖bezierEval n b t‖ ≤ ∑ i : Fin (n + 1), ‖bezierBasis n i t • b i‖ :=
      norm_sum_le _ _
    _ = ∑ i : Fin (n + 1), bezierBasis n i t * ‖b i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (bezierBasis_nonneg ht0 ht1)]
    _ ≤ ∑ i : Fin (n + 1), bezierBasis n i t * M := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin (n + 1) ↦ ‖b j‖) (Finset.mem_univ i))
        (bezierBasis_nonneg ht0 ht1)
    _ = (∑ i : Fin (n + 1), bezierBasis n i t) * M := by rw [Finset.sum_mul]
    _ = M := by rw [sum_bezierBasis, one_mul]

/-- Differentiability of a polynomial Bézier curve on `ℝ`. -/
theorem hasDerivAt_bezierEval [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) (t : ℝ) :
    HasDerivAt (bezierEval n b)
      (∑ i : Fin (n + 1),
        ((n : ℝ) * ((if 0 < (i : ℕ) then bezierBasis (n - 1) (i - 1) t else 0) -
          bezierBasis (n - 1) i t)) • b i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin (n + 1)) _ ↦
    (hasDerivAt_bezierBasis n i t).smul_const (b i)
  convert h using 1
  ext y
  exact bezierEval_apply n b y

/-- Derivative formula for a polynomial Bézier curve. -/
theorem deriv_bezierEval [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) (t : ℝ) :
    deriv (bezierEval n b) t =
      ∑ i : Fin (n + 1),
        ((n : ℝ) * ((if 0 < (i : ℕ) then bezierBasis (n - 1) (i - 1) t else 0) -
          bezierBasis (n - 1) i t)) • b i :=
  (hasDerivAt_bezierEval n b t).deriv

end PolynomialBezier

/-! ### Rational Bézier Curves -/

section RationalBezier

variable {E : Type*}

/-- Denominator weight polynomial `ω(t) = ∑ i, w_i B^n_i(t)` of a rational Bézier curve. -/
noncomputable def rationalBezierDenom (n : ℕ) (w : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), w i * bezierBasis n i t

/-- Homogeneous numerator `p(t) = ∑ i, (w_i B^n_i(t)) • r_i` of a rational Bézier curve. -/
noncomputable def rationalBezierNumer [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) (t : ℝ) : E :=
  ∑ i : Fin (n + 1), (w i * bezierBasis n i t) • r i

/-- Evaluation `r(t) = ω(t)⁻¹ • p(t)` of a degree-`n` rational Bézier curve at `t : ℝ`. -/
noncomputable def rationalBezierEval [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) (t : ℝ) : E :=
  (rationalBezierDenom n w t)⁻¹ • rationalBezierNumer n w r t

theorem rationalBezierDenom_def (n : ℕ) (w : Fin (n + 1) → ℝ) :
    rationalBezierDenom n w = fun t ↦ ∑ i : Fin (n + 1), w i * bezierBasis n i t := by
  unfold rationalBezierDenom; rfl

theorem rationalBezierDenom_apply (n : ℕ) (w : Fin (n + 1) → ℝ) (t : ℝ) :
    rationalBezierDenom n w t = ∑ i : Fin (n + 1), w i * bezierBasis n i t := by
  unfold rationalBezierDenom; rfl

theorem rationalBezierNumer_def [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) :
    rationalBezierNumer n w r = fun t ↦ ∑ i : Fin (n + 1), (w i * bezierBasis n i t) • r i := by
  unfold rationalBezierNumer; rfl

theorem rationalBezierNumer_apply [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) (t : ℝ) :
    rationalBezierNumer n w r t = ∑ i : Fin (n + 1), (w i * bezierBasis n i t) • r i := by
  unfold rationalBezierNumer; rfl

theorem rationalBezierEval_def [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) :
    rationalBezierEval n w r =
      fun t ↦ (rationalBezierDenom n w t)⁻¹ • rationalBezierNumer n w r t := by
  unfold rationalBezierEval; rfl

theorem rationalBezierEval_apply [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) (t : ℝ) :
    rationalBezierEval n w r t =
      (rationalBezierDenom n w t)⁻¹ • rationalBezierNumer n w r t := by
  unfold rationalBezierEval; rfl

/-- Lower bound on `rationalBezierDenom` by the minimum weight on `[0, 1]`. -/
theorem inf_le_rationalBezierDenom (n : ℕ) (w : Fin (n + 1) → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Finset.univ.inf' Finset.univ_nonempty w ≤ rationalBezierDenom n w t := by
  set wmin := Finset.univ.inf' Finset.univ_nonempty w
  calc
    wmin = (∑ i : Fin (n + 1), bezierBasis n i t) * wmin := by
      rw [sum_bezierBasis, one_mul]
    _ = ∑ i : Fin (n + 1), wmin * bezierBasis n i t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ ≤ ∑ i : Fin (n + 1), w i * bezierBasis n i t := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Finset.inf'_le w (Finset.mem_univ i))
        (bezierBasis_nonneg ht0 ht1)

/-- Strict positivity of `rationalBezierDenom` on `[0, 1]` for positive weights. -/
theorem rationalBezierDenom_pos (n : ℕ) {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < rationalBezierDenom n w t := by
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty w :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  exact lt_of_lt_of_le hmin (inf_le_rationalBezierDenom n w ht0 ht1)

/-- Constant control points with nonzero denominator reproduce the constant curve. -/
theorem rationalBezierEval_const [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) {w : Fin (n + 1) → ℝ} {t : ℝ} (hden : rationalBezierDenom n w t ≠ 0) (c : E) :
    rationalBezierEval n w (fun _ ↦ c) t = c := by
  rw [rationalBezierEval_apply, rationalBezierNumer_apply, ← Finset.sum_smul,
    ← rationalBezierDenom_apply, inv_smul_smul₀ hden]

/-- Endpoint interpolation at `t = 0` for positive weights. -/
@[simp]
theorem rationalBezierEval_zero [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) {w : Fin (n + 1) → ℝ} (hw : w 0 ≠ 0) (r : Fin (n + 1) → E) :
    rationalBezierEval n w r 0 = r 0 := by
  have hden : rationalBezierDenom n w 0 = w 0 := by
    rw [rationalBezierDenom_apply, Fin.sum_univ_succ]
    simp [bezierBasis_apply]
  have hnum : rationalBezierNumer n w r 0 = w 0 • r 0 := by
    rw [rationalBezierNumer_apply, Fin.sum_univ_succ]
    simp [bezierBasis_apply]
  rw [rationalBezierEval_apply, hden, hnum, inv_smul_smul₀ hw]

/-- Endpoint interpolation at `t = 1` for positive weights. -/
@[simp]
theorem rationalBezierEval_one [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) {w : Fin (n + 1) → ℝ} (hw : w (Fin.last n) ≠ 0) (r : Fin (n + 1) → E) :
    rationalBezierEval n w r 1 = r (Fin.last n) := by
  have hzero : ∀ i : Fin n, bezierBasis n i.castSucc 1 = 0 := by
    intro i
    rw [bezierBasis_apply, Fin.val_castSucc, sub_self, zero_pow (Nat.sub_ne_zero_of_lt i.isLt)]
    ring
  have hden : rationalBezierDenom n w 1 = w (Fin.last n) := by
    rw [rationalBezierDenom_apply, Fin.sum_univ_castSucc]
    rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hzero i, mul_zero]), zero_add]
    simp [bezierBasis_apply]
  have hnum : rationalBezierNumer n w r 1 = w (Fin.last n) • r (Fin.last n) := by
    rw [rationalBezierNumer_apply, Fin.sum_univ_castSucc]
    rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hzero i, mul_zero, zero_smul]), zero_add]
    simp [bezierBasis_apply]
  rw [rationalBezierEval_apply, hden, hnum, inv_smul_smul₀ hw]

/-- Convex-hull norm bound for a rational Bézier curve on `[0, 1]`. -/
theorem norm_rationalBezierEval_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (r : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖rationalBezierEval n w r t‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖r i‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖r i‖)
  have hden : 0 < rationalBezierDenom n w t := rationalBezierDenom_pos n hw ht0 ht1
  have hnum : ‖rationalBezierNumer n w r t‖ ≤ rationalBezierDenom n w t * M := by
    calc
      ‖rationalBezierNumer n w r t‖ ≤ ∑ i : Fin (n + 1), ‖(w i * bezierBasis n i t) • r i‖ :=
        norm_sum_le _ _
      _ = ∑ i : Fin (n + 1), w i * bezierBasis n i t * ‖r i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnonneg : 0 ≤ w i * bezierBasis n i t :=
          mul_nonneg (hw i).le (bezierBasis_nonneg ht0 ht1)
        rw [norm_smul, Real.norm_of_nonneg hnonneg]
      _ ≤ ∑ i : Fin (n + 1), w i * bezierBasis n i t * M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hnonneg : 0 ≤ w i * bezierBasis n i t :=
          mul_nonneg (hw i).le (bezierBasis_nonneg ht0 ht1)
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j : Fin (n + 1) ↦ ‖r j‖) (Finset.mem_univ i)) hnonneg
      _ = rationalBezierDenom n w t * M := by
        rw [← Finset.sum_mul, rationalBezierDenom_apply]
  rw [rationalBezierEval_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
  calc
    (rationalBezierDenom n w t)⁻¹ * ‖rationalBezierNumer n w r t‖
      ≤ (rationalBezierDenom n w t)⁻¹ * (rationalBezierDenom n w t * M) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hden.le)
    _ = M := inv_mul_cancel_left₀ hden.ne' M

/-- Differentiability of `rationalBezierDenom` on `ℝ`. -/
theorem hasDerivAt_rationalBezierDenom (n : ℕ) (w : Fin (n + 1) → ℝ) (t : ℝ) :
    HasDerivAt (rationalBezierDenom n w)
      (∑ i : Fin (n + 1),
        w i * ((n : ℝ) * ((if 0 < (i : ℕ) then bezierBasis (n - 1) (i - 1) t else 0) -
          bezierBasis (n - 1) i t))) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin (n + 1)) _ ↦
    (hasDerivAt_bezierBasis n i t).const_mul (w i)
  convert h using 1
  ext y
  exact rationalBezierDenom_apply n w y

/-- Differentiability of `rationalBezierNumer` on `ℝ`. -/
theorem hasDerivAt_rationalBezierNumer [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) (t : ℝ) :
    HasDerivAt (rationalBezierNumer n w r)
      (∑ i : Fin (n + 1),
        (w i * ((n : ℝ) * ((if 0 < (i : ℕ) then bezierBasis (n - 1) (i - 1) t else 0) -
          bezierBasis (n - 1) i t))) • r i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin (n + 1)) _ ↦
    ((hasDerivAt_bezierBasis n i t).const_mul (w i)).smul_const (r i)
  convert h using 1
  ext y
  exact rationalBezierNumer_apply n w r y

/-- Quotient-rule differentiability of a rational Bézier curve whenever `ω(t) ≠ 0`. -/
theorem hasDerivAt_rationalBezierEval [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) {t : ℝ}
    (hden : rationalBezierDenom n w t ≠ 0) :
    HasDerivAt (rationalBezierEval n w r)
      ((rationalBezierDenom n w t ^ 2)⁻¹ •
        (rationalBezierDenom n w t • deriv (rationalBezierNumer n w r) t -
          deriv (rationalBezierDenom n w) t • rationalBezierNumer n w r t)) t := by
  have hd : HasDerivAt (rationalBezierDenom n w) (deriv (rationalBezierDenom n w) t) t := by
    rw [(hasDerivAt_rationalBezierDenom n w t).deriv]
    exact hasDerivAt_rationalBezierDenom n w t
  have hp : HasDerivAt (rationalBezierNumer n w r) (deriv (rationalBezierNumer n w r) t) t := by
    rw [(hasDerivAt_rationalBezierNumer n w r t).deriv]
    exact hasDerivAt_rationalBezierNumer n w r t
  have hinv := hd.inv hden
  have hsmul := hinv.smul hp
  rw [rationalBezierEval_def]
  convert hsmul using 1
  simp only [Pi.inv_apply]
  rw [smul_sub, sub_eq_add_neg]
  congr 1
  · rw [smul_smul]
    congr 1
    field_simp [hden]
  · rw [← neg_smul, smul_smul]
    congr 1
    ring

/-- Quotient-rule derivative formula for a rational Bézier curve whenever `ω(t) ≠ 0`. -/
theorem deriv_rationalBezierEval [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) {t : ℝ}
    (hden : rationalBezierDenom n w t ≠ 0) :
    deriv (rationalBezierEval n w r) t =
      (rationalBezierDenom n w t ^ 2)⁻¹ •
        (rationalBezierDenom n w t • deriv (rationalBezierNumer n w r) t -
          deriv (rationalBezierDenom n w) t • rationalBezierNumer n w r t) :=
  (hasDerivAt_rationalBezierEval n w r hden).deriv

end RationalBezier

/-! ### Degree Elevation -/

section DegreeElevation

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Single-step degree elevation from degree `n` to `n + 1`. -/
noncomputable def degreeElevateStep (n : ℕ) (b : Fin (n + 1) → E) (i : Fin (n + 2)) : E :=
  (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • if hi : 0 < (i : ℕ) then b ⟨i - 1, by omega⟩ else 0) +
    ((1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ)) • if hi : (i : ℕ) < n + 1 then b ⟨i, hi⟩ else 0)

/-- Multi-step degree elevation by `e` steps from degree `n` to `n + e`. -/
noncomputable def degreeElevate (n e : ℕ) (b : Fin (n + 1) → E) (i : Fin (n + e + 1)) : E :=
  (((n + e).choose i : ℝ))⁻¹ •
    ∑ j ∈ Finset.Icc ((i : ℕ) - e) (min n i),
      ((n.choose j * e.choose ((i : ℕ) - j) : ℝ)) •
        if hj : j < n + 1 then b ⟨j, hj⟩ else 0

theorem degreeElevateStep_def (n : ℕ) (b : Fin (n + 1) → E) :
    degreeElevateStep n b = fun i : Fin (n + 2) ↦
      (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) •
        if hi : 0 < (i : ℕ) then b ⟨(i : ℕ) - 1, by omega⟩ else 0) +
      ((1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ)) •
        if hi : (i : ℕ) < n + 1 then b ⟨(i : ℕ), hi⟩ else 0) := by
  unfold degreeElevateStep; rfl

theorem degreeElevate_def (n e : ℕ) (b : Fin (n + 1) → E) :
    degreeElevate n e b = fun i : Fin (n + e + 1) ↦
      (((n + e).choose i : ℝ))⁻¹ •
        ∑ j ∈ Finset.Icc ((i : ℕ) - e) (min n i),
          ((n.choose j * e.choose ((i : ℕ) - j) : ℝ)) •
            if hj : j < n + 1 then b ⟨j, hj⟩ else 0 := by
  unfold degreeElevate; rfl

/-- Zero-step degree elevation is the identity on control points. -/
@[simp]
theorem degreeElevate_zero (n : ℕ) (b : Fin (n + 1) → E) (i : Fin (n + 0 + 1)) :
    degreeElevate n 0 b i = b ⟨i, by omega⟩ := by
  have hicc : Finset.Icc ((i : ℕ) - 0) (min n i) = {(i : ℕ)} := by
    ext j
    simp only [Nat.sub_zero, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hpos : ((n + 0).choose i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : (i : ℕ) ≤ n + 0)).ne'
  simp only [degreeElevate, hicc, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right,
    Nat.cast_one, mul_one, add_zero, i.isLt, ↓reduceDIte]
  exact inv_smul_smul₀ hpos _

/-- One-step degree elevation agrees with `degreeElevateStep`. -/
theorem degreeElevate_one (n : ℕ) (b : Fin (n + 1) → E) (i : Fin (n + 1 + 1)) :
    degreeElevate n 1 b i = degreeElevateStep n b i := by
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hchoose : ((n + 1).choose i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : (i : ℕ) ≤ n + 1)).ne'
  rcases eq_or_ne (i : ℕ) 0 with h0 | h0
  · simp [degreeElevate, degreeElevateStep, h0]
  · rcases eq_or_ne (i : ℕ) (n + 1) with htop | htop
    · suffices b ⟨n, Nat.lt_succ_self n⟩ =
          (((n : ℝ) + 1) / ((n : ℝ) + 1)) • b ⟨n, Nat.lt_succ_self n⟩ by
        simpa [degreeElevate, degreeElevateStep, htop] using this
      rw [← Nat.cast_add_one, div_self hn1, one_smul]
    · have hicc : Finset.Icc ((i : ℕ) - 1) (min n i) = {(i : ℕ) - 1, (i : ℕ)} := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hne : (i : ℕ) - 1 ≠ (i : ℕ) := by omega
      have hchoose_eq : ((n + 1).choose (i : ℕ) : ℝ) =
          (n.choose ((i : ℕ) - 1) : ℝ) + (n.choose (i : ℕ) : ℝ) := by
        have hnat : (n + 1).choose (i : ℕ) = n.choose ((i : ℕ) - 1) + n.choose (i : ℕ) := by
          cases hival : (i : ℕ) with
          | zero => omega
          | succ k =>
            simpa [Nat.add_comm] using Nat.choose_succ_succ n k
        exact_mod_cast hnat
      have hc1 : ((n.choose ((i : ℕ) - 1) : ℝ)) / ((n + 1).choose (i : ℕ) : ℝ) =
          (i : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [div_eq_div_iff hchoose hn1]
        have hnat : n.choose ((i : ℕ) - 1) * (n + 1) = (i : ℕ) * (n + 1).choose (i : ℕ) := by
          cases hival : (i : ℕ) with
          | zero => omega
          | succ k =>
            rw [Nat.add_sub_cancel]
            have h1 := Nat.add_one_mul_choose_eq n k
            linarith
        exact_mod_cast hnat
      have hc2 : ((n.choose (i : ℕ) : ℝ)) / ((n + 1).choose (i : ℕ) : ℝ) =
          1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        have hsum : ((n.choose ((i : ℕ) - 1) : ℝ) + (n.choose (i : ℕ) : ℝ)) /
            ((n + 1).choose (i : ℕ) : ℝ) = 1 := by
          rw [← hchoose_eq, div_self hchoose]
        rw [add_div, hc1] at hsum
        linarith
      simp only [degreeElevate, degreeElevateStep, hicc, Finset.sum_pair hne,
        Nat.pos_of_ne_zero h0, ↓reduceDIte, show (i : ℕ) < n + 1 by omega,
        show (i : ℕ) - 1 < n + 1 by omega]
      have hs1 : (i : ℕ) - ((i : ℕ) - 1) = 1 := by omega
      have hs2 : (i : ℕ) - (i : ℕ) = 0 := Nat.sub_self _
      rw [hs1, hs2]
      simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul, hc1, hc2]

/-- Degree elevation preserves the evaluated polynomial Bézier curve identically on `ℝ`. -/
theorem bezierEval_degreeElevate (n e : ℕ) (b : Fin (n + 1) → E) (t : ℝ) :
    bezierEval (n + e) (degreeElevate n e b) t = bezierEval n b t := by
  rw [bezierEval_apply, bezierEval_apply]
  simp only [degreeElevate]
  let term (i j : ℕ) : E :=
    (bezierBasis (n + e) i t * (((n + e).choose i : ℝ)⁻¹ *
      (n.choose j * e.choose (i - j) : ℝ))) •
        if hj : j < n + 1 then b ⟨j, hj⟩ else 0
  have h1 : ∀ i : Fin (n + e + 1),
      bezierBasis (n + e) i t •
        (((n + e).choose i : ℝ)⁻¹ •
          ∑ j ∈ Finset.Icc ((i : ℕ) - e) (min n i),
            ((n.choose j * e.choose ((i : ℕ) - j) : ℝ)) •
              if hj : j < n + 1 then b ⟨j, hj⟩ else 0) =
      ∑ j ∈ Finset.range (n + 1),
        if j ≤ (i : ℕ) ∧ (i : ℕ) ≤ j + e then term i j else 0 := by
    intro i
    have hfilt : Finset.Icc ((i : ℕ) - e) (min n i) =
        (Finset.range (n + 1)).filter (fun j ↦ j ≤ (i : ℕ) ∧ (i : ℕ) ≤ j + e) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [smul_smul, Finset.smul_sum, hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j ≤ (i : ℕ) ∧ (i : ℕ) ≤ j + e
    · simp only [hji, and_self, ↓reduceIte, term]
      rw [smul_smul, mul_assoc]
    · simp [hji]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hrhs : ∀ j ∈ Finset.range (n + 1),
      (∑ i : Fin (n + e + 1), if j ≤ (i : ℕ) ∧ (i : ℕ) ≤ j + e then term i j else 0) =
        bezierBasis n j t • if hj : j < n + 1 then b ⟨j, hj⟩ else 0 := by
    intro j hj
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrange :
        (∑ i : Fin (n + e + 1), if j ≤ (i : ℕ) ∧ (i : ℕ) ≤ j + e then term i j else 0) =
        ∑ i ∈ Finset.Icc j (j + e), term i j := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if j ≤ i ∧ i ≤ j + e then term i j else 0)]
      have hfilt : Finset.Icc j (j + e) =
          (Finset.range (n + e + 1)).filter (fun i ↦ j ≤ i ∧ i ≤ j + e) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.sum_filter]
    rw [hrange, bezierBasis_degreeElevate n e j hjle t, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [term]
    simp only [div_eq_mul_inv]
    congr 1
    ring
  rw [Finset.sum_congr rfl hrhs, ← Fin.sum_univ_eq_sum_range (fun j ↦
    bezierBasis n j t • if hj : j < n + 1 then b ⟨j, hj⟩ else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.isLt]

/-- Degree elevation by `e₁ + e₂` equals iterating degree elevation by `e₁` then `e₂`. -/
theorem degreeElevate_add (n e₁ e₂ : ℕ) (b : Fin (n + 1) → E) (i : Fin (n + (e₁ + e₂) + 1)) :
    degreeElevate n (e₁ + e₂) b i =
      degreeElevate (n + e₁) e₂ (degreeElevate n e₁ b) ⟨i, by omega⟩ := by
  simp only [degreeElevate]
  let cell (j k : ℕ) : E :=
    ((e₂.choose ((i : ℕ) - k) * (n.choose j * e₁.choose (k - j)) : ℝ)) •
      if hj : j < n + 1 then b ⟨j, hj⟩ else 0
  have hcell_zero_of_gt1 : ∀ j k, j + e₁ < k → cell j k = 0 := by
    intro j k hgt
    have hc : e₁.choose (k - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [cell, hc]
  have hcell_zero_of_gt2 : ∀ j k, k + e₂ < (i : ℕ) → cell j k = 0 := by
    intro j k hgt
    have hc : e₂.choose ((i : ℕ) - k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [cell, hc]
  have hrhs :
      ∑ k ∈ Finset.Icc ((i : ℕ) - e₂) (min (n + e₁) i),
        (((n + e₁).choose k * e₂.choose ((i : ℕ) - k) : ℝ)) •
          (if hk : k < n + e₁ + 1 then
            (((n + e₁).choose k : ℝ))⁻¹ •
              ∑ j ∈ Finset.Icc (k - e₁) (min n k),
                ((n.choose j * e₁.choose (k - j) : ℝ)) •
                  if hj : j < n + 1 then b ⟨j, hj⟩ else 0
          else 0) =
      ∑ k ∈ Finset.range (n + e₁ + 1),
        ∑ j ∈ Finset.range (n + 1),
          if j ≤ k ∧ k ≤ j + e₁ ∧ k ≤ (i : ℕ) ∧ (i : ℕ) ≤ k + e₂ then cell j k else 0 := by
    have hfilt_k : Finset.Icc ((i : ℕ) - e₂) (min (n + e₁) i) =
        (Finset.range (n + e₁ + 1)).filter (fun k ↦ k ≤ (i : ℕ) ∧ (i : ℕ) ≤ k + e₂) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt_k, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n + e₁ + 1 := Finset.mem_range.mp hk
    by_cases hki : k ≤ (i : ℕ) ∧ (i : ℕ) ≤ k + e₂
    · have hkpos : ((n + e₁).choose k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k ≤ n + e₁)).ne'
      have hfilt_j : Finset.Icc (k - e₁) (min n k) =
          (Finset.range (n + 1)).filter (fun j ↦ j ≤ k ∧ k ≤ j + e₁) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      simp only [hki, and_self, ↓reduceIte, hklt, ↓reduceDIte, smul_smul, Finset.smul_sum,
        hfilt_j, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j ≤ k ∧ k ≤ j + e₁
      · simp only [hjk, and_self, ↓reduceIte, cell]
        rw [smul_smul]
        congr 1
        calc
          ((n + e₁).choose k : ℝ) * (e₂.choose ((i : ℕ) - k) : ℝ) *
              ((n + e₁).choose k : ℝ)⁻¹ * ((n.choose j : ℝ) * (e₁.choose (k - j) : ℝ))
            = (((n + e₁).choose k : ℝ) * ((n + e₁).choose k : ℝ)⁻¹) *
                ((e₂.choose ((i : ℕ) - k) : ℝ) * ((n.choose j : ℝ) * (e₁.choose (k - j) : ℝ))) := by
              ring
          _ = (e₂.choose ((i : ℕ) - k) : ℝ) * ((n.choose j : ℝ) * (e₁.choose (k - j) : ℝ)) := by
              rw [mul_inv_cancel₀ hkpos, one_mul]
      · simp [hjk]
    · simp only [hki, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp
  have hadd : n + e₁ + e₂ = n + (e₁ + e₂) := by omega
  simp only [hadd]
  congr 1
  have hlhs :
      ∑ j ∈ Finset.Icc ((i : ℕ) - (e₁ + e₂)) (min n i),
        ((n.choose j * (e₁ + e₂).choose ((i : ℕ) - j) : ℝ)) •
          (if hj : j < n + 1 then b ⟨j, hj⟩ else 0) =
      ∑ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (n + e₁ + 1),
          if j ≤ k ∧ k ≤ j + e₁ ∧ k ≤ (i : ℕ) ∧ (i : ℕ) ≤ k + e₂ then cell j k else 0 := by
    have hfilt_j : Finset.Icc ((i : ℕ) - (e₁ + e₂)) (min n i) =
        (Finset.range (n + 1)).filter (fun j ↦ j ≤ (i : ℕ) ∧ (i : ℕ) ≤ j + (e₁ + e₂)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt_j, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hji : j ≤ (i : ℕ) ∧ (i : ℕ) ≤ j + (e₁ + e₂)
    · simp only [hji, and_self, ↓reduceIte]
      have hvand := Nat.add_choose_eq e₁ e₂ ((i : ℕ) - j)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ e₁.choose a * e₂.choose b) ((i : ℕ) - j)] at hvand
      have hvandR : ((e₁ + e₂).choose ((i : ℕ) - j) : ℝ) =
          ∑ r ∈ Finset.range ((i : ℕ) - j + 1),
            (e₁.choose r : ℝ) * (e₂.choose ((i : ℕ) - j - r) : ℝ) := by
        exact_mod_cast hvand
      rw [hvandR, Finset.mul_sum, Finset.sum_smul]
      have hshift :
          ∑ r ∈ Finset.range ((i : ℕ) - j + 1),
            ((n.choose j : ℝ) * ((e₁.choose r : ℝ) * (e₂.choose ((i : ℕ) - j - r) : ℝ))) •
              (if hj' : j < n + 1 then b ⟨j, hj'⟩ else 0) =
          ∑ k ∈ Finset.Icc j (i : ℕ), cell j k := by
        refine Finset.sum_nbij' (fun r ↦ j + r) (fun k ↦ k - j) ?_ ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
          omega
        · intro k hk
          simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
          omega
        · intro r _; omega
        · intro k hk
          have hjk : j ≤ k := (Finset.mem_Icc.mp hk).1
          omega
        · intro r hr
          simp only [Finset.mem_range] at hr
          dsimp [cell]
          have hsub1 : j + r - j = r := Nat.add_sub_cancel_left j r
          have hsub2 : (i : ℕ) - j - r = (i : ℕ) - (j + r) := by omega
          rw [hsub1, hsub2]
          congr 1
          ring
      rw [hshift]
      have hsplit : ∑ k ∈ Finset.Icc j (i : ℕ), cell j k =
          ∑ k ∈ Finset.Icc j (min (n + e₁) (i : ℕ)), cell j k := by
        have hjlt : j < n + 1 := Finset.mem_range.mp hj
        refine (Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)).symm
        · simp only [Finset.mem_Icc] at hk ⊢
          omega
        · simp only [Finset.mem_Icc] at hk hnot
          exact hcell_zero_of_gt1 j k (by omega)
      rw [hsplit]
      have hfilt_k : Finset.Icc j (min (n + e₁) (i : ℕ)) =
          (Finset.range (n + e₁ + 1)).filter (fun k ↦ j ≤ k ∧ k ≤ (i : ℕ)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt_k, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hjk hfull hfull2
      · rfl
      · rcases not_and_or.mp (fun hmid : k ≤ j + e₁ ∧ (i : ℕ) ≤ k + e₂ ↦
          hfull ⟨hjk.1, hmid.1, hjk.2, hmid.2⟩) with hgt1 | hgt2
        · exact hcell_zero_of_gt1 j k (by omega)
        · exact hcell_zero_of_gt2 j k (by omega)
      · exfalso; exact hjk ⟨hfull2.1, hfull2.2.2.1⟩
      · rfl
    · simp only [hji, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnfull : ¬(j ≤ k ∧ k ≤ j + e₁ ∧ k ≤ (i : ℕ) ∧ (i : ℕ) ≤ k + e₂) := by omega
      exact ite_eq_right_iff.mpr fun h ↦ (hnfull h).elim
  rw [hlhs, hrhs, Finset.sum_comm]

/-- Positivity of degree-elevated weights when all original weights are positive. -/
theorem degreeElevate_pos (n e : ℕ) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (i : Fin (n + e + 1)) :
    0 < degreeElevate n e w i := by
  unfold degreeElevate
  have hchoose : 0 < ((n + e).choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : (i : ℕ) ≤ n + e)
  refine mul_pos (inv_pos.mpr hchoose) ?_
  refine Finset.sum_pos ?_ ?_
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    have hjlt : j < n + 1 := by omega
    simp only [hjlt, ↓reduceDIte, smul_eq_mul]
    have hc1 : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ n)
    have hc2 : 0 < (e.choose ((i : ℕ) - j) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : (i : ℕ) - j ≤ e)
    exact mul_pos (mul_pos hc1 hc2) (hw ⟨j, hjlt⟩)
  · refine ⟨min n i, Finset.mem_Icc.mpr ⟨?_, le_rfl⟩⟩
    omega

/-- Degree elevation of homogeneous control points and weights preserves a rational Bézier curve. -/
theorem rationalBezierEval_degreeElevate (n e : ℕ)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j) (r : Fin (n + 1) → E) (t : ℝ) :
    rationalBezierEval (n + e)
      (degreeElevate n e w)
      (fun i ↦ (degreeElevate n e w i)⁻¹ • degreeElevate n e (fun j ↦ w j • r j) i) t =
      rationalBezierEval n w r t := by
  have hden : rationalBezierDenom (n + e) (degreeElevate n e w) t =
      rationalBezierDenom n w t := by
    have hb := bezierEval_degreeElevate n e w t
    simpa [rationalBezierDenom_apply, bezierEval_apply, smul_eq_mul, mul_comm] using hb
  have hnum_elem : ∀ i : Fin (n + e + 1),
      (degreeElevate n e w i * bezierBasis (n + e) i t) •
        ((degreeElevate n e w i)⁻¹ • degreeElevate n e (fun j ↦ w j • r j) i) =
      bezierBasis (n + e) i t • degreeElevate n e (fun j ↦ w j • r j) i := by
    intro i
    have hwi : degreeElevate n e w i ≠ 0 := (degreeElevate_pos n e hw i).ne'
    have hscalar :
        (degreeElevate n e w i * bezierBasis (n + e) i t) * (degreeElevate n e w i)⁻¹ =
        bezierBasis (n + e) i t := by
      calc
        (degreeElevate n e w i * bezierBasis (n + e) i t) * (degreeElevate n e w i)⁻¹
          = bezierBasis (n + e) i t * (degreeElevate n e w i * (degreeElevate n e w i)⁻¹) := by
            ring
        _ = bezierBasis (n + e) i t := by rw [mul_inv_cancel₀ hwi, mul_one]
    rw [smul_smul, hscalar]
  have hnum : rationalBezierNumer (n + e) (degreeElevate n e w)
      (fun i ↦ (degreeElevate n e w i)⁻¹ • degreeElevate n e (fun j ↦ w j • r j) i) t =
      rationalBezierNumer n w r t := by
    rw [rationalBezierNumer_apply]
    simp_rw [hnum_elem]
    have hb := bezierEval_degreeElevate n e (fun j ↦ w j • r j) t
    simpa [bezierEval_apply, rationalBezierNumer_apply, smul_smul, mul_comm] using hb
  rw [rationalBezierEval_apply, rationalBezierEval_apply, hden, hnum]

end DegreeElevation

/-! ### Weighted Vector Ratio Inequality -/

/-- Weighted vector ratio bound: for nonnegative weights `c_k` and positive denominators `b_k`,
`‖(∑ b_k c_k)⁻¹ • ∑ c_k • a_k‖ ≤ max_k ‖a_k‖ / b_k`. -/
theorem norm_sum_smul_div_sum_le_max {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (a : ι → E) (b c : ι → ℝ)
    (hb : ∀ k ∈ s, 0 < b k) (hc : ∀ k ∈ s, 0 ≤ c k)
    (hsum : 0 < ∑ k ∈ s, b k * c k) :
    ‖(∑ k ∈ s, b k * c k)⁻¹ • ∑ k ∈ s, c k • a k‖ ≤
      s.sup' hs (fun k ↦ ‖a k‖ / b k) := by
  set M := s.sup' hs (fun k ↦ ‖a k‖ / b k)
  have hnum : ‖∑ k ∈ s, c k • a k‖ ≤ (∑ k ∈ s, b k * c k) * M := by
    calc
      ‖∑ k ∈ s, c k • a k‖ ≤ ∑ k ∈ s, ‖c k • a k‖ := norm_sum_le _ _
      _ = ∑ k ∈ s, c k * ‖a k‖ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hc k hk)]
      _ ≤ ∑ k ∈ s, (b k * c k) * M := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hbk : 0 < b k := hb k hk
        have hle : ‖a k‖ / b k ≤ M :=
          Finset.le_sup' (fun j ↦ ‖a j‖ / b j) hk
        have hale : ‖a k‖ ≤ b k * M := by
          rw [mul_comm]
          exact (div_le_iff₀ hbk).mp hle
        calc
          c k * ‖a k‖ ≤ c k * (b k * M) :=
            mul_le_mul_of_nonneg_left hale (hc k hk)
          _ = (b k * c k) * M := by ring
      _ = (∑ k ∈ s, b k * c k) * M := by rw [← Finset.sum_mul]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsum.le)]
  calc
    (∑ k ∈ s, b k * c k)⁻¹ * ‖∑ k ∈ s, c k • a k‖
      ≤ (∑ k ∈ s, b k * c k)⁻¹ * ((∑ k ∈ s, b k * c k) * M) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hsum.le)
    _ = M := inv_mul_cancel_left₀ hsum.ne' M

end NumericalAnalysis
