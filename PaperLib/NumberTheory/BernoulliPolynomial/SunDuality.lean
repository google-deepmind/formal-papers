module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial

/-!
# Z.-W. Sun's Duality Identity, Integer Shifts, and Two-Sided Faulhaber Formulas

This module develops Z.-W. Sun's combinatorial duality identity for Bernoulli polynomials,
signed integer-shift difference identities, Euler umbral evaluation functionals, and the
two-sided Faulhaber–Bernoulli polynomial and power-sum identities over arbitrary commutative
$\mathbb{Q}$-algebras $R$, following:
* polynomial integration of `Polynomial.uniformUmbralEval` on derivatives, constancy of
  polynomials with vanishing formal derivative over commutative $\mathbb{Q}$-algebras, and the
  algebraic Beta identity $\mathcal{L}_U(X^k (1 - X)^\ell) = \frac{1}{(k + \ell + 1)
  \binom{k + \ell}{k}}$;
* reflection, half-argument evaluation $B_n(1/2) = (2^{1-n} - 1) B_n$, and positive, negative,
  and signed integer-shift difference formulas $B_n(x + r) - B_n(x)$ for $r \in \mathbb{Z}$;
* Z.-W. Sun's duality identity `Polynomial.sun_bernoulli_duality` for $x + y + z = 1$ and its
  symmetric midpoint corollary `Polynomial.sum_choose_bernoulli_one_sub_div_two`;
* the Euler umbral evaluation functional `Polynomial.eulerUmbralEval` and the binomial-Euler
  midpoint identity `Polynomial.sum_choose_aeval_euler_zero`;
* the two-sided Bernoulli–Faulhaber polynomial identity `Polynomial.two_sided_bernoulli_identity`,
  integer two-sided power sums `Polynomial.sum_Icc_pow_mul_sub_eq_bernoulli`, and half-integer
  Euler-number evaluations `Polynomial.sum_choose_bernoulli_div_mul_two_pow_eq_euler`, together
  with concrete rational non-vacuity checks.

## Main declarations

- `Polynomial.uniformUmbralEval_derivative`,
  `Polynomial.uniformUmbralEval_X_pow_mul_one_sub_X_pow`,
  `Polynomial.sum_choose_neg_one_pow_div`: uniform umbral derivative formula and algebraic Beta
  integral over commutative $\mathbb{Q}$-algebras
- `Polynomial.aeval_bernoulli_one_add`, `Polynomial.aeval_bernoulli_one_sub`,
  `Polynomial.aeval_bernoulli_half`, `Polynomial.aeval_bernoulli_add_natCast_sub`,
  `Polynomial.aeval_bernoulli_sub_natCast_sub`, `Polynomial.aeval_bernoulli_add_intCast_sub`:
  translation, reflection, half-argument, and signed integer-shift difference formulas
- `Polynomial.sun_bernoulli_duality`, `Polynomial.sum_choose_bernoulli_one_sub_div_two`: Z.-W.
  Sun's Bernoulli polynomial duality identity and its symmetric midpoint specialization
- `Polynomial.eulerUmbralEval`, `Polynomial.eulerUmbralEval_def`,
  `Polynomial.eulerUmbralEval_monomial`, `Polynomial.eulerUmbralEval_X_pow`,
  `Polynomial.eulerUmbralEval_X`, `Polynomial.eulerUmbralEval_C`,
  `Polynomial.eulerUmbralEval_one`, `Polynomial.eulerUmbralEval_C_add_X_pow`,
  `Polynomial.eulerUmbralEval_X_add_C_pow`, `Polynomial.sum_choose_aeval_euler_zero`: Euler umbral
  evaluation functional and binomial-Euler midpoint reduction
- `Polynomial.two_sided_bernoulli_identity`, `Polynomial.sum_Icc_pow_mul_sub_eq_bernoulli`,
  `Polynomial.sum_choose_bernoulli_div_mul_two_pow_eq_euler`,
  `Polynomial.two_sided_bernoulli_identity_neg_two_witness`,
  `Polynomial.sum_Icc_and_euler_bridge_witness`: general two-sided
  Bernoulli–Faulhaber identities, Euler-number bridge, and concrete non-vacuity witnesses

## References

* J. Fernando Barbero G., Juan Margalef-Bentabol, Eduardo J. S. Villaseñor, *A two-sided
  Faulhaber-like formula involving Bernoulli polynomials*, arXiv:2002.00550 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

open Finset

section UniformCalculusAndBeta

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma algebraMap_inv_nat_add_one_mul (n : ℕ) :
    algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : R) = 1 := by
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← map_natCast (algebraMap ℚ R) (n + 1), ← map_mul, one_div_mul_cancel hn, map_one]

/-- Evaluating the uniform umbral functional `Polynomial.uniformUmbralEval` on the formal
derivative $Q'$ of any $Q \in R[X]$ equals $Q(1) - Q(0)$. -/
theorem uniformUmbralEval_derivative (Q : R[X]) :
    uniformUmbralEval Q.derivative = Q.eval 1 - Q.eval 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    ring
  | monomial n c =>
    cases n with
    | zero => simp
    | succ m =>
      rw [derivative_monomial, Nat.add_sub_cancel, uniformUmbralEval_monomial, eval_monomial,
        eval_monomial]
      have hzero : (0 : R) ^ (m + 1) = 0 := zero_pow (Nat.succ_ne_zero m)
      rw [one_pow, hzero, mul_one, mul_zero, sub_zero]
      have hcast : ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, mul_assoc c ((m + 1 : ℕ) : R), mul_comm ((m + 1 : ℕ) : R),
        algebraMap_inv_nat_add_one_mul, mul_one]

private lemma eq_C_uniformUmbralEval_of_derivative_eq_zero {P : R[X]} (hP : P.derivative = 0) :
    P = C (uniformUmbralEval P) := by
  have hconst : P = C (P.coeff 0) := by
    ext n
    cases n with
    | zero => simp
    | succ m =>
      have hd : P.derivative.coeff m = 0 := by rw [hP, coeff_zero]
      rw [coeff_derivative] at hd
      have hunit := algebraMap_inv_nat_add_one_mul (R := R) m
      have hcast : ((m : R) + 1) = ((m + 1 : ℕ) : R) := by push_cast; rfl
      rw [hcast] at hd
      rw [coeff_C_of_ne_zero (Nat.succ_ne_zero m)]
      calc P.coeff (m + 1)
        _ = P.coeff (m + 1) * ((m + 1 : ℕ) : R) *
              algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ)) := by
          rw [mul_assoc, mul_comm ((m + 1 : ℕ) : R), hunit, mul_one]
        _ = 0 := by rw [hd, zero_mul]
  calc P = C (P.coeff 0) := hconst
    _ = C (uniformUmbralEval (C (P.coeff 0))) := by rw [uniformUmbralEval_C]
    _ = C (uniformUmbralEval P) := by rw [← hconst]

private lemma choose_beta_rat_eq (k l : ℕ) :
    (1 / ((k + 1 : ℕ) : ℚ)) * ((l + 1 : ℕ) : ℚ) *
        (1 / (((k + 1 + l + 1 : ℕ) : ℚ) * ((k + 1 + l).choose (k + 1) : ℚ))) =
      1 / (((k + (l + 1) + 1 : ℕ) : ℚ) * ((k + (l + 1)).choose k : ℚ)) := by
  have h1 : ((k + l + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
      ((k + l + 1 : ℕ) : ℚ) * ((k + l).choose k : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (k + l) k).symm
  have h2 : ((k + l + 1).choose k : ℚ) * ((l + 1 : ℕ) : ℚ) =
      ((k + l + 1 : ℕ) : ℚ) * ((k + l).choose k : ℚ) := by
    rw [← Nat.choose_symm (by omega : k ≤ k + l + 1),
      show k + l + 1 - k = l + 1 by omega,
      ← Nat.choose_symm (by omega : k ≤ k + l), show k + l - k = l by omega]
    exact_mod_cast (Nat.add_one_mul_choose_eq (k + l) l).symm
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hl1 : ((l + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hkl2 : ((k + l + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hc1 : ((k + 1 + l).choose (k + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k + 1 ≤ k + 1 + l)).ne'
  have hc2 : ((k + (l + 1)).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ k + (l + 1))).ne'
  rw [show k + 1 + l = k + l + 1 by omega] at hc1 ⊢
  rw [show k + (l + 1) = k + l + 1 by omega] at hc2 ⊢
  rw [show k + l + 1 + 1 = k + l + 2 by omega]
  field_simp [hk1, hl1, hkl2, hc1, hc2]
  linear_combination (h1.symm - h2.symm)

/-- Algebraic Beta evaluation via `Polynomial.uniformUmbralEval`: for all $k, \ell \in \mathbb{N}$,
$\mathcal{L}_U(X^k (1 - X)^\ell) = \frac{1}{(k + \ell + 1)\binom{k + \ell}{k}}$ in $R$. -/
theorem uniformUmbralEval_X_pow_mul_one_sub_X_pow (k l : ℕ) :
    uniformUmbralEval (X ^ k * (1 - X) ^ l : R[X]) =
      algebraMap ℚ R (1 / (((k + l + 1 : ℕ) : ℚ) * ((k + l).choose k : ℚ))) := by
  induction l generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, uniformUmbralEval_X_pow, add_zero, Nat.choose_self,
      Nat.cast_one]
    congr 1; push_cast; rfl
  | succ l ih =>
    let Q : R[X] := X ^ (k + 1) * (1 - X) ^ (l + 1)
    have hQ0 : Q.eval 0 = 0 := by simp [Q, zero_pow (Nat.succ_ne_zero k)]
    have hQ1 : Q.eval 1 = 0 := by simp [Q, zero_pow (Nat.succ_ne_zero l)]
    have hderiv_eval := uniformUmbralEval_derivative Q
    rw [hQ0, hQ1, sub_zero] at hderiv_eval
    have hQderiv : Q.derivative =
        ((k + 1 : ℕ) : R[X]) * (X ^ k * (1 - X) ^ (l + 1)) -
          ((l + 1 : ℕ) : R[X]) * (X ^ (k + 1) * (1 - X) ^ l) := by
      dsimp only [Q]
      rw [derivative_mul, derivative_X_pow, derivative_pow, derivative_sub, derivative_one,
        derivative_X, zero_sub, Nat.add_sub_cancel, Nat.add_sub_cancel]
      simp only [← C_eq_natCast, C_add, C_1, Nat.cast_add, Nat.cast_one]
      ring
    rw [hQderiv, map_sub] at hderiv_eval
    have hlin1 : uniformUmbralEval (((k + 1 : ℕ) : R[X]) * (X ^ k * (1 - X) ^ (l + 1))) =
        ((k + 1 : ℕ) : R) * uniformUmbralEval (X ^ k * (1 - X) ^ (l + 1)) := by
      rw [← C_eq_natCast, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]
    have hlin2 : uniformUmbralEval (((l + 1 : ℕ) : R[X]) * (X ^ (k + 1) * (1 - X) ^ l)) =
        ((l + 1 : ℕ) : R) * uniformUmbralEval (X ^ (k + 1) * (1 - X) ^ l) := by
      rw [← C_eq_natCast, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]
    rw [hlin1, hlin2, sub_eq_zero] at hderiv_eval
    have hrec : uniformUmbralEval (X ^ k * (1 - X) ^ (l + 1) : R[X]) =
        algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * ((l + 1 : ℕ) : R) *
          uniformUmbralEval (X ^ (k + 1) * (1 - X) ^ l) := by
      calc uniformUmbralEval (X ^ k * (1 - X) ^ (l + 1) : R[X])
        _ = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
              (((k + 1 : ℕ) : R) * uniformUmbralEval (X ^ k * (1 - X) ^ (l + 1))) := by
          rw [← mul_assoc, algebraMap_inv_nat_add_one_mul, one_mul]
        _ = _ := by rw [hderiv_eval]; ring
    rw [hrec, ih (k + 1), ← map_natCast (algebraMap ℚ R) (l + 1), ← map_mul, ← map_mul,
      choose_beta_rat_eq k l]

/-- Combinatorial Beta identity over any commutative $\mathbb{Q}$-algebra $R$: for all
$k, \ell \in \mathbb{N}$,
$\sum_{j=0}^{\ell} \binom{\ell}{j} \frac{(-1)^j}{k + j + 1} =
\frac{1}{(k + \ell + 1)\binom{k + \ell}{k}}$. -/
theorem sum_choose_neg_one_pow_div (k l : ℕ) :
    ∑ j ∈ range (l + 1), (l.choose j : R) * (-1 : R) ^ j *
        algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ)) =
      algebraMap ℚ R (1 / (((k + l + 1 : ℕ) : ℚ) * ((k + l).choose k : ℚ))) := by
  have hpoly : (X ^ k * (1 - X) ^ l : R[X]) =
      ∑ j ∈ range (l + 1), ((l.choose j : R) * (-1 : R) ^ j) • X ^ (k + j) := by
    rw [sub_eq_add_neg (1 : R[X]) X, add_comm, add_pow, Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, ← neg_one_mul (X : R[X]), mul_pow, ← C_1, ← C_neg, smul_eq_C_mul,
      C_mul, C_pow, C_neg, C_1, C_eq_natCast, pow_add]
    ring
  have heval := congr_arg (uniformUmbralEval (R := R)) hpoly
  rw [uniformUmbralEval_X_pow_mul_one_sub_X_pow, map_sum] at heval
  rw [heval]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, uniformUmbralEval_X_pow, smul_eq_mul]
  congr 2
  simp only [Nat.cast_add, Nat.cast_one]

end UniformCalculusAndBeta

section BernoulliShiftsAndReflection

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Forward difference identity for Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$: $B_n(1 + x) = B_n(x) + n x^{n-1}$. -/
theorem aeval_bernoulli_one_add (n : ℕ) (x : R) :
    aeval (1 + x) (Polynomial.bernoulli n) =
      aeval x (Polynomial.bernoulli n) + (n : R) * x ^ (n - 1) := by
  have h := congr_arg (aeval x) (Polynomial.bernoulli_comp_one_add_X n)
  simpa [aeval_comp, nsmul_eq_mul] using h

/-- Reflection symmetry for Bernoulli polynomials over any commutative $\mathbb{Q}$-algebra $R$:
$B_n(1 - x) = (-1)^n B_n(x)$. -/
theorem aeval_bernoulli_one_sub (n : ℕ) (x : R) :
    aeval (1 - x) (Polynomial.bernoulli n) =
      (-1 : R) ^ n * aeval x (Polynomial.bernoulli n) := by
  have h := congr_arg (aeval x) (Polynomial.bernoulli_comp_one_sub_X n)
  simpa [aeval_comp] using h

/-- Half-argument evaluation of Bernoulli polynomials over any commutative $\mathbb{Q}$-algebra
$R$: $B_n(1/2) = \left(\frac{2}{2^n} - 1\right) B_n$. -/
theorem aeval_bernoulli_half (n : ℕ) :
    aeval (algebraMap ℚ R (1 / 2 : ℚ)) (Polynomial.bernoulli n) =
      algebraMap ℚ R ((2 / (2 : ℚ) ^ n - 1) * _root_.bernoulli n) := by
  have hreal := bernoulliFun_eval_half n
  rw [bernoulliFun_eq_aeval] at hreal
  have hq : (Polynomial.bernoulli n).eval (1 / 2 : ℚ) =
      (2 / (2 : ℚ) ^ n - 1) * _root_.bernoulli n := by
    apply FaithfulSMul.algebraMap_injective ℚ ℝ
    have hcast1 : algebraMap ℚ ℝ ((Polynomial.bernoulli n).eval (1 / 2 : ℚ)) =
        aeval (2⁻¹ : ℝ) (Polynomial.bernoulli n) := by
      rw [← aeval_algebraMap_apply_eq_algebraMap_eval]
      simp [one_div]
    rw [hcast1, hreal]
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_one]
    rfl
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, hq]

/-- Positive integer-shift difference identity for Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$: for $d, n \in \mathbb{N}$ and $x \in R$,
$B_n(x + d) - B_n(x) = n \sum_{k=0}^{d-1} (x + k)^{n-1}$. -/
theorem aeval_bernoulli_add_natCast_sub (d n : ℕ) (x : R) :
    aeval (x + (d : R)) (Polynomial.bernoulli n) - aeval x (Polynomial.bernoulli n) =
      (n : R) * ∑ k ∈ range d, (x + (k : R)) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ p =>
    rw [add_comm x (d : R), ← sum_range_add_pow_eq_bernoulli_sub d p x]
    push_cast; rfl

/-- Negative integer-shift difference identity for Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$: for $d, n \in \mathbb{N}$ and $x \in R$,
$B_n(x - d) - B_n(x) = - n \sum_{k=0}^{d-1} (x - k - 1)^{n-1}$. -/
theorem aeval_bernoulli_sub_natCast_sub (d n : ℕ) (x : R) :
    aeval (x - (d : R)) (Polynomial.bernoulli n) - aeval x (Polynomial.bernoulli n) =
      -((n : R) * ∑ k ∈ range d, (x - (k : R) - 1) ^ (n - 1)) := by
  have h := aeval_bernoulli_add_natCast_sub d n (x - (d : R))
  rw [sub_add_cancel] at h
  have hneg : aeval (x - (d : R)) (Polynomial.bernoulli n) - aeval x (Polynomial.bernoulli n) =
      -(aeval x (Polynomial.bernoulli n) - aeval (x - (d : R)) (Polynomial.bernoulli n)) := by
    ring
  rw [hneg, h]
  congr 2
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hlt : k < d := mem_range.mp hk
  have hkd : k ≤ d - 1 := Nat.le_pred_of_lt hlt
  have hcast : ((d - 1 - k : ℕ) : R) = (d : R) - 1 - (k : R) := by
    rw [Nat.cast_sub hkd, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hcast]
  congr 1; ring

/-- Signed integer-shift difference identity for Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$: for $r \in \mathbb{Z}$, $n \in \mathbb{N}$, and $x \in R$,
$B_n(x + r) - B_n(x) = n\,\mathrm{sign}(r)\bigl(\sum_{k=1}^{\lvert r \rvert - 1}
(x + k\,\mathrm{sign}(r) - 1)^{n-1} + \frac{1 + \mathrm{sign}(r)}{2}(x + r - 1)^{n-1} +
\frac{1 - \mathrm{sign}(r)}{2}(x - 1)^{n-1}\bigr)$. -/
theorem aeval_bernoulli_add_intCast_sub (r : ℤ) (n : ℕ) (x : R) :
    aeval (x + (r : R)) (Polynomial.bernoulli n) - aeval x (Polynomial.bernoulli n) =
      (n : R) * (Int.sign r : R) *
        (∑ k ∈ Finset.Icc 1 (r.natAbs - 1),
            (x + (k : R) * (Int.sign r : R) - 1) ^ (n - 1) +
          algebraMap ℚ R ((1 + (Int.sign r : ℚ)) / 2) * (x + (r : R) - 1) ^ (n - 1) +
          algebraMap ℚ R ((1 - (Int.sign r : ℚ)) / 2) * (x - 1) ^ (n - 1)) := by
  rcases Int.lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hsign : r.sign = -1 := Int.sign_eq_neg_one_iff_neg.mpr hr_neg
    obtain ⟨d, hd⟩ : ∃ d : ℕ, r.natAbs = d + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hr_neg.ne)
    have hrZ : r = -((d + 1 : ℕ) : ℤ) := by
      have hna := Int.ofNat_natAbs_of_nonpos hr_neg.le
      omega
    have hr_cast : (r : R) = -((d + 1 : ℕ) : R) := by rw [hrZ]; push_cast; rfl
    have hcoeff1 : algebraMap ℚ R ((1 + (r.sign : ℚ)) / 2) = 0 := by rw [hsign]; norm_num
    have hcoeff2 : algebraMap ℚ R ((1 - (r.sign : ℚ)) / 2) = 1 := by rw [hsign]; norm_num
    rw [hr_cast, ← sub_eq_add_neg, aeval_bernoulli_sub_natCast_sub (d + 1) n x,
      hcoeff1, hcoeff2, hsign, Int.cast_neg, Int.cast_one, hd, Nat.add_sub_cancel,
      zero_mul, add_zero, one_mul]
    have hsum : (∑ k ∈ Finset.Icc 1 d, (x + (k : R) * (-1) - 1) ^ (n - 1)) + (x - 1) ^ (n - 1) =
        ∑ k ∈ range (d + 1), (x - (k : R) - 1) ^ (n - 1) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, add_comm _ ((x - 1) ^ (n - 1))]
      congr 1
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine sum_congr rfl fun k _ ↦ ?_
      congr 1; push_cast; ring
    rw [hsum]; ring
  · simp
  · have hsign : r.sign = 1 := Int.sign_eq_one_iff_pos.mpr hr_pos
    obtain ⟨d, hd⟩ : ∃ d : ℕ, r.natAbs = d + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hr_pos.ne')
    have hrZ : r = ((d + 1 : ℕ) : ℤ) := by
      have hna := Int.natAbs_of_nonneg hr_pos.le
      omega
    have hr_cast : (r : R) = ((d + 1 : ℕ) : R) := by rw [hrZ]; push_cast; rfl
    have hcoeff1 : algebraMap ℚ R ((1 + (r.sign : ℚ)) / 2) = 1 := by rw [hsign]; norm_num
    have hcoeff2 : algebraMap ℚ R ((1 - (r.sign : ℚ)) / 2) = 0 := by rw [hsign]; norm_num
    rw [hr_cast, aeval_bernoulli_add_natCast_sub (d + 1) n x,
      hcoeff1, hcoeff2, hsign, Int.cast_one, hd, Nat.add_sub_cancel,
      one_mul, zero_mul, add_zero, mul_one]
    have hsum : (∑ k ∈ Finset.Icc 1 d, (x + (k : R) * 1 - 1) ^ (n - 1)) +
          (x + ((d + 1 : ℕ) : R) - 1) ^ (n - 1) =
        ∑ k ∈ range (d + 1), (x + (k : R)) ^ (n - 1) := by
      rw [sum_range_succ, show x + ((d + 1 : ℕ) : R) - 1 = x + (d : R) by push_cast; ring]
      congr 1
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine sum_congr rfl fun k _ ↦ ?_
      congr 1; push_cast; ring
    rw [hsum]

end BernoulliShiftsAndReflection

section SunBernoulliDuality

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma aeval_polyRing_eq_map_comp (P : ℚ[X]) (u : R[X]) :
    aeval u P = (P.map (algebraMap ℚ R)).comp u := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, add_comp, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp,
      X_pow_comp, IsScalarTower.algebraMap_apply ℚ R R[X], Polynomial.algebraMap_eq]

private lemma eval_aeval_polyRing (P : ℚ[X]) (u : R[X]) (y : R) :
    (aeval u P).eval y = aeval (u.eval y) P := by
  rw [aeval_polyRing_eq_map_comp, eval_comp, eval_map, aeval_def]

private lemma derivative_aeval_polyRing (P : ℚ[X]) (u : R[X]) :
    (aeval u P).derivative = aeval u P.derivative * u.derivative := by
  rw [aeval_polyRing_eq_map_comp, derivative_comp, Polynomial.derivative_map,
    aeval_polyRing_eq_map_comp, mul_comm]

private lemma cancel_nat_add_one {n : ℕ} {a : R}
    (h : ((n + 1 : ℕ) : R) * a = 0) : a = 0 := by
  calc
    a = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * (((n + 1 : ℕ) : R) * a) := by
      rw [← mul_assoc, algebraMap_inv_nat_add_one_mul, one_mul]
    _ = 0 := by rw [h, mul_zero]

private lemma aeval_natCast_add_one (u : R[X]) (n : ℕ) :
    aeval u ((n : ℚ[X]) + 1) = C ((n + 1 : ℕ) : R) := by
  rw [map_add, map_natCast, map_one, ← C_eq_natCast, ← C_1, ← C_add, ← Nat.cast_add_one]

private lemma sunAux_derivative_eq_zero (k l : ℕ) (x : R) :
    (C ((-1 : R) ^ k) * (∑ j ∈ range (k + 1),
        C ((k.choose j : R) * x ^ (k - j) * algebraMap ℚ R (1 / ((l + j + 1 : ℕ) : ℚ))) *
          aeval (X : R[X]) (Polynomial.bernoulli (l + j + 1))) +
      C ((-1 : R) ^ l) * (∑ j ∈ range (l + 1),
        C ((l.choose j : R) * x ^ (l - j) * algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ))) *
          aeval (C (1 - x) - X) (Polynomial.bernoulli (k + j + 1)))).derivative = 0 := by
  let u1 : R[X] := X
  let u2 : R[X] := C (1 - x) - X
  have hu1_deriv : u1.derivative = 1 := derivative_X
  have hu2_deriv : u2.derivative = -1 := by
    dsimp only [u2]; rw [derivative_sub, derivative_C, derivative_X, zero_sub]
  change (C ((-1 : R) ^ k) * (∑ j ∈ range (k + 1),
      C ((k.choose j : R) * x ^ (k - j) * algebraMap ℚ R (1 / ((l + j + 1 : ℕ) : ℚ))) *
        aeval u1 (Polynomial.bernoulli (l + j + 1))) +
    C ((-1 : R) ^ l) * (∑ j ∈ range (l + 1),
      C ((l.choose j : R) * x ^ (l - j) * algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ))) *
        aeval u2 (Polynomial.bernoulli (k + j + 1)))).derivative = 0
  rw [derivative_add, derivative_C_mul, derivative_C_mul, derivative_sum, derivative_sum]
  have ht1 : ∀ j ∈ range (k + 1),
      (C ((k.choose j : R) * x ^ (k - j) * algebraMap ℚ R (1 / ((l + j + 1 : ℕ) : ℚ))) *
        aeval u1 (Polynomial.bernoulli (l + j + 1))).derivative =
      C ((k.choose j : R) * x ^ (k - j)) * aeval u1 (Polynomial.bernoulli (l + j)) := by
    intro j _
    rw [derivative_C_mul, derivative_aeval_polyRing, hu1_deriv, mul_one,
      Polynomial.derivative_bernoulli_add_one, map_mul (aeval u1), aeval_natCast_add_one,
      ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_assoc, algebraMap_inv_nat_add_one_mul, mul_one]
  have ht2 : ∀ j ∈ range (l + 1),
      (C ((l.choose j : R) * x ^ (l - j) * algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ))) *
        aeval u2 (Polynomial.bernoulli (k + j + 1))).derivative =
      -(C ((l.choose j : R) * x ^ (l - j)) * aeval u2 (Polynomial.bernoulli (k + j))) := by
    intro j _
    rw [derivative_C_mul, derivative_aeval_polyRing, hu2_deriv, mul_neg_one,
      Polynomial.derivative_bernoulli_add_one, map_mul (aeval u2), aeval_natCast_add_one,
      mul_neg, ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_assoc, algebraMap_inv_nat_add_one_mul, mul_one]
  rw [sum_congr rfl ht1, sum_congr rfl ht2]
  let T : (R[X])[X] := Polynomial.X
  let B1 : (R[X])[X] := C u1 + T
  let B2 : (R[X])[X] := C (C x + X) + T
  have hB2 : B2 = B1 + C (C x) := by
    dsimp only [B1, B2, u1]
    rw [map_add, add_comm (C (C x)) (C X)]
    ring
  have hsum1 : C ((-1 : R) ^ k) *
      ∑ j ∈ range (k + 1),
        C ((k.choose j : R) * x ^ (k - j)) * aeval u1 (Polynomial.bernoulli (l + j)) =
      (-1 : R[X]) ^ k * bernoulliUmbralEval (B1 ^ l * B2 ^ k) := by
    rw [hB2, add_pow B1 (C (C x)) k, Finset.mul_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← bernoulliUmbralEval_C_add_X_pow u1 (l + j)]
    have hterm : B1 ^ l * (B1 ^ j * C (C x) ^ (k - j) * (k.choose j : (R[X])[X])) =
        (C ((k.choose j : R) * x ^ (k - j))) • B1 ^ (l + j) := by
      rw [smul_eq_C_mul, pow_add]
      simp only [C_mul, C_pow, C_eq_natCast]
      ring
    rw [hterm, LinearMap.map_smul, smul_eq_mul]
    have hk_C : C ((-1 : R) ^ k) = (-1 : R[X]) ^ k := by simp
    rw [hk_C]
  have hsum2 : C ((-1 : R) ^ l) *
      ∑ j ∈ range (l + 1),
        -(C ((l.choose j : R) * x ^ (l - j)) * aeval u2 (Polynomial.bernoulli (k + j))) =
      -((-1 : R[X]) ^ k * bernoulliUmbralEval (B1 ^ l * B2 ^ k)) := by
    have hu2_refl : ∀ n : ℕ, aeval u2 (Polynomial.bernoulli n) =
        (-1 : R[X]) ^ n * aeval (C x + X) (Polynomial.bernoulli n) := fun n ↦ by
      have h1 : u2 = 1 - (C x + X) := by
        dsimp only [u2]; rw [map_sub, map_one]; ring
      rw [h1, aeval_bernoulli_one_sub]
    have hC_B : (C (C x) - B2 : (R[X])[X]) ^ l = (-1 : (R[X])[X]) ^ l * B1 ^ l := by
      have hsub : C (C x) - B2 = -B1 := by rw [hB2]; ring
      rw [hsub, neg_pow B1 l]
    have hcomb : (-1 : R[X]) ^ (k + l) *
        bernoulliUmbralEval (B2 ^ k * (C (C x) - B2) ^ l) =
        (-1 : R[X]) ^ k * bernoulliUmbralEval (B1 ^ l * B2 ^ k) := by
      rw [hC_B]
      have hsmul : B2 ^ k * ((-1 : (R[X])[X]) ^ l * B1 ^ l) =
          ((-1 : R[X]) ^ l) • (B1 ^ l * B2 ^ k) := by
        rw [smul_eq_C_mul]; simp only [C_pow, C_neg, C_1]; ring
      rw [hsmul, LinearMap.map_smul, smul_eq_mul, pow_add (-1 : R[X]) k l]
      have hl2 : (-1 : R[X]) ^ l * (-1 : R[X]) ^ l = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc (-1 : R[X]) ^ k * (-1 : R[X]) ^ l *
            ((-1 : R[X]) ^ l * bernoulliUmbralEval (B1 ^ l * B2 ^ k))
        _ = (-1 : R[X]) ^ k * ((-1 : R[X]) ^ l * (-1 : R[X]) ^ l) *
              bernoulliUmbralEval (B1 ^ l * B2 ^ k) := by ring
        _ = (-1 : R[X]) ^ k * bernoulliUmbralEval (B1 ^ l * B2 ^ k) := by rw [hl2, mul_one]
    rw [← hcomb, sub_eq_add_neg (C (C x)) B2, add_comm (C (C x)) (-B2),
      add_pow (-B2) (C (C x)) l, Finset.mul_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_neg, neg_inj, hu2_refl (k + j), ← bernoulliUmbralEval_C_add_X_pow (C x + X) (k + j)]
    have hterm : B2 ^ k * ((-B2) ^ j * C (C x) ^ (l - j) * (l.choose j : (R[X])[X])) =
        (C ((l.choose j : R) * x ^ (l - j)) * (-1 : R[X]) ^ j) • B2 ^ (k + j) := by
      rw [smul_eq_C_mul, neg_pow B2 j, pow_add B2 k j]
      simp only [C_mul, C_pow, C_neg, C_1, C_eq_natCast]
      ring
    rw [hterm, LinearMap.map_smul, smul_eq_mul]
    have hl_C : C ((-1 : R) ^ l) = (-1 : R[X]) ^ l := by simp
    rw [hl_C, pow_add (-1 : R[X]) k l, pow_add (-1 : R[X]) k j]
    ring
  rw [hsum1, hsum2, add_neg_cancel]

private lemma uniformUmbralEval_aeval_bernoulli_X (n : ℕ) (hn : 1 ≤ n) :
    uniformUmbralEval (aeval (X : R[X]) (Polynomial.bernoulli n)) = 0 := by
  have hdu1 := congr_arg (uniformUmbralEval (R := R))
    (derivative_aeval_polyRing (Polynomial.bernoulli (n + 1)) (X : R[X]))
  rw [uniformUmbralEval_derivative, derivative_X, mul_one,
    Polynomial.derivative_bernoulli_add_one, map_mul, eval_aeval_polyRing,
    eval_aeval_polyRing] at hdu1
  have h10 : (1 : R) = 1 + 0 := (add_zero 1).symm
  rw [eval_X, eval_X, h10, aeval_bernoulli_one_add, add_sub_cancel_left,
    zero_pow (by omega), mul_zero, aeval_natCast_add_one, ← smul_eq_C_mul,
    LinearMap.map_smul, smul_eq_mul] at hdu1
  exact cancel_nat_add_one hdu1.symm

private lemma uniformUmbralEval_aeval_bernoulli_one_sub_sub_X (n : ℕ) (x : R) :
    uniformUmbralEval (aeval (C (1 - x) - X) (Polynomial.bernoulli n)) = (-x) ^ n := by
  let u2 : R[X] := C (1 - x) - X
  have hu2_deriv : u2.derivative = -1 := by
    dsimp only [u2]; rw [derivative_sub, derivative_C, derivative_X, zero_sub]
  have hdu2 := congr_arg (uniformUmbralEval (R := R))
    (derivative_aeval_polyRing (Polynomial.bernoulli (n + 1)) u2)
  rw [uniformUmbralEval_derivative, hu2_deriv, mul_neg_one,
    Polynomial.derivative_bernoulli_add_one, map_neg, map_mul, eval_aeval_polyRing,
    eval_aeval_polyRing] at hdu2
  have hu2_1 : u2.eval 1 = -x := by simp [u2]
  have hu2_0 : u2.eval 0 = 1 - x := by simp [u2]
  rw [hu2_1, hu2_0, show (1 - x : R) = 1 + (-x) by ring, aeval_bernoulli_one_add,
    Nat.add_sub_cancel, aeval_natCast_add_one, ← smul_eq_C_mul, LinearMap.map_smul,
    smul_eq_mul, sub_add_cancel_left] at hdu2
  have hzero : ((n + 1 : ℕ) : R) * (uniformUmbralEval (aeval u2 (Polynomial.bernoulli n)) -
      (-x) ^ n) = 0 := by
    have heq := neg_inj.mp hdu2
    rw [mul_sub, heq, sub_self]
  exact sub_eq_zero.mp (cancel_nat_add_one hzero)

/-- Z.-W. Sun's combinatorial Bernoulli duality identity over any commutative
$\mathbb{Q}$-algebra $R$: for all $k, \ell \in \mathbb{N}$ and $x, y, z \in R$ with
$x + y + z = 1$,
$(-1)^k \sum_{j=0}^k \binom{k}{j} x^{k-j} \frac{B_{\ell+j+1}(y)}{\ell+j+1} +
(-1)^\ell \sum_{j=0}^\ell \binom{\ell}{j} x^{\ell-j} \frac{B_{k+j+1}(z)}{k+j+1} =
\frac{(-x)^{k+\ell+1}}{(k+\ell+1)\binom{k+\ell}{k}}$. -/
theorem sun_bernoulli_duality (k l : ℕ) {x y z : R} (hxyz : x + y + z = 1) :
    (-1 : R) ^ k * (∑ j ∈ range (k + 1), (k.choose j : R) * x ^ (k - j) *
        algebraMap ℚ R (1 / ((l + j + 1 : ℕ) : ℚ)) *
        aeval y (Polynomial.bernoulli (l + j + 1))) +
      (-1 : R) ^ l * (∑ j ∈ range (l + 1), (l.choose j : R) * x ^ (l - j) *
        algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ)) *
        aeval z (Polynomial.bernoulli (k + j + 1))) =
      (-x) ^ (k + l + 1) *
        algebraMap ℚ R (1 / (((k + l + 1 : ℕ) : ℚ) * ((k + l).choose k : ℚ))) := by
  have hz_eq : z = 1 - x - y := by linear_combination hxyz
  rw [hz_eq]
  let P : R[X] :=
    C ((-1 : R) ^ k) * (∑ j ∈ range (k + 1),
        C ((k.choose j : R) * x ^ (k - j) * algebraMap ℚ R (1 / ((l + j + 1 : ℕ) : ℚ))) *
          aeval (X : R[X]) (Polynomial.bernoulli (l + j + 1))) +
      C ((-1 : R) ^ l) * (∑ j ∈ range (l + 1),
        C ((l.choose j : R) * x ^ (l - j) * algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ))) *
          aeval (C (1 - x) - X) (Polynomial.bernoulli (k + j + 1)))
  have hP_const := congr_arg (eval y)
    (eq_C_uniformUmbralEval_of_derivative_eq_zero (sunAux_derivative_eq_zero k l x))
  have hLHS : P.eval y =
      (-1 : R) ^ k * (∑ j ∈ range (k + 1), (k.choose j : R) * x ^ (k - j) *
          algebraMap ℚ R (1 / ((l + j + 1 : ℕ) : ℚ)) *
          aeval y (Polynomial.bernoulli (l + j + 1))) +
        (-1 : R) ^ l * (∑ j ∈ range (l + 1), (l.choose j : R) * x ^ (l - j) *
          algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ)) *
          aeval (1 - x - y) (Polynomial.bernoulli (k + j + 1))) := by
    dsimp only [P]
    simp only [eval_add, eval_mul, eval_C, eval_finsetSum, eval_aeval_polyRing, eval_sub, eval_X]
  rw [eval_C] at hP_const
  rw [← hLHS, hP_const]
  rw [map_add, ← smul_eq_C_mul, LinearMap.map_smul, map_sum, smul_eq_mul,
    ← smul_eq_C_mul, LinearMap.map_smul, map_sum, smul_eq_mul]
  have hz1 : ∑ j ∈ range (k + 1), uniformUmbralEval
      (C ((k.choose j : R) * x ^ (k - j) * algebraMap ℚ R (1 / ((l + j + 1 : ℕ) : ℚ))) *
        aeval (X : R[X]) (Polynomial.bernoulli (l + j + 1))) = 0 := by
    refine sum_eq_zero fun j _ ↦ ?_
    rw [← smul_eq_C_mul, LinearMap.map_smul,
      uniformUmbralEval_aeval_bernoulli_X (l + j + 1) (by omega), smul_zero]
  have hz2 : ∑ j ∈ range (l + 1), uniformUmbralEval
      (C ((l.choose j : R) * x ^ (l - j) * algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ))) *
        aeval (C (1 - x) - X) (Polynomial.bernoulli (k + j + 1))) =
      ∑ j ∈ range (l + 1), (l.choose j : R) * x ^ (l - j) *
        algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ)) * (-x) ^ (k + j + 1) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_C_mul, LinearMap.map_smul,
      uniformUmbralEval_aeval_bernoulli_one_sub_sub_X (k + j + 1) x, smul_eq_mul]
  rw [hz1, mul_zero, zero_add, hz2, Finset.mul_sum]
  have hfactor : ∀ j ∈ range (l + 1),
      (-1 : R) ^ l * ((l.choose j : R) * x ^ (l - j) *
          algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ)) * (-x) ^ (k + j + 1)) =
        (-x) ^ (k + l + 1) *
          ((l.choose j : R) * (-1 : R) ^ j * algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ))) := by
    intro j hj
    have hjl : j ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow : (-1 : R) ^ l * x ^ (l - j) * (-x) ^ (k + j + 1) =
        (-x) ^ (k + l + 1) * (-1 : R) ^ j := by
      simp only [← neg_one_mul x, mul_pow]
      have h1 : (-1 : R) ^ l * (-1 : R) ^ (k + j + 1) =
          (-1 : R) ^ (k + l + 1) * (-1 : R) ^ j := by
        rw [← pow_add, ← pow_add, show l + (k + j + 1) = k + l + 1 + j by omega]
      have h2 : x ^ (l - j) * x ^ (k + j + 1) = x ^ (k + l + 1) := by
        rw [← pow_add, show l - j + (k + j + 1) = k + l + 1 by omega]
      calc (-1 : R) ^ l * x ^ (l - j) * ((-1 : R) ^ (k + j + 1) * x ^ (k + j + 1))
        _ = ((-1 : R) ^ l * (-1 : R) ^ (k + j + 1)) * (x ^ (l - j) * x ^ (k + j + 1)) := by ring
        _ = ((-1 : R) ^ (k + l + 1) * (-1 : R) ^ j) * x ^ (k + l + 1) := by rw [h1, h2]
        _ = (-1 : R) ^ (k + l + 1) * x ^ (k + l + 1) * (-1 : R) ^ j := by ring
    calc (-1 : R) ^ l * ((l.choose j : R) * x ^ (l - j) *
            algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ)) * (-x) ^ (k + j + 1))
      _ = ((-1 : R) ^ l * x ^ (l - j) * (-x) ^ (k + j + 1)) *
            ((l.choose j : R) * algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ))) := by ring
      _ = ((-x) ^ (k + l + 1) * (-1 : R) ^ j) *
            ((l.choose j : R) * algebraMap ℚ R (1 / ((k + j + 1 : ℕ) : ℚ))) := by rw [hpow]
      _ = _ := by ring
  rw [sum_congr rfl hfactor, ← Finset.mul_sum, sum_choose_neg_one_pow_div]

/-- Symmetric midpoint specialization of Z.-W. Sun's Bernoulli duality identity over any
commutative $\mathbb{Q}$-algebra $R$: for all $m \in \mathbb{N}$ and $w \in R$,
$\sum_{k=0}^m \binom{m}{k} \frac{B_{m+k+1}((1 - w)/2)}{m + k + 1} w^{m-k} =
\frac{(-1)^{m+1}}{2} \frac{w^{2m+1}}{(2m + 1)\binom{2m}{m}}$. -/
theorem sum_choose_bernoulli_one_sub_div_two (m : ℕ) (w : R) :
    ∑ k ∈ range (m + 1), (m.choose k : R) *
        algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
        aeval (algebraMap ℚ R (1 / 2 : ℚ) * (1 - w)) (Polynomial.bernoulli (m + k + 1)) *
        w ^ (m - k) =
      (-1 : R) ^ (m + 1) *
        algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) *
        w ^ (2 * m + 1) := by
  let y : R := algebraMap ℚ R (1 / 2 : ℚ) * (1 - w)
  have hxyz : w + y + y = 1 := by
    dsimp only [y]
    have h2 : algebraMap ℚ R (1 / 2 : ℚ) + algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
      rw [← map_add]; norm_num
    linear_combination (1 - w) * h2
  have hsun := sun_bernoulli_duality m m hxyz
  have hS : ∑ k ∈ range (m + 1), (m.choose k : R) * w ^ (m - k) *
        algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
        aeval y (Polynomial.bernoulli (m + k + 1)) =
      ∑ k ∈ range (m + 1), (m.choose k : R) *
        algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
        aeval y (Polynomial.bernoulli (m + k + 1)) * w ^ (m - k) :=
    sum_congr rfl fun k _ ↦ by ring
  rw [hS] at hsun
  have hm2 : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hhalf : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hden : algebraMap ℚ R (1 / 2 : ℚ) *
      algebraMap ℚ R (1 / (((m + m + 1 : ℕ) : ℚ) * ((m + m).choose m : ℚ))) =
      algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) := by
    rw [← map_mul]; congr 1; rw [← two_mul m]; ring
  have hpow : (-w) ^ (m + m + 1) = -(w ^ (2 * m + 1)) := by
    rw [← two_mul m, ← neg_one_mul w, mul_pow, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one, neg_one_mul]
  set S : R := ∑ k ∈ range (m + 1), (m.choose k : R) *
      algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
      aeval y (Polynomial.bernoulli (m + k + 1)) * w ^ (m - k)
  calc S
    _ = algebraMap ℚ R (1 / 2 : ℚ) * (-1 : R) ^ m * ((-1 : R) ^ m * S + (-1 : R) ^ m * S) := by
      calc S
        _ = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * ((-1 : R) ^ m * (-1 : R) ^ m) * S := by
          rw [hhalf, hm2, one_mul, one_mul]
        _ = _ := by ring
    _ = algebraMap ℚ R (1 / 2 : ℚ) * (-1 : R) ^ m * (-(w ^ (2 * m + 1)) *
          algebraMap ℚ R (1 / (((m + m + 1 : ℕ) : ℚ) * ((m + m).choose m : ℚ)))) := by
      rw [hsun, hpow]
    _ = -((-1 : R) ^ m) * (algebraMap ℚ R (1 / 2 : ℚ) *
          algebraMap ℚ R (1 / (((m + m + 1 : ℕ) : ℚ) * ((m + m).choose m : ℚ)))) *
          w ^ (2 * m + 1) := by ring
    _ = _ := by rw [hden, pow_succ (-1 : R) m]; ring

end SunBernoulliDuality

section EulerUmbralAndMidpoint

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $R$-linear Euler umbral evaluation functional $\mathcal{L}_{E,z} : R[X] \to R$ centered
at $z \in R$ over a commutative $\mathbb{Q}$-algebra $R$, sending each monomial $X^n$ to the
Euler polynomial value $E_n(z)$. -/
noncomputable def eulerUmbralEval (z : R) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton R R (aeval z (Polynomial.euler n))

/-- Definitional expansion of `Polynomial.eulerUmbralEval` via `Polynomial.lsum`. -/
theorem eulerUmbralEval_def (z : R) :
    eulerUmbralEval z =
      Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton R R (aeval z (Polynomial.euler n)) :=
  rfl

/-- Evaluating `Polynomial.eulerUmbralEval z` on $c X^n$ yields $c E_n(z)$ in $R$. -/
@[simp, grind =]
theorem eulerUmbralEval_monomial (z : R) (n : ℕ) (c : R) :
    eulerUmbralEval z (monomial n c) = c * aeval z (Polynomial.euler n) := by
  simp [eulerUmbralEval, smul_eq_mul]

/-- Evaluating `Polynomial.eulerUmbralEval z` on $X^n \in R[X]$ yields $E_n(z)$ in $R$. -/
@[simp, grind =]
theorem eulerUmbralEval_X_pow (z : R) (n : ℕ) :
    eulerUmbralEval z (X ^ n : R[X]) = aeval z (Polynomial.euler n) := by
  rw [← monomial_one_right_eq_X_pow, eulerUmbralEval_monomial, one_mul]

/-- Evaluating `Polynomial.eulerUmbralEval z` on $X \in R[X]$ yields $E_1(z) = z - 1 / 2$. -/
@[simp, grind =]
theorem eulerUmbralEval_X (z : R) :
    eulerUmbralEval z (X : R[X]) = z - algebraMap ℚ R (1 / 2 : ℚ) := by
  rw [← pow_one (X : R[X]), eulerUmbralEval_X_pow, Polynomial.euler_one]
  simp

/-- Evaluating `Polynomial.eulerUmbralEval z` on a constant polynomial $C(c)$ returns $c$. -/
@[simp, grind =]
theorem eulerUmbralEval_C (z c : R) : eulerUmbralEval z (C c) = c := by
  rw [← monomial_zero_left, eulerUmbralEval_monomial, Polynomial.euler_zero, map_one, mul_one]

/-- Evaluating `Polynomial.eulerUmbralEval z` on $1 \in R[X]$ returns $1 \in R$. -/
@[simp, grind =]
theorem eulerUmbralEval_one (z : R) : eulerUmbralEval z (1 : R[X]) = 1 :=
  eulerUmbralEval_C z 1

/-- Evaluating `Polynomial.eulerUmbralEval z` on $(X + y)^n \in R[X]$ yields $E_n(z + y)$. -/
@[simp, grind =]
theorem eulerUmbralEval_X_add_C_pow (z y : R) (n : ℕ) :
    eulerUmbralEval z ((X + C y) ^ n) = aeval (z + y) (Polynomial.euler n) := by
  rw [add_pow, map_sum, Polynomial.aeval_euler_add]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ k), C_mul_X_pow_eq_monomial,
    eulerUmbralEval_monomial]
  ring

/-- Evaluating `Polynomial.eulerUmbralEval z` on $(y + X)^n \in R[X]$ yields $E_n(z + y)$. -/
@[simp, grind =]
theorem eulerUmbralEval_C_add_X_pow (z y : R) (n : ℕ) :
    eulerUmbralEval z ((C y + X) ^ n) = aeval (z + y) (Polynomial.euler n) := by
  rw [add_comm (C y) X, eulerUmbralEval_X_add_C_pow]

/-- Binomial midpoint identity expressing $\sum_{k=0}^m \binom{m}{k} E_{m+k}(0)$ in terms of
classical Euler numbers $E_{2k}$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem sum_choose_aeval_euler_zero (m : ℕ) :
    ∑ k ∈ range (m + 1), (m.choose k : R) * aeval (0 : R) (Polynomial.euler (m + k)) =
      (-1 : R) ^ m * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m)) *
        ∑ k ∈ range (m + 1), (-1 : R) ^ k * (m.choose k : R) *
          algebraMap ℚ R (eulerNumber (2 * k)) := by
  let h : R := algebraMap ℚ R (1 / 2 : ℚ)
  have hadd : h + h = 1 := by dsimp only [h]; rw [← map_add]; norm_num
  let p : R[X] := (X - C h) ^ m * (1 + (X - C h)) ^ m
  have hp1 : eulerUmbralEval h p =
      ∑ k ∈ range (m + 1), (m.choose k : R) * aeval (0 : R) (Polynomial.euler (m + k)) := by
    have hpoly : p =
        ∑ k ∈ range (m + 1), (m.choose k : R) • (X + C (-h)) ^ (m + k) := by
      dsimp only [p]
      have h1 : (1 + (X - C h) : R[X]) = (X + C (-h)) + 1 := by rw [C_neg]; ring
      have h2 : (X - C h : R[X]) = X + C (-h) := by rw [C_neg]; ring
      rw [h1, h2, add_pow (X + C (-h)) 1 m, Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, ← C_eq_natCast, smul_eq_C_mul, pow_add]
      ring
    rw [hpoly, map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, eulerUmbralEval_X_add_C_pow, smul_eq_mul, add_neg_cancel]
  have hp2 : eulerUmbralEval h p =
      (-1 : R) ^ m * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m)) *
        ∑ k ∈ range (m + 1), (-1 : R) ^ k * (m.choose k : R) *
          algebraMap ℚ R (eulerNumber (2 * k)) := by
    have h1p : (1 + (X - C h) : R[X]) = X + C h := by
      have hC : C (1 : R) - C h = C h := by
        rw [← map_sub]; congr 1; exact sub_eq_of_eq_add hadd.symm
      calc (1 + (X - C h) : R[X]) = X + (C 1 - C h) := by rw [C_1]; ring
        _ = X + C h := by rw [hC]
    have hprod : p = (-1 : R[X]) ^ m * (C (h ^ 2) + (-X ^ 2)) ^ m := by
      dsimp only [p]
      rw [h1p, ← mul_pow, show (X - C h) * (X + C h) = -(C (h ^ 2) + (-X ^ 2)) by
        rw [C_pow]; ring]
      rw [neg_pow]
    have hpoly : p = ∑ k ∈ range (m + 1),
        ((-1 : R) ^ m * (-1 : R) ^ k * (m.choose k : R) * h ^ (2 * (m - k))) • X ^ (2 * k) := by
      rw [hprod, add_comm (C (h ^ 2)) (-X ^ 2), add_pow (-X ^ 2) (C (h ^ 2)) m, Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_C_mul, ← neg_one_mul (X ^ 2 : R[X]), mul_pow, ← pow_mul X 2 k]
      simp only [C_mul, C_pow, C_neg, C_1, C_eq_natCast]
      rw [pow_mul (C h) 2 (m - k)]
      ring
    rw [hpoly, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [LinearMap.map_smul, eulerUmbralEval_X_pow, smul_eq_mul]
    have heval : aeval h (Polynomial.euler (2 * k)) =
        algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * k) * eulerNumber (2 * k)) := by
      dsimp only [h]
      rw [aeval_algebraMap_apply_eq_algebraMap_eval, eulerNumber_def (2 * k)]
      congr 1
      have h2k : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
      field_simp [h2k]
    have hpow2 : h ^ (2 * (m - k)) = algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * (m - k))) := by
      dsimp only [h]
      rw [← map_pow, one_div, inv_pow, ← one_div]
    have hcomb : h ^ (2 * (m - k)) *
        algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * k) * eulerNumber (2 * k)) =
        algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m)) * algebraMap ℚ R (eulerNumber (2 * k)) := by
      rw [hpow2, ← map_mul, ← map_mul]
      congr 1
      have h1 : (2 : ℚ) ^ (2 * (m - k)) * (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ (2 * m) := by
        rw [← pow_add, show 2 * (m - k) + 2 * k = 2 * m by omega]
      have h2k : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
      have h2mk : (2 : ℚ) ^ (2 * (m - k)) ≠ 0 := by positivity
      rw [← h1]
      field_simp [h2k, h2mk]
    calc (-1 : R) ^ m * (-1 : R) ^ k * (m.choose k : R) * h ^ (2 * (m - k)) *
          aeval h (Polynomial.euler (2 * k))
      _ = (-1 : R) ^ m * (-1 : R) ^ k * (m.choose k : R) *
            (h ^ (2 * (m - k)) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * k) * eulerNumber (2 * k))) := by
        rw [heval]; ring
      _ = _ := by rw [hcomb]; ring
  exact hp1.symm.trans hp2

end EulerUmbralAndMidpoint

section TwoSidedFaulhaber

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma sum_choose_mul_pow_add (m : ℕ) (w a : R) :
    ∑ j ∈ range (m + 1), (m.choose j : R) * w ^ (m - j) * a ^ (m + j) =
      (a * (a + w)) ^ m := by
  calc ∑ j ∈ range (m + 1), (m.choose j : R) * w ^ (m - j) * a ^ (m + j)
    _ = a ^ m * ∑ j ∈ range (m + 1), a ^ j * w ^ (m - j) * (m.choose j : R) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ ↦ by rw [pow_add a m j]; ring
    _ = a ^ m * (a + w) ^ m := by rw [add_pow]
    _ = (a * (a + w)) ^ m := by rw [mul_pow]

private lemma cancel_two_pow_mul_inv (k : ℕ) :
    (2 : R) ^ k * algebraMap ℚ R (1 / (2 : ℚ) ^ k) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_pow, ← map_mul,
    mul_one_div_cancel (by positivity : (2 : ℚ) ^ k ≠ 0), map_one]

private lemma midpoint_diff_factor_pow (u w : R) (k : ℕ) :
    (algebraMap ℚ R (1 / 2 : ℚ) * (u - w) *
        (algebraMap ℚ R (1 / 2 : ℚ) * (u - w) + w)) ^ k =
      (-1 : R) ^ k * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * k)) * (w ^ 2 - u ^ 2) ^ k := by
  have h2 : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have h4 : algebraMap ℚ R (1 / 2 : ℚ) ^ 2 = algebraMap ℚ R (1 / 4 : ℚ) := by
    rw [← map_pow]; norm_num
  have huw : algebraMap ℚ R (1 / 2 : ℚ) * (u - w) + w =
      algebraMap ℚ R (1 / 2 : ℚ) * (u + w) := by
    calc algebraMap ℚ R (1 / 2 : ℚ) * (u - w) + w
      _ = algebraMap ℚ R (1 / 2 : ℚ) * (u - w) + w * (algebraMap ℚ R (1 / 2 : ℚ) * 2) := by
        rw [h2, mul_one]
      _ = _ := by ring
  have hprod : algebraMap ℚ R (1 / 2 : ℚ) * (u - w) *
      (algebraMap ℚ R (1 / 2 : ℚ) * (u - w) + w) =
      -(algebraMap ℚ R (1 / 4 : ℚ)) * (w ^ 2 - u ^ 2) := by
    rw [huw]
    calc algebraMap ℚ R (1 / 2 : ℚ) * (u - w) * (algebraMap ℚ R (1 / 2 : ℚ) * (u + w))
      _ = algebraMap ℚ R (1 / 2 : ℚ) ^ 2 * (u ^ 2 - w ^ 2) := by ring
      _ = _ := by rw [h4]; ring
  rw [hprod, mul_pow, neg_pow (algebraMap ℚ R (1 / 4 : ℚ)) k, ← map_pow,
    show (1 / 4 : ℚ) ^ k = 1 / (2 : ℚ) ^ (2 * k) by
      rw [show (1 / 4 : ℚ) = 1 / (2 : ℚ) ^ 2 by norm_num, one_div, one_div, inv_pow, ← pow_mul]]

private lemma solve_from_signed_sum (L C T : R) (m : ℕ)
    (hsun : (-1 : R) ^ m * L + (-1 : R) ^ m * (L + T) = C) :
    L = algebraMap ℚ R (1 / 2 : ℚ) * (-1 : R) ^ m * (C - (-1 : R) ^ m * T) := by
  have hm2 : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hhalf2 : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  calc L
    _ = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * ((-1 : R) ^ m * (-1 : R) ^ m) * L := by
      rw [hhalf2, hm2, one_mul, one_mul]
    _ = algebraMap ℚ R (1 / 2 : ℚ) * (-1 : R) ^ m *
          (((-1 : R) ^ m * L + (-1 : R) ^ m * (L + T)) - (-1 : R) ^ m * T) := by ring
    _ = _ := by rw [hsun]

private lemma sun_shifted_sum_step (d m : ℕ) (w y z ε : R) (c : ℕ → R)
    (hshift : ∀ j ∈ range (m + 1), aeval z (Polynomial.bernoulli (m + j + 1)) =
      aeval y (Polynomial.bernoulli (m + j + 1)) +
        ε * ((m + j + 1 : ℕ) : R) * ∑ i ∈ range d, c i ^ (m + j)) :
    ∑ j ∈ range (m + 1), (m.choose j : R) * w ^ (m - j) *
        algebraMap ℚ R (1 / ((m + j + 1 : ℕ) : ℚ)) *
        aeval z (Polynomial.bernoulli (m + j + 1)) =
      (∑ j ∈ range (m + 1), (m.choose j : R) *
          algebraMap ℚ R (1 / ((m + j + 1 : ℕ) : ℚ)) *
          aeval y (Polynomial.bernoulli (m + j + 1)) * w ^ (m - j)) +
        ε * ∑ i ∈ range d, (c i * (c i + w)) ^ m := by
  have hinv : ∀ n : ℕ, ((n + 1 : ℕ) : R) * algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) = 1 := by
    intro n
    rw [← map_natCast (algebraMap ℚ R) (n + 1), ← map_mul,
      mul_one_div_cancel (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0), map_one]
  have h1 : ∀ j ∈ range (m + 1), (m.choose j : R) * w ^ (m - j) *
        algebraMap ℚ R (1 / ((m + j + 1 : ℕ) : ℚ)) *
        aeval z (Polynomial.bernoulli (m + j + 1)) =
      (m.choose j : R) * algebraMap ℚ R (1 / ((m + j + 1 : ℕ) : ℚ)) *
          aeval y (Polynomial.bernoulli (m + j + 1)) * w ^ (m - j) +
        ∑ i ∈ range d, ε * ((m.choose j : R) * w ^ (m - j) * c i ^ (m + j)) := by
    intro j hj
    calc (m.choose j : R) * w ^ (m - j) * algebraMap ℚ R (1 / ((m + j + 1 : ℕ) : ℚ)) *
          aeval z (Polynomial.bernoulli (m + j + 1))
      _ = (m.choose j : R) * w ^ (m - j) * algebraMap ℚ R (1 / ((m + j + 1 : ℕ) : ℚ)) *
            (aeval y (Polynomial.bernoulli (m + j + 1)) +
              ε * ((m + j + 1 : ℕ) : R) * ∑ i ∈ range d, c i ^ (m + j)) := by rw [hshift j hj]
      _ = (m.choose j : R) * algebraMap ℚ R (1 / ((m + j + 1 : ℕ) : ℚ)) *
            aeval y (Polynomial.bernoulli (m + j + 1)) * w ^ (m - j) +
          ε * (((m + j + 1 : ℕ) : R) * algebraMap ℚ R (1 / ((m + j + 1 : ℕ) : ℚ))) *
            (m.choose j : R) * w ^ (m - j) * ∑ i ∈ range d, c i ^ (m + j) := by ring
      _ = _ := by
        rw [hinv (m + j), mul_one, Finset.mul_sum]
        congr 1
        refine sum_congr rfl fun i _ ↦ by ring
  rw [sum_congr rfl h1, sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_choose_mul_pow_add]

private lemma sum_range_midpoint_pow_eq (d m : ℕ) (w : R) (u c : ℕ → R)
    (hc : ∀ i ∈ range d, c i = algebraMap ℚ R (1 / 2 : ℚ) * (u i - w)) :
    ∑ i ∈ range d, (w ^ 2 - u i ^ 2) ^ m =
      (-1 : R) ^ m * (2 : R) ^ (2 * m) * ∑ i ∈ range d, (c i * (c i + w)) ^ m := by
  have hm2 : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hc i hi, midpoint_diff_factor_pow (u i) w m]
  calc (w ^ 2 - u i ^ 2) ^ m
    _ = ((-1 : R) ^ m * (-1 : R) ^ m) *
          ((2 : R) ^ (2 * m) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m))) * (w ^ 2 - u i ^ 2) ^ m := by
      rw [hm2, cancel_two_pow_mul_inv (2 * m), one_mul, one_mul]
    _ = _ := by ring

private lemma two_sided_bernoulli_main_rhs_const (m : ℕ) (w : R) :
    (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) *
        ((2 * w) ^ (2 * m + 1) *
          algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ)))) =
      algebraMap ℚ R (1 / 2 : ℚ) * (-1 : R) ^ m * (-(w ^ (2 * m + 1)) *
        algebraMap ℚ R (1 / (((m + m + 1 : ℕ) : ℚ) * ((m + m).choose m : ℚ)))) := by
  have hw : (-1 : R) ^ (m + 1) *
      ((2 * w) ^ (2 * m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1))) =
      (-1 : R) ^ m * -(w ^ (2 * m + 1)) := by
    rw [mul_pow]
    have hpow2 : (2 : R) ^ (2 * m + 1) * w ^ (2 * m + 1) *
        algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) = w ^ (2 * m + 1) := by
      calc (2 : R) ^ (2 * m + 1) * w ^ (2 * m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1))
        _ = ((2 : R) ^ (2 * m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1))) *
              w ^ (2 * m + 1) := by ring
        _ = w ^ (2 * m + 1) := by rw [cancel_two_pow_mul_inv (2 * m + 1), one_mul]
    rw [hpow2, pow_succ (-1 : R) m]
    ring
  have hq_eq : algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) =
      algebraMap ℚ R (1 / 2 : ℚ) *
        algebraMap ℚ R (1 / (((m + m + 1 : ℕ) : ℚ) * ((m + m).choose m : ℚ))) := by
    rw [← map_mul]; congr 1; rw [← two_mul m]; ring
  calc _ = ((-1 : R) ^ (m + 1) *
          ((2 * w) ^ (2 * m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)))) *
        algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) := by ring
    _ = _ := by rw [hw, hq_eq]; ring

private lemma two_sided_bernoulli_rhs_half_cancel (m : ℕ) (S : R) :
    (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) *
        ((-1 : R) ^ m * (2 : R) ^ (2 * m) * S) =
      -(algebraMap ℚ R (1 / 2 : ℚ) * S) := by
  have hhalf_pow : algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) =
      algebraMap ℚ R (1 / 2 : ℚ) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m)) := by
    rw [← map_mul]; congr 1; rw [pow_succ (2 : ℚ) (2 * m)]; ring
  have hm2 : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hprod2m : algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m)) * (2 : R) ^ (2 * m) = 1 := by
    rw [mul_comm, cancel_two_pow_mul_inv (2 * m)]
  rw [hhalf_pow]
  calc _ = algebraMap ℚ R (1 / 2 : ℚ) * ((-1 : R) ^ (m + 1) * (-1 : R) ^ m) *
        (algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m)) * (2 : R) ^ (2 * m)) * S := by ring
    _ = _ := by
      rw [pow_succ (-1 : R) m, show (-1 : R) ^ m * -1 * (-1 : R) ^ m =
        -((-1 : R) ^ m * (-1 : R) ^ m) by ring, hm2, hprod2m]
      ring

private lemma two_sided_bernoulli_sun_eq (N : ℤ) (m : ℕ) (w : R) :
    (-1 : R) ^ m * (∑ k ∈ range (m + 1), (m.choose k : R) *
          algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
          aeval (algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w))
            (Polynomial.bernoulli (m + k + 1)) * w ^ (m - k)) +
        (-1 : R) ^ m * (∑ j ∈ range (m + 1), (m.choose j : R) * w ^ (m - j) *
          algebraMap ℚ R (1 / ((m + j + 1 : ℕ) : ℚ)) *
          aeval (algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w) + ((1 - N : ℤ) : R))
            (Polynomial.bernoulli (m + j + 1))) =
      -(w ^ (2 * m + 1)) *
        algebraMap ℚ R (1 / (((m + m + 1 : ℕ) : ℚ) * ((m + m).choose m : ℚ))) := by
  let y : R := algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w)
  let z : R := y + ((1 - N : ℤ) : R)
  have h2 : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hxyz : w + y + z = 1 := by
    dsimp only [z, y]
    calc w + algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w) +
          (algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w) + ((1 - N : ℤ) : R))
      _ = (algebraMap ℚ R (1 / 2 : ℚ) * 2 - 1) * ((N : R) - w) + 1 := by push_cast; ring
      _ = 1 := by rw [h2]; ring
  have hsun := sun_bernoulli_duality m m hxyz
  rw [show (-w) ^ (m + m + 1) = -(w ^ (2 * m + 1)) by
    rw [← two_mul m, ← neg_one_mul w, mul_pow, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one, neg_one_mul]] at hsun
  have hcomm : ∑ k ∈ range (m + 1), (m.choose k : R) * w ^ (m - k) *
        algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
        aeval y (Polynomial.bernoulli (m + k + 1)) =
      ∑ k ∈ range (m + 1), (m.choose k : R) *
        algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
        aeval y (Polynomial.bernoulli (m + k + 1)) * w ^ (m - k) :=
    sum_congr rfl fun k _ ↦ by ring
  simpa only [y, z, hcomm] using hsun

private lemma two_sided_bernoulli_identity_neg {N : ℤ} (hN : N < 1) (m : ℕ) (w : R) :
    ∑ k ∈ range (m + 1), (m.choose k : R) *
        algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
        aeval (algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w))
          (Polynomial.bernoulli (m + k + 1)) * w ^ (m - k) =
      (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) *
        ((2 * w) ^ (2 * m + 1) *
            algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) -
          (Int.sign (N - 1) : R) *
            ∑ k ∈ Finset.Icc 1 (N - 1).natAbs,
              (w ^ 2 - (((N - 1).natAbs : R) - 2 * (k : R) + 1) ^ 2) ^ m) := by
  let y : R := algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w)
  let z : R := y + ((1 - N : ℤ) : R)
  have h2 : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hsign : (N - 1).sign = -1 := Int.sign_eq_neg_one_iff_neg.mpr (by omega)
  set d : ℕ := (N - 1).natAbs
  have hdZ : (1 - N : ℤ) = (d : ℤ) := by
    have hna := Int.ofNat_natAbs_of_nonpos (by omega : N - 1 ≤ 0)
    omega
  have hNd : (N : R) = 1 - (d : R) := by
    have hNZ : N = 1 - (d : ℤ) := by omega
    rw [hNZ]; push_cast; rfl
  have hsum_z := sun_shifted_sum_step d m w y z (1 : R) (fun i ↦ y + (i : R)) fun j _ ↦ by
    have hz_d : z = y + (d : R) := by dsimp only [z]; rw [hdZ]; push_cast; rfl
    have hsub := aeval_bernoulli_add_natCast_sub d (m + j + 1) y
    rw [hz_d, one_mul]
    simpa [Nat.add_sub_cancel] using sub_eq_iff_eq_add'.mp hsub
  have hsun := two_sided_bernoulli_sun_eq N m w
  change (-1 : R) ^ m * _ + (-1 : R) ^ m * _ = _ at hsun
  rw [hsum_z] at hsun
  have hlhs := solve_from_signed_sum _ _ _ m hsun
  have hIcc : ∑ k ∈ Finset.Icc 1 d, (w ^ 2 - ((d : R) - 2 * (k : R) + 1) ^ 2) ^ m =
      (-1 : R) ^ m * (2 : R) ^ (2 * m) *
        ∑ i ∈ range d, ((y + (i : R)) * ((y + (i : R)) + w)) ^ m := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      ← Finset.sum_range_reflect]
    have href : ∑ i ∈ range d, (w ^ 2 - ((d : R) - 2 * ((1 + (d - 1 - i) : ℕ) : R) + 1) ^ 2) ^ m =
        ∑ i ∈ range d, (w ^ 2 - (1 - (d : R) + 2 * (i : R)) ^ 2) ^ m := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hid : i < d := mem_range.mp hi
      have hcast_k : ((1 + (d - 1 - i) : ℕ) : R) = (d : R) - (i : R) := by
        rw [show 1 + (d - 1 - i) = d - i by omega, Nat.cast_sub hid.le]
      rw [show (d : R) - 2 * ((1 + (d - 1 - i) : ℕ) : R) + 1 = 1 - (d : R) + 2 * (i : R) by
        rw [hcast_k]; ring]
    rw [href]
    refine sum_range_midpoint_pow_eq d m w (fun i ↦ 1 - (d : R) + 2 * (i : R))
      (fun i ↦ y + (i : R)) fun i _ ↦ ?_
    dsimp only [y]; rw [hNd]
    calc (algebraMap ℚ R (1 / 2 : ℚ)) * ((1 - (d : R)) - w) + (i : R)
      _ = (algebraMap ℚ R (1 / 2 : ℚ)) * ((1 - (d : R)) - w) +
            (i : R) * ((algebraMap ℚ R (1 / 2 : ℚ)) * 2) := by rw [h2, mul_one]
      _ = _ := by ring
  conv_rhs => rw [hsign, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add, mul_add,
    two_sided_bernoulli_main_rhs_const]
  rw [hlhs, one_mul, sub_eq_add_neg, mul_add]
  congr 1
  rw [hIcc, two_sided_bernoulli_rhs_half_cancel]
  have hm2 : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  set S : R := ∑ i ∈ range d, ((y + (i : R)) * ((y + (i : R)) + w)) ^ m
  calc algebraMap ℚ R (1 / 2 : ℚ) * (-1 : R) ^ m * -((-1 : R) ^ m * S)
    _ = -(algebraMap ℚ R (1 / 2 : ℚ) * ((-1 : R) ^ m * (-1 : R) ^ m) * S) := by ring
    _ = -(algebraMap ℚ R (1 / 2 : ℚ) * S) := by rw [hm2, mul_one]

private lemma two_sided_bernoulli_identity_pos {N : ℤ} (hN : 1 < N) (m : ℕ) (w : R) :
    ∑ k ∈ range (m + 1), (m.choose k : R) *
        algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
        aeval (algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w))
          (Polynomial.bernoulli (m + k + 1)) * w ^ (m - k) =
      (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) *
        ((2 * w) ^ (2 * m + 1) *
            algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) -
          (Int.sign (N - 1) : R) *
            ∑ k ∈ Finset.Icc 1 (N - 1).natAbs,
              (w ^ 2 - (((N - 1).natAbs : R) - 2 * (k : R) + 1) ^ 2) ^ m) := by
  let y : R := algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w)
  let z : R := y + ((1 - N : ℤ) : R)
  have h2 : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hsign : (N - 1).sign = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
  set d : ℕ := (N - 1).natAbs
  have hNd : (N : R) = 1 + (d : R) := by
    have hna := Int.natAbs_of_nonneg (by omega : 0 ≤ N - 1)
    have hNZ : N = 1 + (d : ℤ) := by omega
    rw [hNZ]; push_cast; rfl
  have hsum_z := sun_shifted_sum_step d m w y z (-1 : R) (fun i ↦ y - (i : R) - 1) fun j _ ↦ by
    have hz_d : z = y - (d : R) := by
      have hna := Int.natAbs_of_nonneg (by omega : 0 ≤ N - 1)
      dsimp only [z]
      rw [show 1 - N = -(d : ℤ) by omega]; push_cast; ring
    have hsub := aeval_bernoulli_sub_natCast_sub d (m + j + 1) y
    rw [← hz_d] at hsub
    calc aeval z (Polynomial.bernoulli (m + j + 1))
      _ = (aeval z (Polynomial.bernoulli (m + j + 1)) -
            aeval y (Polynomial.bernoulli (m + j + 1))) +
          aeval y (Polynomial.bernoulli (m + j + 1)) := by ring
      _ = aeval y (Polynomial.bernoulli (m + j + 1)) +
            (-1 : R) * ((m + j + 1 : ℕ) : R) * ∑ i ∈ range d, (y - (i : R) - 1) ^ (m + j) := by
        rw [hsub, Nat.add_sub_cancel]; ring
  have hsun := two_sided_bernoulli_sun_eq N m w
  change (-1 : R) ^ m * _ + (-1 : R) ^ m * _ = _ at hsun
  rw [hsum_z] at hsun
  have hlhs := solve_from_signed_sum _ _ _ m hsun
  have hIcc : ∑ k ∈ Finset.Icc 1 d, (w ^ 2 - ((d : R) - 2 * (k : R) + 1) ^ 2) ^ m =
      (-1 : R) ^ m * (2 : R) ^ (2 * m) *
        ∑ i ∈ range d, ((y - (i : R) - 1) * ((y - (i : R) - 1) + w)) ^ m := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hshift_u : ∑ i ∈ range d, (w ^ 2 - ((d : R) - 2 * ((1 + i : ℕ) : R) + 1) ^ 2) ^ m =
        ∑ i ∈ range d, (w ^ 2 - ((d : R) - 2 * (i : R) - 1) ^ 2) ^ m := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show (d : R) - 2 * ((1 + i : ℕ) : R) + 1 = (d : R) - 2 * (i : R) - 1 by
        push_cast; ring]
    rw [hshift_u]
    refine sum_range_midpoint_pow_eq d m w (fun i ↦ (d : R) - 2 * (i : R) - 1)
      (fun i ↦ y - (i : R) - 1) fun i _ ↦ ?_
    dsimp only [y]; rw [hNd]
    calc (algebraMap ℚ R (1 / 2 : ℚ)) * ((1 + (d : R)) - w) - (i : R) - 1
      _ = (algebraMap ℚ R (1 / 2 : ℚ)) * ((1 + (d : R)) - w) -
            ((i : R) + 1) * ((algebraMap ℚ R (1 / 2 : ℚ)) * 2) := by rw [h2, mul_one]; ring
      _ = _ := by ring
  conv_rhs => rw [hsign, Int.cast_one, one_mul, mul_sub, two_sided_bernoulli_main_rhs_const]
  rw [hlhs, mul_sub]
  congr 1
  rw [hIcc, two_sided_bernoulli_rhs_half_cancel]
  have hm2 : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  set S : R := ∑ i ∈ range d, ((y - (i : R) - 1) * ((y - (i : R) - 1) + w)) ^ m
  calc algebraMap ℚ R (1 / 2 : ℚ) * (-1 : R) ^ m * ((-1 : R) ^ m * (-1 * S))
    _ = -(algebraMap ℚ R (1 / 2 : ℚ) * ((-1 : R) ^ m * (-1 : R) ^ m) * S) := by ring
    _ = -(algebraMap ℚ R (1 / 2 : ℚ) * S) := by rw [hm2, mul_one]

/-- General two-sided Bernoulli–Faulhaber polynomial identity over any commutative
$\mathbb{Q}$-algebra $R$: for all $N \in \mathbb{Z}$, $m \in \mathbb{N}$, and $w \in R$,
$\sum_{k=0}^m \binom{m}{k} \frac{B_{m+k+1}((N - w)/2)}{m + k + 1} w^{m-k} =
\frac{(-1)^{m+1}}{2^{2m+1}} \bigl[\frac{(2w)^{2m+1}}{2(2m + 1)\binom{2m}{m}} -
\mathrm{sign}(N - 1) \sum_{k=1}^{\lvert N - 1 \rvert}
(w^2 - (\lvert N - 1 \rvert - 2k + 1)^2)^m\bigr]$. -/
theorem two_sided_bernoulli_identity (N : ℤ) (m : ℕ) (w : R) :
    ∑ k ∈ range (m + 1), (m.choose k : R) *
        algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
        aeval (algebraMap ℚ R (1 / 2 : ℚ) * ((N : R) - w))
          (Polynomial.bernoulli (m + k + 1)) * w ^ (m - k) =
      (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) *
        ((2 * w) ^ (2 * m + 1) *
            algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) -
          (Int.sign (N - 1) : R) *
            ∑ k ∈ Finset.Icc 1 (N - 1).natAbs,
              (w ^ 2 - (((N - 1).natAbs : R) - 2 * (k : R) + 1) ^ 2) ^ m) := by
  rcases Int.lt_trichotomy N 1 with hN_lt | rfl | hN_gt
  · exact two_sided_bernoulli_identity_neg hN_lt m w
  · simp only [sub_self, Int.sign_zero, Int.cast_zero, Int.natAbs_zero, Nat.cast_zero,
      zero_mul, sub_zero]
    rw [show algebraMap ℚ R (1 / 2 : ℚ) * (((1 : ℤ) : R) - w) =
        algebraMap ℚ R (1 / 2 : ℚ) * (1 - w) by push_cast; rfl,
      sum_choose_bernoulli_one_sub_div_two]
    have hpow2 : (2 * w) ^ (2 * m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) =
        w ^ (2 * m + 1) := by
      rw [mul_pow]
      calc (2 : R) ^ (2 * m + 1) * w ^ (2 * m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1))
        _ = ((2 : R) ^ (2 * m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1))) *
              w ^ (2 * m + 1) := by ring
        _ = w ^ (2 * m + 1) := by rw [cancel_two_pow_mul_inv (2 * m + 1), one_mul]
    calc (-1 : R) ^ (m + 1) *
          algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) *
          w ^ (2 * m + 1)
      _ = (-1 : R) ^ (m + 1) *
            ((2 * w) ^ (2 * m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1))) *
            algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) := by
        rw [hpow2]; ring
      _ = _ := by ring
  · exact two_sided_bernoulli_identity_pos hN_gt m w

/-- Two-sided Faulhaber power-sum formula over any commutative $\mathbb{Q}$-algebra $R$: for all
$m, n \in \mathbb{N}$ with $n \ge 1$,
$\sum_{k=1}^{n-1} k^m (n - k)^m = \frac{n^{2m+1}}{(2m + 1)\binom{2m}{m}} +
2 (-1)^m \sum_{k=0}^m \binom{m}{k} \frac{B_{m+k+1}}{m + k + 1} n^{m-k}$. -/
theorem sum_Icc_pow_mul_sub_eq_bernoulli (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (k : R) ^ m * ((n : R) - (k : R)) ^ m =
      algebraMap ℚ R (1 / (((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) *
          (n : R) ^ (2 * m + 1) +
        2 * (-1 : R) ^ m * ∑ k ∈ range (m + 1), (m.choose k : R) *
          algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) *
          (n : R) ^ (m - k) := by
  have hB0 : ∀ k : ℕ, algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
      aeval (0 : R) (Polynomial.bernoulli (m + k + 1)) =
      algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) := fun k ↦ by
    have hb : aeval (0 : R) (Polynomial.bernoulli (m + k + 1)) =
        algebraMap ℚ R (_root_.bernoulli (m + k + 1)) := by
      rw [← eval_map_algebraMap, Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero]
    rw [hb, ← map_mul, one_div, inv_mul_eq_div]
  have hm_sq : (-1 : R) ^ m * (-1 : R) ^ (m + 1) = -1 := by
    rw [pow_succ (-1 : R) m, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  have h2const : (2 : R) *
      algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) =
      algebraMap ℚ R (1 / (((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; congr 1; ring
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), sum_empty,
      Nat.cast_one]
    have hmid := sum_choose_bernoulli_one_sub_div_two (R := R) m 1
    rw [sub_self, mul_zero, one_pow, mul_one] at hmid
    have hsum_eq : ∑ k ∈ range (m + 1), (m.choose k : R) *
          algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) *
          (1 : R) ^ (m - k) =
        ∑ k ∈ range (m + 1), (m.choose k : R) *
          algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
          aeval (0 : R) (Polynomial.bernoulli (m + k + 1)) * (1 : R) ^ (m - k) :=
      sum_congr rfl fun k _ ↦ by
        rw [mul_assoc (m.choose k : R) (algebraMap ℚ R _), ← hB0 k]; ring
    rw [hsum_eq, hmid]
    calc (0 : R)
      _ = algebraMap ℚ R (1 / (((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) +
            ((-1 : R) ^ m * (-1 : R) ^ (m + 1)) *
              ((2 : R) * algebraMap ℚ R
                (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ)))) := by
        rw [hm_sq, h2const]; ring
      _ = _ := by rw [one_pow]; ring
  · have hthm := two_sided_bernoulli_identity (R := R) (n : ℤ) m (n : R)
    have hzero : algebraMap ℚ R (1 / 2 : ℚ) * (((n : ℤ) : R) - (n : R)) = 0 := by
      rw [Int.cast_natCast, sub_self, mul_zero]
    have hsign : ((n : ℤ) - 1).sign = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
    have hnatAbs : ((n : ℤ) - 1).natAbs = n - 1 := by
      exact_mod_cast Int.natAbs_of_nonneg (by omega : 0 ≤ (n : ℤ) - 1)
    have hLHS : ∑ k ∈ range (m + 1), (m.choose k : R) *
          algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
          aeval (algebraMap ℚ R (1 / 2 : ℚ) * (((n : ℤ) : R) - (n : R)))
            (Polynomial.bernoulli (m + k + 1)) * (n : R) ^ (m - k) =
        ∑ k ∈ range (m + 1), (m.choose k : R) *
          algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) *
          (n : R) ^ (m - k) := by
      rw [hzero]
      exact sum_congr rfl fun k _ ↦ by rw [mul_assoc (m.choose k : R), hB0 k]
    have hIcc_eq : ∑ k ∈ Finset.Icc 1 (n - 1),
          ((n : R) ^ 2 - (((n - 1 : ℕ) : R) - 2 * (k : R) + 1) ^ 2) ^ m =
        (4 : R) ^ m * ∑ k ∈ Finset.Icc 1 (n - 1), (k : R) ^ m * ((n : R) - (k : R)) ^ m := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_sub hn, Nat.cast_one]
      have hid : (n : R) ^ 2 - (((n : R) - 1) - 2 * (k : R) + 1) ^ 2 =
          4 * ((k : R) * ((n : R) - (k : R))) := by ring
      rw [hid, mul_pow, mul_pow]
    rw [hLHS, hsign, hnatAbs, Int.cast_one, one_mul, hIcc_eq] at hthm
    have h2pow : (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) *
        ((2 * (n : R)) ^ (2 * m + 1) *
          algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ)))) =
        (-1 : R) ^ (m + 1) *
          algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) *
          (n : R) ^ (2 * m + 1) := by
      rw [mul_pow]
      calc (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) *
            ((2 : R) ^ (2 * m + 1) * (n : R) ^ (2 * m + 1) *
              algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))))
        _ = (-1 : R) ^ (m + 1) *
              ((2 : R) ^ (2 * m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1))) *
              algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) *
              (n : R) ^ (2 * m + 1) := by ring
        _ = _ := by rw [cancel_two_pow_mul_inv (2 * m + 1), mul_one]
    have h4pow : (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) *
        ((4 : R) ^ m * ∑ k ∈ Finset.Icc 1 (n - 1), (k : R) ^ m * ((n : R) - (k : R)) ^ m) =
        (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / 2 : ℚ) *
          ∑ k ∈ Finset.Icc 1 (n - 1), (k : R) ^ m * ((n : R) - (k : R)) ^ m := by
      have h4_eq : algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) * (4 : R) ^ m =
          algebraMap ℚ R (1 / 2 : ℚ) := by
        rw [← map_ofNat (algebraMap ℚ R) 4, ← map_pow, ← map_mul]
        congr 1
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ (2 : ℚ) (2 * m)]
        field_simp [(by positivity : (2 : ℚ) ^ (2 * m) ≠ 0)]
      calc _ = (-1 : R) ^ (m + 1) * (algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m + 1)) * (4 : R) ^ m) *
              ∑ k ∈ Finset.Icc 1 (n - 1), (k : R) ^ m * ((n : R) - (k : R)) ^ m := by ring
        _ = _ := by rw [h4_eq]
    have h2half : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    have hcomb := congr_arg (2 * (-1 : R) ^ m * ·) hthm
    rw [mul_sub, h2pow, h4pow] at hcomb
    have hstep : 2 * (-1 : R) ^ m *
        ((-1 : R) ^ (m + 1) *
            algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) *
            (n : R) ^ (2 * m + 1) -
          (-1 : R) ^ (m + 1) * algebraMap ℚ R (1 / 2 : ℚ) *
            ∑ k ∈ Finset.Icc 1 (n - 1), (k : R) ^ m * ((n : R) - (k : R)) ^ m) =
        -(algebraMap ℚ R (1 / (((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) *
            (n : R) ^ (2 * m + 1)) +
          ∑ k ∈ Finset.Icc 1 (n - 1), (k : R) ^ m * ((n : R) - (k : R)) ^ m := by
      calc _ = ((-1 : R) ^ m * (-1 : R) ^ (m + 1)) *
              ((2 : R) *
                algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ)))) *
              (n : R) ^ (2 * m + 1) -
            ((-1 : R) ^ m * (-1 : R) ^ (m + 1)) * ((2 : R) * algebraMap ℚ R (1 / 2 : ℚ)) *
              ∑ k ∈ Finset.Icc 1 (n - 1), (k : R) ^ m * ((n : R) - (k : R)) ^ m := by ring
        _ = _ := by rw [hm_sq, h2const, h2half]; ring
    rw [hstep] at hcomb
    linear_combination -hcomb

/-- Half-integer Euler-number specialization over any commutative $\mathbb{Q}$-algebra $R$: for
all $m \in \mathbb{N}$,
$(-1)^{m+1} \sum_{k=0}^m \binom{m}{k} \frac{B_{m+k+1}}{m + k + 1} 2^k =
\frac{1}{2^{m+2}(2m + 1)\binom{2m}{m}} +
\frac{1}{2^{3m+2}} \sum_{k=0}^m (-1)^k \binom{m}{k} E_{2k}$. -/
theorem sum_choose_bernoulli_div_mul_two_pow_eq_euler (m : ℕ) :
    (-1 : R) ^ (m + 1) * ∑ k ∈ range (m + 1), (m.choose k : R) *
        algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) * (2 : R) ^ k =
      algebraMap ℚ R (1 / ((2 : ℚ) ^ (m + 2) * ((2 * m + 1 : ℕ) : ℚ) *
          ((2 * m).choose m : ℚ))) +
        algebraMap ℚ R (1 / (2 : ℚ) ^ (3 * m + 2)) *
          ∑ k ∈ range (m + 1), (-1 : R) ^ k * (m.choose k : R) *
            algebraMap ℚ R (eulerNumber (2 * k)) := by
  have hterm : ∀ k : ℕ,
      (m.choose k : R) *
        algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) * (2 : R) ^ k =
      algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 1)) *
        ((m.choose k : R) *
          algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ))) -
      algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 2)) *
        ((m.choose k : R) * aeval (0 : R) (Polynomial.euler (m + k))) := fun k ↦ by
    have h2k_cast : (2 : R) ^ k = algebraMap ℚ R ((2 : ℚ) ^ k) := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_pow]
    have hq : _root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ) * (2 : ℚ) ^ k =
        1 / (2 : ℚ) ^ (m + 1) *
          (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) -
        1 / (2 : ℚ) ^ (m + 2) *
          (-(2 * ((2 : ℚ) ^ (m + k + 1) - 1) / (m + k + 1 : ℚ)) *
            _root_.bernoulli (m + k + 1)) := by
      have hm1 : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
      have hmk : ((m + k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hpow : (2 : ℚ) ^ (m + k + 1) = (2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ k := by
        rw [← pow_add, show m + 1 + k = m + k + 1 by omega]
      rw [show (2 : ℚ) ^ (m + 2) = 2 * (2 : ℚ) ^ (m + 1) by rw [pow_succ]; ring, hpow]
      push_cast
      field_simp [hm1, hmk]
      ring
    calc (m.choose k : R) *
          algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) * (2 : R) ^ k
      _ = (m.choose k : R) *
            algebraMap ℚ R
              (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ) * (2 : ℚ) ^ k) := by
        rw [h2k_cast, mul_assoc, ← map_mul]
      _ = (m.choose k : R) * (algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 1) *
              (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ))) -
            algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 2) *
              (-(2 * ((2 : ℚ) ^ (m + k + 1) - 1) / (m + k + 1 : ℚ)) *
                _root_.bernoulli (m + k + 1)))) := by
        rw [hq, map_sub]
      _ = _ := by
        rw [Polynomial.aeval_euler_zero, map_mul, map_mul]; push_cast; ring
  rw [sum_congr rfl fun k _ ↦ hterm k, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmid := sum_choose_bernoulli_one_sub_div_two (R := R) m 1
  rw [sub_self, mul_zero, one_pow] at hmid
  have hB0 : ∑ k ∈ range (m + 1), (m.choose k : R) *
        algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) =
      (-1 : R) ^ (m + 1) *
        algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) := by
    have h1 : ∑ k ∈ range (m + 1), (m.choose k : R) *
          algebraMap ℚ R (_root_.bernoulli (m + k + 1) / ((m + k + 1 : ℕ) : ℚ)) =
        ∑ k ∈ range (m + 1), (m.choose k : R) *
          algebraMap ℚ R (1 / ((m + k + 1 : ℕ) : ℚ)) *
          aeval (0 : R) (Polynomial.bernoulli (m + k + 1)) * (1 : R) ^ (m - k) := by
      refine sum_congr rfl fun k _ ↦ ?_
      have hb : aeval (0 : R) (Polynomial.bernoulli (m + k + 1)) =
          algebraMap ℚ R (_root_.bernoulli (m + k + 1)) := by
        rw [← eval_map_algebraMap, Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero]
      rw [hb, one_pow, mul_one, mul_assoc (m.choose k : R), ← map_mul, one_div, inv_mul_eq_div]
    rw [h1, hmid, mul_one]
  rw [hB0, sum_choose_aeval_euler_zero]
  have hm1_sq : (-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hm_prod : (-1 : R) ^ (m + 1) * (-1 : R) ^ m = -1 := by
    rw [pow_succ (-1 : R) m, mul_right_comm,
      show (-1 : R) ^ m * (-1 : R) ^ m = 1 by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow], one_mul]
  have h1 : algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 1)) *
      algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))) =
      algebraMap ℚ R (1 / ((2 : ℚ) ^ (m + 2) * ((2 * m + 1 : ℕ) : ℚ) *
        ((2 * m).choose m : ℚ))) := by
    rw [← map_mul]; congr 1; rw [pow_succ (2 : ℚ) (m + 1)]; ring
  have h2 : algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 2)) *
      algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m)) =
      algebraMap ℚ R (1 / (2 : ℚ) ^ (3 * m + 2)) := by
    rw [← map_mul]; congr 1
    rw [one_div_mul_one_div, ← pow_add (2 : ℚ), show m + 2 + 2 * m = 3 * m + 2 by omega]
  rw [mul_sub]
  calc (-1 : R) ^ (m + 1) * (algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 1)) *
          ((-1 : R) ^ (m + 1) *
            algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ))))) -
        (-1 : R) ^ (m + 1) * (algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 2)) *
          ((-1 : R) ^ m * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m)) *
            ∑ k ∈ range (m + 1), (-1 : R) ^ k * (m.choose k : R) *
              algebraMap ℚ R (eulerNumber (2 * k))))
    _ = ((-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1)) *
          (algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 1)) *
            algebraMap ℚ R (1 / (2 * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).choose m : ℚ)))) -
        ((-1 : R) ^ (m + 1) * (-1 : R) ^ m) *
          (algebraMap ℚ R (1 / (2 : ℚ) ^ (m + 2)) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * m))) *
          ∑ k ∈ range (m + 1), (-1 : R) ^ k * (m.choose k : R) *
            algebraMap ℚ R (eulerNumber (2 * k)) := by ring
    _ = _ := by rw [hm1_sq, h1, hm_prod, h2]; ring

/-- Concrete non-vacuity witness for `Polynomial.two_sided_bernoulli_identity` at negative integer
$N = -2$, $m = 2$, and non-integer rational $w = 3 / 5$, where both sides equal
$-416723 / 500000$. -/
theorem two_sided_bernoulli_identity_neg_two_witness :
    ∑ k ∈ range 3, ((2 : ℕ).choose k : ℚ) * (1 / ((2 + k + 1 : ℕ) : ℚ)) *
        aeval (1 / 2 * ((-2 : ℤ) - (3 / 5 : ℚ))) (Polynomial.bernoulli (2 + k + 1)) *
        (3 / 5 : ℚ) ^ (2 - k) = -416723 / 500000 ∧
      (-1 : ℚ) ^ 3 * (1 / 2 ^ 5) * ((2 * (3 / 5 : ℚ)) ^ 5 * (1 / (2 * 5 * 6)) -
        ((-2 - 1 : ℤ).sign : ℚ) * ∑ k ∈ Finset.Icc 1 (-2 - 1 : ℤ).natAbs,
          ((3 / 5 : ℚ) ^ 2 - (((-2 - 1 : ℤ).natAbs : ℚ) - 2 * k + 1) ^ 2) ^ 2) =
        -416723 / 500000 := by
  have h := two_sided_bernoulli_identity (R := ℚ) (-2 : ℤ) 2 (3 / 5 : ℚ)
  have hrhs : (-1 : ℚ) ^ 3 * (1 / 2 ^ 5) * ((2 * (3 / 5 : ℚ)) ^ 5 * (1 / (2 * 5 * 6)) -
      ((-2 - 1 : ℤ).sign : ℚ) * ∑ k ∈ Finset.Icc 1 (-2 - 1 : ℤ).natAbs,
        ((3 / 5 : ℚ) ^ 2 - (((-2 - 1 : ℤ).natAbs : ℚ) - 2 * k + 1) ^ 2) ^ 2) =
      -416723 / 500000 := by
    have hIcc : Finset.Icc 1 ((-2 - 1 : ℤ).natAbs) = {1, 2, 3} := by decide
    have hsign : ((-2 - 1 : ℤ).sign : ℚ) = -1 := by decide
    have habs : ((-2 - 1 : ℤ).natAbs : ℚ) = 3 := by decide
    rw [hIcc, hsign, habs]
    norm_num [sum_insert, sum_singleton]
  refine ⟨?_, hrhs⟩
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using h.trans hrhs

/-- Concrete non-vacuity witness for `Polynomial.sum_Icc_pow_mul_sub_eq_bernoulli` at
$m = 2$, $n = 5$ ($1^2 \cdot 4^2 + 2^2 \cdot 3^2 + 3^2 \cdot 2^2 + 4^2 \cdot 1^2 = 104$) and
for `Polynomial.sum_choose_bernoulli_div_mul_two_pow_eq_euler` at $m = 2$ (both sides $1 / 30$). -/
theorem sum_Icc_and_euler_bridge_witness :
    ∑ k ∈ Finset.Icc (1 : ℕ) 4, (k : ℚ) ^ 2 * (5 - (k : ℚ)) ^ 2 = 104 ∧
      algebraMap ℚ ℚ (1 / (5 * 6 : ℚ)) * (5 : ℚ) ^ 5 +
        2 * (-1 : ℚ) ^ 2 * ∑ k ∈ range 3, ((2 : ℕ).choose k : ℚ) *
          (_root_.bernoulli (2 + k + 1) / ((2 + k + 1 : ℕ) : ℚ)) * (5 : ℚ) ^ (2 - k) = 104 ∧
      (-1 : ℚ) ^ 3 * ∑ k ∈ range 3, ((2 : ℕ).choose k : ℚ) *
          (_root_.bernoulli (2 + k + 1) / ((2 + k + 1 : ℕ) : ℚ)) * (2 : ℚ) ^ k = 1 / 30 := by
  have h1 : ∑ k ∈ Finset.Icc (1 : ℕ) 4, (k : ℚ) ^ 2 * (5 - (k : ℚ)) ^ 2 = 104 := by
    have hIcc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]; norm_num [sum_insert, sum_singleton]
  have h2 := sum_Icc_pow_mul_sub_eq_bernoulli (R := ℚ) 2 (n := 5) (by omega)
  have hc42 : ((2 * 2).choose 2 : ℚ) = 6 := by decide
  have h3 := sum_choose_bernoulli_div_mul_two_pow_eq_euler (R := ℚ) 2
  have heuler : (1 / ((2 : ℚ) ^ 4 * 5 * ((4 : ℕ).choose 2 : ℚ))) +
      (1 / (2 : ℚ) ^ 8) * ∑ k ∈ range 3, (-1 : ℚ) ^ k * ((2 : ℕ).choose k : ℚ) *
        eulerNumber (2 * k) = 1 / 30 := by
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [mul_zero, mul_one, eulerNumber_zero, eulerNumber_two]
    norm_num [Nat.choose_succ_succ, eulerNumber_four]
  refine ⟨h1, ?_, ?_⟩
  · rw [hc42] at h2
    simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat,
      Algebra.algebraMap_self, RingHom.id_apply] at h2 ⊢
    rw [h1] at h2
    exact h2.symm
  · simp only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat, Algebra.algebraMap_self,
      RingHom.id_apply] at h3
    exact h3.trans heuler

end TwoSidedFaulhaber

end Polynomial
