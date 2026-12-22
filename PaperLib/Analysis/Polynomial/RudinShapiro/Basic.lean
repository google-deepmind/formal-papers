module

public import PaperLib.Analysis.Polynomial.Flat
public import PaperLib.Computability.AutomaticSequence.RudinShapiro

/-!
# Unimodular Polynomials and Rudin–Shapiro Algebraic Identities

This module develops the unit-circle algebraic and norm theory of the Rudin–Shapiro polynomials
$P_k, Q_k \in \mathbb{C}[X]$ built on `Polynomial.IsUnimodularPoly` and
`Polynomial.IsLittlewoodPoly` from `PaperLib.Analysis.Polynomial.Flat`:
lifting `TauCeti.rudinShapiroPolyP` and `TauCeti.rudinShapiroPolyQ` to $\mathbb{C}[X]$,
coefficient, degree, unimodularity, Littlewood shift, and conjugation laws, the unit-circle
parallelogram identity $|P_k(z)|^2 + |Q_k(z)|^2 = 2^{k+1}$ ($|z| = 1$), exact signed
reversal-negation identities $Q_k(-z) = (-1)^{k-1} P_k^{\mathrm{rev}}(z)$ and
$P_k(-z) = (-1)^k Q_k^{\mathrm{rev}}(z)$ ($k \ge 1$), antipodal modulus symmetry
$|Q_k(-z)| = |P_k(z)|$, and equality of $L^q(\mathbb{T})$ norms and Mahler measures for $P_k$
and $Q_k$.

## Main declarations

- `Polynomial.rudinShapiroP`, `Polynomial.rudinShapiroQ`, `Polynomial.rudinShapiroP_def`,
  `Polynomial.rudinShapiroQ_def`, `Polynomial.rudinShapiroP_zero`,
  `Polynomial.rudinShapiroQ_zero`, `Polynomial.rudinShapiroP_succ`,
  `Polynomial.rudinShapiroQ_succ`, `Polynomial.eval_rudinShapiroP`,
  `Polynomial.eval_rudinShapiroQ`, `Polynomial.coeff_rudinShapiroP`,
  `Polynomial.coeff_rudinShapiroQ`, `Polynomial.im_coeff_rudinShapiroP`,
  `Polynomial.im_coeff_rudinShapiroQ`, `Polynomial.natDegree_rudinShapiroP`,
  `Polynomial.natDegree_rudinShapiroQ`, `Polynomial.eval_zero_rudinShapiroP`,
  `Polynomial.eval_zero_rudinShapiroQ`, `Polynomial.isUnimodularPoly_rudinShapiroP`,
  `Polynomial.isUnimodularPoly_rudinShapiroQ`, `Polynomial.isLittlewoodPoly_X_mul_rudinShapiroP`,
  `Polynomial.isLittlewoodPoly_X_mul_rudinShapiroQ`,
  `Polynomial.norm_eval_rudinShapiroP_sq_add_Q_sq_succ`,
  `Polynomial.norm_eval_rudinShapiroP_sq_add_Q_sq`,
  `Polynomial.norm_eval_rudinShapiroP_exp_sq_add_Q_sq`,
  `Polynomial.eval_reverse_eq_pow_mul_eval_inv`, `Polynomial.reverse_rudinShapiroP_succ`,
  `Polynomial.reverse_rudinShapiroQ_succ`, `Polynomial.eval_rudinShapiroQ_neg_eq_reverse`,
  `Polynomial.eval_rudinShapiroP_neg_eq_reverse`,
  `Polynomial.eval_rudinShapiroQ_neg_eq_pow_eval_inv`,
  `Polynomial.eval_rudinShapiroP_neg_eq_pow_eval_inv`,
  `Polynomial.norm_eval_rudinShapiroQ_neg_eq_P`, `Polynomial.norm_eval_rudinShapiroP_neg_eq_Q`,
  `Polynomial.norm_eval_rudinShapiroP_exp_add_pi`,
  `Polynomial.norm_eval_rudinShapiroQ_exp_add_pi`,
  `Polynomial.circleLpNorm_rudinShapiroP_eq_Q`, `Polynomial.mahlerMeasure_rudinShapiroP_eq_Q`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Polynomial Real

namespace Polynomial

/-! ### Rudin–Shapiro Polynomials and Algebraic Identities -/

section RudinShapiroPolynomials

/-- The $k$-th **Rudin–Shapiro polynomial** $P_k \in \mathbb{C}[X]$. -/
def rudinShapiroP (k : ℕ) : ℂ[X] := TauCeti.rudinShapiroPolyP k X

/-- The $k$-th companion **Rudin–Shapiro polynomial** $Q_k \in \mathbb{C}[X]$. -/
def rudinShapiroQ (k : ℕ) : ℂ[X] := TauCeti.rudinShapiroPolyQ k X

/-- Unfolding equation for `Polynomial.rudinShapiroP`. -/
theorem rudinShapiroP_def (k : ℕ) : rudinShapiroP k = TauCeti.rudinShapiroPolyP k X := by rfl

/-- Unfolding equation for `Polynomial.rudinShapiroQ`. -/
theorem rudinShapiroQ_def (k : ℕ) : rudinShapiroQ k = TauCeti.rudinShapiroPolyQ k X := by rfl

/-- Base case $P_0 = 1$. -/
@[simp, grind =] theorem rudinShapiroP_zero : rudinShapiroP 0 = 1 := by
  rw [rudinShapiroP_def, TauCeti.rudinShapiroPolyP_zero]

/-- Base case $Q_0 = 1$. -/
@[simp, grind =] theorem rudinShapiroQ_zero : rudinShapiroQ 0 = 1 := by
  rw [rudinShapiroQ_def, TauCeti.rudinShapiroPolyQ_zero]

/-- Coupled Rudin–Shapiro recurrence $P_{k+1} = P_k + X^{2^k} Q_k$. -/
theorem rudinShapiroP_succ (k : ℕ) :
    rudinShapiroP (k + 1) = rudinShapiroP k + X ^ (2 ^ k) * rudinShapiroQ k := by
  simp only [rudinShapiroP_def, rudinShapiroQ_def, TauCeti.rudinShapiroPolyP_succ]

/-- Coupled Rudin–Shapiro recurrence $Q_{k+1} = P_k - X^{2^k} Q_k$. -/
theorem rudinShapiroQ_succ (k : ℕ) :
    rudinShapiroQ (k + 1) = rudinShapiroP k - X ^ (2 ^ k) * rudinShapiroQ k := by
  simp only [rudinShapiroP_def, rudinShapiroQ_def, TauCeti.rudinShapiroPolyQ_succ]

private lemma eval_sum_range_intCast_mul_X_pow (c : ℕ → ℤ) (N : ℕ) (z : ℂ) :
    (∑ n ∈ Finset.range N, (c n : ℂ[X]) * X ^ n).eval z =
      ∑ n ∈ Finset.range N, (c n : ℂ) * z ^ n := by
  rw [eval_finsetSum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [eval_mul, ← C_eq_intCast, eval_C, eval_pow, eval_X]

private lemma coeff_sum_range_intCast_mul_X_pow (c : ℕ → ℤ) (N m : ℕ) :
    (∑ n ∈ Finset.range N, (c n : ℂ[X]) * X ^ n).coeff m = if m < N then (c m : ℂ) else 0 := by
  rw [finsetSum_coeff]
  have hterm : ∀ n : ℕ, ((c n : ℂ[X]) * X ^ n).coeff m = if m = n then (c n : ℂ) else 0 :=
    fun n ↦ by rw [← C_eq_intCast, coeff_C_mul_X_pow]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_range]

/-- Evaluating `Polynomial.rudinShapiroP k` at $z$ agrees with `TauCeti.rudinShapiroPolyP k z`. -/
theorem eval_rudinShapiroP (k : ℕ) (z : ℂ) :
    (rudinShapiroP k).eval z = TauCeti.rudinShapiroPolyP k z := by
  rw [rudinShapiroP_def, TauCeti.rudinShapiroPolyP_def, TauCeti.rudinShapiroPolyP_def]
  exact eval_sum_range_intCast_mul_X_pow TauCeti.rudinShapiroSign (2 ^ k) z

/-- Evaluating `Polynomial.rudinShapiroQ k` at $z$ agrees with `TauCeti.rudinShapiroPolyQ k z`. -/
theorem eval_rudinShapiroQ (k : ℕ) (z : ℂ) :
    (rudinShapiroQ k).eval z = TauCeti.rudinShapiroPolyQ k z := by
  rw [rudinShapiroQ_def, TauCeti.rudinShapiroPolyQ_def, TauCeti.rudinShapiroPolyQ_def]
  exact eval_sum_range_intCast_mul_X_pow (fun n ↦ TauCeti.rudinShapiroSign (2 ^ k + n)) (2 ^ k) z

/-- Explicit coefficient formula for `Polynomial.rudinShapiroP k`. -/
theorem coeff_rudinShapiroP (k m : ℕ) :
    (rudinShapiroP k).coeff m = if m < 2 ^ k then (TauCeti.rudinShapiroSign m : ℂ) else 0 := by
  rw [rudinShapiroP_def, TauCeti.rudinShapiroPolyP_def]
  exact coeff_sum_range_intCast_mul_X_pow TauCeti.rudinShapiroSign (2 ^ k) m

/-- Explicit coefficient formula for `Polynomial.rudinShapiroQ k`. -/
theorem coeff_rudinShapiroQ (k m : ℕ) :
    (rudinShapiroQ k).coeff m =
      if m < 2 ^ k then (TauCeti.rudinShapiroSign (2 ^ k + m) : ℂ) else 0 := by
  rw [rudinShapiroQ_def, TauCeti.rudinShapiroPolyQ_def]
  exact coeff_sum_range_intCast_mul_X_pow (fun n ↦ TauCeti.rudinShapiroSign (2 ^ k + n)) (2 ^ k) m

private lemma rudinShapiroSign_cast_eq_one_or_neg_one (n : ℕ) :
    (TauCeti.rudinShapiroSign n : ℂ) = 1 ∨ (TauCeti.rudinShapiroSign n : ℂ) = -1 := by
  rw [TauCeti.rudinShapiroSign_def]; cases TauCeti.rudinShapiro n <;> simp

private lemma norm_rudinShapiroSign_cast (n : ℕ) : ‖(TauCeti.rudinShapiroSign n : ℂ)‖ = 1 := by
  rcases rudinShapiroSign_cast_eq_one_or_neg_one n with h | h <;> simp [h]

/-- Every coefficient of $P_k$ at index $m < 2^k$ lies in $\{1, -1\}$. -/
theorem coeff_rudinShapiroP_eq_one_or_neg_one {k m : ℕ} (hm : m < 2 ^ k) :
    (rudinShapiroP k).coeff m = 1 ∨ (rudinShapiroP k).coeff m = -1 := by
  rw [coeff_rudinShapiroP, ite_eq_left hm]; exact rudinShapiroSign_cast_eq_one_or_neg_one m

/-- Every coefficient of $Q_k$ at index $m < 2^k$ lies in $\{1, -1\}$. -/
theorem coeff_rudinShapiroQ_eq_one_or_neg_one {k m : ℕ} (hm : m < 2 ^ k) :
    (rudinShapiroQ k).coeff m = 1 ∨ (rudinShapiroQ k).coeff m = -1 := by
  rw [coeff_rudinShapiroQ, ite_eq_left hm]
  exact rudinShapiroSign_cast_eq_one_or_neg_one (2 ^ k + m)

/-- The $k$-th Rudin–Shapiro polynomial $P_k$ is unimodular of degree $2^k - 1$. -/
theorem isUnimodularPoly_rudinShapiroP (k : ℕ) :
    IsUnimodularPoly (2 ^ k - 1) (rudinShapiroP k) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [isUnimodularPoly_iff]
  exact ⟨fun m hm ↦ by rw [coeff_rudinShapiroP, ite_eq_left (by omega)]; exact
      norm_rudinShapiroSign_cast m,
    fun m hm ↦ by rw [coeff_rudinShapiroP, ite_eq_right (by omega)]⟩

/-- The $k$-th companion Rudin–Shapiro polynomial $Q_k$ is unimodular of degree $2^k - 1$. -/
theorem isUnimodularPoly_rudinShapiroQ (k : ℕ) :
    IsUnimodularPoly (2 ^ k - 1) (rudinShapiroQ k) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [isUnimodularPoly_iff]
  exact ⟨fun m hm ↦ by rw [coeff_rudinShapiroQ, ite_eq_left (by omega)]; exact
      norm_rudinShapiroSign_cast (2 ^ k + m),
    fun m hm ↦ by rw [coeff_rudinShapiroQ, ite_eq_right (by omega)]⟩

/-- The natural degree of `Polynomial.rudinShapiroP k` equals $2^k - 1$. -/
theorem natDegree_rudinShapiroP (k : ℕ) : (rudinShapiroP k).natDegree = 2 ^ k - 1 :=
  (isUnimodularPoly_rudinShapiroP k).natDegree_eq

/-- The natural degree of `Polynomial.rudinShapiroQ k` equals $2^k - 1$. -/
theorem natDegree_rudinShapiroQ (k : ℕ) : (rudinShapiroQ k).natDegree = 2 ^ k - 1 :=
  (isUnimodularPoly_rudinShapiroQ k).natDegree_eq

/-- Every Rudin–Shapiro polynomial $P_k$ is nonzero. -/
theorem rudinShapiroP_ne_zero (k : ℕ) : rudinShapiroP k ≠ 0 :=
  (isUnimodularPoly_rudinShapiroP k).ne_zero

/-- Every companion Rudin–Shapiro polynomial $Q_k$ is nonzero. -/
theorem rudinShapiroQ_ne_zero (k : ℕ) : rudinShapiroQ k ≠ 0 :=
  (isUnimodularPoly_rudinShapiroQ k).ne_zero

/-- The constant coefficient of $P_k$ equals $1$. -/
@[simp, grind =] theorem coeff_zero_rudinShapiroP (k : ℕ) : (rudinShapiroP k).coeff 0 = 1 := by
  rw [coeff_rudinShapiroP, ite_eq_left (by positivity), TauCeti.rudinShapiroSign_zero, Int.cast_one]

/-- The constant coefficient of $Q_k$ equals $1$. -/
@[simp, grind =] theorem coeff_zero_rudinShapiroQ (k : ℕ) : (rudinShapiroQ k).coeff 0 = 1 := by
  rw [coeff_rudinShapiroQ, ite_eq_left (by positivity), add_zero, TauCeti.rudinShapiroSign_two_pow,
    Int.cast_one]

/-- Evaluating $P_k$ at $0$ yields $P_k(0) = 1$. -/
theorem eval_zero_rudinShapiroP (k : ℕ) : (rudinShapiroP k).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_rudinShapiroP]

/-- Evaluating $Q_k$ at $0$ yields $Q_k(0) = 1$. -/
theorem eval_zero_rudinShapiroQ (k : ℕ) : (rudinShapiroQ k).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_rudinShapiroQ]

/-- The leading coefficient of $P_k$ has modulus $1$. -/
@[simp, grind =] theorem norm_leadingCoeff_rudinShapiroP (k : ℕ) :
    ‖(rudinShapiroP k).leadingCoeff‖ = 1 := by
  rw [leadingCoeff, natDegree_rudinShapiroP]
  exact (isUnimodularPoly_rudinShapiroP k).1 (2 ^ k - 1) le_rfl

/-- The leading coefficient of $Q_k$ has modulus $1$. -/
@[simp, grind =] theorem norm_leadingCoeff_rudinShapiroQ (k : ℕ) :
    ‖(rudinShapiroQ k).leadingCoeff‖ = 1 := by
  rw [leadingCoeff, natDegree_rudinShapiroQ]
  exact (isUnimodularPoly_rudinShapiroQ k).1 (2 ^ k - 1) le_rfl

/-- Shifting $P_k$ by $X$ produces a $1$-indexed Littlewood polynomial of degree $2^k$. -/
theorem isLittlewoodPoly_X_mul_rudinShapiroP (k : ℕ) :
    IsLittlewoodPoly (2 ^ k) (X * rudinShapiroP k) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [show (2 ^ k : ℕ) = (2 ^ k - 1) + 1 by omega, isLittlewoodPoly_X_mul_iff]
  exact ⟨(natDegree_rudinShapiroP k).le, fun _ hm ↦
    coeff_rudinShapiroP_eq_one_or_neg_one (by omega)⟩

/-- Shifting $Q_k$ by $X$ produces a $1$-indexed Littlewood polynomial of degree $2^k$. -/
theorem isLittlewoodPoly_X_mul_rudinShapiroQ (k : ℕ) :
    IsLittlewoodPoly (2 ^ k) (X * rudinShapiroQ k) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [show (2 ^ k : ℕ) = (2 ^ k - 1) + 1 by omega, isLittlewoodPoly_X_mul_iff]
  exact ⟨(natDegree_rudinShapiroQ k).le, fun _ hm ↦
    coeff_rudinShapiroQ_eq_one_or_neg_one (by omega)⟩

/-- The coefficient $\ell^2$ norm of $P_k$ equals $\sqrt{2^k}$. -/
theorem l2Norm_rudinShapiroP (k : ℕ) : (rudinShapiroP k).l2Norm = √((2 : ℝ) ^ k) := by
  rw [(isUnimodularPoly_rudinShapiroP k).l2Norm_eq_sqrt, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_add_cancel]

/-- The coefficient $\ell^2$ norm of $Q_k$ equals $\sqrt{2^k}$. -/
theorem l2Norm_rudinShapiroQ (k : ℕ) : (rudinShapiroQ k).l2Norm = √((2 : ℝ) ^ k) := by
  rw [(isUnimodularPoly_rudinShapiroQ k).l2Norm_eq_sqrt, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_add_cancel]

/-- Every coefficient of $P_k$ has imaginary part $0$. -/
@[simp, grind =] theorem im_coeff_rudinShapiroP (k m : ℕ) : ((rudinShapiroP k).coeff m).im = 0 := by
  rw [coeff_rudinShapiroP]; split_ifs <;> simp

/-- Every coefficient of $Q_k$ has imaginary part $0$. -/
@[simp, grind =] theorem im_coeff_rudinShapiroQ (k m : ℕ) : ((rudinShapiroQ k).coeff m).im = 0 := by
  rw [coeff_rudinShapiroQ]; split_ifs <;> simp

private lemma conj_eval_of_im_coeff_eq_zero {p : ℂ[X]} (hp : ∀ m, (p.coeff m).im = 0) (z : ℂ) :
    starRingEnd ℂ (p.eval z) = p.eval (starRingEnd ℂ z) := by
  rw [eval_eq_sum, sum_def, map_sum, eval_eq_sum, sum_def]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [map_mul, map_pow, Complex.conj_eq_iff_im.mpr (hp m)]

/-- Complex conjugation commutes with evaluating $P_k$. -/
theorem conj_eval_rudinShapiroP (k : ℕ) (z : ℂ) :
    starRingEnd ℂ ((rudinShapiroP k).eval z) = (rudinShapiroP k).eval (starRingEnd ℂ z) :=
  conj_eval_of_im_coeff_eq_zero (im_coeff_rudinShapiroP k) z

/-- Complex conjugation commutes with evaluating $Q_k$. -/
theorem conj_eval_rudinShapiroQ (k : ℕ) (z : ℂ) :
    starRingEnd ℂ ((rudinShapiroQ k).eval z) = (rudinShapiroQ k).eval (starRingEnd ℂ z) :=
  conj_eval_of_im_coeff_eq_zero (im_coeff_rudinShapiroQ k) z

private lemma norm_add_sq_add_norm_sub_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- One-step parallelogram recurrence on the unit circle:
$|P_{k+1}(z)|^2 + |Q_{k+1}(z)|^2 = 2(|P_k(z)|^2 + |Q_k(z)|^2)$ for $|z| = 1$. -/
theorem norm_eval_rudinShapiroP_sq_add_Q_sq_succ {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖(rudinShapiroP (k + 1)).eval z‖ ^ 2 + ‖(rudinShapiroQ (k + 1)).eval z‖ ^ 2 =
      2 * (‖(rudinShapiroP k).eval z‖ ^ 2 + ‖(rudinShapiroQ k).eval z‖ ^ 2) := by
  rw [rudinShapiroP_succ, rudinShapiroQ_succ, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
    norm_add_sq_add_norm_sub_sq, norm_mul, norm_pow, hz, one_pow, one_mul]

/-- **Rudin–Shapiro unit-circle norm identity**: $|P_k(z)|^2 + |Q_k(z)|^2 = 2^{k+1}$ for
$|z| = 1$. -/
theorem norm_eval_rudinShapiroP_sq_add_Q_sq {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖(rudinShapiroP k).eval z‖ ^ 2 + ‖(rudinShapiroQ k).eval z‖ ^ 2 = (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => simp; norm_num
  | succ k ih => rw [norm_eval_rudinShapiroP_sq_add_Q_sq_succ hz, ih, ← pow_succ']

/-- Unit-circle angle form $|P_k(e^{it})|^2 + |Q_k(e^{it})|^2 = 2^{k+1}$ for $t \in \mathbb{R}$. -/
theorem norm_eval_rudinShapiroP_exp_sq_add_Q_sq (k : ℕ) (t : ℝ) :
    ‖(rudinShapiroP k).eval (Complex.exp (Complex.I * t))‖ ^ 2 +
        ‖(rudinShapiroQ k).eval (Complex.exp (Complex.I * t))‖ ^ 2 = (2 : ℝ) ^ (k + 1) :=
  norm_eval_rudinShapiroP_sq_add_Q_sq (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]) k

/-- Evaluation formula for polynomial reversal: $p^{\mathrm{rev}}(z) = z^{\deg p} p(z^{-1})$ for
$z \neq 0$. -/
theorem eval_reverse_eq_pow_mul_eval_inv {F : Type*} [Field F] {p : F[X]} {z : F} (hz : z ≠ 0) :
    p.reverse.eval z = z ^ p.natDegree * p.eval z⁻¹ := by
  have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have hid := eval₂_reverse_mul_pow (RingHom.id F) z⁻¹ p
  simp only [eval₂_id, invOf_eq_inv, inv_inv] at hid
  rw [← hid, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]

private lemma reverse_add_C_mul_X_pow_mul {p q : ℂ[X]} {d : ℕ} (hd : 1 ≤ d) (s : ℂ)
    (hp : p.natDegree = d - 1) (hq : q.natDegree = d - 1)
    (hdeg : (p + C s * (X ^ d * q)).natDegree = 2 * d - 1) :
    (p + C s * (X ^ d * q)).reverse = C s * q.reverse + X ^ d * p.reverse := by
  ext m
  rw [coeff_reverse, hdeg, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_reverse, hq,
    X_pow_mul, coeff_mul_X_pow', X_pow_mul, coeff_mul_X_pow', coeff_reverse, hp]
  by_cases hm1 : m < d
  · rw [revAt_le (by omega), revAt_le (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      add_zero, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2 * d - 1 - m), zero_add,
      show 2 * d - 1 - m - d = d - 1 - m by omega]
  · by_cases hm2 : m < 2 * d
    · have hq0 : q.coeff (revAt (d - 1) m) = 0 := by
        rw [revAt_eq_self_of_lt (by omega)]; exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [revAt_le (by omega), ite_eq_right (by omega), mul_zero, add_zero, hq0, mul_zero,
        zero_add, ite_eq_left (by omega), revAt_le (by omega),
        show 2 * d - 1 - m = d - 1 - (m - d) by omega]
    · have h1 : revAt (2 * d - 1) m = m := revAt_eq_self_of_lt (by omega)
      have h2 : revAt (d - 1) m = m := revAt_eq_self_of_lt (by omega)
      have h3 : revAt (d - 1) (m - d) = m - d := revAt_eq_self_of_lt (by omega)
      rw [h1, h2, ite_eq_left (by omega), ite_eq_left (by omega), h3,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m - d),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m),
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m - d)]
      ring

/-- Reversal recurrence
$P_{k+1}^{\mathrm{rev}} = Q_k^{\mathrm{rev}} + X^{2^k} P_k^{\mathrm{rev}}$. -/
theorem reverse_rudinShapiroP_succ (k : ℕ) :
    (rudinShapiroP (k + 1)).reverse =
      (rudinShapiroQ k).reverse + X ^ (2 ^ k) * (rudinShapiroP k).reverse := by
  have heq : rudinShapiroP (k + 1) = rudinShapiroP k + C 1 * (X ^ (2 ^ k) * rudinShapiroQ k) := by
    rw [C_1, one_mul, rudinShapiroP_succ]
  rw [heq, reverse_add_C_mul_X_pow_mul Nat.one_le_two_pow 1 (natDegree_rudinShapiroP k)
    (natDegree_rudinShapiroQ k) (by rw [← heq, natDegree_rudinShapiroP, pow_succ']), C_1, one_mul]

/-- Reversal recurrence
$Q_{k+1}^{\mathrm{rev}} = X^{2^k} P_k^{\mathrm{rev}} - Q_k^{\mathrm{rev}}$. -/
theorem reverse_rudinShapiroQ_succ (k : ℕ) :
    (rudinShapiroQ (k + 1)).reverse =
      X ^ (2 ^ k) * (rudinShapiroP k).reverse - (rudinShapiroQ k).reverse := by
  have heq : rudinShapiroQ (k + 1) =
      rudinShapiroP k + C (-1) * (X ^ (2 ^ k) * rudinShapiroQ k) := by
    rw [map_neg, C_1, neg_one_mul, ← sub_eq_add_neg, rudinShapiroQ_succ]
  rw [heq, reverse_add_C_mul_X_pow_mul Nat.one_le_two_pow (-1) (natDegree_rudinShapiroP k)
    (natDegree_rudinShapiroQ k) (by rw [← heq, natDegree_rudinShapiroQ, pow_succ']),
    map_neg, C_1, neg_one_mul]
  ring

private lemma eval_rudinShapiro_neg_eq_reverse_aux (z : ℂ) :
    ∀ n : ℕ,
      (rudinShapiroQ (n + 1)).eval (-z) = (-1 : ℂ) ^ n * (rudinShapiroP (n + 1)).reverse.eval z ∧
        (rudinShapiroP (n + 1)).eval (-z) =
          (-1 : ℂ) ^ (n + 1) * (rudinShapiroQ (n + 1)).reverse.eval z
  | 0 => by
    have hrev1 : (1 : ℂ[X]).reverse = 1 := by rw [← C_1, reverse_C]
    exact ⟨by rw [rudinShapiroQ_succ, reverse_rudinShapiroP_succ, rudinShapiroP_zero,
        rudinShapiroQ_zero, hrev1]; simp,
      by rw [rudinShapiroP_succ, reverse_rudinShapiroQ_succ, rudinShapiroP_zero,
        rudinShapiroQ_zero, hrev1]; simp; ring⟩
  | n + 1 => by
    obtain ⟨ihQ, ihP⟩ := eval_rudinShapiro_neg_eq_reverse_aux z n
    have hneg : (-z) ^ (2 ^ (n + 1)) = z ^ (2 ^ (n + 1)) :=
      (by rw [pow_succ']; exact even_two_mul _ : Even (2 ^ (n + 1))).neg_pow z
    exact ⟨by rw [rudinShapiroQ_succ, reverse_rudinShapiroP_succ, eval_sub, eval_mul, eval_pow,
        eval_X, eval_add, eval_mul, eval_pow, eval_X, hneg, ihP, ihQ, pow_succ]; ring,
      by rw [rudinShapiroP_succ, reverse_rudinShapiroQ_succ, eval_add, eval_mul, eval_pow,
        eval_X, eval_sub, eval_mul, eval_pow, eval_X, hneg, ihP, ihQ, pow_succ, pow_succ]; ring⟩

/-- Signed reversal-negation identity $Q_k(-z) = (-1)^{k-1} P_k^{\mathrm{rev}}(z)$ ($k \ge 1$). -/
theorem eval_rudinShapiroQ_neg_eq_reverse {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (rudinShapiroQ k).eval (-z) = (-1 : ℂ) ^ (k - 1) * (rudinShapiroP k).reverse.eval z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using (eval_rudinShapiro_neg_eq_reverse_aux z n).1

/-- Signed reversal-negation identity $P_k(-z) = (-1)^k Q_k^{\mathrm{rev}}(z)$ ($k \ge 1$). -/
theorem eval_rudinShapiroP_neg_eq_reverse {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (rudinShapiroP k).eval (-z) = (-1 : ℂ) ^ k * (rudinShapiroQ k).reverse.eval z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (eval_rudinShapiro_neg_eq_reverse_aux z n).2

/-- Base-case reversal-negation identity $Q_0(-z) = P_0^{\mathrm{rev}}(z)$. -/
theorem eval_rudinShapiroQ_zero_neg (z : ℂ) :
    (rudinShapiroQ 0).eval (-z) = (rudinShapiroP 0).reverse.eval z := by
  simp only [rudinShapiroQ_zero, rudinShapiroP_zero, ← C_1, reverse_C, eval_C]

/-- Base-case reversal-negation identity $P_0(-z) = Q_0^{\mathrm{rev}}(z)$. -/
theorem eval_rudinShapiroP_zero_neg (z : ℂ) :
    (rudinShapiroP 0).eval (-z) = (rudinShapiroQ 0).reverse.eval z := by
  simp only [rudinShapiroP_zero, rudinShapiroQ_zero, ← C_1, reverse_C, eval_C]

/-- Inversion form $Q_k(-z) = (-1)^{k-1} z^{2^k - 1} P_k(z^{-1})$ for $k \ge 1$ and $z \neq 0$. -/
theorem eval_rudinShapiroQ_neg_eq_pow_eval_inv {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0) :
    (rudinShapiroQ k).eval (-z) =
      (-1 : ℂ) ^ (k - 1) * z ^ (2 ^ k - 1) * (rudinShapiroP k).eval z⁻¹ := by
  rw [eval_rudinShapiroQ_neg_eq_reverse hk z, eval_reverse_eq_pow_mul_eval_inv hz,
    natDegree_rudinShapiroP, mul_assoc]

/-- Inversion form $P_k(-z) = (-1)^k z^{2^k - 1} Q_k(z^{-1})$ for $k \ge 1$ and $z \neq 0$. -/
theorem eval_rudinShapiroP_neg_eq_pow_eval_inv {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0) :
    (rudinShapiroP k).eval (-z) =
      (-1 : ℂ) ^ k * z ^ (2 ^ k - 1) * (rudinShapiroQ k).eval z⁻¹ := by
  rw [eval_rudinShapiroP_neg_eq_reverse hk z, eval_reverse_eq_pow_mul_eval_inv hz,
    natDegree_rudinShapiroQ, mul_assoc]

private lemma inv_eq_conj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = starRingEnd ℂ z :=
  inv_eq_of_mul_eq_one_right <| by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

/-- Unit-circle antipodal modulus symmetry $|Q_k(-z)| = |P_k(z)|$ for $|z| = 1$. -/
theorem norm_eval_rudinShapiroQ_neg_eq_P (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroQ k).eval (-z)‖ = ‖(rudinShapiroP k).eval z‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
    rw [eval_rudinShapiroQ_neg_eq_pow_eval_inv (Nat.one_le_iff_ne_zero.mpr hk) hz0,
      inv_eq_conj_of_norm_eq_one hz, ← conj_eval_rudinShapiroP, norm_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_conj]

/-- Unit-circle antipodal modulus symmetry $|P_k(-z)| = |Q_k(z)|$ for $|z| = 1$. -/
theorem norm_eval_rudinShapiroP_neg_eq_Q (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroP k).eval (-z)‖ = ‖(rudinShapiroQ k).eval z‖ := by
  simpa only [neg_neg] using
    (norm_eval_rudinShapiroQ_neg_eq_P k (by rwa [norm_neg] : ‖-z‖ = 1)).symm

/-- Antipodal squared-modulus sum $|P_k(z)|^2 + |P_k(-z)|^2 = 2^{k+1}$ for $|z| = 1$. -/
theorem norm_eval_rudinShapiroP_sq_add_neg_sq (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroP k).eval z‖ ^ 2 + ‖(rudinShapiroP k).eval (-z)‖ ^ 2 = (2 : ℝ) ^ (k + 1) := by
  rw [norm_eval_rudinShapiroP_neg_eq_Q k hz, norm_eval_rudinShapiroP_sq_add_Q_sq hz k]

/-- Antipodal squared-modulus sum $|Q_k(z)|^2 + |Q_k(-z)|^2 = 2^{k+1}$ for $|z| = 1$. -/
theorem norm_eval_rudinShapiroQ_sq_add_neg_sq (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroQ k).eval z‖ ^ 2 + ‖(rudinShapiroQ k).eval (-z)‖ ^ 2 = (2 : ℝ) ^ (k + 1) := by
  rw [norm_eval_rudinShapiroQ_neg_eq_P k hz, add_comm, norm_eval_rudinShapiroP_sq_add_Q_sq hz k]

private lemma exp_I_mul_add_pi (t : ℝ) :
    Complex.exp (Complex.I * ((t : ℂ) + (Real.pi : ℂ))) = -Complex.exp (Complex.I * (t : ℂ)) := by
  rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg_one]

/-- Half-period shift symmetry $|P_k(e^{i(t+\pi)})| = |Q_k(e^{it})|$ for all $t \in \mathbb{R}$. -/
theorem norm_eval_rudinShapiroP_exp_add_pi (k : ℕ) (t : ℝ) :
    ‖(rudinShapiroP k).eval (Complex.exp (Complex.I * (t + Real.pi)))‖ =
      ‖(rudinShapiroQ k).eval (Complex.exp (Complex.I * t))‖ := by
  rw [exp_I_mul_add_pi, norm_eval_rudinShapiroP_neg_eq_Q k
    (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])]

/-- Half-period shift symmetry $|Q_k(e^{i(t+\pi)})| = |P_k(e^{it})|$ for all $t \in \mathbb{R}$. -/
theorem norm_eval_rudinShapiroQ_exp_add_pi (k : ℕ) (t : ℝ) :
    ‖(rudinShapiroQ k).eval (Complex.exp (Complex.I * (t + Real.pi)))‖ =
      ‖(rudinShapiroP k).eval (Complex.exp (Complex.I * t))‖ := by
  rw [exp_I_mul_add_pi, norm_eval_rudinShapiroQ_neg_eq_P k
    (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])]

private lemma circleAverage_comp_norm_eval_rudinShapiroP_eq_Q (F : ℝ → ℝ) (k : ℕ) :
    Real.circleAverage (fun z ↦ F ‖(rudinShapiroP k).eval z‖) 0 1 =
      Real.circleAverage (fun z ↦ F ‖(rudinShapiroQ k).eval z‖) 0 1 := by
  rw [Real.circleAverage_eq_integral_add Real.pi, Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmap : circleMap 0 1 (θ + Real.pi) = -circleMap 0 1 θ := by
    rw [circleMap, circleMap, zero_add, zero_add, Complex.ofReal_one, one_mul, one_mul,
      Complex.ofReal_add, mul_comm ((θ : ℂ) + (Real.pi : ℂ)), mul_comm (θ : ℂ), exp_I_mul_add_pi]
  rw [hmap, norm_eval_rudinShapiroP_neg_eq_Q k (by simp [circleMap])]

/-- For every $k \in \mathbb{N}$ and $q \in \mathbb{R}$, $P_k$ and $Q_k$ have equal $L^q$ norms. -/
theorem circleLpNorm_rudinShapiroP_eq_Q (k : ℕ) (q : ℝ) :
    (rudinShapiroP k).circleLpNorm q = (rudinShapiroQ k).circleLpNorm q := by
  rw [circleLpNorm_def, circleLpNorm_def,
    circleAverage_comp_norm_eval_rudinShapiroP_eq_Q (fun x ↦ x ^ q) k]

/-- For every $k \in \mathbb{N}$, $P_k$ and $Q_k$ have equal Mahler measure. -/
theorem mahlerMeasure_rudinShapiroP_eq_Q (k : ℕ) :
    (rudinShapiroP k).mahlerMeasure = (rudinShapiroQ k).mahlerMeasure := by
  have h := circleAverage_comp_norm_eval_rudinShapiroP_eq_Q Real.log k
  simp only [Real.circleAverage_def, smul_eq_mul] at h
  rw [mahlerMeasure_def_of_ne_zero (rudinShapiroP_ne_zero k),
    mahlerMeasure_def_of_ne_zero (rudinShapiroQ_ne_zero k), h]

end RudinShapiroPolynomials

end Polynomial
