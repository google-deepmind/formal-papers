module

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.RBell
public import PaperLib.Combinatorics.Enumerative.Touchard

/-!
# $r$-Touchard Polynomials, Complementary Bell Numbers, and Wilf's Conjecture

This module extends `Polynomial.touchardPoly` and `Nat.rStirlingSecond` with Mező's $r$-Touchard
polynomials `Polynomial.rTouchardPoly` over general semirings, Touchard's binomial recurrence,
Mező's shift identity, the vertical Stirling convolution and Touchard binomial addition formula, the
double-exponential formal generating series `PowerSeries.touchardSeries`, complementary Bell and
complementary $r$-Bell numbers, Dil–Kurt's $k!$-weighted shifted ordered Bell numbers
`Nat.shiftedOrderedBell`, and Wilf's complementary Bell nonvanishing conjecture
`Nat.WilfBellConjecture`.

## Main declarations

- `Nat.sum_choose_stirlingSecond_mul_stirlingSecond`,
  `Nat.sum_Icc_choose_stirlingSecond_mul_stirlingSecond`: vertical Stirling second-kind convolution
  identities.
- `Polynomial.rTouchardPoly`, `Polynomial.eval_touchardPoly`,
  `Polynomial.touchardPoly_succ_eq_X_mul_sum`, `Polynomial.eval_touchardPoly_succ`,
  `Polynomial.rTouchardPoly_eq_sum_touchardPoly`,
  `Polynomial.eval_rTouchardPoly_eq_sum_eval_touchardPoly`,
  `Polynomial.sum_choose_eval_touchardPoly_mul`, `Polynomial.sum_choose_eval_touchardPoly_neg_mul`,
  `PowerSeries.touchardSeries`, `PowerSeries.touchardSeries_eq_exp_comp`: $r$-Touchard polynomials,
  binomial recurrences, Mező's shift formula, binomial addition and orthogonality formulas, and
  double-exponential generating series.
- `Nat.complementaryBell`, `Finpartition.card_even_sub_card_odd`,
  `Nat.sum_choose_mul_complementaryBell`, `Nat.complementaryRBell`,
  `Nat.complementaryRBell_eq_sum_choose_mul_complementaryBell`, `Nat.shiftedOrderedBell`,
  `Nat.shiftedOrderedBell_eq_sum_choose_mul_orderedBell`: complementary Bell numbers, complementary
  $r$-Bell numbers, and Dil–Kurt shifted ordered Bell numbers.
- `Nat.WilfBellConjecture`, `Nat.wilfBellConjecture_def`, `Nat.wilfBellConjecture_iff`,
  `Nat.complementaryBell_ne_zero_of_le_five`, `Nat.complementaryBell_two`: Wilf's complementary Bell
  nonvanishing conjecture, verified small-$n$ range $n \le 5$, and sharpness witness at $n = 2$.

## References

* Yahia Djemmada, Levent Kargın, Mümün Can, *Partial Deranged Bell Numbers and Their
  Combinatorial Properties*, arXiv:2507.21643 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

/-! ### 1. Vertical Stirling convolution and $r$-Touchard polynomials -/

namespace Nat

private lemma rStirlingSecond_add_eq_sum_sub (r n k : ℕ) :
    Nat.rStirlingSecond r (n + r) (k + r) =
      ∑ m ∈ Finset.range (n + 1), n.choose m * r ^ m * (n - m).stirlingSecond k := by
  rw [Nat.rStirlingSecond_add_add_eq_sum_range]
  refine Finset.sum_nbij' (fun j ↦ n - j) (fun m ↦ n - m)
    (fun j hj ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))
    (fun m hm ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hm; omega))
    (fun j hj ↦ by have := Finset.mem_range.1 hj; omega)
    (fun m hm ↦ by have := Finset.mem_range.1 hm; omega) fun j hj ↦ ?_
  have hle : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [Nat.sub_sub_self hle, Nat.choose_symm hle]
  ring

/-- Vertical Stirling convolution identity:
$\sum_{k=0}^{n} \binom{n}{k} \genfrac{\{}{\}}{0pt}{}{n - k}{a} \genfrac{\{}{\}}{0pt}{}{k}{b} =
\binom{a + b}{a} \genfrac{\{}{\}}{0pt}{}{n}{a + b}$. -/
theorem sum_choose_stirlingSecond_mul_stirlingSecond (n a b : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).stirlingSecond a * k.stirlingSecond b =
      (a + b).choose a * n.stirlingSecond (a + b) := by
  have hpow := congrArg (PowerSeries.coeff n) (PowerSeries.stirlingSecondPow_mul (R := ℚ) b a)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k m ↦ PowerSeries.coeff k (PowerSeries.stirlingSecondPow ℚ b) *
      PowerSeries.coeff m (PowerSeries.stirlingSecondPow ℚ a)) n,
    PowerSeries.coeff_smul, smul_eq_mul, add_comm b a] at hpow
  rw [show (a + b).choose b = (a + b).choose a from (Nat.choose_symm_add).symm] at hpow
  simp only [PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply] at hpow
  have hmul := congrArg ((n.factorial : ℚ) * ·) hpow
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcast :
      ∑ k ∈ Finset.range (n + 1),
          ((n.choose k * (n - k).stirlingSecond a * k.stirlingSecond b : ℕ) : ℚ) =
        (((a + b).choose a * n.stirlingSecond (a + b) : ℕ) : ℚ) := by
    have hlhs :
        (n.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1),
            (k.stirlingSecond b : ℚ) / (k.factorial : ℚ) *
              ((n - k).stirlingSecond a / ((n - k).factorial : ℚ)) =
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k * (n - k).stirlingSecond a * k.stirlingSecond b : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hch : ((n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) =
          (n.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
      have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      push_cast
      field_simp [hk_ne, hnk_ne]
      rw [← hch]
      ring
    have hrhs :
        (n.factorial : ℚ) * (((a + b).choose a : ℚ) *
            ((n.stirlingSecond (a + b) : ℚ) / (n.factorial : ℚ))) =
          (((a + b).choose a * n.stirlingSecond (a + b) : ℕ) : ℚ) := by
      push_cast; field_simp [hn]
    exact hlhs.symm.trans (hmul.trans hrhs)
  rw [← Nat.cast_sum] at hcast
  exact_mod_cast hcast

/-- Support-trimmed vertical Stirling convolution over `Finset.Icc b n`:
$\sum_{k=b}^{n} \binom{n}{k} \genfrac{\{}{\}}{0pt}{}{n - k}{a} \genfrac{\{}{\}}{0pt}{}{k}{b} =
\binom{a + b}{a} \genfrac{\{}{\}}{0pt}{}{n}{a + b}$. -/
theorem sum_Icc_choose_stirlingSecond_mul_stirlingSecond (n a b : ℕ) :
    ∑ k ∈ Finset.Icc b n, n.choose k * (n - k).stirlingSecond a * k.stirlingSecond b =
      (a + b).choose a * n.stirlingSecond (a + b) := by
  rw [← sum_choose_stirlingSecond_mul_stirlingSecond n a b]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hk; omega))
    fun k hk hnot ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Finset.mem_Icc, not_and_or] at hnot
  rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : k < b), mul_zero]

end Nat

namespace Polynomial

section Semiring

/-- The $(r, n)$-th $r$-Touchard polynomial
$T_{n, r}(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r X^k \in R[X]$ over a
semiring $R$. -/
noncomputable def rTouchardPoly (R : Type*) [Semiring R] (r n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (Nat.rStirlingSecond r (n + r) (k + r) : R) * Polynomial.X ^ k

variable {R : Type*} [Semiring R]

/-- Definitional unfolding of `Polynomial.rTouchardPoly`. -/
theorem rTouchardPoly_def (r n : ℕ) :
    rTouchardPoly R r n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.rStirlingSecond r (n + r) (k + r) : R) * Polynomial.X ^ k := by
  rfl

/-- Coefficient of $X^k$ in `Polynomial.rTouchardPoly R r n`. -/
@[simp, grind =]
theorem coeff_rTouchardPoly (r n k : ℕ) :
    (rTouchardPoly R r n).coeff k = (Nat.rStirlingSecond r (n + r) (k + r) : R) := by
  rw [rTouchardPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ n
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) k,
      ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) h]
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) k,
      ite_eq_right_iff.2 fun h ↦ absurd (Nat.lt_succ_iff.1 (Finset.mem_range.1 h)) hk,
      Nat.rStirlingSecond_eq_zero_of_lt (by omega : n + r < k + r), Nat.cast_zero]

/-- Pointwise evaluation of `Polynomial.touchardPoly R n` at $x \in R$. -/
theorem eval_touchardPoly (n : ℕ) (x : R) :
    (touchardPoly R n).eval x = ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : R) * x ^ k := by
  rw [touchardPoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_C_mul, eval_X_pow]

/-- Pointwise evaluation of `Polynomial.rTouchardPoly R r n` at $x \in R$. -/
theorem eval_rTouchardPoly (r n : ℕ) (x : R) :
    (rTouchardPoly R r n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.rStirlingSecond r (n + r) (k + r) : R) * x ^ k := by
  rw [rTouchardPoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_C_mul, eval_X_pow]

/-- At $r = 0$, `Polynomial.rTouchardPoly` reduces to `Polynomial.touchardPoly`. -/
@[simp]
theorem rTouchardPoly_zero_left (n : ℕ) : rTouchardPoly R 0 n = touchardPoly R n := by
  ext k; simp

/-- Base $r$-Touchard polynomial $T_{0, r}(X) = 1$. -/
@[simp]
theorem rTouchardPoly_zero_right (r : ℕ) : rTouchardPoly R r 0 = 1 := by
  rw [rTouchardPoly_def, Finset.sum_range_one]; simp

/-- Semiring homomorphisms preserve `Polynomial.rTouchardPoly`. -/
@[simp]
theorem map_rTouchardPoly {S : Type*} [Semiring S] (f : R →+* S) (r n : ℕ) :
    (rTouchardPoly R r n).map f = rTouchardPoly S r n := by
  ext k; simp

end Semiring

section RecurrenceAndShift

/-- Touchard's binomial polynomial recurrence
$P_{n + 1}(X) = X \sum_{k=0}^{n} \binom{n}{k} P_k(X)$ over any semiring $R$. -/
theorem touchardPoly_succ_eq_X_mul_sum (R : Type*) [Semiring R] (n : ℕ) :
    Polynomial.touchardPoly R (n + 1) =
      Polynomial.X * ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (n.choose k : R) * Polynomial.touchardPoly R k := by
  ext m
  cases m with
  | zero => simp
  | succ j =>
    rw [coeff_touchardPoly, coeff_X_mul, finsetSum_coeff]
    have hnat : (n + 1).stirlingSecond (j + 1) =
        ∑ k ∈ Finset.range (n + 1), n.choose k * k.stirlingSecond j := by
      rw [← Nat.rStirlingSecond_one_left (Nat.succ_pos n) (Nat.succ_pos j),
        Nat.rStirlingSecond_add_add_eq_sum_range 1 n j]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one]
    rw [hnat, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_C_mul, coeff_touchardPoly, Nat.cast_mul]

/-- Pointwise evaluation form of Touchard's binomial recurrence over a commutative semiring $R$:
$P_{n + 1}(x) = x \sum_{k=0}^{n} \binom{n}{k} P_k(x)$. -/
theorem eval_touchardPoly_succ {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (Polynomial.touchardPoly R (n + 1)).eval x =
      x * ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (Polynomial.touchardPoly R k).eval x := by
  rw [touchardPoly_succ_eq_X_mul_sum, eval_mul, eval_X, eval_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_C_mul]

/-- Mező's shift identity expressing $T_{n, r}(X)$ in the Touchard polynomial basis over any
semiring $R$:
$T_{n, r}(X) = \sum_{k=0}^{n} r^k \binom{n}{k} P_{n - k}(X)$. -/
theorem rTouchardPoly_eq_sum_touchardPoly (R : Type*) [Semiring R] (r n : ℕ) :
    Polynomial.rTouchardPoly R r n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((r ^ k * n.choose k : ℕ) : R) * Polynomial.touchardPoly R (n - k) := by
  ext j
  rw [coeff_rTouchardPoly, finsetSum_coeff, Nat.rStirlingSecond_add_eq_sum_sub, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul, coeff_touchardPoly, mul_comm (n.choose k) (r ^ k), Nat.cast_mul]

/-- Pointwise evaluation form of Mező's shift identity over a commutative semiring $R$:
$T_{n, r}(x) = \sum_{k=0}^{n} r^k \binom{n}{k} P_{n - k}(x)$. -/
theorem eval_rTouchardPoly_eq_sum_eval_touchardPoly {R : Type*} [CommSemiring R]
    (r n : ℕ) (x : R) :
    (Polynomial.rTouchardPoly R r n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (r : R) ^ k * (n.choose k : R) * (Polynomial.touchardPoly R (n - k)).eval x := by
  rw [rTouchardPoly_eq_sum_touchardPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_C_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc]

/-- Binomial addition formula for Touchard polynomials over a commutative semiring $R$:
$\sum_{k=0}^{n} \binom{n}{k} P_k(x) P_{n - k}(y) = P_n(x + y)$. -/
theorem sum_choose_eval_touchardPoly_mul {R : Type*} [CommSemiring R] (n : ℕ) (x y : R) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (Polynomial.touchardPoly R k).eval x *
          (Polynomial.touchardPoly R (n - k)).eval y =
      (Polynomial.touchardPoly R n).eval (x + y) := by
  have heval_le : ∀ {m : ℕ} (hm : m ≤ n) (z : R),
      (Polynomial.touchardPoly R m).eval z =
        ∑ j ∈ Finset.range (n + 1), (m.stirlingSecond j : R) * z ^ j := by
    intro m hm z
    rw [eval_touchardPoly]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun j _ hjm ↦ ?_
    have hlt : m < j := by simp only [Finset.mem_range, not_lt] at hjm; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  have hlhs1 :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (Polynomial.touchardPoly R k).eval x *
            (Polynomial.touchardPoly R (n - k)).eval y =
        ∑ k ∈ Finset.range (n + 1),
          ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            ((n.choose k * (n - k).stirlingSecond b * k.stirlingSecond a : ℕ) : R) *
              (x ^ a * y ^ b) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [heval_le hkn x, heval_le (Nat.sub_le n k) y, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    push_cast
    ring
  have hlhs2 :
      ∑ k ∈ Finset.range (n + 1),
          ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            ((n.choose k * (n - k).stirlingSecond b * k.stirlingSecond a : ℕ) : R) *
              (x ^ a * y ^ b) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (((b + a).choose b * n.stirlingSecond (b + a) : ℕ) : R) * (x ^ a * y ^ b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_choose_stirlingSecond_mul_stirlingSecond]
  rw [hlhs1, hlhs2, eval_touchardPoly]
  symm
  calc
    ∑ m ∈ Finset.range (n + 1), (n.stirlingSecond m : R) * (x + y) ^ m
        = ∑ m ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (m + 1),
            (n.stirlingSecond m : R) * (x ^ a * y ^ (m - a) * (m.choose a : R)) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [add_pow, Finset.mul_sum]
    _ = ∑ m ∈ Finset.range (n + 1), ∑ ab ∈ Finset.antidiagonal m,
          (((ab.2 + ab.1).choose ab.2 * n.stirlingSecond (ab.2 + ab.1) : ℕ) : R) *
            (x ^ ab.1 * y ^ ab.2) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (n.stirlingSecond m : R) * (x ^ a * y ^ b * (m.choose a : R))) m]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.1 hab
      have hch : (ab.2 + ab.1).choose ab.2 = m.choose ab.1 := by
        rw [← hsum, add_comm ab.1 ab.2]
        exact Nat.choose_symm_add
      rw [hch, add_comm ab.2 ab.1, hsum]
      push_cast
      ring
    _ = ∑ p ∈ (Finset.range (n + 1)).sigma Finset.antidiagonal,
          (((p.2.2 + p.2.1).choose p.2.2 * n.stirlingSecond (p.2.2 + p.2.1) : ℕ) : R) *
            (x ^ p.2.1 * y ^ p.2.2) := by
      rw [Finset.sum_sigma]
    _ = ∑ q ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun q ↦ q.1 + q.2 ≤ n),
          (((q.2 + q.1).choose q.2 * n.stirlingSecond (q.2 + q.1) : ℕ) : R) *
            (x ^ q.1 * y ^ q.2) := by
      refine Finset.sum_nbij' (fun p ↦ p.2) (fun q ↦ ⟨q.1 + q.2, q⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hm, hab⟩ := Finset.mem_sigma.1 hp
        have hmn : p.1 ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        have hsum : p.2.1 + p.2.2 = p.1 := Finset.mem_antidiagonal.1 hab
        exact Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩,
            by omega⟩
      · intro q hq
        have hsum : q.1 + q.2 ≤ n := (Finset.mem_filter.1 hq).2
        refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 ?_, Finset.mem_antidiagonal.2 rfl⟩
        dsimp only
        omega
      · intro p hp
        exact Sigma.ext (Finset.mem_antidiagonal.1 (Finset.mem_sigma.1 hp).2) (heq_of_eq rfl)
      · intro _ _; rfl
      · intro _ _; rfl
    _ = ∑ q ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
          (((q.2 + q.1).choose q.2 * n.stirlingSecond (q.2 + q.1) : ℕ) : R) *
            (x ^ q.1 * y ^ q.2) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
      have hgt : n < q.2 + q.1 := by
        rw [Finset.mem_filter] at hnot
        have := not_and.1 hnot hq; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hgt, mul_zero, Nat.cast_zero, zero_mul]
    _ = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (((b + a).choose b * n.stirlingSecond (b + a) : ℕ) : R) * (x ^ a * y ^ b) := by
      rw [Finset.sum_product]

/-- Sign-canceling binomial convolution of Touchard polynomials over a commutative ring $R$:
$\sum_{k=0}^{n} \binom{n}{k} P_{n - k}(-y) P_k(y) = \delta_{n, 0}$. -/
theorem sum_choose_eval_touchardPoly_neg_mul {R : Type*} [CommRing R] (n : ℕ) (y : R) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (Polynomial.touchardPoly R (n - k)).eval (-y) *
          (Polynomial.touchardPoly R k).eval y =
      if n = 0 then 1 else 0 := by
  have hrev :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (Polynomial.touchardPoly R (n - k)).eval (-y) *
            (Polynomial.touchardPoly R k).eval y =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * (Polynomial.touchardPoly R j).eval (-y) *
            (Polynomial.touchardPoly R (n - j)).eval y := by
    refine Finset.sum_nbij' (fun k ↦ n - k) (fun j ↦ n - j)
      (fun k hk ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega))
      (fun j hj ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))
      (fun k hk ↦ by have := Finset.mem_range.1 hk; omega)
      (fun j hj ↦ by have := Finset.mem_range.1 hj; omega) fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Nat.sub_sub_self hle, Nat.choose_symm hle]
  rw [hrev, sum_choose_eval_touchardPoly_mul, neg_add_cancel]
  cases n with
  | zero => simp
  | succ n => simp

end RecurrenceAndShift

end Polynomial

/-! ### 2. Double-exponential formal generating series of Touchard polynomials -/

namespace PowerSeries

section TouchardSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Double-exponential formal generating series
$\sum_{n=0}^{\infty} \frac{P_n(y)}{n!} X^n \in R\llbracket X \rrbracket$ of Touchard polynomials
over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def touchardSeries (y : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (Polynomial.touchardPoly R n).eval y

variable {R}

/-- Definitional unfolding of `PowerSeries.touchardSeries`. -/
theorem touchardSeries_def (y : R) :
    touchardSeries R y =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (Polynomial.touchardPoly R n).eval y := by
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.touchardSeries R y`. -/
@[simp, grind =]
theorem coeff_touchardSeries (y : R) (n : ℕ) :
    coeff n (touchardSeries R y) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (Polynomial.touchardPoly R n).eval y := by
  exact coeff_mk _ _

/-- Double-exponential generating-series identity
$\sum_{n=0}^{\infty} \frac{P_n(y)}{n!} X^n = \exp\bigl(y (e^X - 1)\bigr)$ in
$R\llbracket X \rrbracket$. -/
theorem touchardSeries_eq_exp_comp (y : R) :
    touchardSeries R y =
      PowerSeries.subst (PowerSeries.C y * (PowerSeries.exp R - 1)) (PowerSeries.exp R) := by
  have hsub : HasSubst (C y * (exp R - 1) : R⟦X⟧) := HasSubst.exp_sub_one.mul_right
  ext n
  rw [coeff_touchardSeries, coeff_subst' hsub (exp R) n]
  have hfun :
      (fun d : ℕ ↦ coeff d (exp R) • coeff n ((C y * (exp R - 1)) ^ d)) =
        fun d : ℕ ↦
          algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * ((n.stirlingSecond d : R) * y ^ d) := by
    funext d
    rw [coeff_exp, mul_pow, ← map_pow, ← smul_eq_C_mul, coeff_smul,
      exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_smul, coeff_stirlingSecondPow,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hd : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hrat :
        algebraMap ℚ R (1 / (d.factorial : ℚ)) *
            ((d.factorial : R) * algebraMap ℚ R ((n.stirlingSecond d : ℚ) / (n.factorial : ℚ))) =
          algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.stirlingSecond d : R) := by
      rw [← map_natCast (algebraMap ℚ R) d.factorial, ← map_mul, ← map_mul,
        ← map_natCast (algebraMap ℚ R) (n.stirlingSecond d), ← map_mul]
      congr 1
      field_simp [hd]
    calc
      algebraMap ℚ R (1 / (d.factorial : ℚ)) *
          (y ^ d * ((d.factorial : R) *
            algebraMap ℚ R ((n.stirlingSecond d : ℚ) / (n.factorial : ℚ))))
          = y ^ d * (algebraMap ℚ R (1 / (d.factorial : ℚ)) *
              ((d.factorial : R) *
                algebraMap ℚ R ((n.stirlingSecond d : ℚ) / (n.factorial : ℚ)))) := by ring
      _ = y ^ d * (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.stirlingSecond d : R)) := by rw [hrat]
      _ = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * ((n.stirlingSecond d : R) * y ^ d) := by ring
  rw [hfun, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · rw [← Finset.mul_sum, Polynomial.eval_touchardPoly]
  · intro d hd
    rw [Function.mem_support] at hd
    by_contra hnot
    have hlt : n < d := by simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot; omega
    exact hd (by rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, mul_zero])

end TouchardSeries

end PowerSeries

/-! ### 3. Complementary Bell numbers, shifted ordered Bell numbers, and Wilf's conjecture -/

namespace Nat

/-- The $n$-th *complementary Bell number* (or *Rao–Uppuluri–Carpenter number*, OEIS A000587)
$\tilde{B}_n = \sum_{k=0}^{n} (-1)^k \genfrac{\{}{\}}{0pt}{}{n}{k} \in \mathbb{Z}$. -/
def complementaryBell (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.stirlingSecond k : ℤ)

/-- Definitional unfolding of `Nat.complementaryBell`. -/
theorem complementaryBell_def (n : ℕ) :
    n.complementaryBell = ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.stirlingSecond k : ℤ) := by
  rfl

/-- Evaluation $\tilde{B}_0 = 1$. -/
@[simp] theorem complementaryBell_zero : (0 : ℕ).complementaryBell = 1 := by decide

/-- Evaluation $\tilde{B}_1 = -1$. -/
@[simp] theorem complementaryBell_one : (1 : ℕ).complementaryBell = -1 := by decide

/-- Evaluation $\tilde{B}_2 = 0$ (the unique known zero of $\tilde{B}_n$). -/
@[simp] theorem complementaryBell_two : (2 : ℕ).complementaryBell = 0 := by decide

/-- Evaluation $\tilde{B}_3 = 1$. -/
@[simp] theorem complementaryBell_three : (3 : ℕ).complementaryBell = 1 := by decide

/-- Evaluation $\tilde{B}_4 = 1$. -/
@[simp] theorem complementaryBell_four : (4 : ℕ).complementaryBell = 1 := by decide

/-- Evaluation $\tilde{B}_5 = -2$. -/
@[simp] theorem complementaryBell_five : (5 : ℕ).complementaryBell = -2 := by decide

/-- Over any commutative ring $R$, `(n.complementaryBell : R)` equals `P_n(-1)`. -/
theorem complementaryBell_eq_eval_touchardPoly {R : Type*} [CommRing R] (n : ℕ) :
    (n.complementaryBell : R) = (Polynomial.touchardPoly R n).eval (-1) := by
  rw [complementaryBell_def, Polynomial.eval_touchardPoly, Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- Binomial recurrence $\sum_{k=0}^{n} \binom{n}{k} \tilde{B}_k = -\tilde{B}_{n + 1}$ for
complementary Bell numbers. -/
theorem sum_choose_mul_complementaryBell (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * k.complementaryBell =
      -(n + 1).complementaryBell := by
  have h := Polynomial.eval_touchardPoly_succ (R := ℤ) n (-1)
  simp only [← complementaryBell_eq_eval_touchardPoly (R := ℤ), Int.cast_id] at h
  linarith

/-- The $(r, n)$-th *complementary $r$-Bell number*
$\tilde{B}_{n, r} = \sum_{k=0}^{n} (-1)^k \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r \in
\mathbb{Z}$. -/
def complementaryRBell (r n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.rStirlingSecond r (n + r) (k + r) : ℤ)

/-- Definitional unfolding of `Nat.complementaryRBell`. -/
theorem complementaryRBell_def (r n : ℕ) :
    complementaryRBell r n =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.rStirlingSecond r (n + r) (k + r) : ℤ) := by
  rfl

/-- At $r = 0$, `Nat.complementaryRBell` reduces to `Nat.complementaryBell`. -/
@[simp]
theorem complementaryRBell_zero_left (n : ℕ) :
    complementaryRBell 0 n = n.complementaryBell := by
  simp [complementaryRBell_def, complementaryBell_def]

/-- Over any commutative ring $R$, `(Nat.complementaryRBell r n : R)` equals `T_{n, r}(-1)`. -/
theorem complementaryRBell_eq_eval_rTouchardPoly {R : Type*} [CommRing R] (r n : ℕ) :
    (complementaryRBell r n : R) = (Polynomial.rTouchardPoly R r n).eval (-1) := by
  rw [complementaryRBell_def, Polynomial.eval_rTouchardPoly, Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- Binomial shift identity expressing complementary $r$-Bell numbers in terms of complementary
Bell numbers: $\tilde{B}_{n, r} = \sum_{k=0}^{n} r^k \binom{n}{k} \tilde{B}_{n - k}$. -/
theorem complementaryRBell_eq_sum_choose_mul_complementaryBell (r n : ℕ) :
    complementaryRBell r n =
      ∑ k ∈ Finset.range (n + 1), (r : ℤ) ^ k * (n.choose k : ℤ) * (n - k).complementaryBell := by
  have h := Polynomial.eval_rTouchardPoly_eq_sum_eval_touchardPoly (R := ℤ) r n (-1)
  simpa only [← complementaryRBell_eq_eval_rTouchardPoly (R := ℤ),
    ← complementaryBell_eq_eval_touchardPoly (R := ℤ), Int.cast_id] using h

/-- Dil–Kurt's $(r, n)$-th *shifted ordered Bell number* (with $k!$ non-distinguished block
weighting, as opposed to Mező's $(k + r)!$-weighted `Nat.rOrderedBell`; see A. Dil and V. Kurt,
*Appl. Anal. Discrete Math.* **5** (2011), 212–229):
$w_{n, r} = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r k! \in \mathbb{N}$. -/
def shiftedOrderedBell (r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.rStirlingSecond r (n + r) (k + r) * k.factorial

/-- Definitional unfolding of `Nat.shiftedOrderedBell`. -/
theorem shiftedOrderedBell_def (r n : ℕ) :
    shiftedOrderedBell r n =
      ∑ k ∈ Finset.range (n + 1), Nat.rStirlingSecond r (n + r) (k + r) * k.factorial := by
  rfl

/-- At $r = 0$, `Nat.shiftedOrderedBell` reduces to `Nat.orderedBell`. -/
@[simp]
theorem shiftedOrderedBell_zero_left (n : ℕ) :
    shiftedOrderedBell 0 n = n.orderedBell := by
  rw [shiftedOrderedBell_def, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- Binomial shift identity expressing `Nat.shiftedOrderedBell` in terms of ordered Bell numbers:
$w_{n, r} = \sum_{j=0}^{n} \binom{n}{j} r^{n - j} w_j$. -/
theorem shiftedOrderedBell_eq_sum_choose_mul_orderedBell (r n : ℕ) :
    shiftedOrderedBell r n =
      ∑ j ∈ Finset.range (n + 1), n.choose j * r ^ (n - j) * j.orderedBell := by
  rw [shiftedOrderedBell_def]
  simp_rw [Nat.rStirlingSecond_add_add_eq_sum_range, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have htrim :
      ∑ k ∈ Finset.range (n + 1), n.choose j * j.stirlingSecond k * r ^ (n - j) * k.factorial =
        n.choose j * r ^ (n - j) *
          ∑ k ∈ Finset.range (n + 1), k.factorial * j.stirlingSecond k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htrim, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  congr 1; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) fun k _ hkj ↦ ?_
  have hlt : j < k := by simp only [Finset.mem_range, not_lt] at hkj; omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]

end Nat

namespace Finpartition

/-- The number of finite set partitions of `s` with an even number of blocks minus the number of
partitions of `s` with an odd number of blocks equals `(#s).complementaryBell`. -/
theorem card_even_sub_card_odd {α : Type*} [DecidableEq α] (s : Finset α) :
    (#{P : Finpartition s | Even #P.parts} : ℤ) -
      (#{P : Finpartition s | Odd #P.parts} : ℤ) = (#s).complementaryBell := by
  have hsum_sign :
      ∑ P : Finpartition s, (-1 : ℤ) ^ #P.parts =
        (#{P : Finpartition s | Even #P.parts} : ℤ) -
          (#{P : Finpartition s | Odd #P.parts} : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun P : Finpartition s ↦ Even #P.parts)]
    have heven :
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ Even #P.parts), (-1 : ℤ) ^ #P.parts =
          (#{P : Finpartition s | Even #P.parts} : ℤ) := by
      rw [Finset.sum_congr rfl fun P hP ↦ Even.neg_one_pow (Finset.mem_filter.1 hP).2]; simp
    have hodd_filt :
        Finset.univ.filter (fun P : Finpartition s ↦ ¬Even #P.parts) =
          Finset.univ.filter (fun P : Finpartition s ↦ Odd #P.parts) := by
      ext P; simp [Nat.not_even_iff_odd]
    have hodd :
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ Odd #P.parts), (-1 : ℤ) ^ #P.parts =
          -(#{P : Finpartition s | Odd #P.parts} : ℤ) := by
      rw [Finset.sum_congr rfl fun P hP ↦ Odd.neg_one_pow (Finset.mem_filter.1 hP).2]; simp
    rw [heven, hodd_filt, hodd, sub_eq_add_neg]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)), #P.parts ∈ Finset.range (#s + 1) :=
    fun P _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [← hsum_sign, ← Finset.sum_fiberwise_of_maps_to hmaps, Nat.complementaryBell_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ) ^ k) fun P hP ↦ by
      rw [(Finset.mem_filter.1 hP).2],
    Finset.sum_const, nsmul_eq_mul, card_filter_card_parts_eq s k, mul_comm]

end Finpartition

namespace Nat

/-- **Wilf's complementary Bell nonvanishing conjecture**: for every nonnegative integer $n \ne 2$,
the complementary Bell number $\tilde{B}_n = \sum_{k=0}^{n} (-1)^k \genfrac{\{}{\}}{0pt}{}{n}{k}$
is nonzero (`n.complementaryBell ≠ 0`).

See V. De Angelis and D. Marcello, "Wilf's conjecture", *Amer. Math. Monthly* **123** (2016),
no. 6, 557–573. -/
def WilfBellConjecture : Prop :=
  ∀ n : ℕ, n ≠ 2 → n.complementaryBell ≠ 0

/-- Definitional unfolding of `Nat.WilfBellConjecture`. -/
theorem wilfBellConjecture_def :
    WilfBellConjecture = (∀ n : ℕ, n ≠ 2 → n.complementaryBell ≠ 0) := by
  rfl

/-- Logical equivalence unfolding `Nat.WilfBellConjecture`. -/
@[simp, grind =]
theorem wilfBellConjecture_iff :
    WilfBellConjecture ↔ ∀ n : ℕ, n ≠ 2 → n.complementaryBell ≠ 0 := by
  rfl

/-- Partition-parity characterization of `Nat.WilfBellConjecture`: for every $n \ne 2$, the numbers
of set partitions of `Fin n` with an even and an odd number of blocks are unequal. -/
theorem wilfBellConjecture_iff_card_even_ne_card_odd :
    WilfBellConjecture ↔
      ∀ n : ℕ, n ≠ 2 →
        #{P : Finpartition (Finset.univ : Finset (Fin n)) | Even #P.parts} ≠
          #{P : Finpartition (Finset.univ : Finset (Fin n)) | Odd #P.parts} := by
  rw [wilfBellConjecture_iff]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  have hpar := Finpartition.card_even_sub_card_odd (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hpar
  rw [← hpar, sub_ne_zero]
  exact_mod_cast Iff.rfl

/-- Conditional on `Nat.WilfBellConjecture`, $n = 2$ is the unique nonnegative integer at which
`Nat.complementaryBell` vanishes. -/
theorem WilfBellConjecture.complementaryBell_eq_zero_iff (h : WilfBellConjecture) (n : ℕ) :
    n.complementaryBell = 0 ↔ n = 2 :=
  ⟨fun h0 ↦ Classical.not_not.1 fun hne ↦ h n hne h0, fun hn ↦ hn ▸ complementaryBell_two⟩

/-- Unconditional verification of `Nat.WilfBellConjecture` on the initial range $0 \le n \le 5$:
for every $n \le 5$ with $n \ne 2$, `n.complementaryBell ≠ 0` (whereas
`complementaryBell_two : (2 : ℕ).complementaryBell = 0` shows that $n \ne 2$ is sharp). -/
theorem complementaryBell_ne_zero_of_le_five {n : ℕ} (hle : n ≤ 5) (hne : n ≠ 2) :
    n.complementaryBell ≠ 0 := by
  interval_cases n <;> first | decide | exact absurd rfl hne

end Nat
