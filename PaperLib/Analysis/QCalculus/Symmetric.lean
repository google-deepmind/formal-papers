module

public import PaperLib.Analysis.QCalculus.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Symmetric $(q, q^{-1})$ Jackson $q$-Calculus

Textbook development of symmetric $(q, q^{-1})$ quantum calculus extending `QAnalogue.qInt`,
`QCalculus.qDeriv`, and `QCalculus.jacksonIntegral`:

1. **Symmetric $q$-integers and $q$-factorials**: `QCalculus.symmQInt`, `QCalculus.symmQIntZ`, and
   `QCalculus.symmQFactorial`, defined over any field via the Laurent-polynomial bridge
   $q^{-(n - 1)} [n]_{q^2}$ so that $[n]_q^{\mathrm{sym}} = \frac{q^n - q^{-n}}{q - q^{-1}}$ for
   $q \notin \{0, \pm 1\}$ while remaining well-defined at $q = \pm 1$, together with invariance
   under $q \mapsto q^{-1}$, positivity, non-equality $[n]_q^{\mathrm{sym}} \ne n$ for $n \ge 2$,
   and classical $q \to 1$ limits.
2. **Symmetric Jackson derivative**: `QCalculus.symmQDeriv` given by
   $(D^{(q)} f)(x) = \frac{f(qx) - f(q^{-1}x)}{(q - q^{-1})x}$ for $x \ne 0$ (and $f'(0)$ at
   $x = 0$), invariance under $q \mapsto q^{-1}$, the bridge
   $(D^{(q)} f)(x) = (D_{q^2} f)(q^{-1} x)$, linearity, both symmetric $q$-product rules, positive
   and integer power rules, scaling, the $x$-commutator shift identity, and classical $q \to 1$
   limits.
3. **Symmetric one-sided, interval, and bilateral improper Jackson integrals**:
   `QCalculus.symmBaseJacksonIntegral`, `QCalculus.symmIntervalJacksonIntegral`, and
   `QCalculus.symmImproperJacksonIntegral`, bridging to `QCalculus.jacksonIntegral`, with bounded
   and rapid-decay summability, Fundamental Theorems of symmetric $q$-calculus (both
   $D^{(q)} \int_0^x f\,d_q t = f(x)$ and $\int_0^b D^{(q)} f\,d_q t = f(b) - f(0)$), integral
   uniqueness, and sharpness witnesses.

## Main declarations

* `QCalculus.symmQInt`, `QCalculus.symmQIntZ`, `QCalculus.symmQFactorial`, `QCalculus.symmQInt_inv`,
  `QCalculus.symmQInt_eq_div`, `QCalculus.symmQInt_ne_nat`, `QCalculus.tendsto_symmQInt_nhds_one`.
* `QCalculus.symmQDeriv`, `QCalculus.symmQDeriv_inv_param`,
  `QCalculus.symmQDeriv_eq_qDeriv_sq_div`, `QCalculus.symmQDeriv_mul`, `QCalculus.symmQDeriv_mul'`,
  `QCalculus.symmQDeriv_pow`, `QCalculus.symmQDeriv_zpow`, `QCalculus.tendsto_symmQDeriv_nhds_one`.
* `QCalculus.symmBaseJacksonIntegral`, `QCalculus.symmIntervalJacksonIntegral`,
  `QCalculus.symmImproperJacksonIntegral`, `QCalculus.symmQDeriv_symmBaseJacksonIntegral`,
  `QCalculus.symmBaseJacksonIntegral_symmQDeriv_of_continuousAt_zero`,
  `QCalculus.symmBaseJacksonIntegral_symmQDeriv_of_differentiableAt_zero`,
  `QCalculus.eq_of_forall_symmBaseJacksonIntegral_eq`.
* `QCalculus.symmQInt_half_two_witness`,
  `QCalculus.symmBaseJacksonIntegral_symmQDeriv_const_witness`.

## References

* Julio Cesar Jaramillo Quiceno, Plamen Neytchev Nechev, *On the Deformed Algebras Applications
  to Quantum Physics*, arXiv:2504.04606 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Symmetric $q$-integers and $q$-factorials -/

section SymmQInt

variable {K : Type*} [Field K]

/-- Symmetric $q$-integer $[n]_q^{\mathrm{sym}} = q^{-(n-1)} [n]_{q^2}$, agreeing with
$\frac{q^n - q^{-n}}{q - q^{-1}}$ whenever $q \notin \{0, \pm 1\}$ and evaluating to $n$ at
$q = 1$. -/
def symmQInt (q : K) (n : ℕ) : K :=
  (q ^ (n - 1))⁻¹ * QAnalogue.qInt (q ^ 2) n

/-- Defining formula for `QCalculus.symmQInt`. -/
theorem symmQInt_def (q : K) (n : ℕ) :
    symmQInt q n = (q ^ (n - 1))⁻¹ * QAnalogue.qInt (q ^ 2) n := by
  rw [symmQInt]

/-- Base case $[0]_q^{\mathrm{sym}} = 0$. -/
@[simp, grind =] theorem symmQInt_zero (q : K) : symmQInt q 0 = 0 := by
  simp [symmQInt_def]

/-- Base case $[1]_q^{\mathrm{sym}} = 1$. -/
@[simp, grind =] theorem symmQInt_one_right (q : K) : symmQInt q 1 = 1 := by
  simp [symmQInt_def]

/-- Classical specialization $[n]_1^{\mathrm{sym}} = n$. -/
@[simp, grind =] theorem symmQInt_one_left (n : ℕ) : symmQInt (1 : K) n = (n : K) := by
  simp [symmQInt_def]

/-- Evaluation $[2]_q^{\mathrm{sym}} = q + q^{-1}$ for $q \ne 0$. -/
theorem symmQInt_two {q : K} (hq : q ≠ 0) : symmQInt q 2 = q + q⁻¹ := by
  rw [symmQInt_def, show 2 - 1 = 1 by rfl, pow_one, QAnalogue.qInt_def, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, mul_add, mul_one, inv_mul_eq_div, sq,
    mul_div_cancel_left₀ q hq, add_comm]

/-- Closed form $[n]_q^{\mathrm{sym}} = \frac{q^n - q^{-n}}{q - q^{-1}}$ for
$q \notin \{0, 1, -1\}$. -/
theorem symmQInt_eq_div {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (n : ℕ) :
    symmQInt q n = (q ^ n - (q⁻¹) ^ n) / (q - q⁻¹) := by
  have hq2 : q ^ 2 ≠ 1 := fun h ↦ by
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · exact hq1 rfl
    · exact hqm1 rfl
  have hden : q - q⁻¹ ≠ 0 := fun h ↦ by
    have hq2' : q ^ 2 = 1 := by
      have hm := congr_arg (· * q) h
      simp only [sub_mul, inv_mul_cancel₀ hq0, zero_mul, sub_eq_zero, ← sq] at hm
      exact hm
    exact hq2 hq2'
  cases n with
  | zero => simp
  | succ n =>
    rw [symmQInt_def, Nat.succ_sub_one, qInt_eq_one_sub_pow_div hq2, inv_pow]
    have hqpow : q ^ n ≠ 0 := pow_ne_zero n hq0
    have hq2n : (q ^ 2) ^ (n + 1) = q ^ (n + 1) * q ^ (n + 1) := by
      rw [← pow_add, ← pow_mul, two_mul]
    rw [hq2n]
    field_simp [hq0, hden, hqpow, show 1 - q ^ 2 ≠ 0 from sub_ne_zero.mpr hq2.symm,
      pow_ne_zero (n + 1) hq0]
    rw [pow_succ q n]
    ring

/-- Recurrence $[n + 1]_q^{\mathrm{sym}} = q^{-1} [n]_q^{\mathrm{sym}} + q^n$ for $q \ne 0$
and $n \ge 1$. -/
theorem symmQInt_succ {q : K} (hq : q ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    symmQInt q (n + 1) = q⁻¹ * symmQInt q n + q ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [symmQInt_def, symmQInt_def, Nat.add_sub_cancel, Nat.add_sub_cancel, QAnalogue.qInt_succ,
    mul_add]
  have h1 : (q ^ (m + 1))⁻¹ * QAnalogue.qInt (q ^ 2) (m + 1) =
      q⁻¹ * ((q ^ m)⁻¹ * QAnalogue.qInt (q ^ 2) (m + 1)) := by
    rw [pow_succ', mul_inv, mul_assoc]
  have h2 : (q ^ (m + 1))⁻¹ * (q ^ 2) ^ (m + 1) = q ^ (m + 1) := by
    rw [← pow_mul, two_mul, pow_add q (m + 1) (m + 1), inv_mul_cancel_left₀ (pow_ne_zero _ hq)]
  rw [h1, h2]

/-- Symmetric recurrence $[n + 2]_q^{\mathrm{sym}} = (q + q^{-1}) [n + 1]_q^{\mathrm{sym}} -
[n]_q^{\mathrm{sym}}$ for $q \ne 0$. -/
theorem symmQInt_succ_succ {q : K} (hq : q ≠ 0) (n : ℕ) :
    symmQInt q (n + 2) = (q + q⁻¹) * symmQInt q (n + 1) - symmQInt q n := by
  cases n with
  | zero => simp [symmQInt_two hq]
  | succ n =>
    rw [symmQInt_succ hq (by omega), symmQInt_succ hq (by omega)]
    have hinv : q⁻¹ * q ^ (n + 1) = q ^ n := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    have hqinv : q * (q⁻¹ * symmQInt q (n + 1)) = symmQInt q (n + 1) := by
      rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    calc q⁻¹ * (q⁻¹ * symmQInt q (n + 1) + q ^ (n + 1)) + q ^ (n + 2)
        = q⁻¹ * (q⁻¹ * symmQInt q (n + 1)) + q ^ n + q * q ^ (n + 1) := by
          rw [mul_add, hinv, pow_succ', add_assoc]
      _ = (q + q⁻¹) * (q⁻¹ * symmQInt q (n + 1) + q ^ (n + 1)) -
            symmQInt q (n + 1) := by
          rw [add_mul, mul_add, mul_add, hqinv, hinv]
          ring

/-- Symmetry under $q \mapsto q^{-1}$: $[n]_{q^{-1}}^{\mathrm{sym}} = [n]_q^{\mathrm{sym}}$. -/
@[simp, grind =] theorem symmQInt_inv (q : K) (n : ℕ) : symmQInt q⁻¹ n = symmQInt q n := by
  by_cases hq : q = 0
  · subst hq; simp
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [symmQInt_succ_succ (inv_ne_zero hq) n, symmQInt_succ_succ hq n, inv_inv,
          ih (n + 1) (by omega), ih n (by omega), add_comm q⁻¹ q]

/-- Sum-of-powers expansion $[n]_q^{\mathrm{sym}} = \sum_{i = 0}^{n - 1} q^{2i - (n - 1)}$ for
$q \ne 0$. -/
theorem symmQInt_eq_sum_zpow {q : K} (hq : q ≠ 0) (n : ℕ) :
    symmQInt q n = ∑ i ∈ Finset.range n, q ^ (2 * (i : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
  rw [symmQInt_def, QAnalogue.qInt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq, mul_comm 2 i]
  congr 1; omega

/-- Signed symmetric $q$-integer $[n]_q^{\mathrm{sym}}$ for $n \in \mathbb{Z}$, extending
`symmQInt` by $[-n]_q^{\mathrm{sym}} = -[n]_q^{\mathrm{sym}}$. -/
def symmQIntZ (q : K) (n : ℤ) : K :=
  if 0 ≤ n then symmQInt q n.toNat else -symmQInt q (-n).toNat

/-- Defining formula for `QCalculus.symmQIntZ`. -/
theorem symmQIntZ_def (q : K) (n : ℤ) :
    symmQIntZ q n = if 0 ≤ n then symmQInt q n.toNat else -symmQInt q (-n).toNat := by
  rw [symmQIntZ]

@[simp, grind =] theorem symmQIntZ_natCast (q : K) (n : ℕ) :
    symmQIntZ q (n : ℤ) = symmQInt q n := by
  simp [symmQIntZ_def]

@[simp, grind =] theorem symmQIntZ_zero (q : K) : symmQIntZ q 0 = 0 := by
  simp [symmQIntZ_def]

@[simp, grind =] theorem symmQIntZ_one_right (q : K) : symmQIntZ q 1 = 1 := by
  simpa using symmQIntZ_natCast q 1

@[simp, grind =] theorem symmQIntZ_one_left (n : ℤ) : symmQIntZ (1 : K) n = (n : K) := by
  rw [symmQIntZ_def]
  split_ifs with hn
  · rw [symmQInt_one_left]
    have h1 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← Int.cast_natCast (R := K), h1]
  · rw [symmQInt_one_left]
    have h1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast (R := K), h1, Int.cast_neg, neg_neg]

@[simp, grind =] theorem symmQIntZ_neg (q : K) (n : ℤ) :
    symmQIntZ q (-n) = -symmQIntZ q n := by
  rw [symmQIntZ_def, symmQIntZ_def]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ -n) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), neg_neg]
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hn.le h), neg_neg]

@[simp, grind =] theorem symmQIntZ_inv (q : K) (n : ℤ) :
    symmQIntZ q⁻¹ n = symmQIntZ q n := by
  simp [symmQIntZ_def]

/-- Closed form $[n]_q^{\mathrm{sym}} = \frac{q^n - q^{-n}}{q - q^{-1}}$ for $n \in \mathbb{Z}$
and $q \notin \{0, 1, -1\}$. -/
theorem symmQIntZ_eq_div {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (n : ℤ) :
    symmQIntZ q n = (q ^ n - q ^ (-n)) / (q - q⁻¹) := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [symmQIntZ_natCast, symmQInt_eq_div hq0 hq1 hqm1, zpow_natCast, zpow_neg, zpow_natCast,
      inv_pow]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have hn_eq : n = -(m : ℤ) := by omega
    rw [hn_eq, symmQIntZ_neg, symmQIntZ_natCast, symmQInt_eq_div hq0 hq1 hqm1, neg_neg,
      zpow_neg, zpow_natCast, inv_pow, ← neg_div, neg_sub]

/-- The symmetric $q$-factorial $[n]_q^{\mathrm{sym}}! = \prod_{i = 1}^n [i]_q^{\mathrm{sym}}$. -/
def symmQFactorial (q : K) (n : ℕ) : K :=
  ∏ i ∈ Finset.range n, symmQInt q (i + 1)

/-- Defining formula for `QCalculus.symmQFactorial`. -/
theorem symmQFactorial_def (q : K) (n : ℕ) :
    symmQFactorial q n = ∏ i ∈ Finset.range n, symmQInt q (i + 1) := by
  rw [symmQFactorial]

@[simp, grind =] theorem symmQFactorial_zero (q : K) : symmQFactorial q 0 = 1 := by
  simp [symmQFactorial_def]

@[grind =] theorem symmQFactorial_succ (q : K) (n : ℕ) :
    symmQFactorial q (n + 1) = symmQFactorial q n * symmQInt q (n + 1) := by
  simp [symmQFactorial_def, Finset.prod_range_succ]

@[simp, grind =] theorem symmQFactorial_one_right (q : K) : symmQFactorial q 1 = 1 := by
  simp [symmQFactorial_succ]

@[simp, grind =] theorem symmQFactorial_one_left (n : ℕ) :
    symmQFactorial (1 : K) n = (n.factorial : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [symmQFactorial_succ, ih, symmQInt_one_left, ← Nat.cast_mul, mul_comm, Nat.factorial_succ]

@[simp, grind =] theorem symmQFactorial_inv (q : K) (n : ℕ) :
    symmQFactorial q⁻¹ n = symmQFactorial q n := by
  simp [symmQFactorial_def]

end SymmQInt

section SymmQIntReal

/-- Strict positivity $0 < [n]_q^{\mathrm{sym}}$ over `ℝ` for $q > 0$ and $n > 0$. -/
theorem symmQInt_pos {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) : 0 < symmQInt q n := by
  rw [symmQInt_def]
  exact mul_pos (inv_pos.mpr (pow_pos hq _)) (qInt_pos (sq_nonneg q) hn)

/-- Strict positivity $0 < [n]_q^{\mathrm{sym}}!$ over `ℝ` for $q > 0$. -/
theorem symmQFactorial_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < symmQFactorial q n := by
  rw [symmQFactorial_def]
  exact Finset.prod_pos fun i _ ↦ symmQInt_pos hq (Nat.succ_pos i)

private lemma symmQInt_add_two_eq {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    symmQInt q (n + 2) = q ^ (n + 1) + (q ^ (n + 1))⁻¹ + symmQInt q n := by
  rw [symmQInt_eq_sum_zpow hq, symmQInt_eq_sum_zpow hq]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hshift :
      ∑ x ∈ Finset.range n, q ^ (2 * ((x + 1 : ℕ) : ℤ) - ((n + 2 - 1 : ℕ) : ℤ)) =
        ∑ i ∈ Finset.range n, q ^ (2 * (i : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rcases n with _ | m
    · omega
    · congr 1; omega
  have htop : q ^ (2 * ((n + 1 : ℕ) : ℤ) - ((n + 2 - 1 : ℕ) : ℤ)) = q ^ (n + 1) := by
    rw [show 2 * ((n + 1 : ℕ) : ℤ) - ((n + 2 - 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) by omega,
      zpow_natCast]
  have hbot : q ^ (2 * ((0 : ℕ) : ℤ) - ((n + 2 - 1 : ℕ) : ℤ)) = (q ^ (n + 1))⁻¹ := by
    rw [show 2 * ((0 : ℕ) : ℤ) - ((n + 2 - 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast]
  rw [hshift, htop, hbot]
  ring

private lemma le_symmQInt_of_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : (n : ℝ) ≤ symmQInt q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [symmQInt_add_two_eq hq.ne' n]
      have hpair : (2 : ℝ) ≤ q ^ (n + 1) + (q ^ (n + 1))⁻¹ := by
        have hsq : 0 ≤ (q ^ (n + 1) - 1) ^ 2 := sq_nonneg _
        have hmul : (2 : ℝ) * q ^ (n + 1) ≤ (q ^ (n + 1)) ^ 2 + 1 := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hmul (pow_pos hq (n + 1)).le
        simpa [field, (pow_pos hq (n + 1)).ne'] using hdiv
      have ihn := ih n (by omega)
      push_cast
      linarith

/-- Strict inequality $n < [n]_q^{\mathrm{sym}}$ for $q > 0$, $q \ne 1$, and $n \ge 2$. -/
theorem lt_symmQInt_of_pos {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) < symmQInt q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [symmQInt_add_two_eq hq.ne' m]
  have hqm1 : q ^ (m + 1) ≠ 1 := by
    intro h
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · exact absurd h (pow_lt_one₀ hq.le hlt (Nat.succ_ne_zero m)).ne
    · exact absurd h (one_lt_pow₀ hgt (Nat.succ_ne_zero m)).ne'
  have hpair : (2 : ℝ) < q ^ (m + 1) + (q ^ (m + 1))⁻¹ := by
    have hsq : 0 < (q ^ (m + 1) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hqm1)
    have hmul : (2 : ℝ) * q ^ (m + 1) < (q ^ (m + 1)) ^ 2 + 1 := by nlinarith
    have hdiv := div_lt_div_of_pos_right hmul (pow_pos hq (m + 1))
    simpa [field, (pow_pos hq (m + 1)).ne'] using hdiv
  have hm := le_symmQInt_of_pos hq m
  push_cast
  linarith

private lemma symmQInt_neg_eq_of_neg (q : ℝ) (n : ℕ) :
    symmQInt q n = (-1 : ℝ) ^ (n - 1) * symmQInt (-q) n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [symmQInt_def, symmQInt_def, Nat.succ_sub_one, neg_sq, neg_pow q n, mul_inv]
    have hneg1 : ((-1 : ℝ) ^ n)⁻¹ = (-1 : ℝ) ^ n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, inv_one]
      · rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, inv_neg, inv_one]
    have hsq1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hneg1]
    calc (q ^ n)⁻¹ * QAnalogue.qInt (q ^ 2) (n + 1)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((q ^ n)⁻¹ * QAnalogue.qInt (q ^ 2) (n + 1)) := by
          rw [hsq1, one_mul]
      _ = (-1 : ℝ) ^ n * ((q ^ n)⁻¹ * (-1 : ℝ) ^ n * QAnalogue.qInt (q ^ 2) (n + 1)) := by
          ring
      _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (q ^ n)⁻¹ * QAnalogue.qInt (q ^ 2) (n + 1)) := by
          ring

/-- Non-equality $[n]_q^{\mathrm{sym}} \ne n$ over `ℝ` for $q \notin \{0, 1, -1\}$ and $n \ge 2$. -/
theorem symmQInt_ne_nat {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    {n : ℕ} (hn : 2 ≤ n) : symmQInt q n ≠ (n : ℝ) := by
  rcases lt_or_gt_of_ne hq0 with hneg | hpos
  · rw [symmQInt_neg_eq_of_neg q n]
    have hnq1 : -q ≠ 1 := fun h ↦ hqm1 (by linarith)
    have hgt := lt_symmQInt_of_pos (neg_pos.mpr hneg) hnq1 hn
    rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]; exact hgt.ne'
    · rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
      have hpos_symm : 0 < symmQInt (-q) n := symmQInt_pos (neg_pos.mpr hneg) (by omega)
      linarith
  · exact (lt_symmQInt_of_pos hpos hq1 hn).ne'

/-- Classical $q \to 1$ limit $\lim_{q \to 1} [n]_q^{\mathrm{sym}} = n$ over `ℝ`. -/
theorem tendsto_symmQInt_nhds_one (n : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ symmQInt q n) (nhds 1) (nhds (n : ℝ)) := by
  have hsum : Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qInt (q ^ 2) n) (nhds 1) (nhds (n : ℝ)) := by
    simp only [QAnalogue.qInt_def]
    have hterm : ∀ i ∈ Finset.range n,
        Filter.Tendsto (fun q : ℝ ↦ (q ^ 2) ^ i) (nhds 1) (nhds (1 : ℝ)) := fun i _ ↦ by
      have hcont : Continuous (fun q : ℝ ↦ (q ^ 2) ^ i) := (continuous_pow 2).pow i
      simpa using hcont.tendsto (1 : ℝ)
    simpa using tendsto_finsetSum (Finset.range n) hterm
  have hinv : Filter.Tendsto (fun q : ℝ ↦ (q ^ (n - 1))⁻¹) (nhds 1) (nhds (1 : ℝ)) := by
    simpa using ((continuous_pow (n - 1)).tendsto (1 : ℝ)).inv₀
      (by norm_num : (1 : ℝ) ^ (n - 1) ≠ 0)
  have hmul := hinv.mul hsum
  rw [one_mul] at hmul
  exact hmul.congr fun q ↦ (symmQInt_def q n).symm

/-- Classical $q \to 1$ limit $\lim_{q \to 1} [n]_q^{\mathrm{sym}}! = n!$ over `ℝ`. -/
theorem tendsto_symmQFactorial_nhds_one (n : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ symmQFactorial q n) (nhds 1) (nhds (n.factorial : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ)]
    simpa only [symmQFactorial_succ] using ih.mul (tendsto_symmQInt_nhds_one (n + 1))

end SymmQIntReal

/-! ### Symmetric Jackson derivative $D^{(q)}$ -/

section SymmQDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Symmetric Jackson $q$-derivative $(D^{(q)} f)(x) = \frac{f(qx) - f(q^{-1}x)}{(q - q^{-1})x}$
for $x \ne 0$, and $f'(0)$ at $x = 0$. -/
noncomputable def symmQDeriv (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  by classical exact if x = 0 then deriv f 0 else (f (q * x) - f (q⁻¹ * x)) / ((q - q⁻¹) * x)

/-- Defining formula for `QCalculus.symmQDeriv`. -/
theorem symmQDeriv_def (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    symmQDeriv q f x =
      (by classical exact if x = 0 then deriv f 0 else
        (f (q * x) - f (q⁻¹ * x)) / ((q - q⁻¹) * x)) := by
  rw [symmQDeriv]

/-- Evaluation of `QCalculus.symmQDeriv` away from `0`. -/
theorem symmQDeriv_of_ne_zero {q : 𝕜} {f : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q f x = (f (q * x) - f (q⁻¹ * x)) / ((q - q⁻¹) * x) := by
  classical simp [symmQDeriv_def, hx]

@[simp, grind =] theorem symmQDeriv_zero (q : 𝕜) (f : 𝕜 → 𝕜) :
    symmQDeriv q f 0 = deriv f 0 := by
  classical simp [symmQDeriv_def]

/-- Congruence of `QCalculus.symmQDeriv` at a nonzero point $x$. -/
theorem symmQDeriv_congr {q : 𝕜} {f g : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0)
    (h1 : f (q * x) = g (q * x)) (h2 : f (q⁻¹ * x) = g (q⁻¹ * x)) :
    symmQDeriv q f x = symmQDeriv q g x := by
  rw [symmQDeriv_of_ne_zero hx, symmQDeriv_of_ne_zero hx, h1, h2]

/-- Symmetry under $q \mapsto q^{-1}$: $D^{(q^{-1})} f(x) = D^{(q)} f(x)$ unconditionally. -/
@[simp, grind =] theorem symmQDeriv_inv_param (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    symmQDeriv q⁻¹ f x = symmQDeriv q f x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [symmQDeriv_of_ne_zero hx, symmQDeriv_of_ne_zero hx, inv_inv]
    rw [show q⁻¹ - q = -(q - q⁻¹) by ring, neg_mul, div_neg, neg_div', neg_sub]

/-- Bridge to the one-sided Jackson derivative:
$(D^{(q)} f)(x) = (D_{q^2} f)(q^{-1} x)$ for $q \ne 0$ and $x \ne 0$. -/
theorem symmQDeriv_eq_qDeriv_sq_div {q : 𝕜} (hq : q ≠ 0) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q f x = qDeriv (q ^ 2) f (q⁻¹ * x) := by
  rw [symmQDeriv_of_ne_zero hx, qDeriv_of_ne_zero (mul_ne_zero (inv_ne_zero hq) hx)]
  have hmul : q ^ 2 * (q⁻¹ * x) = q * x := by
    rw [sq, mul_assoc q q (q⁻¹ * x), ← mul_assoc q q⁻¹ x, mul_inv_cancel₀ hq, one_mul]
  have hden : (1 - q ^ 2) * (q⁻¹ * x) = -((q - q⁻¹) * x) := by
    field_simp [hq]; ring
  rw [hmul, hden, div_neg, neg_div', neg_sub]

@[simp, grind =] theorem symmQDeriv_one_of_ne_zero (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv 1 f x = 0 := by
  simp [symmQDeriv_of_ne_zero hx]

@[simp, grind =] theorem symmQDeriv_neg_one_of_ne_zero (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv (-1) f x = 0 := by
  simp [symmQDeriv_of_ne_zero hx]

@[simp] theorem symmQDeriv_const (q c : 𝕜) (x : 𝕜) :
    symmQDeriv q (fun _ ↦ c) x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [symmQDeriv_of_ne_zero hx]

/-- Identity rule $D^{(q)}(\mathrm{id})(x) = 1$ for $q \notin \{0, 1, -1\}$. -/
theorem symmQDeriv_id {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (x : 𝕜) :
    symmQDeriv q id x = 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [symmQDeriv_of_ne_zero hx, id_eq, id_eq, ← sub_mul]
    have hden : (q - q⁻¹) * x ≠ 0 := by
      refine mul_ne_zero (fun h ↦ ?_) hx
      have hsq : q ^ 2 = 1 := by
        have hm := congr_arg (· * q) h
        simp only [sub_mul, inv_mul_cancel₀ hq0, zero_mul, sub_eq_zero, ← sq] at hm
        exact hm
      rcases sq_eq_one_iff.mp hsq with rfl | rfl
      · exact hq1 rfl
      · exact hqm1 rfl
    exact div_self hden

/-- Additivity of `QCalculus.symmQDeriv` away from zero. -/
theorem symmQDeriv_add (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ f t + g t) x = symmQDeriv q f x + symmQDeriv q g x := by
  simp only [symmQDeriv_of_ne_zero hx]; rw [← add_div]; congr 1; ring

/-- Subtractivity of `QCalculus.symmQDeriv` away from zero. -/
theorem symmQDeriv_sub (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ f t - g t) x = symmQDeriv q f x - symmQDeriv q g x := by
  simp only [symmQDeriv_of_ne_zero hx]; rw [← sub_div]; congr 1; ring

/-- Negation rule for `QCalculus.symmQDeriv` away from zero. -/
theorem symmQDeriv_neg (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ -f t) x = -symmQDeriv q f x := by
  simp only [symmQDeriv_of_ne_zero hx]; rw [← neg_div]; congr 1; ring

/-- Left scalar linearity of `QCalculus.symmQDeriv` away from zero. -/
theorem symmQDeriv_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ c * f t) x = c * symmQDeriv q f x := by
  simp only [symmQDeriv_of_ne_zero hx, ← mul_sub, mul_div_assoc']

/-- Right scalar linearity of `QCalculus.symmQDeriv` away from zero. -/
theorem symmQDeriv_mul_const (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ f t * c) x = symmQDeriv q f x * c := by
  simp only [mul_comm _ c]; exact symmQDeriv_const_mul q c f hx

/-- Finite-sum linearity of `QCalculus.symmQDeriv` away from zero. -/
theorem symmQDeriv_fun_sum {ι : Type*} (s : Finset ι) (q : 𝕜) (f : ι → 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, symmQDeriv q (f i) x := by
  simp only [symmQDeriv_of_ne_zero hx, ← Finset.sum_sub_distrib, ← Finset.sum_div]

/-- First symmetric $q$-product rule
$D^{(q)}(fg)(x) = (D^{(q)} f)(x) g(q^{-1} x) + f(qx) (D^{(q)} g)(x)$ for $x \ne 0$. -/
theorem symmQDeriv_mul (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ f t * g t) x =
      symmQDeriv q f x * g (q⁻¹ * x) + f (q * x) * symmQDeriv q g x := by
  simp only [symmQDeriv_of_ne_zero hx]
  by_cases hq : q - q⁻¹ = 0
  · simp [hq]
  · field_simp [mul_ne_zero hq hx]; ring

/-- Second symmetric $q$-product rule
$D^{(q)}(fg)(x) = (D^{(q)} f)(x) g(qx) + f(q^{-1} x) (D^{(q)} g)(x)$ for $x \ne 0$. -/
theorem symmQDeriv_mul' (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ f t * g t) x =
      symmQDeriv q f x * g (q * x) + f (q⁻¹ * x) * symmQDeriv q g x := by
  simp only [symmQDeriv_of_ne_zero hx]
  by_cases hq : q - q⁻¹ = 0
  · simp [hq]
  · field_simp [mul_ne_zero hq hx]; ring

/-- Monomial power rule $D^{(q)}(t \mapsto t^n)(x) = [n]_q^{\mathrm{sym}} x^{n - 1}$ for
$q \notin \{0, 1, -1\}$ and $n \in \mathbb{N}$ (at $x \ne 0$, or any $x$ when $n \ne 0$). -/
theorem symmQDeriv_pow {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    (n : ℕ) {x : 𝕜} (hx : x ≠ 0 ∨ n ≠ 0) :
    symmQDeriv q (fun t ↦ t ^ n) x = symmQInt q n * x ^ (n - 1) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hn0 : n ≠ 0 := hx.resolve_left (not_not.mpr rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [symmQDeriv_zero, (hasDerivAt_pow (m + 1) (0 : 𝕜)).deriv]
    cases m with
    | zero => simp
    | succ m => simp
  · have hqden : q - q⁻¹ ≠ 0 := by
      intro h
      have hm := congr_arg (· * q) h
      simp only [sub_mul, inv_mul_cancel₀ hq0, zero_mul, sub_eq_zero, ← sq] at hm
      rcases sq_eq_one_iff.mp hm with rfl | rfl
      · exact hq1 rfl
      · exact hqm1 rfl
    rw [symmQDeriv_of_ne_zero hx0, symmQInt_eq_div hq0 hq1 hqm1]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, mul_pow, mul_pow]
      field_simp [hqden, hx0]
      rw [pow_succ x n]
      ring

/-- Integer-power rule $D^{(q)}(t \mapsto t^n)(x) = [n]_q^{\mathrm{sym}} x^{n - 1}$ for
$n \in \mathbb{Z}$, $x \ne 0$, and $q \notin \{0, 1, -1\}$. -/
theorem symmQDeriv_zpow {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    (n : ℤ) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ t ^ n) x = symmQIntZ q n * x ^ (n - 1) := by
  have hqden : q - q⁻¹ ≠ 0 := by
    intro h
    have hm := congr_arg (· * q) h
    simp only [sub_mul, inv_mul_cancel₀ hq0, zero_mul, sub_eq_zero, ← sq] at hm
    rcases sq_eq_one_iff.mp hm with rfl | rfl
    · exact hq1 rfl
    · exact hqm1 rfl
  rw [symmQDeriv_of_ne_zero hx, symmQIntZ_eq_div hq0 hq1 hqm1, mul_zpow, mul_zpow,
    zpow_sub_one₀ hx, inv_zpow, zpow_neg]
  have hqn : q ^ n ≠ 0 := zpow_ne_zero n hq0
  have hxn : x ^ n ≠ 0 := zpow_ne_zero n hx
  field_simp [hqden, hx, hq0, hqn, hxn]

/-- Scaling rule $D^{(q)}(t \mapsto f(c t))(x) = c (D^{(q)} f)(c x)$ for $x \ne 0$. -/
theorem symmQDeriv_comp_mul_left (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    symmQDeriv q (fun t ↦ f (c * t)) x = c * symmQDeriv q f (c * x) := by
  by_cases hc : c = 0
  · subst hc; simp [symmQDeriv_of_ne_zero hx]
  · rw [symmQDeriv_of_ne_zero hx, symmQDeriv_of_ne_zero (mul_ne_zero hc hx), mul_left_comm c q x,
      mul_left_comm c q⁻¹ x]
    by_cases hq : q - q⁻¹ = 0
    · simp [hq]
    · field_simp [hc, hx, hq]

/-- Exact commutator identity for multiplication by $x$ and $D^{(q)}$:
$x (D^{(q)} f)(x) - D^{(q)}(t \mapsto t f(t))(x) = -(f(q^{-1} x) + (q - 1) x (D^{(q)} f)(x))$
for $q \notin \{0, 1, -1\}$ and $x \ne 0$. -/
theorem x_mul_symmQDeriv_sub_symmQDeriv_mul_x {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    x * symmQDeriv q f x - symmQDeriv q (fun t ↦ t * f t) x =
      -(f (q⁻¹ * x) + (q - 1) * x * symmQDeriv q f x) := by
  have hmul := symmQDeriv_mul q (fun t ↦ t) f hx
  have hid : symmQDeriv q (fun t ↦ t) x = 1 := symmQDeriv_id hq0 hq1 hqm1 x
  rw [hmul, hid, one_mul]
  ring

/-- Second form of the commutator identity for multiplication by $x$ and $D^{(q)}$:
$x (D^{(q)} f)(x) - D^{(q)}(t \mapsto t f(t))(x) = -(f(q x) + (q^{-1} - 1) x (D^{(q)} f)(x))$
for $q \notin \{0, 1, -1\}$ and $x \ne 0$. -/
theorem x_mul_symmQDeriv_sub_symmQDeriv_mul_x' {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    x * symmQDeriv q f x - symmQDeriv q (fun t ↦ t * f t) x =
      -(f (q * x) + (q⁻¹ - 1) * x * symmQDeriv q f x) := by
  have hmul := symmQDeriv_mul' q (fun t ↦ t) f hx
  have hid : symmQDeriv q (fun t ↦ t) x = 1 := symmQDeriv_id hq0 hq1 hqm1 x
  rw [hmul, hid, one_mul]
  ring

end SymmQDeriv

section SymmQDerivLimit

open Filter
open scoped Topology

/-- Classical limit $\lim_{q \to 1} (D^{(q)} f)(x) = f'$ whenever $f$ has derivative $f'$ at
$x \ne 0$. -/
theorem tendsto_symmQDeriv_nhds_one {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : x ≠ 0) :
    Tendsto (fun q : ℝ ↦ symmQDeriv q f x) (𝓝[≠] 1) (𝓝 f') := by
  have hslope : Tendsto (fun y : ℝ ↦ (f y - f x) / (y - x)) (𝓝[≠] x) (𝓝 f') := by
    simpa only [slope_fun_def, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div] using
      hasDerivAt_iff_tendsto_slope.mp hf
  have hmul_q : Tendsto (fun q : ℝ ↦ q * x) (𝓝[≠] 1) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun q : ℝ ↦ q * x) := continuous_id.mul continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      intro hqx
      exact hq (mul_right_cancel₀ hx (by simpa using hqx))
  have hmul_inv : Tendsto (fun q : ℝ ↦ q⁻¹ * x) (𝓝[≠] 1) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun q : ℝ ↦ q⁻¹ * x) 1 :=
        (continuousAt_inv₀ one_ne_zero).mul continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)]
        with q hq hq0
      intro hqx
      have hqi : q⁻¹ = 1 := mul_right_cancel₀ hx (by simpa using hqx)
      exact hq (inv_eq_one.mp hqi)
  have hs1 : Tendsto (fun q : ℝ ↦ (f (q * x) - f x) / ((q - 1) * x)) (𝓝[≠] 1) (𝓝 f') := by
    refine (hslope.comp hmul_q).congr' ?_
    filter_upwards with q
    simp [Function.comp_apply, sub_mul]
  have hs2 : Tendsto (fun q : ℝ ↦ (f (q⁻¹ * x) - f x) / ((q⁻¹ - 1) * x)) (𝓝[≠] 1) (𝓝 f') := by
    refine (hslope.comp hmul_inv).congr' ?_
    filter_upwards with q
    simp [Function.comp_apply, sub_mul]
  have hcomb : Tendsto (fun q : ℝ ↦
      (q / (q + 1)) * ((f (q * x) - f x) / ((q - 1) * x)) +
      (1 / (q + 1)) * ((f (q⁻¹ * x) - f x) / ((q⁻¹ - 1) * x)))
      (𝓝[≠] 1) (𝓝 ((1 / 2) * f' + (1 / 2) * f')) := by
    have hq1 : Tendsto (fun q : ℝ ↦ q / (q + 1)) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
      have hcont : ContinuousAt (fun q : ℝ ↦ q / (q + 1)) 1 :=
        continuousAt_id.div (continuousAt_id.add continuousAt_const) (by norm_num)
      simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hq2 : Tendsto (fun q : ℝ ↦ (1 : ℝ) / (q + 1)) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
      have hcont : ContinuousAt (fun q : ℝ ↦ (1 : ℝ) / (q + 1)) 1 :=
        continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
      simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact (hq1.mul hs1).add (hq2.mul hs2)
  have hhalf : (1 / 2 : ℝ) * f' + (1 / 2 : ℝ) * f' = f' := by ring
  rw [hhalf] at hcomb
  refine hcomb.congr' ?_
  have hmem0 : ∀ᶠ q : ℝ in 𝓝[≠] 1, q ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)
  have hmemm1 : ∀ᶠ q : ℝ in 𝓝[≠] 1, q ≠ -1 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (1 : ℝ) ≠ -1))
  filter_upwards [self_mem_nhdsWithin, hmem0, hmemm1] with q hq1 hq0 hqm1
  have hqadd : q + 1 ≠ 0 := fun h ↦ hqm1 (by linarith)
  have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hqinv1 : q⁻¹ - 1 = -(q - 1) / q := by field_simp [hq0]; ring
  have hden_eq : q - q⁻¹ = (q + 1) * (q - 1) / q := by field_simp [hq0]; ring
  rw [symmQDeriv_of_ne_zero hx, hqinv1, hden_eq]
  field_simp [hq0, hqadd, hqsub, hx]
  ring

/-- One-sided classical limit $\lim_{q \to 1^-} (D^{(q)} f)(x) = f'$ for $q \in (0, 1)$. -/
theorem tendsto_symmQDeriv_nhdsLT_one {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : x ≠ 0) :
    Tendsto (fun q : ℝ ↦ symmQDeriv q f x) (𝓝[<] 1) (𝓝 f') :=
  (tendsto_symmQDeriv_nhds_one hf hx).mono_left
    (nhdsWithin_mono 1 fun _ h ↦ ne_of_lt h)

end SymmQDerivLimit

/-! ### Symmetric one-sided, interval, and improper Jackson integrals -/

section SymmJacksonIntegral

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Symmetric one-sided Jackson integral
$\int_0^b f(x)\,d_q^{\mathrm{sym}} x = b (q^{-1} - q) \sum_{n=0}^\infty q^{2n+1} f(b q^{2n+1})$. -/
noncomputable def symmBaseJacksonIntegral (q : 𝕜) (f : 𝕜 → 𝕜) (b : 𝕜) : 𝕜 :=
  b * (q⁻¹ - q) * ∑' n : ℕ, q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1))

/-- Defining formula for `QCalculus.symmBaseJacksonIntegral`. -/
theorem symmBaseJacksonIntegral_def (q : 𝕜) (f : 𝕜 → 𝕜) (b : 𝕜) :
    symmBaseJacksonIntegral q f b =
      b * (q⁻¹ - q) * ∑' n : ℕ, q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)) := by
  rw [symmBaseJacksonIntegral]

@[simp, grind =] theorem symmBaseJacksonIntegral_zero_right (q : 𝕜) (f : 𝕜 → 𝕜) :
    symmBaseJacksonIntegral q f 0 = 0 := by simp [symmBaseJacksonIntegral_def]

@[simp, grind =] theorem symmBaseJacksonIntegral_zero_left (f : 𝕜 → 𝕜) (b : 𝕜) :
    symmBaseJacksonIntegral 0 f b = 0 := by simp [symmBaseJacksonIntegral_def]

@[simp, grind =] theorem symmBaseJacksonIntegral_one_left (f : 𝕜 → 𝕜) (b : 𝕜) :
    symmBaseJacksonIntegral 1 f b = 0 := by simp [symmBaseJacksonIntegral_def]

@[simp, grind =] theorem symmBaseJacksonIntegral_neg_one_left (f : 𝕜 → 𝕜) (b : 𝕜) :
    symmBaseJacksonIntegral (-1) f b = 0 := by simp [symmBaseJacksonIntegral_def]

/-- Bridge identity $\int_0^b f(x)\,d_q^{\mathrm{sym}} x = q^{-1} \int_0^{q b} f(x)\,d_{q^2} x$
for $q \ne 0$. -/
theorem symmBaseJacksonIntegral_eq_inv_mul_jacksonIntegral {q : 𝕜} (hq : q ≠ 0)
    (f : 𝕜 → 𝕜) (b : 𝕜) :
    symmBaseJacksonIntegral q f b = q⁻¹ * jacksonIntegral (q ^ 2) f (q * b) := by
  rw [symmBaseJacksonIntegral_def, jacksonIntegral_def]
  have hsum : (∑' n : ℕ, (q ^ 2) ^ n * f (q * b * (q ^ 2) ^ n)) =
      q⁻¹ * ∑' n : ℕ, q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hqpow : (q ^ 2) ^ n = q ^ (2 * n) := (pow_mul q 2 n).symm
    have harg : q * b * (q ^ 2) ^ n = b * q ^ (2 * n + 1) := by
      rw [hqpow, pow_succ']; ring
    have hcoeff : q ^ (2 * n) = q⁻¹ * q ^ (2 * n + 1) := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    rw [harg, hqpow, hcoeff, mul_assoc]
  rw [hsum]
  have hcoeff : q⁻¹ * ((1 - q ^ 2) * (q * b)) * q⁻¹ = b * (q⁻¹ - q) := by
    field_simp [hq]
  calc b * (q⁻¹ - q) * ∑' n : ℕ, q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1))
      = q⁻¹ * ((1 - q ^ 2) * (q * b)) * q⁻¹ *
          ∑' n : ℕ, q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)) := by rw [hcoeff]
    _ = q⁻¹ * ((1 - q ^ 2) * (q * b) *
          (q⁻¹ * ∑' n : ℕ, q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)))) := by ring

/-- Pointwise congruence on $\{b q^{2n+1} : n \in \mathbb{N}\}$. -/
theorem symmBaseJacksonIntegral_congr (q : 𝕜) {f g : 𝕜 → 𝕜} (b : 𝕜)
    (h : ∀ n : ℕ, f (b * q ^ (2 * n + 1)) = g (b * q ^ (2 * n + 1))) :
    symmBaseJacksonIntegral q f b = symmBaseJacksonIntegral q g b := by
  rw [symmBaseJacksonIntegral_def, symmBaseJacksonIntegral_def]
  congr 1
  exact tsum_congr fun n ↦ by rw [h n]

/-- Additivity of `QCalculus.symmBaseJacksonIntegral` under summability. -/
theorem symmBaseJacksonIntegral_add (q : 𝕜) {f g : 𝕜 → 𝕜} (b : 𝕜)
    (hf : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)))
    (hg : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * g (b * q ^ (2 * n + 1))) :
    symmBaseJacksonIntegral q (fun x ↦ f x + g x) b =
      symmBaseJacksonIntegral q f b + symmBaseJacksonIntegral q g b := by
  simp only [symmBaseJacksonIntegral_def, mul_add]
  rw [hf.tsum_add hg]; ring

/-- Negation rule for `QCalculus.symmBaseJacksonIntegral`. -/
theorem symmBaseJacksonIntegral_neg (q : 𝕜) (f : 𝕜 → 𝕜) (b : 𝕜) :
    symmBaseJacksonIntegral q (fun x ↦ -f x) b = -symmBaseJacksonIntegral q f b := by
  simp only [symmBaseJacksonIntegral_def, mul_neg, tsum_neg]

/-- Subtractivity of `QCalculus.symmBaseJacksonIntegral` under summability. -/
theorem symmBaseJacksonIntegral_sub (q : 𝕜) {f g : 𝕜 → 𝕜} (b : 𝕜)
    (hf : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)))
    (hg : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * g (b * q ^ (2 * n + 1))) :
    symmBaseJacksonIntegral q (fun x ↦ f x - g x) b =
      symmBaseJacksonIntegral q f b - symmBaseJacksonIntegral q g b := by
  have h := symmBaseJacksonIntegral_add q (f := f) (g := fun x ↦ -g x) b hf
    (by simpa [mul_neg] using hg.neg)
  simpa only [sub_eq_add_neg, symmBaseJacksonIntegral_neg] using h

/-- Left scalar linearity of `QCalculus.symmBaseJacksonIntegral`. -/
theorem symmBaseJacksonIntegral_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) (b : 𝕜) :
    symmBaseJacksonIntegral q (fun x ↦ c * f x) b = c * symmBaseJacksonIntegral q f b := by
  simp only [symmBaseJacksonIntegral_def,
    show ∀ n : ℕ, q ^ (2 * n + 1) * (c * f (b * q ^ (2 * n + 1))) =
      c * (q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1))) from fun n ↦ by ring,
    tsum_mul_left]
  ring

/-- Summability of the symmetric Jackson series when $\lVert q \rVert < 1$ and
$\lVert f(b q^{2n+1}) \rVert \le M$ over a complete normed field `𝕜`. -/
theorem summable_symmBaseJacksonIntegral_of_bounded [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (f : 𝕜 → 𝕜) (b : 𝕜) {M : ℝ} (hM : ∀ n : ℕ, ‖f (b * q ^ (2 * n + 1))‖ ≤ M) :
    Summable fun n : ℕ ↦ q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hq2 : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hgeom : Summable fun n : ℕ ↦ (M * ‖q‖) * (‖q‖ ^ 2) ^ n :=
    (summable_geometric_of_lt_one (sq_nonneg ‖q‖) hq2).mul_left (M * ‖q‖)
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_mul, norm_pow, pow_add, pow_mul, pow_one]
  calc (‖q‖ ^ 2) ^ n * ‖q‖ * ‖f (b * q ^ (2 * n + 1))‖
      ≤ (‖q‖ ^ 2) ^ n * ‖q‖ * M := by gcongr; exact hM n
    _ = M * ‖q‖ * (‖q‖ ^ 2) ^ n := by ring

/-- Symmetric interval Jackson integral
$\int_a^b f(x)\,d_q^{\mathrm{sym}} x = \int_0^b f(x)\,d_q^{\mathrm{sym}} x -
\int_0^a f(x)\,d_q^{\mathrm{sym}} x$. -/
noncomputable def symmIntervalJacksonIntegral (q : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) : 𝕜 :=
  symmBaseJacksonIntegral q f b - symmBaseJacksonIntegral q f a

/-- Defining formula for `QCalculus.symmIntervalJacksonIntegral`. -/
theorem symmIntervalJacksonIntegral_def (q : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    symmIntervalJacksonIntegral q f a b =
      symmBaseJacksonIntegral q f b - symmBaseJacksonIntegral q f a := by
  rw [symmIntervalJacksonIntegral]

@[simp, grind =] theorem symmIntervalJacksonIntegral_self (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    symmIntervalJacksonIntegral q f a a = 0 := by simp [symmIntervalJacksonIntegral_def]

@[simp, grind =] theorem symmIntervalJacksonIntegral_zero_left (q : 𝕜) (f : 𝕜 → 𝕜) (b : 𝕜) :
    symmIntervalJacksonIntegral q f 0 b = symmBaseJacksonIntegral q f b := by
  simp [symmIntervalJacksonIntegral_def]

/-- Swap of endpoints reverses sign: $\int_b^a f = -\int_a^b f$. -/
theorem symmIntervalJacksonIntegral_swap (q : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    symmIntervalJacksonIntegral q f b a = -symmIntervalJacksonIntegral q f a b := by
  simp [symmIntervalJacksonIntegral_def, neg_sub]

/-- Additivity over adjacent intervals $\int_a^c f = \int_a^b f + \int_b^c f$. -/
theorem symmIntervalJacksonIntegral_add_adjacent (q : 𝕜) (f : 𝕜 → 𝕜) (a b c : 𝕜) :
    symmIntervalJacksonIntegral q f a c =
      symmIntervalJacksonIntegral q f a b + symmIntervalJacksonIntegral q f b c := by
  simp [symmIntervalJacksonIntegral_def]

/-- Left scalar linearity of `QCalculus.symmIntervalJacksonIntegral`. -/
theorem symmIntervalJacksonIntegral_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    symmIntervalJacksonIntegral q (fun x ↦ c * f x) a b =
      c * symmIntervalJacksonIntegral q f a b := by
  simp [symmIntervalJacksonIntegral_def, symmBaseJacksonIntegral_const_mul, mul_sub]

/-- Additivity of `QCalculus.symmIntervalJacksonIntegral` under endpoint summability. -/
theorem symmIntervalJacksonIntegral_add (q : 𝕜) {f g : 𝕜 → 𝕜} (a b : 𝕜)
    (hfa : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * f (a * q ^ (2 * n + 1)))
    (hfb : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)))
    (hga : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * g (a * q ^ (2 * n + 1)))
    (hgb : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * g (b * q ^ (2 * n + 1))) :
    symmIntervalJacksonIntegral q (fun x ↦ f x + g x) a b =
      symmIntervalJacksonIntegral q f a b + symmIntervalJacksonIntegral q g a b := by
  simp only [symmIntervalJacksonIntegral_def, symmBaseJacksonIntegral_add q _ hfb hgb,
    symmBaseJacksonIntegral_add q _ hfa hga]
  ring

/-- Subtractivity of `QCalculus.symmIntervalJacksonIntegral` under endpoint summability. -/
theorem symmIntervalJacksonIntegral_sub (q : 𝕜) {f g : 𝕜 → 𝕜} (a b : 𝕜)
    (hfa : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * f (a * q ^ (2 * n + 1)))
    (hfb : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)))
    (hga : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * g (a * q ^ (2 * n + 1)))
    (hgb : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * g (b * q ^ (2 * n + 1))) :
    symmIntervalJacksonIntegral q (fun x ↦ f x - g x) a b =
      symmIntervalJacksonIntegral q f a b - symmIntervalJacksonIntegral q g a b := by
  simp only [symmIntervalJacksonIntegral_def, symmBaseJacksonIntegral_sub q _ hfb hgb,
    symmBaseJacksonIntegral_sub q _ hfa hga]
  ring

/-- Bilateral improper symmetric Jackson integral over $(-\infty, \infty)$:
$\int_{-\infty}^\infty f(x)\,d_q^{\mathrm{sym}} x =
(q^{-1} - q) \bigl(\sum_{n \in \mathbb{Z}} q^{2n+1} f(-q^{2n+1}) +
\sum_{n \in \mathbb{Z}} q^{2n+1} f(q^{2n+1})\bigr)$. -/
noncomputable def symmImproperJacksonIntegral (q : 𝕜) (f : 𝕜 → 𝕜) : 𝕜 :=
  (q⁻¹ - q) *
    ((∑' n : ℤ, q ^ (2 * n + 1) * f (-(q ^ (2 * n + 1)))) +
      ∑' n : ℤ, q ^ (2 * n + 1) * f (q ^ (2 * n + 1)))

/-- Defining formula for `QCalculus.symmImproperJacksonIntegral`. -/
theorem symmImproperJacksonIntegral_def (q : 𝕜) (f : 𝕜 → 𝕜) :
    symmImproperJacksonIntegral q f =
      (q⁻¹ - q) *
        ((∑' n : ℤ, q ^ (2 * n + 1) * f (-(q ^ (2 * n + 1)))) +
          ∑' n : ℤ, q ^ (2 * n + 1) * f (q ^ (2 * n + 1))) := by
  rw [symmImproperJacksonIntegral]

@[simp, grind =] theorem symmImproperJacksonIntegral_one_left (f : 𝕜 → 𝕜) :
    symmImproperJacksonIntegral 1 f = 0 := by simp [symmImproperJacksonIntegral_def]

@[simp, grind =] theorem symmImproperJacksonIntegral_neg_one_left (f : 𝕜 → 𝕜) :
    symmImproperJacksonIntegral (-1) f = 0 := by simp [symmImproperJacksonIntegral_def]

/-- Unconditional orientation reversal under $q \mapsto q^{-1}$ (holding also at $q = 0$ with
$0^{-1} = 0$). -/
theorem symmImproperJacksonIntegral_inv (q : 𝕜) (f : 𝕜 → 𝕜) :
    symmImproperJacksonIntegral q⁻¹ f = -symmImproperJacksonIntegral q f := by
  rw [symmImproperJacksonIntegral_def, symmImproperJacksonIntegral_def, inv_inv]
  let e : ℤ ≃ ℤ := Equiv.mk (fun n ↦ -n - 1) (fun m ↦ -m - 1)
    (fun n ↦ by dsimp only; omega) (fun m ↦ by dsimp only; omega)
  have h1 : (∑' n : ℤ, (q⁻¹) ^ (2 * n + 1) * f (-((q⁻¹) ^ (2 * n + 1)))) =
      ∑' m : ℤ, q ^ (2 * m + 1) * f (-(q ^ (2 * m + 1))) := by
    rw [← e.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hpow : (q⁻¹) ^ (2 * e m + 1) = q ^ (2 * m + 1) := by
      rw [inv_zpow, ← zpow_neg]
      congr 1
      dsimp [e]; omega
    rw [hpow]
  have h2 : (∑' n : ℤ, (q⁻¹) ^ (2 * n + 1) * f ((q⁻¹) ^ (2 * n + 1))) =
      ∑' m : ℤ, q ^ (2 * m + 1) * f (q ^ (2 * m + 1)) := by
    rw [← e.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hpow : (q⁻¹) ^ (2 * e m + 1) = q ^ (2 * m + 1) := by
      rw [inv_zpow, ← zpow_neg]
      congr 1
      dsimp [e]; omega
    rw [hpow]
  rw [h1, h2]
  ring

/-- Congruence on the bilateral lattice $\{\pm q^{2n+1} : n \in \mathbb{Z}\}$. -/
theorem symmImproperJacksonIntegral_congr (q : 𝕜) {f g : 𝕜 → 𝕜}
    (h : ∀ n : ℤ, f (q ^ (2 * n + 1)) = g (q ^ (2 * n + 1)) ∧
      f (-(q ^ (2 * n + 1))) = g (-(q ^ (2 * n + 1)))) :
    symmImproperJacksonIntegral q f = symmImproperJacksonIntegral q g := by
  rw [symmImproperJacksonIntegral_def, symmImproperJacksonIntegral_def]
  congr 1
  congr 1
  · exact tsum_congr fun n ↦ by rw [(h n).2]
  · exact tsum_congr fun n ↦ by rw [(h n).1]

/-- Additivity of `QCalculus.symmImproperJacksonIntegral` under bilateral summability. -/
theorem symmImproperJacksonIntegral_add (q : 𝕜) {f g : 𝕜 → 𝕜}
    (hfneg : Summable fun n : ℤ ↦ q ^ (2 * n + 1) * f (-(q ^ (2 * n + 1))))
    (hfpos : Summable fun n : ℤ ↦ q ^ (2 * n + 1) * f (q ^ (2 * n + 1)))
    (hgneg : Summable fun n : ℤ ↦ q ^ (2 * n + 1) * g (-(q ^ (2 * n + 1))))
    (hgpos : Summable fun n : ℤ ↦ q ^ (2 * n + 1) * g (q ^ (2 * n + 1))) :
    symmImproperJacksonIntegral q (fun x ↦ f x + g x) =
      symmImproperJacksonIntegral q f + symmImproperJacksonIntegral q g := by
  simp only [symmImproperJacksonIntegral_def, mul_add]
  rw [hfneg.tsum_add hgneg, hfpos.tsum_add hgpos]
  ring

/-- Left scalar linearity of `QCalculus.symmImproperJacksonIntegral`. -/
theorem symmImproperJacksonIntegral_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) :
    symmImproperJacksonIntegral q (fun x ↦ c * f x) = c * symmImproperJacksonIntegral q f := by
  simp only [symmImproperJacksonIntegral_def,
    show ∀ n : ℤ, q ^ (2 * n + 1) * (c * f (-(q ^ (2 * n + 1)))) =
      c * (q ^ (2 * n + 1) * f (-(q ^ (2 * n + 1)))) from fun n ↦ by ring,
    show ∀ n : ℤ, q ^ (2 * n + 1) * (c * f (q ^ (2 * n + 1))) =
      c * (q ^ (2 * n + 1) * f (q ^ (2 * n + 1))) from fun n ↦ by ring,
    tsum_mul_left]
  ring

/-- Summability of the signed bilateral series $\sum_{n \in \mathbb{Z}} q^{2n+1} f(s q^{2n+1})$
for $s \ne 0$, $0 < \lVert q \rVert < 1$, $\lVert f \rVert \le C_0$, and
$\lVert x \rVert^2 \lVert f(x) \rVert \le C_2$ over a complete normed field `𝕜`. -/
theorem summable_symmImproper_of_norm_bound [CompleteSpace 𝕜] {q : 𝕜} (hq0 : 0 < ‖q‖)
    (hq1 : ‖q‖ < 1) {f : 𝕜 → 𝕜} {s : 𝕜} (hs : s ≠ 0) {C₀ C₂ : ℝ}
    (hC₀ : ∀ x, ‖f x‖ ≤ C₀) (hC₂ : ∀ x, ‖x‖ ^ 2 * ‖f x‖ ≤ C₂) :
    Summable fun n : ℤ ↦ q ^ (2 * n + 1) * f (s * q ^ (2 * n + 1)) := by
  have hq2 : ‖q‖ ^ 2 < 1 := by nlinarith [hq0.le]
  have hC₀_nonneg : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hC₂_nonneg : 0 ≤ C₂ := by
    have := hC₂ 0
    simpa using this
  have hpos_sum :
      Summable fun n : ℕ ↦ q ^ (2 * (n : ℤ) + 1) * f (s * q ^ (2 * (n : ℤ) + 1)) := by
    have hgeom : Summable fun n : ℕ ↦ (C₀ * ‖q‖) * (‖q‖ ^ 2) ^ n :=
      (summable_geometric_of_lt_one (sq_nonneg ‖q‖) hq2).mul_left (C₀ * ‖q‖)
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [norm_mul, norm_zpow, show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by omega, zpow_natCast,
      pow_add, pow_mul, pow_one]
    calc (‖q‖ ^ 2) ^ n * ‖q‖ * ‖f (s * q ^ ((2 * n + 1 : ℕ) : ℤ))‖
        ≤ (‖q‖ ^ 2) ^ n * ‖q‖ * C₀ := by
          gcongr; simpa [zpow_natCast] using hC₀ _
      _ = C₀ * ‖q‖ * (‖q‖ ^ 2) ^ n := by ring
  have hneg_sum :
      Summable fun n : ℕ ↦
        q ^ (2 * (-(n : ℤ) - 1) + 1) * f (s * q ^ (2 * (-(n : ℤ) - 1) + 1)) := by
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
    have hgeom : Summable fun n : ℕ ↦ (C₂ / ‖s‖ ^ 2 * ‖q‖) * (‖q‖ ^ 2) ^ n :=
      (summable_geometric_of_lt_one (sq_nonneg ‖q‖) hq2).mul_left (C₂ / ‖s‖ ^ 2 * ‖q‖)
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    have hexp : 2 * (-(n : ℤ) - 1) + 1 = -((2 * n + 1 : ℕ) : ℤ) := by omega
    rw [hexp, norm_mul, norm_zpow, zpow_neg, zpow_natCast]
    set r : ℝ := ‖q‖ ^ (2 * n + 1)
    have hr_pos : 0 < r := pow_pos hq0 _
    have hx_bound : ‖f (s * q ^ (-((2 * n + 1 : ℕ) : ℤ)))‖ ≤ C₂ * r ^ 2 / ‖s‖ ^ 2 := by
      have hx := hC₂ (s * q ^ (-((2 * n + 1 : ℕ) : ℤ)))
      have hnormx : ‖s * q ^ (-((2 * n + 1 : ℕ) : ℤ))‖ = ‖s‖ * r⁻¹ := by
        rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast]
      rw [hnormx, mul_pow, inv_pow] at hx
      rw [le_div_iff₀ (sq_pos_of_ne_zero hs_pos.ne')]
      calc ‖f (s * q ^ (-((2 * n + 1 : ℕ) : ℤ)))‖ * ‖s‖ ^ 2
          = (‖s‖ ^ 2 * (r ^ 2)⁻¹ * ‖f (s * q ^ (-((2 * n + 1 : ℕ) : ℤ)))‖) * r ^ 2 := by
            field_simp [hr_pos.ne']
        _ ≤ C₂ * r ^ 2 := by gcongr
    have hr_eq : r = ‖q‖ * (‖q‖ ^ 2) ^ n := by
      dsimp [r]; rw [pow_add, pow_one, pow_mul]; ring
    calc r⁻¹ * ‖f (s * q ^ (-((2 * n + 1 : ℕ) : ℤ)))‖
        ≤ r⁻¹ * (C₂ * r ^ 2 / ‖s‖ ^ 2) := by gcongr
      _ = (C₂ / ‖s‖ ^ 2) * r := by field_simp [hr_pos.ne']
      _ = C₂ / ‖s‖ ^ 2 * ‖q‖ * (‖q‖ ^ 2) ^ n := by rw [hr_eq]; ring
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hpos_sum, ?_⟩
  rw [← summable_nat_add_iff 1]
  refine hneg_sum.congr fun n ↦ ?_
  have hn_eq : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
  rw [hn_eq]

end SymmJacksonIntegral

/-! ### Fundamental Theorems of symmetric $q$-calculus and uniqueness -/

section SymmFTC

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- First Fundamental Theorem of symmetric $q$-calculus:
$D^{(q)}_x \bigl(\int_0^x f(t)\,d_q^{\mathrm{sym}} t\bigr)(b) = f(b)$ for $q \ne 0$,
$q^2 \ne 1$, and $b \ne 0$, assuming summability along $\{b q^{2n}\}$. -/
theorem symmQDeriv_symmBaseJacksonIntegral {q : 𝕜} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (f : 𝕜 → 𝕜) {b : 𝕜} (hb : b ≠ 0)
    (hs : Summable fun n : ℕ ↦ q ^ (2 * n) * f (b * q ^ (2 * n))) :
    symmQDeriv q (symmBaseJacksonIntegral q f) b = f b := by
  rw [symmQDeriv_eq_qDeriv_sq_div hq0 _ hb]
  have hcongr : symmBaseJacksonIntegral q f = fun x ↦ q⁻¹ * jacksonIntegral (q ^ 2) f (q * x) :=
    funext (symmBaseJacksonIntegral_eq_inv_mul_jacksonIntegral hq0 f)
  rw [hcongr]
  have hb' : q⁻¹ * b ≠ 0 := mul_ne_zero (inv_ne_zero hq0) hb
  rw [qDeriv_const_mul (q ^ 2) q⁻¹ (fun x ↦ jacksonIntegral (q ^ 2) f (q * x)) hb',
    qDeriv_comp_mul_left (q ^ 2) q (jacksonIntegral (q ^ 2) f) hb']
  have hmul : q * (q⁻¹ * b) = b := by rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
  rw [hmul, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
  refine qDeriv_jacksonIntegral hq2 f hb ?_
  refine hs.congr fun n ↦ ?_
  rw [← pow_mul, mul_comm 2 n]

/-- Single-step telescoping identity for symmetric Jackson integration of $D^{(q)} f$. -/
theorem symmBaseJacksonIntegral_term_qDeriv {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    (f : 𝕜 → 𝕜) {b : 𝕜} (hb : b ≠ 0) (n : ℕ) :
    b * (q⁻¹ - q) * (q ^ (2 * n + 1) * symmQDeriv q f (b * q ^ (2 * n + 1))) =
      f (b * q ^ (2 * n)) - f (b * q ^ (2 * n + 2)) := by
  have hnode : b * q ^ (2 * n + 1) ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hq0)
  rw [symmQDeriv_of_ne_zero hnode]
  have hqden : q - q⁻¹ ≠ 0 := by
    intro h
    have hsq : q ^ 2 = 1 := by
      have hm := congr_arg (· * q) h
      simp only [sub_mul, inv_mul_cancel₀ hq0, zero_mul, sub_eq_zero, ← sq] at hm
      exact hm
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hq1 rfl
    · exact hqm1 rfl
  have h1 : q * (b * q ^ (2 * n + 1)) = b * q ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ']; ring
  have h2 : q⁻¹ * (b * q ^ (2 * n + 1)) = b * q ^ (2 * n) := by
    calc q⁻¹ * (b * q ^ (2 * n + 1))
        = (q⁻¹ * q) * (b * q ^ (2 * n)) := by rw [pow_succ']; ring
      _ = b * q ^ (2 * n) := by rw [inv_mul_cancel₀ hq0, one_mul]
  rw [h1, h2]
  have hden_ne : (q - q⁻¹) * (b * q ^ (2 * n + 1)) ≠ 0 := mul_ne_zero hqden hnode
  have hnum : b * (q⁻¹ - q) * q ^ (2 * n + 1) = -((q - q⁻¹) * (b * q ^ (2 * n + 1))) := by ring
  rw [← mul_assoc, hnum, mul_div_assoc', neg_mul, neg_div,
    mul_div_cancel_left₀ _ hden_ne, neg_sub]

/-- Finite-sum telescoping identity for the Second Fundamental Theorem of symmetric
$q$-calculus. -/
theorem sum_range_symmQDeriv_eq {q : 𝕜} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    (f : 𝕜 → 𝕜) {b : 𝕜} (hb : b ≠ 0) (N : ℕ) :
    b * (q⁻¹ - q) * ∑ n ∈ Finset.range N, q ^ (2 * n + 1) * symmQDeriv q f (b * q ^ (2 * n + 1)) =
      f b - f (b * q ^ (2 * N)) := by
  rw [Finset.mul_sum]
  calc ∑ n ∈ Finset.range N,
          b * (q⁻¹ - q) * (q ^ (2 * n + 1) * symmQDeriv q f (b * q ^ (2 * n + 1)))
      = ∑ n ∈ Finset.range N, (f (b * q ^ (2 * n)) - f (b * q ^ (2 * (n + 1)))) :=
        Finset.sum_congr rfl fun n _ ↦ by
          simpa [Nat.mul_add] using symmBaseJacksonIntegral_term_qDeriv hq0 hq1 hqm1 f hb n
    _ = f (b * q ^ (2 * 0)) - f (b * q ^ (2 * N)) :=
        Finset.sum_range_sub' (fun n ↦ f (b * q ^ (2 * n))) N
    _ = f b - f (b * q ^ (2 * N)) := by simp

/-- Second Fundamental Theorem of symmetric $q$-calculus:
$\int_0^b (D^{(q)} f)(x)\,d_q^{\mathrm{sym}} x = f(b) - f(0)$ for $0 < \lVert q \rVert < 1$
whenever `f` is continuous at `0` and the defining series is summable. -/
theorem symmBaseJacksonIntegral_symmQDeriv_of_continuousAt_zero {q : 𝕜} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) {f : 𝕜 → 𝕜} (hf : ContinuousAt f 0) {b : 𝕜}
    (hs : Summable fun n : ℕ ↦ q ^ (2 * n + 1) * symmQDeriv q f (b * q ^ (2 * n + 1))) :
    symmBaseJacksonIntegral q (symmQDeriv q f) b = f b - f 0 := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hq_ne1 : q ≠ 1 := fun h ↦ by simp [h] at hq1
    have hq_nem1 : q ≠ -1 := fun h ↦ by simp [h] at hq1
    have harg : Filter.Tendsto (fun N : ℕ ↦ b * q ^ (2 * N)) Filter.atTop (nhds 0) := by
      have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
      simpa only [pow_mul, mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2)
    have hf_arg : Filter.Tendsto (fun N : ℕ ↦ f (b * q ^ (2 * N))) Filter.atTop (nhds (f 0)) :=
      hf.tendsto.comp harg
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ b * (q⁻¹ - q) *
          ∑ n ∈ Finset.range N, q ^ (2 * n + 1) * symmQDeriv q f (b * q ^ (2 * n + 1)))
        Filter.atTop (nhds (f b - f 0)) := by
      simpa only [sum_range_symmQDeriv_eq hq0 hq_ne1 hq_nem1 f hb] using
        tendsto_const_nhds.sub hf_arg
    have hs' := hs.mul_left (b * (q⁻¹ - q))
    have hlim' : Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          b * (q⁻¹ - q) * (q ^ (2 * n + 1) * symmQDeriv q f (b * q ^ (2 * n + 1))))
        Filter.atTop (nhds (f b - f 0)) := by
      simpa only [Finset.mul_sum] using hlim
    have heq := tendsto_nhds_unique hs'.hasSum.tendsto_sum_nat hlim'
    rw [symmBaseJacksonIntegral_def, ← tsum_mul_left]
    exact heq

/-- Automatic summability of $q^{2n+1} (D^{(q)} f)(b q^{2n+1})$ for $q \ne 0$,
$\lVert q \rVert < 1$, when `f` is differentiable at `0` over a complete normed field `𝕜`. -/
theorem summable_symmBase_symmQDeriv_of_differentiableAt_zero [CompleteSpace 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {f : 𝕜 → 𝕜} (hf : DifferentiableAt 𝕜 f 0) (b : 𝕜) :
    Summable fun n : ℕ ↦ q ^ (2 * n + 1) * symmQDeriv q f (b * q ^ (2 * n + 1)) := by
  have hs := summable_pow_mul_qDeriv_of_differentiableAt_zero
    (q := q ^ 2) (by rw [norm_pow]; nlinarith [norm_nonneg q]) hf b
  refine (hs.mul_left q).congr fun n ↦ ?_
  by_cases hb : b = 0
  · subst hb
    simp only [zero_mul, symmQDeriv_zero, qDeriv_zero]
    rw [← mul_assoc, mul_comm q ((q ^ 2) ^ n), ← pow_mul, mul_comm 2 n, ← pow_succ]
  · have hnode : b * q ^ (2 * n + 1) ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hq0)
    rw [symmQDeriv_eq_qDeriv_sq_div hq0 f hnode]
    have harg : q⁻¹ * (b * q ^ (2 * n + 1)) = b * (q ^ 2) ^ n := by
      calc q⁻¹ * (b * q ^ (2 * n + 1))
          = (q⁻¹ * q) * (b * (q ^ 2) ^ n) := by rw [pow_succ', ← pow_mul, mul_comm 2 n]; ring
        _ = b * (q ^ 2) ^ n := by rw [inv_mul_cancel₀ hq0, one_mul]
    have hpow : q * (q ^ 2) ^ n = q ^ (2 * n + 1) := by
      rw [← pow_mul, mul_comm 2 n, ← pow_succ']
    rw [harg, ← mul_assoc, hpow]

/-- Second Fundamental Theorem of symmetric $q$-calculus for `f` differentiable at `0` over a
complete nontrivially normed field `𝕜`:
$\int_0^b (D^{(q)} f)(x)\,d_q^{\mathrm{sym}} x = f(b) - f(0)$. -/
theorem symmBaseJacksonIntegral_symmQDeriv_of_differentiableAt_zero [CompleteSpace 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {f : 𝕜 → 𝕜} (hf : DifferentiableAt 𝕜 f 0) (b : 𝕜) :
    symmBaseJacksonIntegral q (symmQDeriv q f) b = f b - f 0 :=
  symmBaseJacksonIntegral_symmQDeriv_of_continuousAt_zero hq0 hq1 hf.continuousAt
    (summable_symmBase_symmQDeriv_of_differentiableAt_zero hq0 hq1 hf b)

/-- Uniqueness for symmetric Jackson integral equations on `𝕜 \ {0}`: if two functions have equal
symmetric Jackson integrals for all upper limits $b \in \mathbb{𝕜}$ and satisfy the pointwise
summability condition at every $b \ne 0$, then they agree everywhere away from $0$. -/
theorem eq_of_forall_symmBaseJacksonIntegral_eq {q : 𝕜} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    {f g : 𝕜 → 𝕜}
    (hf : ∀ b : 𝕜, b ≠ 0 → Summable fun n : ℕ ↦ q ^ (2 * n) * f (b * q ^ (2 * n)))
    (hg : ∀ b : 𝕜, b ≠ 0 → Summable fun n : ℕ ↦ q ^ (2 * n) * g (b * q ^ (2 * n)))
    (heq : ∀ b : 𝕜, symmBaseJacksonIntegral q f b = symmBaseJacksonIntegral q g b)
    {x : 𝕜} (hx : x ≠ 0) :
    f x = g x := by
  have hfn : symmBaseJacksonIntegral q f = symmBaseJacksonIntegral q g := funext heq
  rw [← symmQDeriv_symmBaseJacksonIntegral hq0 hq2 f hx (hf x hx),
    ← symmQDeriv_symmBaseJacksonIntegral hq0 hq2 g hx (hg x hx), hfn]

end SymmFTC

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete symmetric $q$-integer evaluation $[2]_{1/2}^{\mathrm{sym}} = \frac{5}{2} \ne 2$. -/
theorem symmQInt_half_two_witness :
    symmQInt (1 / 2 : ℝ) 2 = 5 / 2 ∧ symmQInt (1 / 2 : ℝ) 2 ≠ (2 : ℝ) := by
  have hval : symmQInt (1 / 2 : ℝ) 2 = 5 / 2 := by
    rw [symmQInt_two (by norm_num)]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Sharpness witness for the $f(0)$ boundary term in the Second Fundamental Theorem of symmetric
$q$-calculus: for constant $f \equiv 1$,
$\int_0^1 D^{(1/2)} 1\,d_{1/2}^{\mathrm{sym}} x = 0 \ne 1$. -/
theorem symmBaseJacksonIntegral_symmQDeriv_const_witness :
    symmBaseJacksonIntegral (1 / 2 : ℝ) (symmQDeriv (1 / 2) (fun _ : ℝ ↦ 1)) 1 = 0 ∧
      (0 : ℝ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  simp [symmQDeriv_const, symmBaseJacksonIntegral_def]

end Witnesses

end QCalculus
