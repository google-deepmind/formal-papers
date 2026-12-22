module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.Additive.LucasRepresentation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.NumberTheory.Additive.FibonacciPartition.Asymptotics

/-!
# Classical Lucas Numbers, Product-to-Sum Identities, and Golden-Ratio Bounds

This module extends the foundational `Nat.lucas` API from `PaperLib.Data.Nat.Zeckendorf` and
`PaperLib.NumberTheory.Additive.LucasRepresentation.Basic`, together with `LinearRecurrence.lucasV`
from `PaperLib.Algebra.LinearRecurrence.Lucas`, with the algebraic, sandwich, and analytic
infrastructure for classical Lucas numbers $L_0 = 2$, $L_1 = 1$, $L_{n+2} = L_n + L_{n+1}$:

* order/injectivity characterizations on $\mathbb{N}_{\ge 1}$, global injectivity on $\mathbb{N}$,
  partial-sum formulas, and specialization of the second-kind Lucas sequence
  `LinearRecurrence.lucasV 1 (-1)` over any commutative ring (re-exporting linear growth
  $n \le L_n$ from `PaperLib.NumberTheory.Additive.LucasRepresentation.Basic`);
* companion linear identities relating $L_n$ and $F_n$ (`5 * F_{n+1} = L_n + L_{n+2}`,
  `2 * L_{n+1} = 5 * F_n + L_n`, `L_n = F_{n-1} + F_{n+1}`), the Lucas Cassini identity
  $L_{n+1}^2 - L_n L_{n+2} = -5(-1)^n$, and $\gcd(F_n, L_n) \mid 2$;
* difference-indexed product-to-sum identities $L_m L_n = L_{m+n} + (-1)^m L_{n-m}$ and
  $5 F_m F_n = L_{m+n} - (-1)^m L_{n-m}$ ($m \le n$), symmetric addition formulas, and multi-step
  Lucas recurrences;
* sharp consecutive Fibonacci--Lucas sandwich inequalities $F_{n+1} < L_n < F_{n+2}$ ($n \ge 3$),
  $F_{m+n+1} < L_m L_n < F_{m+n+2}$ ($2 \le m \le n$, $(m, n) \notin \{(2, 2), (2, 4)\}$), and
  $L_{m+n-4} < F_m F_n < L_{m+n-3}$ ($3 \le m \le n$, $(m, n) \neq (3, 3)$), together with
  explicit boundary witnesses;
* Binet's trace formula $L_n = \varphi^n + \psi^n$ and two-sided exponential and logarithmic bounds
  in powers of both the golden ratio $\varphi$ and the absolute conjugate $|\psi| = \varphi^{-1}$.

## Main declarations

* `PaperLib.Nat.lucas_le_lucas`, `PaperLib.Nat.lucas_lt_lucas_iff`,
  `PaperLib.Nat.lucas_eq_lucas_iff`, `PaperLib.Nat.lucas_injective`,
  `PaperLib.Nat.lucas_succ_eq_sum_range_add_one`, `PaperLib.Nat.sum_range_succ_lucas`:
  monotonicity on `Set.Ici 1`, global injectivity on `ℕ`, and partial sums (re-exporting
  `Nat.lucas`, `Nat.lucas_def`, `Nat.lucas_pos`, `Nat.lucas_lt_lucas_succ`, and
  `Nat.lucas_strictMonoOn` from `PaperLib.Data.Nat.Zeckendorf` and `PaperLib.Nat.self_le_lucas`
  from `PaperLib.NumberTheory.Additive.LucasRepresentation.Basic`).
* `PaperLib.LinearRecurrence.lucasV_one_neg_one_eq_lucas`,
  `PaperLib.LinearRecurrence.isSolution_orderTwo_lucas`:
  identification of `lucasV 1 (-1)` with `Nat.lucas` over any commutative ring.
* `PaperLib.Nat.lucas_succ_eq_fib_add_fib`, `PaperLib.Nat.lucas_eq_fib_sub_one_add_fib_succ`,
  `PaperLib.Nat.two_mul_fib_succ_eq_fib_add_lucas`,
  `PaperLib.Nat.two_mul_lucas_succ_eq_five_mul_fib_add_lucas`,
  `PaperLib.Nat.five_mul_fib_succ_eq_lucas_add_lucas`, `PaperLib.Nat.lucas_succ_sq_sub_lucas_mul`,
  `PaperLib.Nat.gcd_fib_lucas_dvd_two`: companion, Cassini, and greatest-common-divisor identities
  (re-exporting `Nat.fib_two_mul_eq_fib_mul_lucas`, `Nat.lucas_sq_sub_five_mul_fib_sq`, and
  `Nat.lucas_two_mul_intCast` from `PaperLib.Data.Nat.Zeckendorf`).
* `PaperLib.Nat.lucas_mul_lucas_intCast`, `PaperLib.Nat.five_mul_fib_mul_fib_intCast`,
  `PaperLib.Nat.two_mul_lucas_add_eq`, `PaperLib.Nat.two_mul_fib_add_eq`,
  `PaperLib.Nat.five_mul_lucas_eq_lucas_add_three_add_two_mul`,
  `PaperLib.Nat.lucas_add_four_eq_five_mul_lucas_add_three_mul`: product-to-sum identities and
  multi-step Lucas recurrences.
* `PaperLib.Nat.fib_succ_lt_lucas`, `PaperLib.Nat.lucas_lt_fib_add_two`,
  `PaperLib.Nat.fib_add_succ_lt_lucas_mul_lucas`, `PaperLib.Nat.lucas_mul_lucas_lt_fib_add_two`,
  `PaperLib.Nat.lucas_add_sub_four_lt_fib_mul_fib`,
  `PaperLib.Nat.fib_mul_fib_lt_lucas_add_sub_three`: consecutive Fibonacci--Lucas sandwich
  inequalities.
* `PaperLib.Real.coe_lucas_eq`, `PaperLib.Real.coe_fib_eq_div_sub`,
  `PaperLib.Real.abs_goldenConj_eq_inv_goldenRatio`, `PaperLib.Real.abs_goldenConj_zpow_neg`,
  `PaperLib.Real.log_abs_goldenConj`, `PaperLib.Nat.goldenRatio_zpow_sub_one_le_lucas`,
  `PaperLib.Nat.lucas_le_two_mul_goldenRatio_pow`, `PaperLib.Nat.lucas_le_goldenRatio_pow_add_one`,
  `PaperLib.Nat.lucas_isTheta_goldenRatio_pow`, `PaperLib.Nat.log_lucas_ge`,
  `PaperLib.Nat.log_lucas_le`, `PaperLib.Nat.abs_goldenConj_zpow_le_fib`,
  `PaperLib.Nat.fib_le_abs_goldenConj_zpow`, `PaperLib.Nat.abs_goldenConj_zpow_le_lucas`,
  `PaperLib.Nat.lucas_le_abs_goldenConj_zpow`: Binet's formula and golden-ratio / conjugate-power
  bounds.

## References

* Ahmet Daşdemir, Ahmet Emin, *Fibonacci or Lucas numbers that are products of two Lucas numbers
  or two Fibonacci numbers*, arXiv:2312.02577 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Nat

open _root_.Nat

/-! ### Monotonicity, global injectivity, and partial sums -/

/-- Shifted recurrence `L_{n + 1} = L_{n - 1} + L_n` for every nonzero `n : ℕ`. -/
theorem lucas_add_one {n : ℕ} (hn : n ≠ 0) : lucas (n + 1) = lucas (n - 1) + lucas n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k => exact lucas_add_two k

private lemma lucas_three_eq : lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, lucas_add_two, lucas_one, lucas_two]

private lemma lucas_four_eq : lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, lucas_add_two, lucas_two, lucas_three_eq]

private lemma lucas_five_eq : lucas 5 = 11 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, lucas_add_two, lucas_three_eq, lucas_four_eq]

private lemma lucas_six_eq : lucas 6 = 18 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, lucas_add_two, lucas_four_eq, lucas_five_eq]

private lemma lucas_seven_eq : lucas 7 = 29 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, lucas_add_two, lucas_five_eq, lucas_six_eq]

/-- Monotonicity `L_m ≤ L_n` for `1 ≤ m ≤ n`. -/
theorem lucas_le_lucas {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : lucas m ≤ lucas n :=
  lucas_strictMonoOn.monotoneOn hm (hm.trans hmn) hmn

/-- Strict order characterization `L_m < L_n ↔ m < n` for `m ≥ 1` and `n ≥ 1`. -/
theorem lucas_lt_lucas_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    lucas m < lucas n ↔ m < n :=
  lucas_strictMonoOn.lt_iff_lt hm hn

/-- Injectivity characterization `L_m = L_n ↔ m = n` on `{n : ℕ | 1 ≤ n}`. -/
theorem lucas_eq_lucas_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    lucas m = lucas n ↔ m = n :=
  lucas_strictMonoOn.injOn.eq_iff hm hn

/-- Global injectivity of `Nat.lucas` on all of `ℕ` (since `L_0 = 2`, `L_1 = 1`, and `L_n ≥ 3`
for `n ≥ 2`). -/
theorem lucas_injective : Function.Injective lucas := by
  have hzero_ne : ∀ k : ℕ, 1 ≤ k → lucas 0 ≠ lucas k := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [lucas_zero, lucas_one]
      decide
    · have h3 : 3 ≤ lucas k := by
        simpa [lucas_two] using lucas_le_lucas (by decide : 1 ≤ 2) (by omega : 2 ≤ k)
      rw [lucas_zero]
      omega
  intro m n hmn
  cases m with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact absurd hmn (hzero_ne (n + 1) (by omega))
  | succ m =>
    cases n with
    | zero => exact absurd hmn.symm (hzero_ne (m + 1) (by omega))
    | succ n => exact (lucas_eq_lucas_iff (by omega) (by omega)).mp hmn

/-- Prefix-sum identity `L_{n + 1} = (∑_{k < n} L_k) + 1` for every `n : ℕ`. -/
theorem lucas_succ_eq_sum_range_add_one (n : ℕ) :
    lucas (n + 1) = (∑ k ∈ Finset.range n, lucas k) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, lucas_add_two, ih]
    ring

/-- Closed form `∑_{k = 0}^n L_k = L_{n + 2} - 1` for every `n : ℕ`. -/
theorem sum_range_succ_lucas (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), lucas k = lucas (n + 2) - 1 := by
  have h := lucas_succ_eq_sum_range_add_one (n + 1)
  change ∑ k ∈ Finset.range (n + 1), lucas k = lucas (n + 1 + 1) - 1
  omega

end Nat

namespace LinearRecurrence

open _root_.LinearRecurrence

/-! ### Specialization of `LinearRecurrence.lucasV` to `Nat.lucas` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- At `(p, q) = (1, -1)`, the companion Lucas sequence `lucasV 1 (-1)` over any commutative ring
`R` coincides with `Nat.lucas` cast into `R`. -/
@[simp]
theorem lucasV_one_neg_one_eq_lucas (n : ℕ) :
    lucasV (1 : R) (-1) n = (Nat.lucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasV_add_two, Nat.lucas_add_two, ih0, ih1]
    push_cast
    ring

/-- Over any commutative ring `R`, the cast Lucas sequence `n ↦ (Nat.lucas n : R)` solves
`orderTwo 1 (-1)`. -/
theorem isSolution_orderTwo_lucas :
    (orderTwo (1 : R) (-1)).IsSolution (fun n ↦ (Nat.lucas n : R)) := by
  have h : (fun n ↦ (Nat.lucas n : R)) = lucasV (1 : R) (-1) := by
    ext n
    exact (lucasV_one_neg_one_eq_lucas n).symm
  rw [h]
  exact isSolution_orderTwo_lucasV (1 : R) (-1)

end CommRing

end LinearRecurrence

namespace Nat

open _root_.Nat

/-! ### Companion, Cassini, and greatest-common-divisor identities -/

/-- Companion identity `L_{n + 1} = F_n + F_{n + 2}` for every `n : ℕ`. -/
theorem lucas_succ_eq_fib_add_fib (n : ℕ) : lucas (n + 1) = fib n + fib (n + 2) := by
  have h := LinearRecurrence.lucasV_succ_eq (1 : ℤ) (-1) n
  simp only [LinearRecurrence.lucasV_one_neg_one_eq_lucas,
    LinearRecurrence.lucasU_one_neg_one_eq_fib] at h
  have hf : (fib (n + 2) : ℤ) = fib n + fib (n + 1) := by exact_mod_cast fib_add_two (n := n)
  have hint : (lucas (n + 1) : ℤ) = (fib n : ℤ) + fib (n + 2) := by linarith
  exact_mod_cast hint

/-- Unshifted companion identity `L_n = F_{n - 1} + F_{n + 1}` for every `n ≥ 1`. -/
theorem lucas_eq_fib_sub_one_add_fib_succ {n : ℕ} (hn : 1 ≤ n) :
    lucas n = fib (n - 1) + fib (n + 1) := by
  cases n with
  | zero => omega
  | succ k => exact lucas_succ_eq_fib_add_fib k

/-- Linear companion relation `2 * F_{n + 1} = F_n + L_n` for every `n : ℕ`. -/
theorem two_mul_fib_succ_eq_fib_add_lucas (n : ℕ) :
    2 * fib (n + 1) = fib n + lucas n := by
  have h := LinearRecurrence.two_mul_lucasU_succ (1 : ℤ) (-1) n
  simp only [LinearRecurrence.lucasU_one_neg_one_eq_fib,
    LinearRecurrence.lucasV_one_neg_one_eq_lucas, one_mul] at h
  exact_mod_cast h

/-- Dual linear companion relation `2 * L_{n + 1} = 5 * F_n + L_n` for every `n : ℕ`. -/
theorem two_mul_lucas_succ_eq_five_mul_fib_add_lucas (n : ℕ) :
    2 * lucas (n + 1) = 5 * fib n + lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hL2 : lucas (n + 3) = lucas (n + 1) + lucas (n + 2) := lucas_add_two (n + 1)
    have hL1 : lucas (n + 2) = lucas n + lucas (n + 1) := lucas_add_two n
    have hF1 : fib (n + 2) = fib n + fib (n + 1) := fib_add_two
    change 2 * lucas (n + 3) = 5 * fib (n + 2) + lucas (n + 2)
    change 2 * lucas (n + 2) = 5 * fib (n + 1) + lucas (n + 1) at ih1
    omega

/-- Companion trace identity `5 * F_{n + 1} = L_n + L_{n + 2}` for every `n : ℕ`. -/
theorem five_mul_fib_succ_eq_lucas_add_lucas (n : ℕ) :
    5 * fib (n + 1) = lucas n + lucas (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hF2 : fib (n + 3) = fib (n + 1) + fib (n + 2) := fib_add_two
    have hL1 : lucas (n + 2) = lucas n + lucas (n + 1) := lucas_add_two n
    have hL3 : lucas (n + 4) = lucas (n + 2) + lucas (n + 3) := lucas_add_two (n + 2)
    change 5 * fib (n + 3) = lucas (n + 2) + lucas (n + 4)
    change 5 * fib (n + 2) = lucas (n + 1) + lucas (n + 3) at ih1
    omega

/-- Cassini identity `L_{n + 1}^2 - L_n * L_{n + 2} = -5 * (-1)^n` for Lucas numbers over `ℤ`. -/
theorem lucas_succ_sq_sub_lucas_mul (n : ℕ) :
    (lucas (n + 1) : ℤ) ^ 2 - (lucas n : ℤ) * lucas (n + 2) = -5 * (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (lucas (n + 2) : ℤ) = lucas n + lucas (n + 1) := by exact_mod_cast lucas_add_two n
    have h2 : (lucas (n + 3) : ℤ) = lucas (n + 1) + lucas (n + 2) := by
      exact_mod_cast lucas_add_two (n + 1)
    have hstep : (lucas (n + 2) : ℤ) ^ 2 - (lucas (n + 1) : ℤ) * lucas (n + 3) =
        -((lucas (n + 1) : ℤ) ^ 2 - (lucas n : ℤ) * lucas (n + 2)) := by
      rw [h2, h1]
      ring
    change (lucas (n + 2) : ℤ) ^ 2 - (lucas (n + 1) : ℤ) * lucas (n + 3) = -5 * (-1) ^ (n + 1)
    rw [hstep, ih, pow_succ]
    ring

/-- For every `n : ℕ`, `gcd(F_n, L_n)` divides `2`. -/
theorem gcd_fib_lucas_dvd_two (n : ℕ) : Nat.gcd (fib n) (lucas n) ∣ 2 := by
  rw [gcd_fib_lucas]
  split_ifs <;> decide

/-! ### Product-to-sum identities and multi-step Lucas recurrences -/

private lemma lucas_mul_lucas_add_intCast (m : ℕ) :
    ∀ r : ℕ, (lucas m : ℤ) * lucas (m + r) = lucas (2 * m + r) + (-1) ^ m * lucas r := by
  induction m using Nat.twoStepInduction with
  | zero => intro r; simp; ring
  | one =>
    intro r
    have hrec : (lucas (r + 2) : ℤ) = lucas r + lucas (r + 1) := by exact_mod_cast lucas_add_two r
    rw [show 1 + r = r + 1 by omega, show 2 * 1 + r = r + 2 by omega, lucas_one]
    push_cast
    linarith
  | more m ih0 ih1 =>
    intro r
    have hm : (lucas (m + 2) : ℤ) = lucas m + lucas (m + 1) := by exact_mod_cast lucas_add_two m
    have hr : (lucas (r + 2) : ℤ) = lucas r + lucas (r + 1) := by exact_mod_cast lucas_add_two r
    have htop : (lucas (2 * m + r + 4) : ℤ) = lucas (2 * m + r + 2) + lucas (2 * m + r + 3) := by
      exact_mod_cast lucas_add_two (2 * m + r + 2)
    have step0 := ih0 (r + 2)
    have step1 := ih1 (r + 1)
    rw [show 2 * m + (r + 2) = 2 * m + r + 2 by omega] at step0
    rw [show 2 * (m + 1) + (r + 1) = 2 * m + r + 3 by omega,
      show (m + 1) + (r + 1) = m + (r + 2) by omega] at step1
    calc
      (lucas (m + 2) : ℤ) * lucas (m + 2 + r)
        = (lucas m : ℤ) * lucas (m + (r + 2)) + (lucas (m + 1) : ℤ) * lucas (m + (r + 2)) := by
          rw [show m + 2 + r = m + (r + 2) by omega, hm]; ring
      _ = ((lucas (2 * m + r + 2) : ℤ) + (-1) ^ m * lucas (r + 2)) +
            ((lucas (2 * m + r + 3) : ℤ) + (-1) ^ (m + 1) * lucas (r + 1)) := by rw [step0, step1]
      _ = lucas (2 * (m + 2) + r) + (-1) ^ (m + 2) * lucas r := by
          rw [show 2 * (m + 2) + r = 2 * m + r + 4 by omega, htop, hr, pow_succ (-1 : ℤ) m,
            pow_add (-1 : ℤ) m 2]
          ring

private lemma five_mul_fib_mul_fib_add_intCast (m : ℕ) :
    ∀ r : ℕ, 5 * (fib m : ℤ) * fib (m + r) = lucas (2 * m + r) - (-1) ^ m * lucas r := by
  induction m using Nat.twoStepInduction with
  | zero => intro r; simp
  | one =>
    intro r
    have h5 : (5 * fib (r + 1) : ℤ) = lucas r + lucas (r + 2) := by
      exact_mod_cast five_mul_fib_succ_eq_lucas_add_lucas r
    rw [show 1 + r = r + 1 by omega, show 2 * 1 + r = r + 2 by omega, fib_one]
    push_cast at h5 ⊢
    linarith
  | more m ih0 ih1 =>
    intro r
    have hm : (fib (m + 2) : ℤ) = fib m + fib (m + 1) := by exact_mod_cast fib_add_two (n := m)
    have hr : (lucas (r + 2) : ℤ) = lucas r + lucas (r + 1) := by exact_mod_cast lucas_add_two r
    have htop : (lucas (2 * m + r + 4) : ℤ) = lucas (2 * m + r + 2) + lucas (2 * m + r + 3) := by
      exact_mod_cast lucas_add_two (2 * m + r + 2)
    have step0 := ih0 (r + 2)
    have step1 := ih1 (r + 1)
    rw [show 2 * m + (r + 2) = 2 * m + r + 2 by omega] at step0
    rw [show 2 * (m + 1) + (r + 1) = 2 * m + r + 3 by omega,
      show (m + 1) + (r + 1) = m + (r + 2) by omega] at step1
    calc
      5 * (fib (m + 2) : ℤ) * fib (m + 2 + r)
        = 5 * (fib m : ℤ) * fib (m + (r + 2)) + 5 * (fib (m + 1) : ℤ) * fib (m + (r + 2)) := by
          rw [show m + 2 + r = m + (r + 2) by omega, hm]; ring
      _ = ((lucas (2 * m + r + 2) : ℤ) - (-1) ^ m * lucas (r + 2)) +
            ((lucas (2 * m + r + 3) : ℤ) - (-1) ^ (m + 1) * lucas (r + 1)) := by rw [step0, step1]
      _ = lucas (2 * (m + 2) + r) - (-1) ^ (m + 2) * lucas r := by
          rw [show 2 * (m + 2) + r = 2 * m + r + 4 by omega, htop, hr, pow_succ (-1 : ℤ) m,
            pow_add (-1 : ℤ) m 2]
          ring

/-- Product-to-sum formula `L_m * L_n = L_{m + n} + (-1)^m * L_{n - m}` over `ℤ` for `m ≤ n`. -/
theorem lucas_mul_lucas_intCast {m n : ℕ} (hmn : m ≤ n) :
    (lucas m : ℤ) * lucas n = lucas (m + n) + (-1) ^ m * lucas (n - m) := by
  have h := lucas_mul_lucas_add_intCast m (n - m)
  have h1 : m + (n - m) = n := Nat.add_sub_of_le hmn
  have h2 : 2 * m + (n - m) = m + n := by omega
  rwa [h1, h2] at h

/-- Product-to-sum formula `5 * F_m * F_n = L_{m + n} - (-1)^m * L_{n - m}` over `ℤ` for `m ≤ n`.
-/
theorem five_mul_fib_mul_fib_intCast {m n : ℕ} (hmn : m ≤ n) :
    5 * (fib m : ℤ) * fib n = lucas (m + n) - (-1) ^ m * lucas (n - m) := by
  have h := five_mul_fib_mul_fib_add_intCast m (n - m)
  have h1 : m + (n - m) = n := Nat.add_sub_of_le hmn
  have h2 : 2 * m + (n - m) = m + n := by omega
  rwa [h1, h2] at h

/-- Symmetric addition law `2 * L_{m + n} = L_m * L_n + 5 * F_m * F_n` for all `m, n : ℕ`. -/
theorem two_mul_lucas_add_eq (m n : ℕ) :
    2 * lucas (m + n) = lucas m * lucas n + 5 * fib m * fib n := by
  rcases le_total m n with hmn | hnm
  · have hL := lucas_mul_lucas_intCast hmn
    have hF := five_mul_fib_mul_fib_intCast hmn
    have hint : (2 * lucas (m + n) : ℤ) = (lucas m : ℤ) * lucas n + 5 * fib m * fib n := by
      linarith
    exact_mod_cast hint
  · have hL := lucas_mul_lucas_intCast hnm
    have hF := five_mul_fib_mul_fib_intCast hnm
    rw [add_comm n m] at hL hF
    have hint : (2 * lucas (m + n) : ℤ) = (lucas m : ℤ) * lucas n + 5 * fib m * fib n := by
      linarith
    exact_mod_cast hint

/-- Symmetric Fibonacci--Lucas addition law `2 * F_{m + n} = F_m * L_n + F_n * L_m` for all
`m, n : ℕ`. -/
theorem two_mul_fib_add_eq (m n : ℕ) :
    2 * fib (m + n) = fib m * lucas n + fib n * lucas m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp
    ring
  | one =>
    have h := two_mul_fib_succ_eq_fib_add_lucas n
    rw [show 1 + n = n + 1 by omega, fib_one, lucas_one]
    omega
  | more m ih0 ih1 =>
    have hidx0 : m + 2 + n = (m + n) + 2 := by omega
    have hidx1 : m + 1 + n = (m + n) + 1 := by omega
    rw [hidx0, fib_add_two (n := m + n), fib_add_two (n := m), lucas_add_two m]
    rw [hidx1] at ih1
    linarith

private lemma lucas_expand_small (j : ℕ) :
    lucas (j + 4) = 2 * lucas j + 3 * lucas (j + 1) ∧
      lucas (j + 5) = 3 * lucas j + 5 * lucas (j + 1) ∧
      lucas (j + 6) = 5 * lucas j + 8 * lucas (j + 1) := by
  simp only [show j + 6 = (j + 4) + 2 from rfl, show j + 5 = (j + 3) + 2 from rfl,
    show j + 4 = (j + 2) + 2 from rfl, show j + 3 = (j + 1) + 2 from rfl, lucas_add_two]
  omega

/-- Five-step Lucas identity `5 * L_r = L_{r + 3} + 2 * L_{r - 2}` for every `r ≥ 2`. -/
theorem five_mul_lucas_eq_lucas_add_three_add_two_mul {r : ℕ} (hr : 2 ≤ r) :
    5 * lucas r = lucas (r + 3) + 2 * lucas (r - 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hexp := (lucas_expand_small j).2.1
  have h2 := lucas_add_two j
  rw [Nat.add_sub_cancel_right, show j + 2 + 3 = j + 5 by omega]
  omega

/-- Symmetric two-step Lucas identity `L_{r + 2} + L_{r - 2} = 3 * L_r` for every `r ≥ 2`. -/
theorem lucas_add_two_add_lucas_sub_two {r : ℕ} (hr : 2 ≤ r) :
    lucas (r + 2) + lucas (r - 2) = 3 * lucas r := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hexp := (lucas_expand_small j).1
  have h2 := lucas_add_two j
  rw [Nat.add_sub_cancel_right, show j + 2 + 2 = j + 4 by omega]
  omega

/-- Four-step Lucas identity `L_{r + 4} = 5 * L_r + 3 * L_{r - 1}` for every `r ≥ 1`. -/
theorem lucas_add_four_eq_five_mul_lucas_add_three_mul {r : ℕ} (hr : 1 ≤ r) :
    lucas (r + 4) = 5 * lucas r + 3 * lucas (r - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hexp := (lucas_expand_small j).2.1
  rw [Nat.add_sub_cancel_right, show j + 1 + 4 = j + 5 by omega]
  omega

/-- Six-step Lucas difference identity `L_{k + 1} + L_{k + 3} - 5 * L_k = L_{k - 1} + L_{k - 3}`
over `ℤ` for every `k ≥ 3`. -/
theorem lucas_add_one_add_lucas_add_three_sub_five_mul {k : ℕ} (hk : 3 ≤ k) :
    (lucas (k + 1) : ℤ) + lucas (k + 3) - 5 * lucas k = lucas (k - 1) + lucas (k - 3) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨h4, _, h6⟩ := lucas_expand_small j
  have h2 := lucas_add_two j
  have h3 : lucas (j + 3) = lucas (j + 1) + lucas (j + 2) := lucas_add_two (j + 1)
  rw [show j + 3 + 1 = j + 4 by omega, show j + 3 + 3 = j + 6 by omega,
    show j + 3 - 1 = j + 2 by omega, show j + 3 - 3 = j by omega]
  omega

/-! ### Consecutive Fibonacci--Lucas sandwich inequalities -/

/-- Lower single-term sandwich `F_{n + 1} < L_n` for every `n ≥ 2`. -/
theorem fib_succ_lt_lucas {n : ℕ} (hn : 2 ≤ n) : fib (n + 1) < lucas n := by
  rw [lucas_eq_fib_sub_one_add_fib_succ (by omega)]
  have hpos : 0 < fib (n - 1) := fib_pos.mpr (by omega)
  omega

/-- Upper single-term sandwich `L_n < F_{n + 2}` for every `n ≥ 3`. -/
theorem lucas_lt_fib_add_two {n : ℕ} (hn : 3 ≤ n) : lucas n < fib (n + 2) := by
  rw [lucas_eq_fib_sub_one_add_fib_succ (by omega), fib_add_two]
  have hlt : fib (n - 1) < fib n := (fib_lt_fib (by omega)).mpr (by omega)
  omega

/-- Lower consecutive Fibonacci sandwich `F_{m + n + 1} < L_m * L_n` for `2 ≤ m ≤ n`. -/
theorem fib_add_succ_lt_lucas_mul_lucas {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    fib (m + n + 1) < lucas m * lucas n := by
  set r := n - m
  set k := m + n
  have hF5 : (5 * fib (k + 1) : ℤ) = lucas k + lucas (k + 2) := by
    exact_mod_cast five_mul_fib_succ_eq_lucas_add_lucas k
  have h3L : (lucas (k + 2) : ℤ) + lucas (k - 2) = 3 * lucas k := by
    exact_mod_cast lucas_add_two_add_lucas_sub_two (by omega : 2 ≤ k)
  have hprod := lucas_mul_lucas_intCast hmn
  have hdiff : 5 * ((lucas m : ℤ) * lucas n - fib (k + 1)) =
      lucas k + lucas (k - 2) + 5 * (-1) ^ m * lucas r := by
    linarith
  have hpos_rhs : 0 < (lucas k : ℤ) + lucas (k - 2) + 5 * (-1) ^ m * lucas r := by
    rcases m.even_or_odd with hm_even | hm_odd
    · rw [hm_even.neg_one_pow]
      have hk_pos : (0 : ℤ) < lucas k := by exact_mod_cast lucas_pos k
      have hk2_pos : (0 : ℤ) < lucas (k - 2) := by exact_mod_cast lucas_pos (k - 2)
      have hr_pos : (0 : ℤ) < lucas r := by exact_mod_cast lucas_pos r
      linarith
    · rw [hm_odd.neg_one_pow]
      have hm3 : 3 ≤ m := by rcases hm_odd with ⟨t, rfl⟩; omega
      cases hr_eq : r with
      | zero =>
        have hle : lucas 6 ≤ lucas k := lucas_le_lucas (by decide) (by omega)
        have h6 : lucas 6 = 18 := lucas_six_eq
        have hk2_pos : 0 < lucas (k - 2) := lucas_pos (k - 2)
        have hL0 : lucas 0 = 2 := lucas_zero
        omega
      | succ r' =>
        have hr4 : lucas (r' + 1 + 4) = 5 * lucas (r' + 1) + 3 * lucas r' := by
          simpa using lucas_add_four_eq_five_mul_lucas_add_three_mul (r := r' + 1) (by omega)
        have hle : lucas (r' + 1 + 4) ≤ lucas k := lucas_le_lucas (by omega) (by omega)
        have hr'_pos : 0 < lucas r' := lucas_pos r'
        have hk2_pos : 0 < lucas (k - 2) := lucas_pos (k - 2)
        omega
  have hlt_int : (fib (k + 1) : ℤ) < (lucas m : ℤ) * lucas n := by linarith
  exact_mod_cast hlt_int

/-- Upper consecutive Fibonacci sandwich `L_m * L_n < F_{m + n + 2}` for `2 ≤ m ≤ n` outside the
two boundary pairs `(2, 2)` and `(2, 4)`. -/
theorem lucas_mul_lucas_lt_fib_add_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hne22 : ¬(m = 2 ∧ n = 2)) (hne24 : ¬(m = 2 ∧ n = 4)) :
    lucas m * lucas n < fib (m + n + 2) := by
  set r := n - m
  set k := m + n
  have hF5 : (5 * fib (k + 2) : ℤ) = lucas (k + 1) + lucas (k + 3) := by
    exact_mod_cast five_mul_fib_succ_eq_lucas_add_lucas (k + 1)
  have h6step := lucas_add_one_add_lucas_add_three_sub_five_mul (k := k) (by omega)
  have hprod := lucas_mul_lucas_intCast hmn
  have hdiff : 5 * ((fib (k + 2) : ℤ) - (lucas m : ℤ) * lucas n) =
      lucas (k - 1) + lucas (k - 3) - 5 * (-1) ^ m * lucas r := by
    linarith
  have hpos_rhs : 0 < (lucas (k - 1) : ℤ) + lucas (k - 3) - 5 * (-1) ^ m * lucas r := by
    rcases m.even_or_odd with hm_even | hm_odd
    · rw [hm_even.neg_one_pow]
      by_cases hm2 : m = 2
      · subst hm2
        rcases eq_or_ne r 1 with hr1 | hr_ne1
        · have hn3 : n = 3 := by omega
          subst hn3
          have hk1 : k - 1 = 4 := rfl
          have hk3 : k - 3 = 2 := rfl
          rw [hk1, hk3, hr1, lucas_four_eq, lucas_two, lucas_one]
          norm_num
        · have hr3 : 3 ≤ r := by omega
          have hk_eq1 : k - 1 = r + 3 := by omega
          have hk_eq3 : k - 3 = r + 1 := by omega
          have h5r := five_mul_lucas_eq_lucas_add_three_add_two_mul (by omega : 2 ≤ r)
          have hlt1 : lucas (r - 2) < lucas (r - 1) := by
            have hsub : r - 2 + 1 = r - 1 := by omega
            rw [← hsub]
            exact lucas_lt_lucas_succ (by omega)
          have hrec_r : lucas r = lucas (r - 2) + lucas (r - 1) := by
            have hsub : r - 2 + 2 = r := by omega
            nth_rw 1 [← hsub]
            rw [lucas_add_two, show r - 2 + 1 = r - 1 by omega]
          have hlt2 : lucas r < lucas (r + 1) := lucas_lt_lucas_succ (by omega)
          rw [hk_eq1, hk_eq3]
          omega
      · have hm4 : 4 ≤ m := by rcases hm_even with ⟨t, rfl⟩; omega
        cases hr_eq : r with
        | zero =>
          have hle : lucas 7 ≤ lucas (k - 1) := lucas_le_lucas (by decide) (by omega)
          have h7 : lucas 7 = 29 := lucas_seven_eq
          have hk3_pos : 0 < lucas (k - 3) := lucas_pos (k - 3)
          have hL0 : lucas 0 = 2 := lucas_zero
          omega
        | succ r' =>
          have hr4 : lucas (r' + 1 + 4) = 5 * lucas (r' + 1) + 3 * lucas r' := by
            simpa using lucas_add_four_eq_five_mul_lucas_add_three_mul (r := r' + 1) (by omega)
          have hle : lucas (r' + 1 + 4) ≤ lucas (k - 1) := lucas_le_lucas (by omega) (by omega)
          have hr'_pos : 0 < lucas r' := lucas_pos r'
          have hk3_pos : 0 < lucas (k - 3) := lucas_pos (k - 3)
          omega
    · rw [hm_odd.neg_one_pow]
      have hk1_pos : (0 : ℤ) < lucas (k - 1) := by exact_mod_cast lucas_pos (k - 1)
      have hk3_pos : (0 : ℤ) < lucas (k - 3) := by exact_mod_cast lucas_pos (k - 3)
      have hr_pos : (0 : ℤ) < lucas r := by exact_mod_cast lucas_pos r
      linarith
  have hlt_int : (lucas m : ℤ) * lucas n < fib (k + 2) := by linarith
  exact_mod_cast hlt_int

/-- Lower consecutive Lucas sandwich `L_{m + n - 4} < F_m * F_n` for `3 ≤ m ≤ n` with
`(m, n) ≠ (3, 3)`. -/
theorem lucas_add_sub_four_lt_fib_mul_fib {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hne33 : ¬(m = 3 ∧ n = 3)) :
    lucas (m + n - 4) < fib m * fib n := by
  set r := n - m
  set k := m + n
  have hk7 : 7 ≤ k := by omega
  have h4step : (lucas k : ℤ) = 5 * lucas (k - 4) + 3 * lucas (k - 5) := by
    have h := lucas_add_four_eq_five_mul_lucas_add_three_mul (r := k - 4) (by omega)
    have ha : k - 4 + 4 = k := by omega
    have hb : k - 4 - 1 = k - 5 := by omega
    rw [ha, hb] at h
    exact_mod_cast h
  have hprod := five_mul_fib_mul_fib_intCast hmn
  have hdiff : 5 * ((fib m : ℤ) * fib n - lucas (k - 4)) =
      3 * lucas (k - 5) - (-1) ^ m * lucas r := by
    linarith
  have hpos_rhs : 0 < 3 * (lucas (k - 5) : ℤ) - (-1) ^ m * lucas r := by
    rcases m.even_or_odd with hm_even | hm_odd
    · rw [hm_even.neg_one_pow]
      have hm4 : 4 ≤ m := by rcases hm_even with ⟨t, rfl⟩; omega
      cases hr_eq : r with
      | zero =>
        have hle : lucas 3 ≤ lucas (k - 5) := lucas_le_lucas (by decide) (by omega)
        have h3 : lucas 3 = 4 := lucas_three_eq
        have hL0 : lucas 0 = 2 := lucas_zero
        omega
      | succ r' =>
        have hle : lucas (r' + 1) ≤ lucas (k - 5) := lucas_le_lucas (by omega) (by omega)
        have hpos : 0 < lucas (k - 5) := lucas_pos (k - 5)
        omega
    · rw [hm_odd.neg_one_pow]
      have hk5_pos : (0 : ℤ) < lucas (k - 5) := by exact_mod_cast lucas_pos (k - 5)
      have hr_pos : (0 : ℤ) < lucas r := by exact_mod_cast lucas_pos r
      linarith
  have hlt_int : (lucas (k - 4) : ℤ) < (fib m : ℤ) * fib n := by linarith
  exact_mod_cast hlt_int

/-- Upper consecutive Lucas sandwich `F_m * F_n < L_{m + n - 3}` for `3 ≤ m ≤ n` with
`(m, n) ≠ (3, 3)`. -/
theorem fib_mul_fib_lt_lucas_add_sub_three {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hne33 : ¬(m = 3 ∧ n = 3)) :
    fib m * fib n < lucas (m + n - 3) := by
  set r := n - m
  set k := m + n
  have hk7 : 7 ≤ k := by omega
  have h5step : 5 * (lucas (k - 3) : ℤ) = lucas k + 2 * lucas (k - 5) := by
    have h := five_mul_lucas_eq_lucas_add_three_add_two_mul (r := k - 3) (by omega)
    have ha : k - 3 + 3 = k := by omega
    have hb : k - 3 - 2 = k - 5 := by omega
    rw [ha, hb] at h
    exact_mod_cast h
  have hprod := five_mul_fib_mul_fib_intCast hmn
  have hdiff : 5 * ((lucas (k - 3) : ℤ) - (fib m : ℤ) * fib n) =
      2 * lucas (k - 5) + (-1) ^ m * lucas r := by
    linarith
  have hpos_rhs : 0 < 2 * (lucas (k - 5) : ℤ) + (-1) ^ m * lucas r := by
    rcases m.even_or_odd with hm_even | hm_odd
    · rw [hm_even.neg_one_pow]
      have hk5_pos : (0 : ℤ) < lucas (k - 5) := by exact_mod_cast lucas_pos (k - 5)
      have hr_pos : (0 : ℤ) < lucas r := by exact_mod_cast lucas_pos r
      linarith
    · rw [hm_odd.neg_one_pow]
      by_cases hm3 : m = 3
      · subst hm3
        have hr1 : 1 ≤ r := by omega
        have hk5_eq : k - 5 = r + 1 := by omega
        have hlt : lucas r < lucas (r + 1) := lucas_lt_lucas_succ hr1
        rw [hk5_eq]
        omega
      · have hm5 : 5 ≤ m := by rcases hm_odd with ⟨t, rfl⟩; omega
        cases hr_eq : r with
        | zero =>
          have hle : lucas 5 ≤ lucas (k - 5) := lucas_le_lucas (by decide) (by omega)
          have h5 : lucas 5 = 11 := lucas_five_eq
          have hL0 : lucas 0 = 2 := lucas_zero
          omega
        | succ r' =>
          have hle : lucas (r' + 1) ≤ lucas (k - 5) := lucas_le_lucas (by omega) (by omega)
          have hpos : 0 < lucas (k - 5) := lucas_pos (k - 5)
          omega
  have hlt_int : (fib m : ℤ) * fib n < lucas (k - 3) := by linarith
  exact_mod_cast hlt_int

/-- Sharpness witness for `(m, n) = (2, 2)` in `lucas_mul_lucas_lt_fib_add_two`:
`F_6 = 8 < 9 = L_2 * L_2 < 13 = F_7`. -/
theorem fib_six_lt_lucas_two_sq_lt_fib_seven :
    fib 6 < lucas 2 * lucas 2 ∧ lucas 2 * lucas 2 < fib 7 := by
  norm_num [lucas_two]

/-- Exact boundary witness for `(m, n) = (2, 4)` in `lucas_mul_lucas_lt_fib_add_two`:
`L_2 * L_4 = F_8 = 21`. -/
theorem lucas_two_mul_lucas_four_eq_fib_eight :
    lucas 2 * lucas 4 = fib 8 ∧ fib 8 = 21 := by
  norm_num [lucas_two, lucas_four_eq]

/-- Exact boundary witness for `(m, n) = (3, 3)` in `fib_mul_fib_lt_lucas_add_sub_three`:
`F_3 * F_3 = L_3 = 4`. -/
theorem fib_three_mul_fib_three_eq_lucas_three :
    fib 3 * fib 3 = lucas 3 ∧ lucas 3 = 4 := by
  norm_num [lucas_three_eq]

end Nat

/-! ### Binet's formula and golden-ratio / conjugate-power bounds -/

namespace Real

/-- **Binet's formula for Lucas numbers.** For every `n : ℕ`,
`(Nat.lucas n : ℝ) = φ ^ n + ψ ^ n`. -/
theorem coe_lucas_eq (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have h := LinearRecurrence.lucasV_eq_add_pow Real.goldenRatio Real.goldenConj n
  rwa [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj,
    LinearRecurrence.lucasV_one_neg_one_eq_lucas] at h

/-- **Binet's formula for Fibonacci numbers** in symmetric difference form
`(Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) / (φ - ψ)`. -/
theorem coe_fib_eq_div_sub (n : ℕ) :
    (Nat.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / (Real.goldenRatio - Real.goldenConj) := by
  rw [Real.coe_fib_eq, Real.goldenRatio_sub_goldenConj]

/-- The absolute value of the golden conjugate `ψ = (1 - √5) / 2` equals `φ⁻¹`. -/
theorem abs_goldenConj_eq_inv_goldenRatio :
    |Real.goldenConj| = Real.goldenRatio⁻¹ := by
  rw [abs_of_neg Real.goldenConj_neg, Real.inv_goldenRatio]

/-- Raising `|ψ|` to any negated integer exponent `-k` recovers `φ ^ k`. -/
theorem abs_goldenConj_zpow_neg (k : ℤ) :
    |Real.goldenConj| ^ (-k) = Real.goldenRatio ^ k := by
  rw [abs_goldenConj_eq_inv_goldenRatio, inv_zpow, zpow_neg, inv_inv]

/-- Since `|ψ| = φ⁻¹ > 0`, the natural logarithm of `|ψ|` satisfies `log |ψ| = -log φ`. -/
theorem log_abs_goldenConj :
    Real.log |Real.goldenConj| = -Real.log Real.goldenRatio := by
  rw [abs_goldenConj_eq_inv_goldenRatio, Real.log_inv]

end Real

namespace Nat

open _root_.Nat

private lemma goldenRatio_pow_add_two (k : ℕ) :
    Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
  calc
    Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := pow_add _ _ _
    _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
    _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring

/-- Lower golden-ratio bound `φ ^ (n - 1) ≤ L_n` in natural exponents for every `n ≥ 1`. -/
theorem goldenRatio_pow_sub_one_le_lucas {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ (n - 1) ≤ (Nat.lucas n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp
    | 2 =>
      have hL2 : (Nat.lucas 2 : ℝ) = 3 := by norm_num [lucas_two]
      rw [hL2]
      simpa using Real.goldenRatio_lt_two.le.trans (by norm_num)
    | k + 3 =>
      have h1 : Real.goldenRatio ^ k ≤ (Nat.lucas (k + 1) : ℝ) := by
        simpa using ih (k + 1) (by omega) (by omega)
      have h2 : Real.goldenRatio ^ (k + 1) ≤ (Nat.lucas (k + 2) : ℝ) := by
        simpa using ih (k + 2) (by omega) (by omega)
      have hrec : (Nat.lucas (k + 3) : ℝ) = (Nat.lucas (k + 1) : ℝ) + (Nat.lucas (k + 2) : ℝ) := by
        exact_mod_cast lucas_add_two (k + 1)
      have hphi := goldenRatio_pow_add_two k
      change Real.goldenRatio ^ (k + 2) ≤ (Nat.lucas (k + 3) : ℝ)
      linarith

/-- Lower golden-ratio bound `φ ^ (n - 1) ≤ L_n` in integer exponents for every `n : ℕ`. -/
theorem goldenRatio_zpow_sub_one_le_lucas (n : ℕ) :
    Real.goldenRatio ^ ((n : ℤ) - 1) ≤ (Nat.lucas n : ℝ) := by
  cases n with
  | zero =>
    have hinv : Real.goldenRatio ^ (-1 : ℤ) ≤ 1 := by
      rw [zpow_neg_one]
      exact (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le
    have hL0 : (Nat.lucas 0 : ℝ) = 2 := by simp
    simp only [CharP.cast_eq_zero, zero_sub]
    linarith
  | succ k =>
    have h := goldenRatio_pow_sub_one_le_lucas (n := k + 1) (by omega)
    have hexp : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa using h

/-- Uniform upper golden-ratio bound `L_n ≤ 2 * φ ^ n` for every `n : ℕ`. -/
theorem lucas_le_two_mul_goldenRatio_pow (n : ℕ) :
    (Nat.lucas n : ℝ) ≤ 2 * Real.goldenRatio ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [lucas_one, cast_one, pow_one]
    linarith [Real.one_lt_goldenRatio]
  | more n ih0 ih1 =>
    have hrec : (Nat.lucas (n + 2) : ℝ) = (Nat.lucas n : ℝ) + (Nat.lucas (n + 1) : ℝ) := by
      exact_mod_cast lucas_add_two n
    have hphi := goldenRatio_pow_add_two n
    linarith

/-- Upper golden-ratio bound `L_n ≤ φ ^ (n + 1)` for every `n ≥ 1`. -/
theorem lucas_le_goldenRatio_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas n : ℝ) ≤ Real.goldenRatio ^ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [lucas_one, cast_one]
      change (1 : ℝ) ≤ Real.goldenRatio ^ 2
      rw [Real.goldenRatio_sq]
      linarith [Real.goldenRatio_pos]
    | 2 =>
      have hsqrt : (2 : ℝ) < √5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hphi : (3 / 2 : ℝ) < Real.goldenRatio := by
        rw [Real.goldenRatio]
        linarith
      have hcube : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
        calc
          Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio := by ring
          _ = (Real.goldenRatio + 1) * Real.goldenRatio := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
          _ = 2 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]; ring
      rw [lucas_two, cast_ofNat]
      change (3 : ℝ) ≤ Real.goldenRatio ^ 3
      linarith
    | k + 3 =>
      have h1 : (Nat.lucas (k + 1) : ℝ) ≤ Real.goldenRatio ^ (k + 2) :=
        ih (k + 1) (by omega) (by omega)
      have h2 : (Nat.lucas (k + 2) : ℝ) ≤ Real.goldenRatio ^ (k + 3) :=
        ih (k + 2) (by omega) (by omega)
      have hrec : (Nat.lucas (k + 3) : ℝ) = (Nat.lucas (k + 1) : ℝ) + (Nat.lucas (k + 2) : ℝ) := by
        exact_mod_cast lucas_add_two (k + 1)
      have hphi := goldenRatio_pow_add_two (k + 2)
      change (Nat.lucas (k + 3) : ℝ) ≤ Real.goldenRatio ^ ((k + 2) + 2)
      linarith

/-- Sharpness witness for `1 ≤ n` in `lucas_le_goldenRatio_pow_add_one`: at `n = 0`,
`φ ^ (0 + 1) = φ < 2 = L_0`. -/
theorem lucas_zero_gt_goldenRatio :
    Real.goldenRatio ^ (0 + 1) < (Nat.lucas 0 : ℝ) := by
  simpa using Real.goldenRatio_lt_two

/-- Asymptotic equivalence `L_n = Θ(φ ^ n)` as `n → ∞`. -/
theorem lucas_isTheta_goldenRatio_pow :
    (fun n : ℕ ↦ (Nat.lucas n : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ ↦ Real.goldenRatio ^ n := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards with n
    have hLn : 0 ≤ (Nat.lucas n : ℝ) := Nat.cast_nonneg _
    have hpn : 0 ≤ Real.goldenRatio ^ n := pow_nonneg Real.goldenRatio_pos.le _
    rw [Real.norm_of_nonneg hLn, Real.norm_of_nonneg hpn]
    exact lucas_le_two_mul_goldenRatio_pow n
  · refine Asymptotics.IsBigO.of_bound Real.goldenRatio ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hLn : 0 ≤ (Nat.lucas n : ℝ) := Nat.cast_nonneg _
    have hpn : 0 ≤ Real.goldenRatio ^ n := pow_nonneg Real.goldenRatio_pos.le _
    rw [Real.norm_of_nonneg hLn, Real.norm_of_nonneg hpn]
    have hlow := goldenRatio_pow_sub_one_le_lucas hn
    have hmul := mul_le_mul_of_nonneg_left hlow Real.goldenRatio_pos.le
    have hpow : Real.goldenRatio * Real.goldenRatio ^ (n - 1) = Real.goldenRatio ^ n := by
      calc
        Real.goldenRatio * Real.goldenRatio ^ (n - 1)
          = Real.goldenRatio ^ 1 * Real.goldenRatio ^ (n - 1) := by rw [pow_one]
        _ = Real.goldenRatio ^ (1 + (n - 1)) := (pow_add _ _ _).symm
        _ = Real.goldenRatio ^ n := by rw [Nat.add_sub_of_le hn]
    rwa [hpow] at hmul

/-- Lower logarithmic bound `(n - 1) * log φ ≤ log L_n` for every `n : ℕ`. -/
theorem log_lucas_ge (n : ℕ) :
    ((n : ℝ) - 1) * Real.log Real.goldenRatio ≤ Real.log (Nat.lucas n : ℝ) := by
  have hpos : (0 : ℝ) < Real.goldenRatio ^ ((n : ℤ) - 1) :=
    zpow_pos Real.goldenRatio_pos _
  have hlog := Real.log_le_log hpos (goldenRatio_zpow_sub_one_le_lucas n)
  rw [Real.log_zpow] at hlog
  simpa using hlog

/-- Upper logarithmic bound `log L_n ≤ (n + 1) * log φ` for every `n ≥ 1`. -/
theorem log_lucas_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Nat.lucas n : ℝ) ≤ ((n : ℝ) + 1) * Real.log Real.goldenRatio := by
  have hpos : (0 : ℝ) < (Nat.lucas n : ℝ) := by exact_mod_cast lucas_pos n
  have hlog := Real.log_le_log hpos (lucas_le_goldenRatio_pow_add_one hn)
  rw [Real.log_pow] at hlog
  simpa using hlog

/-- Conjugate-power lower bound `|ψ| ^ (-(n - 2)) ≤ F_n` for every `n ≥ 1`. -/
theorem abs_goldenConj_zpow_le_fib {n : ℕ} (hn : 1 ≤ n) :
    |Real.goldenConj| ^ (-((n : ℤ) - 2)) ≤ (Nat.fib n : ℝ) := by
  rw [Real.abs_goldenConj_zpow_neg]
  exact PaperLib.Nat.goldenRatio_zpow_sub_two_le_fib hn

/-- Conjugate-power upper bound `F_n ≤ |ψ| ^ (-(n - 1))` for every `n : ℕ`. -/
theorem fib_le_abs_goldenConj_zpow (n : ℕ) :
    (Nat.fib n : ℝ) ≤ |Real.goldenConj| ^ (-((n : ℤ) - 1)) := by
  rw [Real.abs_goldenConj_zpow_neg]
  cases n with
  | zero =>
    simp only [fib_zero, cast_zero, zero_sub]
    exact zpow_nonneg Real.goldenRatio_pos.le _
  | succ k =>
    have hexp : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa using PaperLib.Nat.fib_le_goldenRatio_pow_sub_one (n := k + 1) (by omega)

/-- Conjugate-power lower bound `|ψ| ^ (-(n - 1)) ≤ L_n` for every `n : ℕ`. -/
theorem abs_goldenConj_zpow_le_lucas (n : ℕ) :
    |Real.goldenConj| ^ (-((n : ℤ) - 1)) ≤ (Nat.lucas n : ℝ) := by
  rw [Real.abs_goldenConj_zpow_neg]
  exact goldenRatio_zpow_sub_one_le_lucas n

/-- Conjugate-power upper bound `L_n ≤ |ψ| ^ (-(n + 1))` for every `n ≥ 1`. -/
theorem lucas_le_abs_goldenConj_zpow {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas n : ℝ) ≤ |Real.goldenConj| ^ (-((n : ℤ) + 1)) := by
  rw [Real.abs_goldenConj_zpow_neg]
  have hexp : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hexp, zpow_natCast]
  exact lucas_le_goldenRatio_pow_add_one hn

end Nat

end PaperLib
