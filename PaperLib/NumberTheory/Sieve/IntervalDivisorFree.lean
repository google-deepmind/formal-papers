module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.Sieve.SelbergMultiplicative
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Selberg Sieve Bounds for Interval Prime-Free and Divisor-Free Integers

This module defines the finite sets of positive integers $n \le \lfloor x \rfloor_+$ avoiding all
prime factors or all divisors in a closed real interval $[y, z]$ and proves an explicit
Selberg-sieve upper bound $c_0 x \log y / \log z$ uniformly for all real numbers
$2 \le y \le z \le x$, following:
* the interval prime-free finite set `Nat.intervalPrimeFreeFinset` and interval divisor-free finite
  set `Nat.intervalDivisorFreeFinset`, with floor-free and divisibility membership criteria,
  inclusion `intervalDivisorFreeFinset x y z ⊆ intervalPrimeFreeFinset x y z`, monotonicity in $x$,
  and anti-monotonicity in $[y, z]$;
* an elementary Mertens upper bound `(∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / p))⁻¹ ≤ e^7 log y` for all
  real $y \ge 2$;
* the explicit Selberg-sieve constant `Nat.intervalDivisorFreeConst` ($c_0 = 7000$) satisfying
  $5 + 3 \log c_0 \le 50$ and the uniform upper bounds
  `((intervalPrimeFreeFinset x y z).card : ℝ) ≤ c₀ * x * log y / log z` and
  `((intervalDivisorFreeFinset x y z).card : ℝ) ≤ c₀ * x * log y / log z` for $2 \le y \le z \le x$;
* concrete evaluations at $(6, 2, 3)$ and $(6, 4, 4)$, together with sharpness of the lower
  threshold $y \ge 2$ (`Nat.not_exists_const_card_intervalDivisorFreeFinset_le_of_one_lt`).

## Main declarations

- `Nat.intervalPrimeFreeFinset`, `Nat.intervalDivisorFreeFinset`,
  `Nat.intervalDivisorFreeFinset_subset_intervalPrimeFreeFinset`,
  `Nat.card_intervalDivisorFreeFinset_le_card_intervalPrimeFreeFinset`,
  `Nat.intervalDivisorFreeFinset_subset_of_Icc_subset`
- `Nat.prod_primesLE_floor_one_sub_inv_pos`, `Nat.sum_primesLE_floor_inv_sub_one_le`,
  `Nat.inv_prod_primesLE_floor_one_sub_inv_le`
- `Nat.intervalDivisorFreeConst`, `Nat.five_add_three_mul_log_intervalDivisorFreeConst_le_fifty`,
  `Nat.card_intervalPrimeFreeFinset_le`, `Nat.card_intervalDivisorFreeFinset_le`,
  `Nat.exists_const_card_intervalPrimeFreeFinset_le`,
  `Nat.exists_const_card_intervalDivisorFreeFinset_le`
- `Nat.intervalDivisorFreeFinset_six_two_three`,
  `Nat.card_intervalDivisorFreeFinset_six_two_three`,
  `Nat.not_exists_const_card_intervalDivisorFreeFinset_le_of_one_lt`

## References

* Stijn Cambie, Wouter van Doorn, *Resolution of two conjectures by Erdős and Hall concerning
  separable numbers*, arXiv:2510.19727 (2025) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2510.19727):
  https://github.com/Woett/Lean-files/blob/main/Erd.
-/

@[expose] public section

namespace Nat

/-! ### Interval Prime-Free and Divisor-Free Finite Sets -/

/-- Helper characterizing membership in `Finset.Icc 1 ⌊x⌋₊` without clamped natural-number floor
bounds. -/
private lemma mem_Icc_one_floor_iff {x : ℝ} {n : ℕ} :
    n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 1 ≤ n ∧ (n : ℝ) ≤ x := by
  rw [Finset.mem_Icc]
  refine and_congr_right fun hn1 ↦ ?_
  by_cases hx : 0 ≤ x
  · exact Nat.le_floor_iff hx
  · rw [Nat.floor_of_nonpos (not_le.mp hx).le]
    exact ⟨fun hn0 ↦ by omega,
      fun hnx ↦ by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]⟩

/-- Finite set of positive integers $n \le \lfloor x \rfloor_+$ having no prime factor in the closed
real interval $[y, z]$. -/
noncomputable def intervalPrimeFreeFinset (x y z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ ∀ p ∈ n.primeFactors, ¬ (y ≤ (p : ℝ) ∧ (p : ℝ) ≤ z)

/-- Definitional unfolding of `Nat.intervalPrimeFreeFinset`. -/
theorem intervalPrimeFreeFinset_def (x y z : ℝ) :
    intervalPrimeFreeFinset x y z =
      (Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
        ∀ p ∈ n.primeFactors, ¬ (y ≤ (p : ℝ) ∧ (p : ℝ) ≤ z) := rfl

/-- Floor-level membership characterization of `Nat.intervalPrimeFreeFinset`. -/
theorem mem_intervalPrimeFreeFinset_iff_le_floor {x y z : ℝ} {n : ℕ} :
    n ∈ intervalPrimeFreeFinset x y z ↔
      (1 ≤ n ∧ n ≤ ⌊x⌋₊) ∧ ∀ p ∈ n.primeFactors, ¬ (y ≤ (p : ℝ) ∧ (p : ℝ) ≤ z) := by
  rw [intervalPrimeFreeFinset_def, Finset.mem_filter, Finset.mem_Icc]

/-- Real-threshold membership characterization of `Nat.intervalPrimeFreeFinset`. -/
@[simp, grind =]
theorem mem_intervalPrimeFreeFinset_iff {x y z : ℝ} {n : ℕ} :
    n ∈ intervalPrimeFreeFinset x y z ↔
      1 ≤ n ∧ (n : ℝ) ≤ x ∧ ∀ p ∈ n.primeFactors, ¬ (y ≤ (p : ℝ) ∧ (p : ℝ) ≤ z) := by
  rw [intervalPrimeFreeFinset_def, Finset.mem_filter, mem_Icc_one_floor_iff, and_assoc]

/-- When $x < 1$, `Nat.intervalPrimeFreeFinset` is empty. -/
@[simp]
theorem intervalPrimeFreeFinset_of_lt_one {x : ℝ} (hx : x < 1) (y z : ℝ) :
    intervalPrimeFreeFinset x y z = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rcases mem_intervalPrimeFreeFinset_iff.mp hn with ⟨hn1, hnx, _⟩
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]

/-- Inclusion of `Nat.intervalPrimeFreeFinset` in `Finset.Icc 1 ⌊x⌋₊`. -/
theorem intervalPrimeFreeFinset_subset_Icc (x y z : ℝ) :
    intervalPrimeFreeFinset x y z ⊆ Finset.Icc 1 ⌊x⌋₊ :=
  Finset.filter_subset _ _

/-- Monotonicity of `Nat.intervalPrimeFreeFinset` in the upper cutoff $x$. -/
theorem intervalPrimeFreeFinset_mono_left {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (y z : ℝ) :
    intervalPrimeFreeFinset x₁ y z ⊆ intervalPrimeFreeFinset x₂ y z := fun _ hn ↦ by
  rcases mem_intervalPrimeFreeFinset_iff.mp hn with ⟨hn1, hnx₁, hpf⟩
  exact mem_intervalPrimeFreeFinset_iff.mpr ⟨hn1, hnx₁.trans hx, hpf⟩

/-- Anti-monotonicity of `Nat.intervalPrimeFreeFinset` with respect to inclusion of the forbidden
real interval $[y, z]$. -/
theorem intervalPrimeFreeFinset_subset_of_Icc_subset (x : ℝ) {y₁ z₁ y₂ z₂ : ℝ}
    (h : Set.Icc y₁ z₁ ⊆ Set.Icc y₂ z₂) :
    intervalPrimeFreeFinset x y₂ z₂ ⊆ intervalPrimeFreeFinset x y₁ z₁ := fun _ hn ↦ by
  rcases mem_intervalPrimeFreeFinset_iff.mp hn with ⟨hn1, hnx, hpf⟩
  exact mem_intervalPrimeFreeFinset_iff.mpr ⟨hn1, hnx, fun p hp hp₁ ↦ hpf p hp (h hp₁)⟩

/-- Finite set of positive integers $n \le \lfloor x \rfloor_+$ having no divisor in the closed real
interval $[y, z]$. -/
noncomputable def intervalDivisorFreeFinset (x y z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ ∀ d ∈ n.divisors, ¬ (y ≤ (d : ℝ) ∧ (d : ℝ) ≤ z)

/-- Definitional unfolding of `Nat.intervalDivisorFreeFinset`. -/
theorem intervalDivisorFreeFinset_def (x y z : ℝ) :
    intervalDivisorFreeFinset x y z =
      (Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
        ∀ d ∈ n.divisors, ¬ (y ≤ (d : ℝ) ∧ (d : ℝ) ≤ z) := rfl

/-- Floor-level membership characterization of `Nat.intervalDivisorFreeFinset`. -/
theorem mem_intervalDivisorFreeFinset_iff_le_floor {x y z : ℝ} {n : ℕ} :
    n ∈ intervalDivisorFreeFinset x y z ↔
      (1 ≤ n ∧ n ≤ ⌊x⌋₊) ∧ ∀ d ∈ n.divisors, ¬ (y ≤ (d : ℝ) ∧ (d : ℝ) ≤ z) := by
  rw [intervalDivisorFreeFinset_def, Finset.mem_filter, Finset.mem_Icc]

/-- Real-threshold membership characterization of `Nat.intervalDivisorFreeFinset`. -/
@[simp, grind =]
theorem mem_intervalDivisorFreeFinset_iff {x y z : ℝ} {n : ℕ} :
    n ∈ intervalDivisorFreeFinset x y z ↔
      1 ≤ n ∧ (n : ℝ) ≤ x ∧ ∀ d ∈ n.divisors, ¬ (y ≤ (d : ℝ) ∧ (d : ℝ) ≤ z) := by
  rw [intervalDivisorFreeFinset_def, Finset.mem_filter, mem_Icc_one_floor_iff, and_assoc]

/-- Divisibility characterization of membership in `Nat.intervalDivisorFreeFinset`. -/
theorem mem_intervalDivisorFreeFinset_iff_forall_dvd {x y z : ℝ} {n : ℕ} :
    n ∈ intervalDivisorFreeFinset x y z ↔
      1 ≤ n ∧ (n : ℝ) ≤ x ∧ ∀ d : ℕ, d ∣ n → ¬ (y ≤ (d : ℝ) ∧ (d : ℝ) ≤ z) := by
  rw [mem_intervalDivisorFreeFinset_iff]
  refine and_congr_right fun hn1 ↦ and_congr_right fun _ ↦
    ⟨fun h d hd ↦ h d (Nat.mem_divisors.mpr ⟨hd, by omega⟩),
      fun h d hd ↦ h d (Nat.dvd_of_mem_divisors hd)⟩

/-- When $x < 1$, `Nat.intervalDivisorFreeFinset` is empty. -/
@[simp]
theorem intervalDivisorFreeFinset_of_lt_one {x : ℝ} (hx : x < 1) (y z : ℝ) :
    intervalDivisorFreeFinset x y z = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rcases mem_intervalDivisorFreeFinset_iff.mp hn with ⟨hn1, hnx, _⟩
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]

/-- Inclusion of `Nat.intervalDivisorFreeFinset` in `Finset.Icc 1 ⌊x⌋₊`. -/
theorem intervalDivisorFreeFinset_subset_Icc (x y z : ℝ) :
    intervalDivisorFreeFinset x y z ⊆ Finset.Icc 1 ⌊x⌋₊ :=
  Finset.filter_subset _ _

/-- Monotonicity of `Nat.intervalDivisorFreeFinset` in the upper cutoff $x$. -/
theorem intervalDivisorFreeFinset_mono_left {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (y z : ℝ) :
    intervalDivisorFreeFinset x₁ y z ⊆ intervalDivisorFreeFinset x₂ y z := fun _ hn ↦ by
  rcases mem_intervalDivisorFreeFinset_iff.mp hn with ⟨hn1, hnx₁, hdiv⟩
  exact mem_intervalDivisorFreeFinset_iff.mpr ⟨hn1, hnx₁.trans hx, hdiv⟩

/-- Anti-monotonicity of `Nat.intervalDivisorFreeFinset` with respect to inclusion of the forbidden
real interval $[y, z]$. -/
theorem intervalDivisorFreeFinset_subset_of_Icc_subset (x : ℝ) {y₁ z₁ y₂ z₂ : ℝ}
    (h : Set.Icc y₁ z₁ ⊆ Set.Icc y₂ z₂) :
    intervalDivisorFreeFinset x y₂ z₂ ⊆ intervalDivisorFreeFinset x y₁ z₁ := fun _ hn ↦ by
  rcases mem_intervalDivisorFreeFinset_iff.mp hn with ⟨hn1, hnx, hdiv⟩
  exact mem_intervalDivisorFreeFinset_iff.mpr ⟨hn1, hnx, fun d hd hd₁ ↦ hdiv d hd (h hd₁)⟩

/-- Endpoint anti-monotonicity of `Nat.intervalDivisorFreeFinset` when $y_2 \le y_1$ and
$z_1 \le z_2$. -/
theorem intervalDivisorFreeFinset_subset_of_le (x : ℝ) {y₁ z₁ y₂ z₂ : ℝ}
    (hy : y₂ ≤ y₁) (hz : z₁ ≤ z₂) :
    intervalDivisorFreeFinset x y₂ z₂ ⊆ intervalDivisorFreeFinset x y₁ z₁ :=
  intervalDivisorFreeFinset_subset_of_Icc_subset x (Set.Icc_subset_Icc hy hz)

/-- Every integer avoiding all divisors in $[y, z]$ avoids all prime factors in $[y, z]$. -/
theorem intervalDivisorFreeFinset_subset_intervalPrimeFreeFinset (x y z : ℝ) :
    intervalDivisorFreeFinset x y z ⊆ intervalPrimeFreeFinset x y z := fun _ hn ↦ by
  rcases mem_intervalDivisorFreeFinset_iff.mp hn with ⟨hn1, hnx, hdiv⟩
  exact mem_intervalPrimeFreeFinset_iff.mpr ⟨hn1, hnx, fun p hp ↦
    hdiv p (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, by omega⟩)⟩

/-- Cardinality comparison `#(intervalDivisorFreeFinset x y z) ≤ #(intervalPrimeFreeFinset x y z)`
for all $x, y, z \in \mathbb{R}$. -/
theorem card_intervalDivisorFreeFinset_le_card_intervalPrimeFreeFinset (x y z : ℝ) :
    (intervalDivisorFreeFinset x y z).card ≤ (intervalPrimeFreeFinset x y z).card :=
  Finset.card_le_card (intervalDivisorFreeFinset_subset_intervalPrimeFreeFinset x y z)

/-! ### Mertens Reciprocal-Product Upper Bound -/

/-- Telescoping bound $\sum_{k=2}^M \bigl(\frac{1}{k - 1} - \frac{1}{k}\bigr) \le 1$ for every
$M \in \mathbb{N}$. -/
private lemma sum_Icc_two_inv_sub_one_sub_inv_le_one (M : ℕ) :
    ∑ k ∈ Finset.Icc 2 M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 := by
  rcases lt_or_ge M 2 with hM | hM
  · rw [Finset.Icc_eq_empty_of_lt hM, Finset.sum_empty]
    exact zero_le_one
  · have htel : ∀ N : ℕ, 2 ≤ N →
        ∑ k ∈ Finset.Icc 2 N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ k _ ih =>
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        push_cast
        ring
    rw [htel M hM]
    linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]

/-- Strict positivity of the finite prime Euler product
$\prod_{p \le \lfloor y \rfloor_+} (1 - 1 / p)$ for every $y \in \mathbb{R}$. -/
theorem prod_primesLE_floor_one_sub_inv_pos (y : ℝ) :
    0 < ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) :=
  Finset.prod_pos fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    linarith [one_div_le_one_div_of_le two_pos hp2]

/-- Elementary Mertens upper bound on shifted prime reciprocals: for every real $y \ge 2$,
$\sum_{p \le \lfloor y \rfloor_+} \frac{1}{p - 1} \le \log(\log y) + 7$. -/
theorem sum_primesLE_floor_inv_sub_one_le {y : ℝ} (hy : 2 ≤ y) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) - 1) ≤ Real.log (Real.log y) + 7 := by
  have hsplit : ∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) - 1) =
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) +
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [one_div]; ring
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Finset.Icc 2 ⌊y⌋₊ := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, (Nat.mem_primesLE.mp hp).1⟩
  have htail : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))).trans
      (sum_Icc_two_inv_sub_one_sub_inv_le_one ⌊y⌋₊)
  linarith [hsplit, Nat.sum_primesLE_floor_inv_le hy, htail]

/-- Elementary Mertens reciprocal-product upper bound: for every real $y \ge 2$,
$\bigl(\prod_{p \le \lfloor y \rfloor_+} (1 - 1 / p)\bigr)^{-1} \le e^7 \log y$. -/
theorem inv_prod_primesLE_floor_one_sub_inv_le {y : ℝ} (hy : 2 ≤ y) :
    (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)))⁻¹ ≤ Real.exp 7 * Real.log y := by
  have hlogy_pos : 0 < Real.log y :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log two_pos hy)
  rw [← Finset.prod_inv_distrib]
  have hfac : ∀ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) :=
    fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      ring
  rw [Finset.prod_congr rfl hfac]
  have hexp : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / ((p : ℝ) - 1)) ≤
      Real.exp (∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p _ ↦ by
      linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    positivity
  calc
    ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / ((p : ℝ) - 1))
      ≤ Real.exp (∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) - 1)) := hexp
    _ ≤ Real.exp (Real.log (Real.log y) + 7) :=
        Real.exp_le_exp.mpr (sum_primesLE_floor_inv_sub_one_le hy)
    _ = Real.exp 7 * Real.log y := by
        rw [Real.exp_add, Real.exp_log hlogy_pos, mul_comm]

/-! ### Explicit Constant and Selberg Sieve Bound on Interval Divisor-Free Integers -/

/-- Explicit absolute constant $c_0 = 7000$ in the Selberg-sieve upper bound for interval prime-free
and interval divisor-free integers. -/
def intervalDivisorFreeConst : ℝ := 7000

/-- Definitional unfolding of `Nat.intervalDivisorFreeConst`. -/
theorem intervalDivisorFreeConst_def : intervalDivisorFreeConst = 7000 := rfl

/-- Strict positivity $0 < c_0$ of `Nat.intervalDivisorFreeConst`. -/
theorem intervalDivisorFreeConst_pos : 0 < intervalDivisorFreeConst := by
  rw [intervalDivisorFreeConst_def]; norm_num

/-- Logarithmic budget bound $5 + 3 \log c_0 \le 50$ for `Nat.intervalDivisorFreeConst`. -/
theorem five_add_three_mul_log_intervalDivisorFreeConst_le_fifty :
    5 + 3 * Real.log intervalDivisorFreeConst ≤ 50 := by
  rw [intervalDivisorFreeConst_def]
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp15 : (7000 : ℝ) ≤ Real.exp 15 := by
    calc
      (7000 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) h2_le_exp 15
      _ = Real.exp ((15 : ℕ) * 1) := (Real.exp_natCast_mul 15 1).symm
      _ = Real.exp 15 := by norm_num
  have hlog : Real.log 7000 ≤ 15 := by
    calc
      Real.log 7000 ≤ Real.log (Real.exp 15) := Real.log_le_log (by norm_num) hexp15
      _ = 15 := Real.log_exp 15
  linarith

/-- Exact multiple count $\#\{n \in [1, M] : d \mid n\} = M / d$ for $d > 0$. -/
private lemma card_filter_dvd_Icc_eq_div {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ((Finset.Icc 1 M).filter (d ∣ ·)).card = M / d := by
  have himg : (Finset.Icc 1 M).filter (d ∣ ·) = (Finset.Icc 1 (M / d)).image (d * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkM⟩, ⟨j, rfl⟩⟩
      have hj1 : 1 ≤ j := by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp at hk1
        · omega
      exact ⟨j, ⟨hj1, (Nat.le_div_iff_mul_le hd).mpr (mul_comm d j ▸ hkM)⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hj1, mul_comm d j ▸ (Nat.le_div_iff_mul_le hd).mp hjM⟩,
        dvd_mul_right d j⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Icc,
    Nat.add_sub_cancel]

/-- Remainder bound $|\lfloor \lfloor x \rfloor_+ / d \rfloor - x / d| \le 1$ for $x \ge 0$ and
$d > 0$. -/
private lemma abs_nat_div_floor_sub_div_le_one {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    |((⌊x⌋₊ / d : ℕ) : ℝ) - 1 / (d : ℝ) * x| ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set q : ℕ := ⌊x⌋₊ / d
  set r : ℕ := ⌊x⌋₊ % d
  have hdiv : d * q + r = ⌊x⌋₊ := Nat.div_add_mod ⌊x⌋₊ d
  have hr : r < d := Nat.mod_lt ⌊x⌋₊ hd
  have hle1 : (d : ℝ) * (q : ℝ) ≤ x := by
    have hnat : d * q ≤ ⌊x⌋₊ := by omega
    exact (show (d : ℝ) * (q : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hnat).trans (Nat.floor_le hx)
  have hle2 : x < (d : ℝ) * (q : ℝ) + (d : ℝ) := by
    have hnat : ⌊x⌋₊ + 1 ≤ d * q + d := by omega
    exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hnat)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← mul_le_mul_iff_right₀ hd_pos]
    calc
      (d : ℝ) * (-1 + 1 / (d : ℝ) * x) = x - (d : ℝ) := by field_simp [hd_pos.ne']; ring
      _ ≤ (d : ℝ) * (q : ℝ) := by linarith
  · rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hd_pos]
    calc
      (d : ℝ) * (q : ℝ) ≤ x := hle1
      _ ≤ x + (d : ℝ) := by linarith
      _ = (d : ℝ) * (1 + 1 / (d : ℝ) * x) := by field_simp [hd_pos.ne']; ring

/-- Auxiliary `BoundingSieve` on `Finset.Icc 1 ⌊x⌋₊` with unit weights, total mass $x$, sifting
modulus $P$, and multiplicative density $\nu(d) = \prod_{p \mid d} (1 / p)$. -/
private noncomputable def mkIntervalSieve (x : ℝ) {P : ℕ} (hP : Squarefree P) : BoundingSieve where
  support := Finset.Icc 1 ⌊x⌋₊
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := x
  nu := ArithmeticFunction.prodPrimeFactors (fun p ↦ 1 / (p : ℝ))
  nu_mult := by arith_mult
  nu_pos_of_prime p hp _ := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    exact _root_.div_pos one_pos (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime p hp _ := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    exact (div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast hp.one_lt)

/-- Remainder bound $|R_d(\mathcal{S})| \le 1$ on divisors $d \mid P$ of `mkIntervalSieve`. -/
private lemma abs_rem_mkIntervalSieve_le_one {x : ℝ} (hx : 0 ≤ x) {P : ℕ} (hP : Squarefree P)
    {d : ℕ} (hdP : d ∣ P) :
    |(mkIntervalSieve x hP).rem d| ≤ 1 := by
  have hd_sq : Squarefree d := hP.squarefree_of_dvd hdP
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
  have hmult : (mkIntervalSieve x hP).multSum d = ((⌊x⌋₊ / d : ℕ) : ℝ) := by
    dsimp [BoundingSieve.multSum, mkIntervalSieve]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_dvd_Icc_eq_div hd_pos ⌊x⌋₊]
  have hnu : (mkIntervalSieve x hP).nu d = 1 / (d : ℝ) := by
    dsimp [mkIntervalSieve]
    rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero, Finset.prod_div_distrib,
      Finset.prod_const_one, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
  rw [BoundingSieve.rem, hmult, hnu]
  exact abs_nat_div_floor_sub_div_le_one hx hd_pos

/-- Evaluation $h_{\mathcal{S}}(d) = \prod_{p \in \mathcal{P}(d)} \frac{1}{p - 1}$ on divisors
$d \mid P$ of `mkIntervalSieve`. -/
private lemma selbergTerms_mkIntervalSieve (x : ℝ) {P : ℕ} (hP : Squarefree P) {d : ℕ}
    (hdP : d ∣ P) :
    (mkIntervalSieve x hP).selbergTerms d = ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
  have hd_sq : Squarefree d := hP.squarefree_of_dvd hdP
  rw [BoundingSieve.selbergTerms_apply]
  have hnu_d : (mkIntervalSieve x hP).nu d = ∏ p ∈ d.primeFactors, (1 / (p : ℝ)) := by
    dsimp [mkIntervalSieve]
    rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero]
  have hnu_p : (∏ p ∈ d.primeFactors, (1 - (mkIntervalSieve x hP).nu p)⁻¹) =
      ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ :=
    Finset.prod_congr rfl fun p hp ↦ by
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      dsimp [mkIntervalSieve]
      rw [ArithmeticFunction.prodPrimeFactors_apply hp_pr.ne_zero, hp_pr.primeFactors,
        Finset.prod_singleton]
  rw [hnu_d, hnu_p, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]

/-- Double remainder sum bound $\sum_{d_1, d_2 \mid P,\, d_i \le m} |R_{\mathrm{lcm}(d_1, d_2)}| \le
m^2$ for `mkIntervalSieve`. -/
private lemma err_double_sum_mkIntervalSieve_le {x : ℝ} (hx : 0 ≤ x) {P : ℕ} (hP : Squarefree P)
    (m : ℕ) :
    (∑ d₁ ∈ P.divisors with d₁ ≤ m,
      ∑ d₂ ∈ P.divisors with d₂ ≤ m, |(mkIntervalSieve x hP).rem (d₁.lcm d₂)|) ≤ (m : ℝ) ^ 2 := by
  let D := P.divisors.filter (· ≤ m)
  have hsub : D ⊆ Finset.Icc 1 m := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hd_div, hdm⟩
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd_div, hdm⟩
  have hcard : (D.card : ℝ) ≤ m := by
    have hnat : D.card ≤ m :=
      (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact_mod_cast hnat
  have hle_one : (∑ d₁ ∈ D, ∑ d₂ ∈ D, |(mkIntervalSieve x hP).rem (d₁.lcm d₂)|) ≤
      ∑ _d₁ ∈ D, ∑ _d₂ ∈ D, (1 : ℝ) :=
    Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦
      abs_rem_mkIntervalSieve_le_one hx hP
        (Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1))
  refine hle_one.trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  nlinarith [show (0 : ℝ) ≤ D.card by positivity]

/-- Lower bound $\bigl(\prod_{p \in S} (1 - 1 / p)\bigr) \log z_1 \le S_{\mathcal{S}}(\lceil z_1
\rceil_+ - 1)$ on the truncated Selberg denominator of `mkIntervalSieve`. -/
private lemma prod_one_sub_inv_mul_log_le_selbergSum_mkIntervalSieve (x : ℝ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {z₁ : ℝ} (hz₁ : 1 < z₁)
    {P : ℕ} (hP : Squarefree P)
    (hP_eq : P = ∏ p ∈ (Finset.Ico 1 ⌈z₁⌉₊).filter (fun p ↦ p.Prime ∧ p ∉ S), p) :
    (∏ p ∈ S, (1 - 1 / (p : ℝ))) * Real.log z₁ ≤
      (mkIntervalSieve x hP).selbergSum (⌈z₁⌉₊ - 1) := by
  let P₀ := (Finset.Ico 1 ⌈z₁⌉₊).filter (fun p ↦ p.Prime ∧ p ∉ S)
  have hE_nn : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
      linarith [one_div_le_one_div_of_le two_pos hp2]
  have hp_dvd_iff : ∀ {p : ℕ}, p.Prime → (p ∣ P ↔ p ∈ P₀) := fun {p} hp ↦ by
    constructor
    · intro hpP
      rw [hP_eq] at hpP
      rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨q, hq, hpq⟩
      have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2.1
      rcases (Nat.dvd_prime hq_pr).mp hpq with rfl | rfl
      · exact absurd hp Nat.not_prime_one
      · exact hq
    · intro hp₀
      rw [hP_eq]
      exact Finset.dvd_prod_of_mem id hp₀
  have hdiv_eq : P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z₁) =
      (Finset.Ico 1 ⌈z₁⌉₊).filter (fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdP, hP0⟩, hdz₁⟩
      have hd_sq : Squarefree d := hP.squarefree_of_dvd hdP
      refine ⟨⟨Nat.pos_of_ne_zero hd_sq.ne_zero, Nat.lt_ceil.mpr hdz₁⟩, hd_sq, fun p hpS hpd ↦ ?_⟩
      have hp₀ : p ∈ P₀ := (hp_dvd_iff (hS p hpS)).mp (hpd.trans hdP)
      exact (Finset.mem_filter.mp hp₀).2.2 hpS
    · rintro ⟨⟨hd1, hdz₁⟩, hd_sq, hdS⟩
      have hdP : d ∣ P := by
        rw [← Nat.prod_primeFactors_of_squarefree hd_sq, hP_eq]
        refine Finset.prod_dvd_prod_of_subset d.primeFactors P₀ id fun p hp ↦ ?_
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨hp_pr.one_le, (Nat.le_of_dvd hd1 hpd).trans_lt hdz₁⟩, hp_pr, fun hpS ↦ hdS p hpS hpd⟩
      exact ⟨⟨hdP, hP.ne_zero⟩, Nat.lt_ceil.mp hdz₁⟩
  rw [← (mkIntervalSieve x hP).selbergStrictSum_eq_selbergSum_ceil_sub_one (zero_lt_one.trans hz₁),
    BoundingSieve.selbergStrictSum_def]
  have hsum_eq : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z₁),
      (mkIntervalSieve x hP).selbergTerms d) =
      ∑ d ∈ (Finset.Ico 1 ⌈z₁⌉₊).filter (fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d),
        ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
    rw [← hdiv_eq]
    exact Finset.sum_congr rfl fun d hd ↦
      selbergTerms_mkIntervalSieve x hP (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
  change _ ≤ ∑ l ∈ P.divisors.filter (fun l : ℕ ↦ (l : ℝ) < z₁),
    (mkIntervalSieve x hP).selbergTerms l
  rw [hsum_eq]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_sum_Ico_inv hz₁.le) hE_nn).trans
    ((Finset.prod_one_sub_inv_mul_sum_Ico_le_sum_Ico_coprime S hS z₁).trans
      (Finset.sum_Ico_coprime_inv_le_sum_squarefree_prod_inv_sub_one S z₁))

/-- Every integer in `Nat.intervalPrimeFreeFinset x y z` is coprime to
$P = \prod_{y < p < z_1} p$ when $0 \le y$ and $z_1 \le z$, bounding its cardinality by the sifted
sum of `mkIntervalSieve`. -/
private lemma card_intervalPrimeFreeFinset_le_siftedSum (x : ℝ) {y z z₁ : ℝ} (hy : 0 ≤ y)
    (hz₁z : z₁ ≤ z) {P : ℕ} (hP : Squarefree P)
    (hP_eq : P = ∏ p ∈ (Finset.Ico 1 ⌈z₁⌉₊).filter
      (fun p ↦ p.Prime ∧ p ∉ Nat.primesLE ⌊y⌋₊), p) :
    ((intervalPrimeFreeFinset x y z).card : ℝ) ≤ (mkIntervalSieve x hP).siftedSum := by
  have hsub : intervalPrimeFreeFinset x y z ⊆ (Finset.Icc 1 ⌊x⌋₊).filter (P.Coprime ·) := by
    intro n hn
    rw [intervalPrimeFreeFinset_def, Finset.mem_filter] at hn
    rcases hn with ⟨hnIcc, hpf⟩
    refine Finset.mem_filter.mpr ⟨hnIcc, ?_⟩
    by_contra hncop
    rcases Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr hncop) with ⟨p, hp, hpg⟩
    have hpP : p ∣ P := hpg.trans (Nat.gcd_dvd_left P n)
    have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_right P n)
    rw [hP_eq] at hpP
    rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨q, hq, hpq⟩
    rcases Finset.mem_filter.mp hq with ⟨hqIco, hq_pr, hq_notS⟩
    have hpq_eq : p = q := ((Nat.dvd_prime hq_pr).mp hpq).resolve_left hp.ne_one
    subst hpq_eq
    have hy_lt_p : y < (p : ℝ) := (Nat.floor_lt hy).mp
      (not_le.mp fun hle ↦ hq_notS (Nat.mem_primesLE.mpr ⟨hle, hp⟩))
    have hp_lt_z₁ : (p : ℝ) < z₁ := Nat.lt_ceil.mp (Finset.mem_Ico.mp hqIco).2
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnIcc).1; omega
    exact hpf p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩) ⟨hy_lt_p.le, hp_lt_z₁.le.trans hz₁z⟩
  have hsift : (mkIntervalSieve x hP).siftedSum =
      (((Finset.Icc 1 ⌊x⌋₊).filter (P.Coprime ·)).card : ℝ) := by
    dsimp [BoundingSieve.siftedSum, mkIntervalSieve]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsift]
  exact_mod_cast Finset.card_le_card hsub

/-- Explicit Selberg-sieve upper bound on integers $n \le \lfloor x \rfloor_+$ having no prime
factor in $[y, z]$: for all real $2 \le y \le z \le x$,
$\#(\mathcal{F}_{\mathrm{pr}}(x; y, z)) \le c_0 x \log y / \log z$. -/
theorem card_intervalPrimeFreeFinset_le {x y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) (hzx : z ≤ x) :
    ((intervalPrimeFreeFinset x y z).card : ℝ) ≤
      intervalDivisorFreeConst * x * Real.log y / Real.log z := by
  have hy_pos : 0 < y := by linarith
  have hz_pos : 0 < z := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogy_ge : Real.log 2 ≤ Real.log y := Real.log_le_log two_pos hy
  have hlogy_pos : 0 < Real.log y := hlog2_pos.trans_le hlogy_ge
  have hlogz_ge : Real.log y ≤ Real.log z := Real.log_le_log hy_pos hyz
  have hlogz_pos : 0 < Real.log z := hlogy_pos.trans_le hlogz_ge
  have hlogx_ge : Real.log z ≤ Real.log x := Real.log_le_log hz_pos hzx
  have hlogx_pos : 0 < Real.log x := hlogz_pos.trans_le hlogx_ge
  by_cases hcase : Real.log z ≤ 4 * Real.log y
  · have hcard_x : ((intervalPrimeFreeFinset x y z).card : ℝ) ≤ x := by
      have hnat : (intervalPrimeFreeFinset x y z).card ≤ ⌊x⌋₊ :=
        (Finset.card_le_card (intervalPrimeFreeFinset_subset_Icc x y z)).trans_eq
          (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact (show ((intervalPrimeFreeFinset x y z).card : ℝ) ≤ (⌊x⌋₊ : ℝ) by
        exact_mod_cast hnat).trans (Nat.floor_le hx_pos.le)
    refine hcard_x.trans ((le_div_iff₀ hlogz_pos).mpr ?_)
    rw [intervalDivisorFreeConst_def]
    nlinarith
  · push Not at hcase
    let w : ℝ := Real.exp (Real.log x / 3)
    have hw_pos : 0 < w := Real.exp_pos _
    have hlog_w : Real.log w = Real.log x / 3 := Real.log_exp _
    let z₁ : ℝ := min z w
    have hz₁_pos : 0 < z₁ := lt_min hz_pos hw_pos
    have hlog_z₁_ge : Real.log z / 3 ≤ Real.log z₁ := by
      dsimp only [z₁]
      rcases min_cases z w with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
      · linarith
      · rw [hlog_w]; linarith
    have hlog_y_lt_z₁ : Real.log y < Real.log z₁ := by linarith
    have hy_lt_z₁ : y < z₁ := (Real.log_lt_log_iff hy_pos hz₁_pos).mp hlog_y_lt_z₁
    have hz₁_gt2 : (2 : ℝ) < z₁ := hy.trans_lt hy_lt_z₁
    have hz₁_gt1 : 1 < z₁ := by linarith
    have hlog_z₁_pos : 0 < Real.log z₁ := hlogy_pos.trans hlog_y_lt_z₁
    have hceil3 : 3 ≤ ⌈z₁⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hz₁_gt2)
    let m : ℕ := ⌈z₁⌉₊ - 1
    have hm1 : 1 ≤ m := by omega
    have hm_lt_z₁ : (m : ℝ) < z₁ := Nat.lt_ceil.mp (by omega)
    let S : Finset ℕ := Nat.primesLE ⌊y⌋₊
    have hS_pr : ∀ p ∈ S, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primesLE hp
    let P₀ : Finset ℕ := (Finset.Ico 1 ⌈z₁⌉₊).filter (fun p ↦ p.Prime ∧ p ∉ S)
    let P : ℕ := ∏ p ∈ P₀, p
    have hP_sq : Squarefree P :=
      Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p₁ hp₁ p₂ hp₂ hne ↦ Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (Finset.mem_filter.mp hp₁).2.1
            (Finset.mem_filter.mp hp₂).2.1).mpr hne))
        fun p hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree
    let s := mkIntervalSieve x hP_sq
    have hsift := (card_intervalPrimeFreeFinset_le_siftedSum x hy_pos.le (min_le_left z w)
      hP_sq rfl).trans (s.siftedSum_le_div_selbergSum_add hm1)
    let E : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
    have hE_pos : 0 < E := prod_primesLE_floor_one_sub_inv_pos y
    have hsel_ge : E * Real.log z₁ ≤ s.selbergSum m :=
      prod_one_sub_inv_mul_log_le_selbergSum_mkIntervalSieve x hS_pr hz₁_gt1 hP_sq rfl
    have hmain_le : x / s.selbergSum m ≤ 3 * Real.exp 7 * x * Real.log y / Real.log z := by
      have h1 : x / s.selbergSum m ≤ x * E⁻¹ / Real.log z₁ := by
        calc
          x / s.selbergSum m ≤ x / (E * Real.log z₁) :=
            div_le_div_of_nonneg_left hx_pos.le (mul_pos hE_pos hlog_z₁_pos) hsel_ge
          _ = x * E⁻¹ / Real.log z₁ := by rw [div_mul_eq_div_div_swap, div_eq_mul_inv]; ring
      have h2 : x * E⁻¹ / Real.log z₁ ≤
          x * (Real.exp 7 * Real.log y) / (Real.log z / 3) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (inv_prod_primesLE_floor_one_sub_inv_le hy) hx_pos.le)
          (by positivity) hlog_z₁_ge
      refine h1.trans (h2.trans_eq ?_)
      field_simp [hlogz_pos.ne']
    have herr_le : (∑ d₁ ∈ P.divisors with d₁ ≤ m, ∑ d₂ ∈ P.divisors with d₂ ≤ m,
        |s.rem (d₁.lcm d₂)|) ≤ 5 * x * Real.log y / Real.log z := by
      have hm_le_w : (m : ℝ) ≤ w := hm_lt_z₁.le.trans (min_le_right z w)
      have hw3 : w ^ (3 : ℕ) = x := by
        calc
          w ^ (3 : ℕ) = Real.exp ((3 : ℕ) * (Real.log x / 3)) :=
            (Real.exp_natCast_mul 3 (Real.log x / 3)).symm
          _ = Real.exp (Real.log x) := by congr 1; push_cast; ring
          _ = x := Real.exp_log hx_pos
      have hlog_lt_w : Real.log x / 3 ≤ w := by
        linarith [Real.add_one_le_exp (Real.log x / 3)]
      have hw2_le : w ^ (2 : ℕ) ≤ 3 * x / Real.log x := by
        rw [le_div_iff₀ hlogx_pos]
        have hmul : (Real.log x / 3) * w ^ (2 : ℕ) ≤ w * w ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hlog_lt_w (sq_nonneg w)
        have hcube : w * w ^ (2 : ℕ) = x := by linear_combination hw3
        linarith
      have h3_le_5logy : (3 : ℝ) ≤ 5 * Real.log y := by linarith
      calc
        (∑ d₁ ∈ P.divisors with d₁ ≤ m, ∑ d₂ ∈ P.divisors with d₂ ≤ m, |s.rem (d₁.lcm d₂)|)
          ≤ (m : ℝ) ^ (2 : ℕ) := err_double_sum_mkIntervalSieve_le hx_pos.le hP_sq m
        _ ≤ w ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_w 2
        _ ≤ 3 * x / Real.log x := hw2_le
        _ ≤ 3 * x / Real.log z :=
            div_le_div_of_nonneg_left (by positivity) hlogz_pos hlogx_ge
        _ ≤ 5 * x * Real.log y / Real.log z := by
            refine div_le_div_of_nonneg_right ?_ hlogz_pos.le
            nlinarith
    have hexp7_le : 3 * Real.exp 7 + 5 ≤ intervalDivisorFreeConst := by
      rw [intervalDivisorFreeConst_def]
      have hexp7 : Real.exp 7 ≤ (3 : ℝ) ^ (7 : ℕ) := by
        calc
          Real.exp 7 = Real.exp ((7 : ℕ) * 1) := by norm_num
          _ = (Real.exp 1) ^ (7 : ℕ) := Real.exp_natCast_mul 7 1
          _ ≤ (3 : ℝ) ^ (7 : ℕ) :=
              pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 7
      norm_num at hexp7 ⊢
      linarith
    have hfac_nn : 0 ≤ x * Real.log y / Real.log z := by positivity
    calc
      ((intervalPrimeFreeFinset x y z).card : ℝ)
        ≤ x / s.selbergSum m +
            ∑ d₁ ∈ P.divisors with d₁ ≤ m, ∑ d₂ ∈ P.divisors with d₂ ≤ m,
              |s.rem (d₁.lcm d₂)| := hsift
      _ ≤ 3 * Real.exp 7 * x * Real.log y / Real.log z +
            5 * x * Real.log y / Real.log z := _root_.add_le_add hmain_le herr_le
      _ = (3 * Real.exp 7 + 5) * (x * Real.log y / Real.log z) := by ring
      _ ≤ intervalDivisorFreeConst * (x * Real.log y / Real.log z) :=
          mul_le_mul_of_nonneg_right hexp7_le hfac_nn
      _ = intervalDivisorFreeConst * x * Real.log y / Real.log z := by ring

/-- Explicit Selberg-sieve upper bound on integers $n \le \lfloor x \rfloor_+$ having no divisor in
$[y, z]$: for all real $2 \le y \le z \le x$,
$\#(\mathcal{F}_{\mathrm{div}}(x; y, z)) \le c_0 x \log y / \log z$. -/
theorem card_intervalDivisorFreeFinset_le {x y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) (hzx : z ≤ x) :
    ((intervalDivisorFreeFinset x y z).card : ℝ) ≤
      intervalDivisorFreeConst * x * Real.log y / Real.log z :=
  (Nat.cast_le.mpr (card_intervalDivisorFreeFinset_le_card_intervalPrimeFreeFinset x y z)).trans
    (card_intervalPrimeFreeFinset_le hy hyz hzx)

/-- Existential Selberg-sieve upper bound for `Nat.intervalPrimeFreeFinset` across all real
$2 \le y \le z \le x$. -/
theorem exists_const_card_intervalPrimeFreeFinset_le :
    ∃ c : ℝ, 0 < c ∧ ∀ {x y z : ℝ}, 2 ≤ y → y ≤ z → z ≤ x →
      ((intervalPrimeFreeFinset x y z).card : ℝ) ≤ c * x * Real.log y / Real.log z :=
  ⟨intervalDivisorFreeConst, intervalDivisorFreeConst_pos,
    fun hy hyz hzx ↦ card_intervalPrimeFreeFinset_le hy hyz hzx⟩

/-- Existential Selberg-sieve upper bound for `Nat.intervalDivisorFreeFinset` across all real
$2 \le y \le z \le x$. -/
theorem exists_const_card_intervalDivisorFreeFinset_le :
    ∃ c : ℝ, 0 < c ∧ ∀ {x y z : ℝ}, 2 ≤ y → y ≤ z → z ≤ x →
      ((intervalDivisorFreeFinset x y z).card : ℝ) ≤ c * x * Real.log y / Real.log z :=
  ⟨intervalDivisorFreeConst, intervalDivisorFreeConst_pos,
    fun hy hyz hzx ↦ card_intervalDivisorFreeFinset_le hy hyz hzx⟩

/-! ### Concrete Benchmarks and Sharpness of the Threshold $y \ge 2$ -/

/-- Concrete evaluation `intervalDivisorFreeFinset 6 2 3 = {1, 5}`: among $1 \le n \le 6$, only
$1$ and $5$ have no divisor in $[2, 3]$. -/
theorem intervalDivisorFreeFinset_six_two_three :
    intervalDivisorFreeFinset 6 2 3 = {1, 5} := by
  have h6 : ⌊(6 : ℝ)⌋₊ = 6 := by norm_num
  have heq : intervalDivisorFreeFinset 6 2 3 =
      (Finset.Icc 1 6).filter (fun n ↦ ∀ d ∈ n.divisors, ¬ (2 ≤ d ∧ d ≤ 3)) := by
    rw [intervalDivisorFreeFinset_def, h6]
    refine Finset.filter_congr fun _ _ ↦ forall₂_congr fun d _ ↦ not_congr ?_
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  rw [heq]
  decide

/-- Concrete cardinality `#(intervalDivisorFreeFinset 6 2 3) = 2`. -/
theorem card_intervalDivisorFreeFinset_six_two_three :
    (intervalDivisorFreeFinset 6 2 3).card = 2 := by
  rw [intervalDivisorFreeFinset_six_two_three]
  decide

/-- Concrete evaluation `intervalPrimeFreeFinset 6 2 3 = {1, 5}`. -/
theorem intervalPrimeFreeFinset_six_two_three :
    intervalPrimeFreeFinset 6 2 3 = {1, 5} := by
  have h6 : ⌊(6 : ℝ)⌋₊ = 6 := by norm_num
  have heq : intervalPrimeFreeFinset 6 2 3 =
      (Finset.Icc 1 6).filter (fun n ↦ ∀ p ∈ n.divisors, p.Prime → ¬ (2 ≤ p ∧ p ≤ 3)) := by
    rw [intervalPrimeFreeFinset_def, h6]
    refine Finset.filter_congr fun n _ ↦ ⟨fun h p hp hpr ⟨h1, h2⟩ ↦
      h p (Nat.mem_primeFactors.mpr ⟨hpr, (Nat.mem_divisors.mp hp).1, (Nat.mem_divisors.mp hp).2⟩)
        ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun h p hp ⟨h1, h2⟩ ↦ h p
        (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, (Nat.mem_primeFactors.mp hp).2.2⟩)
        (Nat.prime_of_mem_primeFactors hp) ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  rw [heq]
  decide

/-- Concrete witness separating `Nat.intervalPrimeFreeFinset` from `Nat.intervalDivisorFreeFinset`:
$4 \in \mathrm{intervalPrimeFreeFinset}\ 6\ 4\ 4$ since $\mathcal{P}(4) = \{2\}$ avoids $[4, 4]$. -/
theorem four_mem_intervalPrimeFreeFinset_six_four_four :
    4 ∈ intervalPrimeFreeFinset 6 4 4 := by
  rw [mem_intervalPrimeFreeFinset_iff]
  refine ⟨by omega, by norm_num, fun p hp ⟨h1, _⟩ ↦ ?_⟩
  have hdiv2 : ∀ q ∈ (4 : ℕ).divisors, q.Prime → q = 2 := by decide
  have hp2 : p = 2 := hdiv2 p
    (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, by omega⟩)
    (Nat.prime_of_mem_primeFactors hp)
  subst hp2
  norm_num at h1

/-- Concrete witness separating `Nat.intervalDivisorFreeFinset` from `Nat.intervalPrimeFreeFinset`:
$4 \notin \mathrm{intervalDivisorFreeFinset}\ 6\ 4\ 4$ since $4 \mid 4$ lies in $[4, 4]$. -/
theorem four_notMem_intervalDivisorFreeFinset_six_four_four :
    4 ∉ intervalDivisorFreeFinset 6 4 4 := by
  rw [mem_intervalDivisorFreeFinset_iff]
  push Not
  intro _ _
  exact ⟨4, by decide, by norm_num, by norm_num⟩

/-- Sharpness of the threshold $y \ge 2$ in `Nat.card_intervalDivisorFreeFinset_le`: no positive
constant $c > 0$ can bound `#(intervalDivisorFreeFinset x y z)` by $c x \log y / \log z$ across all
real $1 < y \le z \le x$, because $\log y \to 0^+$ as $y \to 1^+$ while $1$ always belongs to
`intervalDivisorFreeFinset 2 y 2`. -/
theorem not_exists_const_card_intervalDivisorFreeFinset_le_of_one_lt :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ {x y z : ℝ}, 1 < y → y ≤ z → z ≤ x →
      ((intervalDivisorFreeFinset x y z).card : ℝ) ≤ c * x * Real.log y / Real.log z := by
  rintro ⟨c, hc, hbound⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let y : ℝ := min (3 / 2) (Real.exp (Real.log 2 / (4 * c)))
  have hy_gt1 : 1 < y := lt_min (by norm_num)
    (Real.one_lt_exp_iff.mpr (_root_.div_pos hlog2_pos (by positivity)))
  have hy_le2 : y ≤ 2 := (min_le_left _ _).trans (by norm_num)
  have h1_mem : 1 ∈ intervalDivisorFreeFinset 2 y 2 := by
    rw [mem_intervalDivisorFreeFinset_iff]
    refine ⟨le_rfl, by norm_num, fun d hd ⟨h1, _⟩ ↦ ?_⟩
    rw [Nat.divisors_one, Finset.mem_singleton] at hd
    subst hd
    norm_num at h1
    linarith
  have hcard_ge1 : (1 : ℝ) ≤ ((intervalDivisorFreeFinset 2 y 2).card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, h1_mem⟩
  have hlogy_le : Real.log y ≤ Real.log 2 / (4 * c) := by
    calc
      Real.log y ≤ Real.log (Real.exp (Real.log 2 / (4 * c))) :=
        Real.log_le_log (zero_lt_one.trans hy_gt1) (min_le_right _ _)
      _ = Real.log 2 / (4 * c) := Real.log_exp _
  have hspec := hbound (x := 2) (y := y) (z := 2) hy_gt1 hy_le2 le_rfl
  have hrhs_le : c * 2 * Real.log y / Real.log 2 ≤ 1 / 2 := by
    calc
      c * 2 * Real.log y / Real.log 2
        ≤ c * 2 * (Real.log 2 / (4 * c)) / Real.log 2 := by
          refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
          exact mul_le_mul_of_nonneg_left hlogy_le (by positivity)
      _ = 1 / 2 := by field_simp [hc.ne', hlog2_pos.ne']; ring
  linarith

end Nat
