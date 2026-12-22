/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.PrimesModFour

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modulo-4 Restricted Chebyshev Functions and Discrepancy Bounds

This module defines the modulo-$4$ restricted Chebyshev functions `Chebyshev.psiModFour` and
`Chebyshev.thetaModFour`, bridges them to the $\chi_4$-twisted Chebyshev summatory function
`Chebyshev.psiChi4` from `PaperLib.NumberTheory.Analytic.PrimesModFour`
(`Chebyshev.psiModFour_one_sub_three_eq_psiChi4`), and proves the explicit modulo-$60$ discrepancy
bound `Chebyshev.abs_psiModFour_one_sub_three_le` as well as dyadic half-window strict
monotonicity `Chebyshev.thetaModFour_half_lt_of_ge`.

The explicit Chebyshev bounds (`Chebyshev.psi_ge_of_one_le`, `Chebyshev.psi_le_linear_add_log`) and
the modulo-$4$ Bertrand theorems (`Nat.exists_prime_mod_four_eq_three_lt_two_mul`,
`Nat.exists_prime_mod_four_eq_three_in_half_window`,
`Nat.exists_prime_mod_four_eq_three_in_half_window_iff`,
`Nat.not_exists_prime_mod_four_eq_three_in_half_window_six`,
`Nat.exists_prime_mod_four_eq_one_lt_two_mul`,
`Nat.exists_prime_mod_four_eq_one_in_half_window`,
`Nat.exists_prime_mod_four_eq_one_in_half_window_iff`,
`Nat.not_exists_prime_mod_four_eq_one_in_half_window_twelve`) live in
`PaperLib.NumberTheory.Analytic.PrimesModFour` and are re-exported here under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Chebyshev.psiModFour`: Chebyshev's $\psi$ function restricted to $n \equiv r \pmod 4$.
- `Chebyshev.thetaModFour`: Chebyshev's $\theta$ function restricted to primes $p \equiv r \pmod 4$.

## Main results

- **Modulo-4 Chebyshev API**: `Chebyshev.psiModFour_def`, `Chebyshev.thetaModFour_def`,
  `Chebyshev.psiModFour_mod`, `Chebyshev.thetaModFour_mod`,
  `Chebyshev.psiModFour_eq_zero_of_lt_two`, `Chebyshev.thetaModFour_eq_zero_of_lt_two`,
  `Chebyshev.psiModFour_nonneg`, `Chebyshev.thetaModFour_nonneg`, `Chebyshev.psiModFour_mono`,
  `Chebyshev.thetaModFour_mono`, `Chebyshev.psiModFour_sub_thetaModFour_eq_sum_not_prime`,
  `Chebyshev.thetaModFour_le_psiModFour`, `Chebyshev.psiModFour_sub_thetaModFour_le`,
  `Chebyshev.psiModFour_one_add_three_le`, `Chebyshev.psiModFour_one_add_three_ge`,
  `Chebyshev.exists_prime_mod_four_in_Ioc_of_thetaModFour_lt`.
- **$\chi_4$ bridge and discrepancy bounds**: `Chebyshev.psiModFour_one_sub_three_eq_psiChi4`,
  `Chebyshev.abs_psiModFour_one_sub_three_le`, `Chebyshev.thetaModFour_half_lt_of_ge`.

## References

* P. Erdős, *Über die Primzahlen gewisser arithmetischer Reihen* (1935), Math. Z.
* R. Breusch, *Zur Verallgemeinerung des Bertrandschen Postulates, daß zwischen $x$ und $2x$
  stets Primzahlen liegen* (1932), Math. Z.
* P. L. Chebyshev, *Mémoire sur les nombres premiers* (1852), J. Math. Pures Appl.
* N. Costa Pereira, *Elementary estimates for the Chebyshev function $\psi(x)$ and for the
  Möbius function $M(x)$* (1989), Acta Arith.
* Rob Burns, *Factorials and Legendre's three-square theorem*, arXiv:2101.01567 (2021) (source
  licensed under CC BY 4.0).
## Tags

Bertrand's postulate, Chebyshev functions, primes in arithmetic progressions, analytic number theory
-/

public section

namespace Chebyshev

/-! ### Modulo-4 Chebyshev Functions -/

/-- The Chebyshev $\psi$ function restricted to positive integers $n \le x$ congruent to $r$
modulo $4$. -/
@[expose]
noncomputable def psiModFour (r : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n % 4 = r % 4, ArithmeticFunction.vonMangoldt n

/-- Definitional expansion of `Chebyshev.psiModFour`. -/
theorem psiModFour_def (r : ℕ) (x : ℝ) :
    psiModFour r x =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n % 4 = r % 4, ArithmeticFunction.vonMangoldt n := rfl

/-- The Chebyshev $\theta$ function restricted to primes $p \le x$ congruent to $r$ modulo $4$. -/
@[expose]
noncomputable def thetaModFour (r : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime ∧ p % 4 = r % 4, Real.log p

/-- Definitional expansion of `Chebyshev.thetaModFour`. -/
theorem thetaModFour_def (r : ℕ) (x : ℝ) :
    thetaModFour r x = ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime ∧ p % 4 = r % 4, Real.log p := rfl

@[simp, grind =]
theorem psiModFour_mod (r : ℕ) (x : ℝ) : psiModFour (r % 4) x = psiModFour r x := by
  simp [psiModFour_def]

@[simp, grind =]
theorem thetaModFour_mod (r : ℕ) (x : ℝ) : thetaModFour (r % 4) x = thetaModFour r x := by
  simp [thetaModFour_def]

/-- For $x < 2$, `Chebyshev.psiModFour r x` vanishes since $\Lambda(1) = 0$. -/
@[simp, grind =]
theorem psiModFour_eq_zero_of_lt_two {r : ℕ} {x : ℝ} (hx : x < 2) : psiModFour r x = 0 := by
  rw [psiModFour_def]; refine Finset.sum_eq_zero fun n hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
  have hn2 : n < 2 := by exact_mod_cast lt_of_le_of_lt ((Nat.le_floor_iff' hn.1.1.ne').mp hn.1.2) hx
  obtain rfl : n = 1 := by omega
  exact ArithmeticFunction.vonMangoldt_apply_one

/-- For $x < 2$, `Chebyshev.thetaModFour r x` vanishes since no prime satisfies $p < 2$. -/
@[simp, grind =]
theorem thetaModFour_eq_zero_of_lt_two {r : ℕ} {x : ℝ} (hx : x < 2) : thetaModFour r x = 0 := by
  rw [thetaModFour_def]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hlt : (p : ℝ) < 2 := lt_of_le_of_lt ((Nat.le_floor_iff' hp.1.1.ne').mp hp.1.2) hx
  exact absurd (by exact_mod_cast hp.2.1.two_le : (2 : ℝ) ≤ p) hlt.not_ge

/-- Nonnegativity of `Chebyshev.psiModFour`. -/
theorem psiModFour_nonneg (r : ℕ) (x : ℝ) : 0 ≤ psiModFour r x :=
  Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Nonnegativity of `Chebyshev.thetaModFour`. -/
theorem thetaModFour_nonneg (r : ℕ) (x : ℝ) : 0 ≤ thetaModFour r x :=
  Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p

/-- Monotonicity of `Chebyshev.psiModFour r` on $\mathbb{R}$. -/
@[gcongr]
theorem psiModFour_mono (r : ℕ) : Monotone (psiModFour r) := fun _ _ hxy ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)))
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Monotonicity of `Chebyshev.thetaModFour r` on $\mathbb{R}$. -/
@[gcongr]
theorem thetaModFour_mono (r : ℕ) : Monotone (thetaModFour r) := fun _ _ hxy ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)))
    fun p _ _ ↦ Real.log_natCast_nonneg p

/-- The difference `psiModFour r x - thetaModFour r x` equals the sum of $\Lambda(n)$ over
non-prime positive integers $n \le x$ with $n \equiv r \pmod 4$. -/
theorem psiModFour_sub_thetaModFour_eq_sum_not_prime (r : ℕ) (x : ℝ) :
    psiModFour r x - thetaModFour r x =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬n.Prime ∧ n % 4 = r % 4,
        ArithmeticFunction.vonMangoldt n := by
  rw [psiModFour_def, thetaModFour_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hp : n.Prime <;> by_cases hm : n % 4 = r % 4 <;>
    simp [hp, hm, ArithmeticFunction.vonMangoldt_apply_prime]

/-- `Chebyshev.thetaModFour` is bounded above by `Chebyshev.psiModFour`. -/
theorem thetaModFour_le_psiModFour (r : ℕ) (x : ℝ) : thetaModFour r x ≤ psiModFour r x := by
  rw [← sub_nonneg, psiModFour_sub_thetaModFour_eq_sum_not_prime]
  exact Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- The prime-power excess in any residue class modulo $4$ is bounded above by
`Chebyshev.psi x - Chebyshev.theta x`. -/
theorem psiModFour_sub_thetaModFour_le (r : ℕ) (x : ℝ) :
    psiModFour r x - thetaModFour r x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  rw [psiModFour_sub_thetaModFour_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩

private lemma psiModFour_one_add_three_eq_odd (x : ℝ) : psiModFour 1 x + psiModFour 3 x =
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n % 2 = 1, ArithmeticFunction.vonMangoldt n := by
  rw [psiModFour_def, psiModFour_def, show (1 : ℕ) % 4 = 1 from rfl,
    show (3 : ℕ) % 4 = 3 from rfl, ← Finset.sum_union]
  · congr 1; ext n; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  · rw [Finset.disjoint_filter]; intro _ _ _ _; omega

/-- The sum of the two odd modulo-$4$ Chebyshev $\psi$ functions is at most `Chebyshev.psi x`. -/
theorem psiModFour_one_add_three_le (x : ℝ) :
    psiModFour 1 x + psiModFour 3 x ≤ Chebyshev.psi x := by
  rw [psiModFour_one_add_three_eq_odd, Chebyshev.psi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- For $x \ge 1$, removing powers of $2$ from `Chebyshev.psi x` loses at most $\log x$. -/
theorem psiModFour_one_add_three_ge {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x - Real.log x ≤ psiModFour 1 x + psiModFour 3 x := by
  rw [psiModFour_one_add_three_eq_odd]
  have hsplit : Chebyshev.psi x =
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n % 2 = 1, ArithmeticFunction.vonMangoldt n) +
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬(n % 2 = 1), ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi, Finset.sum_filter_add_sum_filter_not]
  suffices heven :
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬(n % 2 = 1), ArithmeticFunction.vonMangoldt n) ≤ Real.log x by
    linarith
  let L := Nat.log 2 ⌊x⌋₊
  have hsub : ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬(n % 2 = 1))).filter IsPrimePow ⊆
      (Finset.Icc 1 L).image (2 ^ ·) := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_Ioc, isPrimePow_nat_iff] at hn
    obtain ⟨⟨⟨_, hnx⟩, heven⟩, p, k, hp, hk, rfl⟩ := hn
    obtain rfl : p = 2 := (Nat.Prime.dvd_iff_eq hp (by norm_num)).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by omega : 2 ∣ p ^ k))
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le Nat.one_lt_two hnx⟩, rfl⟩
  have himg : ∑ n ∈ (Finset.Icc 1 L).image (2 ^ ·), ArithmeticFunction.vonMangoldt n =
      (L : ℝ) * Real.log 2 := by
    rw [Finset.sum_image fun a _ b _ hab ↦ Nat.pow_right_injective le_rfl hab,
      Finset.sum_congr rfl fun k hk ↦ by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by linarith [Finset.mem_Icc.mp hk]),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]]; simp
  have hfl_ne : ⌊x⌋₊ ≠ 0 := by have := (Nat.one_le_floor_iff x).mpr hx; omega
  have hpow_le : ((2 ^ L : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl_ne)).trans (Nat.floor_le (by linarith))
  calc
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬(n % 2 = 1), ArithmeticFunction.vonMangoldt n)
        ≤ ∑ n ∈ (Finset.Icc 1 L).image (2 ^ ·), ArithmeticFunction.vonMangoldt n := by
          rw [← Finset.sum_filter_of_ne fun _ _ hne ↦
            ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ((2 ^ L : ℕ) : ℝ) := by rw [himg, Nat.cast_pow, Real.log_pow]; norm_num
    _ ≤ Real.log x := Real.log_le_log (by positivity) hpow_le

/-- If `thetaModFour r y < thetaModFour r x` with $y \ge 0$, there exists a prime $p$ with
$p \equiv r \pmod 4$ and $y < p \le x$. -/
theorem exists_prime_mod_four_in_Ioc_of_thetaModFour_lt {r : ℕ} {y x : ℝ} (hy : 0 ≤ y)
    (hlt : thetaModFour r y < thetaModFour r x) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = r % 4 ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hx2 : 2 ≤ x := le_of_not_gt fun hx2 ↦ by
    rw [thetaModFour_eq_zero_of_lt_two hx2] at hlt; exact hlt.not_ge (thetaModFour_nonneg r y)
  by_contra! hno; refine hlt.not_ge ?_
  rw [thetaModFour_def, thetaModFour_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ Real.log_natCast_nonneg p
  intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hp.1.2
  exact ⟨⟨hp.1.1, (Nat.le_floor_iff hy).mpr
    (le_of_not_gt fun hy_lt ↦ (hno p hp.2.1 hp.2.2 hy_lt).not_ge hpx)⟩, hp.2⟩

/-! ### Hyperbolic Divisor Sums and Periodic Monotonic Pairing -/

private lemma sum_mul_log_eq_sum_div (g : ℕ → ℝ) (hg : ∀ a b, g (a * b) = g a * g b) (y : ℝ) :
    ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, g k * Real.log (k : ℝ) =
      ∑ m ∈ Finset.Ioc 0 ⌊y⌋₊,
        g m * ∑ d ∈ Finset.Ioc 0 ⌊y / (m : ℝ)⌋₊, g d * ArithmeticFunction.vonMangoldt d := by
  set N := ⌊y⌋₊
  simp_rw [Nat.floor_div_natCast]
  have hlhs : (∑ k ∈ Finset.Ioc 0 N, g k * Real.log (k : ℝ)) =
      ∑ p ∈ (Finset.Ioc 0 N).sigma Nat.divisors, g p.1 * ArithmeticFunction.vonMangoldt p.2 := by
    simp_rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]; rw [Finset.sum_sigma']
  have hrhs : (∑ m ∈ Finset.Ioc 0 N,
        g m * ∑ d ∈ Finset.Ioc 0 (N / m), g d * ArithmeticFunction.vonMangoldt d) =
      ∑ q ∈ (Finset.Ioc 0 N).sigma (fun m ↦ Finset.Ioc 0 (N / m)),
        g q.1 * (g q.2 * ArithmeticFunction.vonMangoldt q.2) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 / p.2, p.2⟩) (fun q ↦ ⟨q.1 * q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hk_pos, hk_le⟩, hd_dvd, _⟩ := hp
    have hmul : k / d * d = k := Nat.div_mul_cancel hd_dvd
    have hq_pos : 0 < k / d := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul; omega
    exact ⟨⟨hq_pos, (Nat.div_le_self k d).trans hk_le⟩, Nat.pos_of_dvd_of_pos hd_dvd hk_pos,
      (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm, hmul]; exact hk_le)⟩
  · rintro ⟨m, d⟩ hq; simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hq ⊢
    obtain ⟨⟨hm_pos, _⟩, hd_pos, hd_le⟩ := hq; have hmd_pos := Nat.mul_pos hm_pos hd_pos
    exact ⟨⟨hmd_pos, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm_pos).mp hd_le⟩,
      dvd_mul_left d m, hmd_pos.ne'⟩
  · rintro ⟨k, d⟩ hp; simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only; congr 1; exact Nat.div_mul_cancel hp.2.1
  · rintro ⟨m, d⟩ hq; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hq
    dsimp only; congr 1; exact Nat.mul_div_cancel m hq.2.1
  · rintro ⟨k, d⟩ hp; simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only; conv_lhs => rw [← Nat.div_mul_cancel hp.2.1]
    rw [hg, mul_assoc]

private lemma sum_Ioc_floor_div_eq_filter_dvd {d : ℕ} (hd : 0 < d) (w : ℕ → ℝ) (F : ℝ → ℝ) (x : ℝ) :
    ∑ k ∈ Finset.Ioc 0 ⌊x / (d : ℝ)⌋₊, w (d * k) * F ((x / (d : ℝ)) / (k : ℝ)) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with d ∣ m, w m * F (x / (m : ℝ)) := by
  refine Finset.sum_nbij' (d * ·) (· / d) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ioc, Finset.mem_filter] at hk ⊢
    rw [Nat.floor_div_natCast] at hk
    exact ⟨⟨Nat.mul_pos hd hk.1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hk.2⟩,
      dvd_mul_right d k⟩
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    obtain ⟨⟨hm_pos, hm_le⟩, hdvd⟩ := hm; have hm_eq := Nat.mul_div_cancel' hdvd
    have hq_pos : 0 < m / d := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hm_eq; omega
    rw [Nat.floor_div_natCast]; exact ⟨hq_pos, Nat.div_le_div_right hm_le⟩
  · exact fun k _ ↦ Nat.mul_div_cancel_left k hd
  · exact fun m hm ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
  · exact fun _ _ ↦ by rw [div_div, ← Nat.cast_mul]

private def pairFinset : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (u, v) :: tl => insert u (insert v (pairFinset tl))

private def validPairs (w : ℕ → ℤ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (u, v) :: tl => decide (u ≠ v) && decide (u ∉ pairFinset tl) && decide (v ∉ pairFinset tl) &&
      decide (1 ≤ u) && decide (u ≤ v) && decide (w u = 1) && decide (w v = -1) && validPairs w tl

private lemma sum_pairFinset_nonneg {w : ℕ → ℤ} {L : List (ℕ × ℕ)} (hvalid : validPairs w L)
    {F : ℕ → ℝ} (hF : ∀ {u v : ℕ}, 1 ≤ u → u ≤ v → F v ≤ F u) (shift : ℕ) :
    0 ≤ ∑ r ∈ pairFinset L, (w r : ℝ) * F (shift + r) := by
  induction L with
  | nil => simp [pairFinset]
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩; simp only [validPairs, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨⟨⟨⟨⟨⟨huv, hu_mem⟩, hv_mem⟩, hu1⟩, huv_le⟩, hwu⟩, hwv⟩, htl⟩ := hvalid
    rw [pairFinset, Finset.sum_insert (by simp [huv, hu_mem]), Finset.sum_insert hv_mem, hwu, hwv]
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    linarith [hF (by omega : 1 ≤ shift + u) (by omega : shift + u ≤ shift + v), ih htl]

private lemma sum_periodic_ge_of_pairs {P a : ℕ} (w : ℕ → ℤ) (hw : ∀ k r, w (P * k + r) = w r)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hf0 : ∀ t < 1, f t = 0) (x : ℝ) {M : ℕ}
    (hN : ⌊x⌋₊ ≤ P * M + a) (L : List (ℕ × ℕ))
    (hset : (Finset.Ioc a (a + P)).filter (fun r ↦ w r ≠ 0) = pairFinset L)
    (hvalid : validPairs w L) :
    (∑ r ∈ (Finset.Ioc 0 a).filter (fun r ↦ w r ≠ 0), (w r : ℝ) * f (x / (r : ℝ))) ≤
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w m : ℝ) * f (x / (m : ℝ)) := by
  let F : ℕ → ℝ := fun m ↦ f (x / (m : ℝ))
  have hF : ∀ {u v : ℕ}, 1 ≤ u → u ≤ v → F v ≤ F u := fun {u v} hu huv ↦ by
    dsimp only [F]
    rcases le_or_gt x 0 with hx | hx
    · rw [hf0 _ (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg v))
          zero_lt_one),
        hf0 _ (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg u)) zero_lt_one)]
    · exact hf_mono (div_le_div_of_nonneg_left hx.le (by exact_mod_cast hu) (by exact_mod_cast huv))
  have hind : ∀ K : ℕ, (∑ m ∈ Finset.Ioc 0 a, (w m : ℝ) * F m) ≤
      ∑ m ∈ Finset.Ioc 0 (P * K + a), (w m : ℝ) * F m := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      have hPK : P * (K + 1) + a = P * K + a + P := by ring
      have hunion : Finset.Ioc 0 (P * K + a + P) =
          Finset.Ioc 0 (P * K + a) ∪ Finset.Ioc (P * K + a) (P * K + a + P) :=
        (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (P * K + a)) (by omega)).symm
      rw [hPK, hunion, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
      have hstep : (∑ m ∈ Finset.Ioc (P * K + a) (P * K + a + P), (w m : ℝ) * F m) =
          ∑ r ∈ (Finset.Ioc a (a + P)).filter (fun r ↦ w r ≠ 0), (w r : ℝ) * F (P * K + r) := by
        rw [← Finset.sum_filter_of_ne (s := Finset.Ioc (P * K + a) (P * K + a + P))
          (p := fun m ↦ w m ≠ 0) (fun _ _ hne hc ↦ hne (by rw [hc, Int.cast_zero, zero_mul]))]
        refine Finset.sum_nbij' (· - P * K) (P * K + ·) ?_ ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
          exact ⟨⟨by omega, by omega⟩, by
            rw [← hw K (m - P * K), show P * K + (m - P * K) = m by omega]; exact hm.2⟩
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢
          exact ⟨⟨by omega, by omega⟩, by rw [hw]; exact hr.2⟩
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm; omega
        · intro _ _; omega
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
          rw [← hw K (m - P * K), show P * K + (m - P * K) = m by omega]
      rw [hstep, hset]; linarith [sum_pairFinset_nonneg hvalid hF (P * K)]
  have hext : (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w m : ℝ) * F m) =
      ∑ m ∈ Finset.Ioc 0 (P * M + a), (w m : ℝ) * F m := by
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hN) fun m hm hnot ↦ ?_
    simp only [Finset.mem_Ioc] at hm hnot
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.1
    have hxm : x < (m : ℝ) := if hx : x < 0 then hx.trans hm_pos else Nat.lt_of_floor_lt (by omega)
    dsimp only [F]; rw [hf0 _ ((div_lt_one hm_pos).mpr hxm), mul_zero]
  have hinit : (∑ r ∈ (Finset.Ioc 0 a).filter (fun r ↦ w r ≠ 0), (w r : ℝ) * F r) =
      ∑ m ∈ Finset.Ioc 0 a, (w m : ℝ) * F m :=
    Finset.sum_filter_of_ne fun _ _ hne hc ↦ hne (by rw [hc, Int.cast_zero, zero_mul])
  dsimp only [F] at hext hinit hind; rw [hinit, hext]; exact hind M

/-! ### Bridge to `Chebyshev.psiChi4` and Modulo-60 Discrepancy Bound -/

/-- `Chebyshev.psiModFour 1 x - Chebyshev.psiModFour 3 x` equals the `χ₄`-twisted Chebyshev
sum `Chebyshev.psiChi4 x`. -/
theorem psiModFour_one_sub_three_eq_psiChi4 (x : ℝ) :
    psiModFour 1 x - psiModFour 3 x = psiChi4 x := by
  rw [psiModFour_def, psiModFour_def, psiChi4_apply, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib,
    show Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ by ext n; simp; omega]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (1 : ℕ) % 4 = 1 from rfl, show (3 : ℕ) % 4 = 3 from rfl,
    ZMod.χ₄_nat_eq_if_mod_four]
  by_cases hn2 : n % 2 = 0
  · simp [hn2, show n % 4 ≠ 1 by omega, show n % 4 ≠ 3 by omega]
  · by_cases hn1 : n % 4 = 1
    · simp [hn2, hn1]
    · have hn3 : n % 4 = 3 := by omega
      simp [hn2, hn3]

private lemma chi4_mul (a b : ℕ) :
    (ZMod.χ₄ (a * b : ℕ) : ℝ) = (ZMod.χ₄ a : ℝ) * (ZMod.χ₄ b : ℝ) := by
  have hm : ZMod.χ₄ ((a : ZMod 4) * (b : ZMod 4)) = ZMod.χ₄ a * ZMod.χ₄ b := map_mul ZMod.χ₄ _ _
  push_cast [← Int.cast_mul]; simpa [Nat.cast_mul] using congrArg (Int.cast (R := ℝ)) hm

private lemma chi4_periodic_four (k r : ℕ) : ZMod.χ₄ (4 * k + r : ℕ) = ZMod.χ₄ r := by
  rw [ZMod.χ₄_nat_mod_four, show (4 * k + r) % 4 = r % 4 by omega, ← ZMod.χ₄_nat_mod_four]

private noncomputable def logTwistS (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ZMod.χ₄ n : ℝ) * Real.log (n : ℝ)

private lemma logTwistS_eq_sum_psiChi4 (x : ℝ) :
    logTwistS x = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (ZMod.χ₄ m : ℝ) * psiChi4 (x / (m : ℝ)) := by
  rw [logTwistS, sum_mul_log_eq_sum_div (fun n ↦ (ZMod.χ₄ n : ℝ)) chi4_mul x]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [psiChi4_apply, show Finset.Icc 1 ⌊x / (m : ℝ)⌋₊ = Finset.Ioc 0 ⌊x / (m : ℝ)⌋₊ by
    ext n; simp; omega]
  exact congrArg _ (Finset.sum_congr rfl fun d _ ↦ by rw [mul_comm])

private lemma log_nat_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
  Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)

private lemma abs_sum_Ioc_chi4_log_le (N : ℕ) :
    |∑ n ∈ Finset.Ioc 0 N, (ZMod.χ₄ n : ℝ) * Real.log (n : ℝ)| ≤ Real.log (N : ℝ) := by
  let s : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ioc 0 m, (ZMod.χ₄ n : ℝ) * Real.log (n : ℝ)
  have hs_succ : ∀ m : ℕ,
      s (m + 1) = s m + (ZMod.χ₄ (m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := fun m ↦ by
    simpa [s] using
      Finset.sum_Ioc_succ_top (Nat.zero_le m) (fun n : ℕ ↦ (ZMod.χ₄ n : ℝ) * Real.log (n : ℝ))
  have hc : ∀ n : ℕ,
      (ZMod.χ₄ n : ℝ) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := fun n ↦ by
    rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num
  have hr1 : ∀ q, s (4 * q + 1) = s (4 * q) + Real.log ((4 * q + 1 : ℕ) : ℝ) := fun q ↦ by
    rw [hs_succ, hc]; split_ifs <;> first | omega | (push_cast; ring)
  have hr2 : ∀ q, s (4 * q + 2) = s (4 * q + 1) := fun q ↦ by
    rw [show 4 * q + 2 = (4 * q + 1) + 1 by omega, hs_succ,
      show (4 * q + 1) + 1 = 4 * q + 2 by omega, hc]
    split_ifs <;> first | omega | simp
  have hr3 : ∀ q, s (4 * q + 3) = s (4 * q + 1) - Real.log ((4 * q + 3 : ℕ) : ℝ) := fun q ↦ by
    rw [show 4 * q + 3 = (4 * q + 2) + 1 by omega, hs_succ, hr2,
      show (4 * q + 2) + 1 = 4 * q + 3 by omega, hc]
    split_ifs <;> first | omega | (push_cast; ring)
  have hr4 : ∀ q, s (4 * (q + 1)) = s (4 * q + 3) := fun q ↦ by
    rw [show 4 * (q + 1) = (4 * q + 3) + 1 by omega, hs_succ,
      show (4 * q + 3) + 1 = 4 * q + 4 by omega, hc]
    split_ifs <;> first | omega | simp
  have hs4_np : ∀ q, s (4 * q) ≤ 0 := fun q ↦ by
    induction q with
    | zero => simp [s]
    | succ q ih =>
      linarith [hr4 q, hr3 q, hr1 q, log_nat_le (by omega) (by omega : 4 * q + 1 ≤ 4 * q + 3)]
  have hs41_nn : ∀ q, 0 ≤ s (4 * q + 1) := fun q ↦ by
    induction q with
    | zero => simp [s, show Finset.Ioc 0 1 = {1} by decide]
    | succ q ih =>
      linarith [hr1 (q + 1), hr4 q, hr3 q,
        log_nat_le (by omega) (by omega : 4 * q + 3 ≤ 4 * (q + 1) + 1)]
  change |s N| ≤ Real.log (N : ℝ)
  let q := N / 4; have hdiv : N = 4 * q + N % 4 := (Nat.div_add_mod N 4).symm
  rcases (by omega : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3) with hr | hr | hr | hr
  · rw [hr, add_zero] at hdiv; rw [hdiv]
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp [s, hq0]
    · rw [show q = (q - 1) + 1 by omega]
      have hlog0 := log_nat_le (by omega) (by omega : 4 * (q - 1) + 3 ≤ 4 * (q - 1 + 1))
      exact abs_le.mpr ⟨by linarith [hr4 (q - 1), hr3 (q - 1), hs41_nn (q - 1)],
        by linarith [hs4_np (q - 1 + 1), Real.log_natCast_nonneg (4 * (q - 1 + 1))]⟩
  · rw [hr] at hdiv; rw [hdiv]
    exact abs_le.mpr ⟨by linarith [hs41_nn q, Real.log_natCast_nonneg (4 * q + 1)],
      by linarith [hr1 q, hs4_np q]⟩
  · rw [hr] at hdiv; rw [hdiv]
    have hlog2 := log_nat_le (by omega) (by omega : 4 * q + 1 ≤ 4 * q + 2)
    exact abs_le.mpr ⟨by linarith [hr2 q, hs41_nn q, Real.log_natCast_nonneg (4 * q + 2)],
      by linarith [hr2 q, hr1 q, hs4_np q]⟩
  · rw [hr] at hdiv; rw [hdiv]
    exact abs_le.mpr ⟨by linarith [hr3 q, hs41_nn q],
      by linarith [hr4 q, hs4_np (q + 1), Real.log_natCast_nonneg (4 * q + 3)]⟩

private noncomputable def logTwistU (x : ℝ) : ℝ :=
  logTwistS x + logTwistS (x / 3) - logTwistS (x / 5) - logTwistS (x / 15)

private lemma abs_logTwistU_le {x : ℝ} (hx : 1 ≤ x) : |logTwistU x| ≤ 4 * Real.log x := by
  have hS : ∀ y : ℝ, y ≤ x → |logTwistS y| ≤ Real.log x := fun y hyx ↦ by
    rcases lt_or_ge y 1 with hy1 | hy1
    · rw [logTwistS, Nat.floor_eq_zero.mpr hy1]; simpa using Real.log_nonneg hx
    · exact (abs_sum_Ioc_chi4_log_le ⌊y⌋₊).trans
        (Real.log_le_log (by exact_mod_cast (Nat.one_le_floor_iff y).mpr hy1)
          ((Nat.floor_le (by linarith)).trans hyx))
  dsimp only [logTwistU]
  linarith [hS x le_rfl, hS (x / 3) (by linarith), hS (x / 5) (by linarith),
    hS (x / 15) (by linarith), abs_add_le (logTwistS x) (logTwistS (x / 3)),
    abs_sub (logTwistS x + logTwistS (x / 3)) (logTwistS (x / 5)),
    abs_sub (logTwistS x + logTwistS (x / 3) - logTwistS (x / 5)) (logTwistS (x / 15))]

private def coprimeChi4 (m : ℕ) : ℤ :=
  if m.Coprime 30 then if m % 2 = 0 then 0 else if m % 4 = 1 then 1 else -1 else 0

private lemma coprimeChi4_eq (m : ℕ) :
    coprimeChi4 m = if m.Coprime 30 then ZMod.χ₄ m else 0 := by
  simp only [coprimeChi4, ZMod.χ₄_nat_eq_if_mod_four]

private lemma coprimeChi4_periodic (k r : ℕ) : coprimeChi4 (60 * k + r) = coprimeChi4 r := by
  have hcop : (60 * k + r).Coprime 30 ↔ r.Coprime 30 := by
    rw [show 60 * k + r = r + (2 * k) * 30 by ring]
    exact Nat.coprime_add_mul_right_left r 30 (2 * k)
  rw [coprimeChi4_eq, coprimeChi4_eq]; simp only [hcop]
  rw [show 60 * k + r = 4 * (15 * k) + r by ring, chi4_periodic_four]

private def sieveChi4 (m : ℕ) : ℤ :=
  (1 - (if 3 ∣ m then 1 else 0) - (if 5 ∣ m then 1 else 0) + (if 15 ∣ m then 1 else 0)) *
    ZMod.χ₄ m

private lemma sieveChi4_eq_coprimeChi4 (m : ℕ) : sieveChi4 m = coprimeChi4 m := by
  have hs_per : ∀ k r, sieveChi4 (60 * k + r) = sieveChi4 r := fun k r ↦ by
    rw [sieveChi4, sieveChi4]
    simp only [show (3 ∣ 60 * k + r) ↔ 3 ∣ r by omega,
      show (5 ∣ 60 * k + r) ↔ 5 ∣ r by omega, show (15 ∣ 60 * k + r) ↔ 15 ∣ r by omega]
    rw [show 60 * k + r = 4 * (15 * k) + r by ring, chi4_periodic_four]
  have hlt : ∀ r < 60, sieveChi4 r = coprimeChi4 r := by
    intro r hr
    simp only [sieveChi4, coprimeChi4, ZMod.χ₄_nat_eq_if_mod_four]
    revert r hr; decide
  rw [← Nat.div_add_mod m 60, hs_per, coprimeChi4_periodic, hlt _ (Nat.mod_lt m (by decide))]

private noncomputable def coprimeSum (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (coprimeChi4 m : ℝ) * f (x / (m : ℝ))

private lemma logTwistU_eq_coprimeSum_sub (x : ℝ) :
    logTwistU x = coprimeSum (psiModFour 1) x - coprimeSum (psiModFour 3) x := by
  have hSd : ∀ {d : ℕ}, 0 < d → (ZMod.χ₄ d : ℝ) * logTwistS (x / (d : ℝ)) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with d ∣ m, (ZMod.χ₄ m : ℝ) * psiChi4 (x / (m : ℝ)) :=
    fun {d} hd ↦ by
      rw [logTwistS_eq_sum_psiChi4, Finset.mul_sum,
        Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← chi4_mul]]
      exact sum_Ioc_floor_div_eq_filter_dvd hd (fun m ↦ (ZMod.χ₄ m : ℝ)) psiChi4 x
  have h3 : -logTwistS (x / 3) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with 3 ∣ m, (ZMod.χ₄ m : ℝ) * psiChi4 (x / (m : ℝ)) := by
    simpa [show ZMod.χ₄ (3 : ℕ) = -1 by rw [ZMod.χ₄_nat_eq_if_mod_four]; decide] using
      hSd (d := 3) (by decide)
  have h5 : logTwistS (x / 5) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with 5 ∣ m, (ZMod.χ₄ m : ℝ) * psiChi4 (x / (m : ℝ)) := by
    simpa [show ZMod.χ₄ (5 : ℕ) = 1 by rw [ZMod.χ₄_nat_eq_if_mod_four]; decide] using
      hSd (d := 5) (by decide)
  have h15 : -logTwistS (x / 15) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with 15 ∣ m, (ZMod.χ₄ m : ℝ) * psiChi4 (x / (m : ℝ)) := by
    simpa [show ZMod.χ₄ (15 : ℕ) = -1 by rw [ZMod.χ₄_nat_eq_if_mod_four]; decide] using
      hSd (d := 15) (by decide)
  rw [show logTwistU x =
      logTwistS x - (-logTwistS (x / 3)) - logTwistS (x / 5) + (-logTwistS (x / 15)) by
    dsimp only [logTwistU]; ring, logTwistS_eq_sum_psiChi4 x, h3, h5, h15,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  dsimp only [coprimeSum]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← sieveChi4_eq_coprimeChi4, ← psiModFour_one_sub_three_eq_psiChi4]
  simp only [sieveChi4, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_ite,
    Int.cast_zero]; split_ifs <;> ring

private lemma coprimeSum_le {f : ℝ → ℝ} (hf_mono : Monotone f) (hf0 : ∀ t < 1, f t = 0)
    (x : ℝ) : coprimeSum f x ≤ f x := by
  have h := sum_periodic_ge_of_pairs (P := 60) (a := 1) (fun m ↦ -coprimeChi4 m)
    (fun k r ↦ by simp [coprimeChi4_periodic]) hf_mono hf0 x (M := ⌊x⌋₊ + 1) (by omega)
    [(7, 13), (11, 17), (19, 29), (23, 37), (31, 41), (43, 49), (47, 53), (59, 61)]
    (by decide) (by decide)
  rw [show (Finset.Ioc 0 1).filter (fun r ↦ -coprimeChi4 r ≠ 0) = {1} by decide] at h
  simp only [Finset.sum_singleton, show coprimeChi4 1 = 1 by decide, Int.cast_neg, Int.cast_one,
    neg_mul, Finset.sum_neg_distrib, Nat.cast_one, div_one] at h
  dsimp only [coprimeSum]; linarith

private lemma coprimeSum_ge {f : ℝ → ℝ} (hf_mono : Monotone f) (hf0 : ∀ t < 1, f t = 0)
    (x : ℝ) : f x - f (x / 7) - f (x / 11) ≤ coprimeSum f x := by
  have h := sum_periodic_ge_of_pairs (P := 60) (a := 11) coprimeChi4 coprimeChi4_periodic
    hf_mono hf0 x (M := ⌊x⌋₊ + 1) (by omega)
    [(13, 19), (17, 23), (29, 31), (37, 43), (41, 47), (49, 59), (53, 67), (61, 71)]
    (by decide) (by decide)
  rw [show (Finset.Ioc 0 11).filter (fun r ↦ coprimeChi4 r ≠ 0) = {1, 7, 11} by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    or_self, Finset.sum_insert, Finset.sum_singleton, show coprimeChi4 1 = 1 by decide,
    show coprimeChi4 7 = -1 by decide, show coprimeChi4 11 = -1 by decide, Int.cast_one,
    Int.cast_neg, one_mul, neg_one_mul, Nat.cast_one, div_one, Nat.cast_ofNat] at h
  dsimp only [coprimeSum]; linarith

/-- Explicit modulo-$4$ Chebyshev discrepancy bound: for all $y \ge 1$,
`|psiModFour 1 y - psiModFour 3 y| ≤ Chebyshev.psi (y / 7) + Chebyshev.psi (y / 11) + 4 * log y`. -/
theorem abs_psiModFour_one_sub_three_le {y : ℝ} (hy : 1 ≤ y) :
    |psiModFour 1 y - psiModFour 3 y| ≤
      Chebyshev.psi (y / 7) + Chebyshev.psi (y / 11) + 4 * Real.log y := by
  have hz : ∀ r, ∀ t < 1, psiModFour r t = 0 := fun _ _ ht ↦
    psiModFour_eq_zero_of_lt_two (by linarith)
  have h1_le := coprimeSum_le (psiModFour_mono 1) (hz 1) y
  have h1_ge := coprimeSum_ge (psiModFour_mono 1) (hz 1) y
  have h3_le := coprimeSum_le (psiModFour_mono 3) (hz 3) y
  have h3_ge := coprimeSum_ge (psiModFour_mono 3) (hz 3) y
  obtain ⟨hU_lo, hU_hi⟩ := abs_le.mp (abs_logTwistU_le hy)
  have hU_eq := logTwistU_eq_coprimeSum_sub y
  exact abs_le.mpr
    ⟨by linarith [psiModFour_one_add_three_le (y / 7), psiModFour_nonneg 1 (y / 7),
        psiModFour_one_add_three_le (y / 11), psiModFour_nonneg 1 (y / 11)],
      by linarith [psiModFour_one_add_three_le (y / 7), psiModFour_nonneg 3 (y / 7),
        psiModFour_one_add_three_le (y / 11), psiModFour_nonneg 3 (y / 11)]⟩

/-- For every real $x \ge 16384$ and every odd residue class $r$ modulo $4$, the modulo-$4$
Chebyshev function strictly increases across the dyadic half-window $(x / 2, x]$. -/
theorem thetaModFour_half_lt_of_ge {r : ℕ} {x : ℝ} (hx : (16384 : ℝ) ≤ x)
    (hr : r % 4 = 1 ∨ r % 4 = 3) : thetaModFour r (x / 2) < thetaModFour r x := by
  obtain ⟨p, hgt, hle, hp, hmod⟩ :
      ∃ p : ℕ, x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p.Prime ∧ p % 4 = r % 4 := by
    rcases hr with h1 | h3
    · obtain ⟨p, hgt, hle, hp, hm⟩ :=
        Real.exists_prime_mod_four_eq_one_in_double (by linarith : 7 ≤ x / 2)
      exact ⟨p, hgt, by linarith, hp, hm.trans h1.symm⟩
    · obtain ⟨p, hgt, hle, hp, hm⟩ :=
        Real.exists_prime_mod_four_eq_three_in_double (by linarith : 7 ≤ x / 2)
      exact ⟨p, hgt, by linarith, hp, hm.trans h3.symm⟩
  rw [thetaModFour_def, thetaModFour_def]
  refine Finset.sum_lt_sum_of_subset
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))))
    ?_ ?_ (Real.log_pos (by exact_mod_cast hp.one_lt))
    fun q _ _ ↦ Real.log_natCast_nonneg q
  · simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hp.pos, Nat.le_floor hle⟩, hp, hmod⟩
  · simp only [Finset.mem_filter, Finset.mem_Ioc, not_and]
    intro hmem _
    have hpf : (p : ℝ) ≤ x / 2 := (Nat.cast_le.mpr hmem.2).trans (Nat.floor_le (by linarith))
    linarith

end Chebyshev
