/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.Padics.Exp.Disc
public import TauCeti.NumberTheory.Padics.Factorial
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# $p$-adic Binomial Power Series and Cassels' Interpolation Lemma

For a prime $p$ and $a \in \mathbb{Q}_p$ lying in the $p$-adic exponential-logarithm convergence
disc ($|a|_p \le p^{-1}$ for odd $p$ and $|a|_2 \le 4^{-1}$ for $p = 2$), the $p$-adic logarithm
$L(a) = \sum_{n=1}^{\infty} (-1)^{n-1} a^n / n$ satisfies $|L(a)|_p = |a|_p$, and the formal
exponential series
$$
  f_a(X) = \sum_{k=0}^{\infty} \frac{L(a)^k}{k!}\,X^k \in \mathbb{Q}_p\llbracket X \rrbracket
$$
is restricted at radius $1$ (`PowerSeries.IsRestricted 1`), satisfies the additive functional
equation $f_a(s + t) = f_a(s) f_a(t)$ on the closed unit disc $|s|_p, |t|_p \le 1$, and
interpolates the integer powers $(1 + a)^s$ for all $s \in \mathbb{Z}$ (Cassels, *Local Fields*,
Chapter 4, Lemma 5.2).

Because $f_a$ is packaged directly as a `PowerSeries ℚ_[p]` restricted at radius $1$ and evaluated
via `PowerSeries.evalAt`, linear combinations of such series plug immediately into Weierstrass
preparation and Strassmann's theorem
(`TauCeti.PowerSeries.IsDistinguished.encard_setOf_evalAt_eq_zero_le`) for bounding zeros of
$p$-adic exponential polynomials in $\mathbb{Z}_p$.

## Main declarations

* `Padic.IsLogExpConvergent`: the sharp convergence disc $|a|_p \le p^{-1}$ ($p$ odd) or
  $|a|_2 \le 4^{-1}$ ($p = 2$) on which the $p$-adic logarithm and exponential are mutually
  inverse isometries.
* `Padic.norm_pow_div_natCast_eq`, `Padic.norm_pow_div_natCast_le_pow`,
  `Padic.norm_pow_div_factorial_eq`, `Padic.norm_pow_div_factorial_le_geometric`: sharp $p$-adic
  divisor and Legendre factorial norm bounds.
* `Padic.padicLogOneAdd`, `Padic.padicLogOneAdd_eq_log`, `Padic.norm_padicLogOneAdd_eq`,
  `Padic.norm_padicLogOneAdd_sub_sum_le`, `Padic.norm_padicLogOneAdd_sub_quadratic_le`: the
  $p$-adic logarithm $\log(1 + a)$, its identification with `NormedSpace.log (1 + a)`, its
  isometry property, and explicit ultrametric truncation error bounds.
* `Padic.oneAddPowSeries`, `Padic.isRestricted_one_oneAddPowSeries`: Cassels' restricted power
  series $\sum_{k=0}^\infty \log(1 + a)^k X^k / k! \in \mathbb{Q}_p\llbracket X \rrbracket$.
* `Padic.evalAt_oneAddPowSeries_add`, `Padic.evalAt_oneAddPowSeries_one`,
  `Padic.evalAt_oneAddPowSeries_zpow`: functional equation on the closed unit disc and
  interpolation of $(1 + a)^s$ at all $s \in \mathbb{Z}$.
* `Padic.isDistinguished_oneAddPowSeries_sub_C`,
  `Padic.encard_setOf_evalAt_oneAddPowSeries_eq_le_one`: Strassmann bridge showing at most one
  root in the closed unit disc for $(1 + a)^s = c$.
-/

@[expose] public section

open Filter Topology
open scoped Nat

namespace Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### 1. Convergence domain for the $p$-adic logarithm and exponential -/

/-- The sharp convergence disc in `ℚ_[p]` on which the $p$-adic exponential and logarithm
converge and are mutually inverse isometries: `‖a‖ ≤ 4⁻¹` when `p = 2` and `‖a‖ ≤ p⁻¹` when
`p` is odd. -/
def IsLogExpConvergent (a : ℚ_[p]) : Prop :=
  if p = 2 then ‖a‖ ≤ (4 : ℝ)⁻¹ else ‖a‖ ≤ (p : ℝ)⁻¹

/-- Definitional unfolding of `Padic.IsLogExpConvergent`. -/
theorem isLogExpConvergent_def (a : ℚ_[p]) :
    IsLogExpConvergent a ↔ if p = 2 then ‖a‖ ≤ (4 : ℝ)⁻¹ else ‖a‖ ≤ (p : ℝ)⁻¹ :=
  Iff.rfl

private abbrev logExpDepth (p : ℕ) : ℕ :=
  if p = 2 then 2 else 1

private lemma one_lt_sub_one_mul_logExpDepth :
    1 < (p - 1) * logExpDepth p := by
  have h2 := hp.out.two_le
  by_cases hp2 : p = 2
  · subst hp2
    decide
  · simp only [logExpDepth, hp2, ↓reduceIte, mul_one]
    omega

/-- `IsLogExpConvergent a` expressed uniformly as `‖a‖ ≤ p ^ (-i)` with `i = 2` for `p = 2` and
`i = 1` for odd `p`. -/
theorem isLogExpConvergent_iff (a : ℚ_[p]) :
    IsLogExpConvergent a ↔ ‖a‖ ≤ (p : ℝ) ^ (-(if p = 2 then (2 : ℤ) else 1)) := by
  rw [isLogExpConvergent_def]
  by_cases hp2 : p = 2
  · subst hp2
    norm_num
  · simp [hp2]

private lemma IsLogExpConvergent.norm_le_zpow_neg_logExpDepth {a : ℚ_[p]}
    (ha : IsLogExpConvergent a) : ‖a‖ ≤ (p : ℝ) ^ (-(logExpDepth p : ℤ)) := by
  rw [isLogExpConvergent_iff] at ha
  simpa [logExpDepth, apply_ite (fun n : ℕ ↦ (n : ℤ))] using ha

private lemma IsLogExpConvergent.norm_lt_amiceRadius {a : ℚ_[p]} (ha : IsLogExpConvergent a) :
    ‖a‖ < TauCeti.amiceRadius p 0 :=
  ha.norm_le_zpow_neg_logExpDepth.trans_lt
    (TauCeti.zpow_neg_lt_amiceRadius_zero one_lt_sub_one_mul_logExpDepth)

/-- For an odd prime `p`, every `a : ℚ_[p]` with `‖a‖ ≤ p⁻¹` satisfies `IsLogExpConvergent`. -/
theorem isLogExpConvergent_of_norm_le_inv (hp2 : p ≠ 2) {a : ℚ_[p]} (ha : ‖a‖ ≤ (p : ℝ)⁻¹) :
    IsLogExpConvergent a := by
  simpa [isLogExpConvergent_def, hp2] using ha

/-- Characterization of `IsLogExpConvergent` for an odd prime `p`. -/
theorem isLogExpConvergent_iff_of_ne_two (hp2 : p ≠ 2) (a : ℚ_[p]) :
    IsLogExpConvergent a ↔ ‖a‖ ≤ (p : ℝ)⁻¹ := by
  simp [isLogExpConvergent_def, hp2]

@[simp]
theorem isLogExpConvergent_two_iff (a : ℚ_[2]) :
    IsLogExpConvergent a ↔ ‖a‖ ≤ (4 : ℝ)⁻¹ := by
  simp [isLogExpConvergent_def]

@[simp]
theorem isLogExpConvergent_zero : IsLogExpConvergent (0 : ℚ_[p]) := by
  rw [isLogExpConvergent_def, norm_zero]
  split_ifs <;> positivity

/-- Every element in the convergence disc satisfies `‖a‖ ≤ p⁻¹`. -/
theorem IsLogExpConvergent.norm_le_inv {a : ℚ_[p]} (ha : IsLogExpConvergent a) :
    ‖a‖ ≤ (p : ℝ)⁻¹ := by
  rw [isLogExpConvergent_def] at ha
  split_ifs at ha with hp2
  · subst hp2
    norm_num at ha ⊢
    linarith
  · exact ha

/-- Every element in the convergence disc has norm strictly less than `1`. -/
theorem IsLogExpConvergent.norm_lt_one {a : ℚ_[p]} (ha : IsLogExpConvergent a) : ‖a‖ < 1 :=
  ha.norm_le_inv.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))

/-- For `a` in the convergence disc, `‖1 + a‖ = 1`. -/
theorem IsLogExpConvergent.norm_one_add_eq_one {a : ℚ_[p]} (ha : IsLogExpConvergent a) :
    ‖1 + a‖ = 1 := by
  have hlt : ‖a‖ < ‖(1 : ℚ_[p])‖ := by simpa only [norm_one] using ha.norm_lt_one
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one,
    max_eq_left ha.norm_lt_one.le]

/-- For `a` in the convergence disc, `1 + a ≠ 0`. -/
theorem IsLogExpConvergent.one_add_ne_zero {a : ℚ_[p]} (ha : IsLogExpConvergent a) :
    1 + a ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [ha.norm_one_add_eq_one]; exact one_ne_zero)

/-- The convergence disc is closed under negation. -/
theorem IsLogExpConvergent.neg {a : ℚ_[p]} (ha : IsLogExpConvergent a) :
    IsLogExpConvergent (-a) := by
  simpa only [isLogExpConvergent_def, norm_neg] using ha

/-- The convergence disc is closed under addition by the ultrametric inequality. -/
theorem IsLogExpConvergent.add {a b : ℚ_[p]} (ha : IsLogExpConvergent a)
    (hb : IsLogExpConvergent b) : IsLogExpConvergent (a + b) := by
  rw [isLogExpConvergent_def] at ha hb ⊢
  split_ifs at ha hb ⊢
  · exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  · exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

/-- The convergence disc is closed under multiplication by elements of norm at most `1`. -/
theorem IsLogExpConvergent.mul_of_norm_le_one {a s : ℚ_[p]} (ha : IsLogExpConvergent a)
    (hs : ‖s‖ ≤ 1) : IsLogExpConvergent (a * s) := by
  have hmul : ‖a * s‖ ≤ ‖a‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg a) hs
  rw [isLogExpConvergent_def] at ha ⊢
  split_ifs at ha ⊢ <;> exact hmul.trans ha

/-- Monotonicity of `IsLogExpConvergent` under smaller $p$-adic norm. -/
theorem IsLogExpConvergent.of_norm_le {a b : ℚ_[p]} (ha : IsLogExpConvergent a)
    (hba : ‖b‖ ≤ ‖a‖) : IsLogExpConvergent b := by
  rw [isLogExpConvergent_def] at ha ⊢
  split_ifs at ha ⊢ <;> exact hba.trans ha

/-! ### 2. Sharp $p$-adic divisor and Legendre factorial norm bounds -/

/-- Exact $p$-adic norm of `a ^ n / n` for `n ≠ 0`. -/
theorem norm_pow_div_natCast_eq (a : ℚ_[p]) {n : ℕ} (hn : n ≠ 0) :
    ‖a ^ n / (n : ℚ_[p])‖ = ‖a‖ ^ n * (p : ℝ) ^ padicValNat p n := by
  rw [norm_div, norm_pow, Padic.norm_natCast_eq_zpow hn, zpow_neg, zpow_natCast, div_inv_eq_mul]

/-- Coarse bound `‖a ^ n / n‖ ≤ n * ‖a‖ ^ n` valid for every `n : ℕ`. -/
theorem norm_pow_div_natCast_le (a : ℚ_[p]) (n : ℕ) :
    ‖a ^ n / (n : ℚ_[p])‖ ≤ (n : ℝ) * ‖a‖ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [norm_pow_div_natCast_eq a hn, mul_comm]
    gcongr
    have hdvd : p ^ padicValNat p n ∣ n := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p n
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd

private lemma add_le_pow_of_lt_prime {N k : ℕ} (hNp : N < p) (hk : 1 ≤ k) :
    N + k ≤ p ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact hNp
  | succ k hk ih =>
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
    calc N + (k + 1) = (N + k) + 1 := by ring
      _ ≤ p ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ p ^ k + p ^ k := Nat.add_le_add_left hpk _
      _ = 2 * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp2
      _ = p ^ (k + 1) := by rw [pow_succ']

/-- Sharp $p$-adic bound on logarithm terms: whenever `N < p` and `‖a‖ ≤ p⁻¹`, every term
`a ^ n / n` with `n ≥ N` has norm at most `‖a‖ ^ N`. -/
theorem norm_pow_div_natCast_le_pow {a : ℚ_[p]} (ha : ‖a‖ ≤ (p : ℝ)⁻¹) {N n : ℕ}
    (hNp : N < p) (hNn : N ≤ n) :
    ‖a ^ n / (n : ℚ_[p])‖ ≤ ‖a‖ ^ N := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [norm_pow_div_natCast_eq a hn]
    have ha1 : ‖a‖ ≤ 1 := ha.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le))
    set k := padicValNat p n
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero, mul_one]
      exact pow_le_pow_of_le_one (norm_nonneg a) ha1 hNn
    · have hdvd : p ^ k ∣ n := by
        dsimp only [k]
        rw [Nat.padicValNat_def]
        exact pow_multiplicity_dvd p n
      have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
      have hNk : N + k ≤ n := (add_le_pow_of_lt_prime hNp hkpos).trans hpk_le
      have hk_le : k ≤ n - N := by omega
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
      have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
      calc ‖a‖ ^ n * (p : ℝ) ^ k
          = ‖a‖ ^ N * (‖a‖ ^ (n - N) * (p : ℝ) ^ k) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hNn]
        _ ≤ ‖a‖ ^ N * ((p : ℝ)⁻¹ ^ (n - N) * (p : ℝ) ^ k) := by gcongr
        _ = ‖a‖ ^ N * ((p : ℝ) ^ (k : ℤ) * (p : ℝ) ^ (-((n - N : ℕ) : ℤ))) := by
            rw [inv_pow, ← zpow_natCast (p : ℝ) k, ← zpow_natCast (p : ℝ) (n - N),
              ← zpow_neg]
            ring
        _ = ‖a‖ ^ N * (p : ℝ) ^ ((k : ℤ) + -((n - N : ℕ) : ℤ)) := by
            rw [← zpow_add₀ hp_pos.ne']
        _ ≤ ‖a‖ ^ N * 1 := by
            gcongr
            exact zpow_le_one_of_nonpos₀ hp_ge1 (by omega)
        _ = ‖a‖ ^ N := mul_one _

/-- Exact $p$-adic norm of `L ^ k / k!`. -/
theorem norm_pow_div_factorial_eq (L : ℚ_[p]) (k : ℕ) :
    ‖L ^ k / (k.factorial : ℚ_[p])‖ = ‖L‖ ^ k * (p : ℝ) ^ padicValNat p k.factorial := by
  rw [norm_div, norm_pow, Padic.norm_natCast_eq_zpow k.factorial_ne_zero, zpow_neg, zpow_natCast,
    div_inv_eq_mul]

/-- Legendre real-power bound on `‖L ^ k / k!‖`:
`‖L ^ k / k!‖ ≤ (‖L‖ * p ^ (1 / (p - 1))) ^ k`. -/
theorem norm_pow_div_factorial_le_rpow (L : ℚ_[p]) (k : ℕ) :
    ‖L ^ k / (k.factorial : ℚ_[p])‖ ≤ (‖L‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ k := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hleg := Padic.rpow_neg_div_le_norm_factorial (p := p) k
  have hinv : ‖(k.factorial : ℚ_[p])‖⁻¹ ≤ (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) := by
    calc ‖(k.factorial : ℚ_[p])‖⁻¹
        ≤ ((p : ℝ) ^ (-((k : ℝ) / ((p : ℝ) - 1))))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hp_pos _) hleg
      _ = (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) := by
          rw [← Real.rpow_neg hp_pos.le, neg_neg]
  rw [norm_div, norm_pow, div_eq_mul_inv, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖(k.factorial : ℚ_[p])‖⁻¹ ≤ (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) := hinv
    _ = ((p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      congr 1
      ring

/-- Uniform geometric decay bound on `‖L ^ k / k!‖` for `L` in the convergence disc. -/
theorem norm_pow_div_factorial_le_geometric {L : ℚ_[p]} (hL : IsLogExpConvergent L) (k : ℕ) :
    ‖L ^ k / (k.factorial : ℚ_[p])‖ ≤
      ((p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))) ^ k := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  refine (norm_pow_div_factorial_le_rpow L k).trans (pow_le_pow_left₀ (by positivity) ?_ k)
  by_cases hp2 : p = 2
  · subst hp2
    rw [isLogExpConvergent_two_iff] at hL
    simp only [Nat.cast_ofNat]
    have hr : (2 : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) - 1)) = 2 := by norm_num
    have hr' : (2 : ℝ) ^ (-((1 : ℝ) / ((2 : ℝ) - 1))) = (2 : ℝ)⁻¹ := by norm_num
    rw [hr, hr']
    linarith
  · have hp3 : (3 : ℝ) ≤ p := by
      have : 3 ≤ p := by have := hp.out.two_le; omega
      exact_mod_cast this
    have hL' : ‖L‖ ≤ (p : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      exact hL.norm_le_inv
    calc ‖L‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))
        ≤ (p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by gcongr
      _ = (p : ℝ) ^ ((-1 : ℝ) + (1 : ℝ) / ((p : ℝ) - 1)) := (Real.rpow_add hp_pos _ _).symm
      _ ≤ (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) := by
          refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
          have htwo : (2 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one hsub_pos).mpr (by linarith)
          linarith [show (1 : ℝ) / ((p : ℝ) - 1) + (1 : ℝ) / ((p : ℝ) - 1) =
            (2 : ℝ) / ((p : ℝ) - 1) by ring]

/-- Strict dominance of the linear term over all higher terms `L ^ k / k!` (`k ≥ 2`) for nonzero
`L` in the convergence disc. -/
theorem norm_pow_div_factorial_lt_norm {L : ℚ_[p]} (hL : IsLogExpConvergent L) (hL0 : L ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) :
    ‖L ^ k / (k.factorial : ℚ_[p])‖ < ‖L‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  have hval_lt : padicValNat p k.factorial < logExpDepth p * (k - 1) := by
    have hleg : (p - 1) * padicValNat p k.factorial < k := by
      rw [Nat.padicValNat_def, Nat.Prime.sub_one_mul_multiplicity_factorial hp.out]
      have hsum_pos : 0 < (p.digits k).sum := by
        have hne : p.digits k ≠ [] := (Nat.digits_ne_nil_iff_ne_zero).mpr (by omega)
        have hlast : 0 < (p.digits k).getLast hne :=
          Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p (show k ≠ 0 by omega))
        exact hlast.trans_le (List.le_sum_of_mem (List.getLast_mem hne))
      omega
    have hdepth := one_lt_sub_one_mul_logExpDepth (p := p)
    have hmul : (p - 1) * padicValNat p k.factorial < (p - 1) * (logExpDepth p * (k - 1)) := by
      have h1 : k - 1 < (p - 1) * logExpDepth p * (k - 1) := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hdepth (by omega : 0 < k - 1)
      have h2 : (p - 1) * padicValNat p k.factorial ≤ k - 1 := by omega
      calc (p - 1) * padicValNat p k.factorial ≤ k - 1 := h2
        _ < (p - 1) * logExpDepth p * (k - 1) := h1
        _ = (p - 1) * (logExpDepth p * (k - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  rw [norm_pow_div_factorial_eq]
  have hLi := hL.norm_le_zpow_neg_logExpDepth
  calc ‖L‖ ^ k * (p : ℝ) ^ padicValNat p k.factorial
      = ‖L‖ * (‖L‖ ^ (k - 1) * (p : ℝ) ^ padicValNat p k.factorial) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    _ ≤ ‖L‖ * (((p : ℝ) ^ (-(logExpDepth p : ℤ))) ^ (k - 1) *
          (p : ℝ) ^ padicValNat p k.factorial) := by gcongr
    _ = ‖L‖ * (p : ℝ) ^ ((padicValNat p k.factorial : ℤ) -
          ((logExpDepth p * (k - 1) : ℕ) : ℤ)) := by
        rw [← zpow_natCast ((p : ℝ) ^ (-(logExpDepth p : ℤ))) (k - 1), ← zpow_mul,
          ← zpow_natCast (p : ℝ) (padicValNat p k.factorial), ← zpow_add₀ hp_pos.ne']
        congr 2
        push_cast
        ring
    _ < ‖L‖ * 1 := by
        gcongr
        exact zpow_lt_one_of_neg₀ hp1 (by omega)
    _ = ‖L‖ := mul_one _

/-! ### 3. The $p$-adic logarithm $\log(1 + a)$ and truncation error bounds -/

/-- The $p$-adic logarithm $\log(1 + a) = \sum_{n=1}^{\infty} (-1)^{n-1} a^n / n$ on `ℚ_[p]`. -/
noncomputable def padicLogOneAdd (a : ℚ_[p]) : ℚ_[p] :=
  ∑' n : ℕ, if n = 0 then 0 else (-1 : ℚ_[p]) ^ (n - 1) * a ^ n / n

/-- Definitional unfolding of `Padic.padicLogOneAdd`. -/
theorem padicLogOneAdd_def (a : ℚ_[p]) :
    padicLogOneAdd a = ∑' n : ℕ, if n = 0 then 0 else (-1 : ℚ_[p]) ^ (n - 1) * a ^ n / n :=
  rfl

private lemma padicLogOneAdd_term_eq (a : ℚ_[p]) (n : ℕ) :
    (if n = 0 then 0 else (-1 : ℚ_[p]) ^ (n - 1) * a ^ n / n) =
      ((-1 : ℚ_[p]) ^ (n + 1) / (n : ℚ_[p])) • ((1 + a) - 1) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, add_sub_cancel_left, smul_eq_mul, div_mul_eq_mul_div]
    congr 2
    rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
    norm_num

/-- `Padic.padicLogOneAdd a` agrees identically with Mathlib's `NormedSpace.log (1 + a)`. -/
theorem padicLogOneAdd_eq_log (a : ℚ_[p]) :
    padicLogOneAdd a = NormedSpace.log (1 + a) := by
  rw [padicLogOneAdd_def, NormedSpace.log_eq_tsum ℚ_[p]]
  exact tsum_congr (padicLogOneAdd_term_eq a)

@[simp]
theorem padicLogOneAdd_zero : padicLogOneAdd (0 : ℚ_[p]) = 0 := by
  rw [padicLogOneAdd_eq_log, add_zero, NormedSpace.log_one]

/-- The terms of `Padic.padicLogOneAdd a` are summable on the open unit disc `‖a‖ < 1`. -/
theorem summable_padicLogOneAdd_term {a : ℚ_[p]} (ha : ‖a‖ < 1) :
    Summable fun n : ℕ ↦ if n = 0 then 0 else (-1 : ℚ_[p]) ^ (n - 1) * a ^ n / n := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun n ↦ ?_)
    (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg a) ha)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    exact norm_pow_div_natCast_le a n

/-- Dot-notation convenience: the terms of `padicLogOneAdd a` are summable on the convergence
disc `IsLogExpConvergent a`. -/
theorem IsLogExpConvergent.summable_padicLogOneAdd_term {a : ℚ_[p]}
    (ha : IsLogExpConvergent a) :
    Summable fun n : ℕ ↦ if n = 0 then 0 else (-1 : ℚ_[p]) ^ (n - 1) * a ^ n / n :=
  Padic.summable_padicLogOneAdd_term ha.norm_lt_one

/-- `HasSum` witness for the defining series of `Padic.padicLogOneAdd` on `‖a‖ < 1`. -/
theorem hasSum_padicLogOneAdd {a : ℚ_[p]} (ha : ‖a‖ < 1) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else (-1 : ℚ_[p]) ^ (n - 1) * a ^ n / n)
      (padicLogOneAdd a) :=
  (summable_padicLogOneAdd_term ha).hasSum

/-- Isometry property of the $p$-adic logarithm on `IsLogExpConvergent`: `‖log(1 + a)‖ = ‖a‖`. -/
theorem norm_padicLogOneAdd_eq {a : ℚ_[p]} (ha : IsLogExpConvergent a) :
    ‖padicLogOneAdd a‖ = ‖a‖ := by
  rw [padicLogOneAdd_eq_log]
  simpa only [add_sub_cancel_left] using
    TauCeti.norm_log_of_norm_sub_one_lt (p := p) (y := 1 + a)
      (by simpa only [add_sub_cancel_left] using ha.norm_lt_amiceRadius)

/-- `padicLogOneAdd` preserves the convergence disc `IsLogExpConvergent`. -/
theorem isLogExpConvergent_padicLogOneAdd {a : ℚ_[p]} (ha : IsLogExpConvergent a) :
    IsLogExpConvergent (padicLogOneAdd a) :=
  ha.of_norm_le (norm_padicLogOneAdd_eq ha).le

/-- Multiplicative homomorphism law for `padicLogOneAdd` on `IsLogExpConvergent`:
`log((1 + a)(1 + b)) = log(1 + a) + log(1 + b)`. -/
theorem padicLogOneAdd_add_mul {a b : ℚ_[p]} (ha : IsLogExpConvergent a)
    (hb : IsLogExpConvergent b) :
    padicLogOneAdd (a + b + a * b) = padicLogOneAdd a + padicLogOneAdd b := by
  rw [padicLogOneAdd_eq_log, padicLogOneAdd_eq_log, padicLogOneAdd_eq_log,
    show 1 + (a + b + a * b) = (1 + a) * (1 + b) by ring]
  exact TauCeti.log_mul_of_norm_sub_one_lt (p := p)
    (by simpa only [add_sub_cancel_left] using ha.norm_lt_amiceRadius)
    (by simpa only [add_sub_cancel_left] using hb.norm_lt_amiceRadius)

/-- General ultrametric truncation error bound for `Padic.padicLogOneAdd`: if every tail index
`n ≥ N` (`n ≠ 0`) satisfies `‖a‖ ^ n * p ^ v_p(n) ≤ C` with `0 ≤ C`, then the error after the
first `N` terms has norm at most `C`. -/
theorem norm_padicLogOneAdd_sub_sum_le {a : ℚ_[p]} (ha : ‖a‖ < 1) (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, N ≤ n → n ≠ 0 → ‖a‖ ^ n * (p : ℝ) ^ padicValNat p n ≤ C) :
    ‖padicLogOneAdd a -
      ∑ n ∈ Finset.range N, (if n = 0 then 0 else (-1 : ℚ_[p]) ^ (n - 1) * a ^ n / n)‖ ≤ C := by
  have hsum := summable_padicLogOneAdd_term ha
  have hsplit := hsum.sum_add_tsum_nat_add N
  rw [← padicLogOneAdd_def] at hsplit
  rw [show padicLogOneAdd a -
      ∑ n ∈ Finset.range N, (if n = 0 then 0 else (-1 : ℚ_[p]) ^ (n - 1) * a ^ n / n) =
      ∑' k : ℕ, (if k + N = 0 then 0
        else (-1 : ℚ_[p]) ^ (k + N - 1) * a ^ (k + N) / ((k + N : ℕ) : ℚ_[p])) by
    exact sub_eq_of_eq_add' hsplit.symm]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC fun k ↦ ?_
  rcases eq_or_ne (k + N) 0 with h0 | hne
  · simp [h0, hC]
  · simp only [hne, ↓reduceIte, mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    rw [norm_pow_div_natCast_eq a hne]
    exact hbound (k + N) (Nat.le_add_left N k) hne

/-- Sharp truncation bound when `N < p` and `‖a‖ ≤ p⁻¹`: the tail after `Finset.range N` has
norm at most `‖a‖ ^ N`. -/
theorem norm_padicLogOneAdd_sub_sum_le_pow {a : ℚ_[p]} (ha : ‖a‖ ≤ (p : ℝ)⁻¹) {N : ℕ}
    (hNp : N < p) :
    ‖padicLogOneAdd a -
      ∑ n ∈ Finset.range N, (if n = 0 then 0 else (-1 : ℚ_[p]) ^ (n - 1) * a ^ n / n)‖ ≤
      ‖a‖ ^ N := by
  have ha1 : ‖a‖ < 1 := ha.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  refine norm_padicLogOneAdd_sub_sum_le ha1 N (by positivity) fun n hNn hn ↦ ?_
  simpa only [norm_pow_div_natCast_eq a hn] using norm_pow_div_natCast_le_pow ha hNp hNn

/-- Linear truncation bound for odd primes `p ≠ 2`: `‖log(1 + a) - a‖ ≤ ‖a‖ ^ 2` for
`‖a‖ ≤ p⁻¹`. -/
theorem norm_padicLogOneAdd_sub_self_le {a : ℚ_[p]} (hp2 : p ≠ 2) (ha : ‖a‖ ≤ (p : ℝ)⁻¹) :
    ‖padicLogOneAdd a - a‖ ≤ ‖a‖ ^ 2 := by
  have h2p : 2 < p := by have := hp.out.two_le; omega
  simpa [Finset.sum_range_succ] using norm_padicLogOneAdd_sub_sum_le_pow ha h2p

/-- Quadratic truncation bound for primes `p ≥ 5`: `‖log(1 + a) - (a - a ^ 2 / 2)‖ ≤ ‖a‖ ^ 3`
for `‖a‖ ≤ p⁻¹`. -/
theorem norm_padicLogOneAdd_sub_quadratic_le {a : ℚ_[p]} (hp5 : 5 ≤ p) (ha : ‖a‖ ≤ (p : ℝ)⁻¹) :
    ‖padicLogOneAdd a - (a - a ^ 2 / 2)‖ ≤ ‖a‖ ^ 3 := by
  have h3p : 3 < p := by omega
  have h := norm_padicLogOneAdd_sub_sum_le_pow ha h3p
  simpa [Finset.sum_range_succ, sub_eq_add_neg, neg_div] using h

/-! ### 4. Cassels' restricted binomial power series `oneAddPowSeries` -/

/-- The formal power series `∑_{k ≥ 0} (log(1 + a)) ^ k / k! * X ^ k` over `ℚ_[p]`, whose
evaluation on the closed unit disc `‖s‖ ≤ 1` interpolates `(1 + a) ^ s` (Cassels, *Local Fields*,
Chapter 4, Lemma 5.2). -/
noncomputable def oneAddPowSeries (a : ℚ_[p]) : PowerSeries ℚ_[p] :=
  PowerSeries.mk fun k ↦ (padicLogOneAdd a) ^ k / (k.factorial : ℚ_[p])

/-- Definitional unfolding of `Padic.oneAddPowSeries`. -/
theorem oneAddPowSeries_def (a : ℚ_[p]) :
    oneAddPowSeries a = PowerSeries.mk fun k ↦ (padicLogOneAdd a) ^ k / (k.factorial : ℚ_[p]) :=
  rfl

@[simp]
theorem coeff_oneAddPowSeries (a : ℚ_[p]) (k : ℕ) :
    PowerSeries.coeff k (oneAddPowSeries a) = (padicLogOneAdd a) ^ k / (k.factorial : ℚ_[p]) := by
  rw [oneAddPowSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_oneAddPowSeries (a : ℚ_[p]) :
    PowerSeries.constantCoeff (oneAddPowSeries a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oneAddPowSeries]
  simp

/-- The degree-`0` coefficient of `oneAddPowSeries a` is `1`. -/
theorem coeff_zero_oneAddPowSeries (a : ℚ_[p]) :
    PowerSeries.coeff 0 (oneAddPowSeries a) = 1 := by
  simp

/-- The degree-`1` coefficient of `oneAddPowSeries a` is `padicLogOneAdd a`. -/
theorem coeff_one_oneAddPowSeries (a : ℚ_[p]) :
    PowerSeries.coeff 1 (oneAddPowSeries a) = padicLogOneAdd a := by
  simp

/-- The degree-`2` coefficient of `oneAddPowSeries a` is `(padicLogOneAdd a) ^ 2 / 2`. -/
theorem coeff_two_oneAddPowSeries (a : ℚ_[p]) :
    PowerSeries.coeff 2 (oneAddPowSeries a) = (padicLogOneAdd a) ^ 2 / 2 := by
  simp [Nat.factorial_two]

@[simp]
theorem oneAddPowSeries_zero : oneAddPowSeries (0 : ℚ_[p]) = 1 := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [PowerSeries.coeff_one]

/-- Exact $p$-adic norm of the `k`-th coefficient of `oneAddPowSeries a`. -/
theorem norm_coeff_oneAddPowSeries_eq (a : ℚ_[p]) (k : ℕ) :
    ‖PowerSeries.coeff k (oneAddPowSeries a)‖ =
      ‖padicLogOneAdd a‖ ^ k * (p : ℝ) ^ padicValNat p k.factorial := by
  rw [coeff_oneAddPowSeries, norm_pow_div_factorial_eq]

/-- Sharp bound on the `k`-th coefficient of `oneAddPowSeries a` on `IsLogExpConvergent`. -/
theorem norm_coeff_oneAddPowSeries_le {a : ℚ_[p]} (ha : IsLogExpConvergent a) (k : ℕ) :
    ‖PowerSeries.coeff k (oneAddPowSeries a)‖ ≤
      ‖a‖ ^ k * (p : ℝ) ^ padicValNat p k.factorial := by
  rw [norm_coeff_oneAddPowSeries_eq, norm_padicLogOneAdd_eq ha]

/-- Geometric decay bound on the coefficients of `oneAddPowSeries a`. -/
theorem norm_coeff_oneAddPowSeries_le_geometric {a : ℚ_[p]} (ha : IsLogExpConvergent a) (k : ℕ) :
    ‖PowerSeries.coeff k (oneAddPowSeries a)‖ ≤
      ((p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))) ^ k := by
  rw [coeff_oneAddPowSeries]
  exact norm_pow_div_factorial_le_geometric (isLogExpConvergent_padicLogOneAdd ha) k

/-- Every coefficient of `oneAddPowSeries a` is a $p$-adic integer (norm `≤ 1`) when
`IsLogExpConvergent a`. -/
theorem norm_coeff_oneAddPowSeries_le_one {a : ℚ_[p]} (ha : IsLogExpConvergent a) (k : ℕ) :
    ‖PowerSeries.coeff k (oneAddPowSeries a)‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  refine (norm_coeff_oneAddPowSeries_le_geometric ha k).trans (pow_le_one₀ (by positivity) ?_)
  exact Real.rpow_le_one_of_one_le_of_nonpos hp1.le
    (neg_nonpos.mpr (div_nonneg zero_le_one hsub_pos.le))

/-- For nonzero `a` in `IsLogExpConvergent`, every coefficient of degree `k ≥ 2` has norm
strictly smaller than `‖a‖`. -/
theorem norm_coeff_oneAddPowSeries_lt_norm {a : ℚ_[p]} (ha : IsLogExpConvergent a) (ha0 : a ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) :
    ‖PowerSeries.coeff k (oneAddPowSeries a)‖ < ‖a‖ := by
  have hL0 : padicLogOneAdd a ≠ 0 := by
    intro h
    have hnorm := norm_padicLogOneAdd_eq ha
    rw [h, norm_zero] at hnorm
    exact ha0 (norm_eq_zero.mp hnorm.symm)
  rw [coeff_oneAddPowSeries, ← norm_padicLogOneAdd_eq ha]
  exact norm_pow_div_factorial_lt_norm (isLogExpConvergent_padicLogOneAdd ha) hL0 hk

/-- `oneAddPowSeries a` is a restricted power series at radius `1` (`PowerSeries.IsRestricted 1`)
whenever `IsLogExpConvergent a`. -/
theorem isRestricted_one_oneAddPowSeries {a : ℚ_[p]} (ha : IsLogExpConvergent a) :
    (oneAddPowSeries a).IsRestricted 1 := by
  rw [PowerSeries.isRestricted_iff']
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hr_lt : (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos (div_pos one_pos hsub_pos))
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt)
  simpa only [one_pow, mul_one] using norm_coeff_oneAddPowSeries_le_geometric ha k

private lemma rescale_oneAddPowSeries_eq_rescale_exp (a s : ℚ_[p]) :
    PowerSeries.rescale s (oneAddPowSeries a) =
      PowerSeries.rescale (padicLogOneAdd a * s) (PowerSeries.exp ℚ_[p]) := by
  ext k
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_pow, div_eq_mul_inv]
  ring

/-- Evaluation of `oneAddPowSeries a` at any `s : ℚ_[p]` agrees identically with
`NormedSpace.exp (padicLogOneAdd a * s)`. -/
theorem evalAt_oneAddPowSeries_eq_exp (a s : ℚ_[p]) :
    (oneAddPowSeries a).evalAt s = NormedSpace.exp (padicLogOneAdd a * s) := by
  rw [PowerSeries.evalAt_def, NormedSpace.exp_eq_expSeries_sum ℚ_[p], NormedSpace.expSeries_sum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_oneAddPowSeries, smul_eq_mul, smul_eq_mul, mul_pow, div_eq_mul_inv]
  ring

/-- Evaluation of `oneAddPowSeries a` at `0` equals `1`. -/
theorem evalAt_oneAddPowSeries_zero (a : ℚ_[p]) :
    (oneAddPowSeries a).evalAt (0 : ℚ_[p]) = 1 := by
  rw [PowerSeries.evalAt_at_zero, constantCoeff_oneAddPowSeries, map_one]

/-- **Additive functional equation on the closed unit disc.** For `IsLogExpConvergent a` and
`‖s‖ ≤ 1`, `‖t‖ ≤ 1`, `(oneAddPowSeries a).evalAt (s + t)` equals the product of the evaluations
at `s` and `t`. -/
theorem evalAt_oneAddPowSeries_add {a : ℚ_[p]} (ha : IsLogExpConvergent a) {s t : ℚ_[p]}
    (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    (oneAddPowSeries a).evalAt (s + t) =
      (oneAddPowSeries a).evalAt s * (oneAddPowSeries a).evalAt t := by
  have hfs : (PowerSeries.rescale s (oneAddPowSeries a)).IsRestricted 1 :=
    (TauCeti.PowerSeries.isRestricted_of_abs_le (isRestricted_one_oneAddPowSeries ha)
      (by simpa [abs_of_nonneg (norm_nonneg s)] using hs)).rescale
  have hft : (PowerSeries.rescale t (oneAddPowSeries a)).IsRestricted 1 :=
    (TauCeti.PowerSeries.isRestricted_of_abs_le (isRestricted_one_oneAddPowSeries ha)
      (by simpa [abs_of_nonneg (norm_nonneg t)] using ht)).rescale
  have hmul : PowerSeries.rescale s (oneAddPowSeries a) *
      PowerSeries.rescale t (oneAddPowSeries a) =
      PowerSeries.rescale (s + t) (oneAddPowSeries a) := by
    rw [rescale_oneAddPowSeries_eq_rescale_exp, rescale_oneAddPowSeries_eq_rescale_exp,
      rescale_oneAddPowSeries_eq_rescale_exp, PowerSeries.exp_mul_exp_eq_exp_add, mul_add]
  have heval := hfs.evalAt_mul hft (b := (1 : ℚ_[p])) (by simp)
  rw [hmul, PowerSeries.evalAt_rescale, PowerSeries.evalAt_rescale,
    PowerSeries.evalAt_rescale] at heval
  simpa only [smul_eq_mul, mul_one] using heval

/-- Evaluation of `oneAddPowSeries a` on the closed unit disc is never zero. -/
theorem evalAt_oneAddPowSeries_ne_zero {a : ℚ_[p]} (ha : IsLogExpConvergent a) {s : ℚ_[p]}
    (hs : ‖s‖ ≤ 1) :
    (oneAddPowSeries a).evalAt s ≠ 0 := by
  have hprod : (oneAddPowSeries a).evalAt s * (oneAddPowSeries a).evalAt (-s) = 1 := by
    rw [← evalAt_oneAddPowSeries_add ha hs (by simpa only [norm_neg] using hs), add_neg_cancel,
      evalAt_oneAddPowSeries_zero]
  exact left_ne_zero_of_mul_eq_one hprod

/-- Negation law on the closed unit disc: `f_a(-s) = (f_a(s))⁻¹`. -/
theorem evalAt_oneAddPowSeries_neg {a : ℚ_[p]} (ha : IsLogExpConvergent a) {s : ℚ_[p]}
    (hs : ‖s‖ ≤ 1) :
    (oneAddPowSeries a).evalAt (-s) = ((oneAddPowSeries a).evalAt s)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← evalAt_oneAddPowSeries_add ha (by simpa only [norm_neg] using hs) hs, neg_add_cancel,
    evalAt_oneAddPowSeries_zero]

/-- **Evaluation at `1`**: for `IsLogExpConvergent a`, `(oneAddPowSeries a).evalAt 1 = 1 + a`. -/
theorem evalAt_oneAddPowSeries_one {a : ℚ_[p]} (ha : IsLogExpConvergent a) :
    (oneAddPowSeries a).evalAt (1 : ℚ_[p]) = 1 + a := by
  rw [evalAt_oneAddPowSeries_eq_exp, mul_one, padicLogOneAdd_eq_log]
  exact TauCeti.exp_log_of_norm_sub_one_lt (p := p)
    (by simpa only [add_sub_cancel_left] using ha.norm_lt_amiceRadius)

/-- Interpolation at natural numbers: `(oneAddPowSeries a).evalAt n = (1 + a) ^ n`. -/
theorem evalAt_oneAddPowSeries_natCast {a : ℚ_[p]} (ha : IsLogExpConvergent a) (n : ℕ) :
    (oneAddPowSeries a).evalAt (n : ℚ_[p]) = (1 + a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖(n : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (n : ℤ)
    rw [Nat.cast_succ, evalAt_oneAddPowSeries_add ha hn (by simp), ih,
      evalAt_oneAddPowSeries_one ha, pow_succ]

/-- **Cassels' $p$-adic interpolation theorem** (Cassels, *Local Fields*, Chapter 4, Lemma 5.2):
for every `a : ℚ_[p]` with `IsLogExpConvergent a` and every integer `s : ℤ`, the restricted power
series `oneAddPowSeries a` evaluates at `s` to `(1 + a) ^ s`. -/
theorem evalAt_oneAddPowSeries_zpow {a : ℚ_[p]} (ha : IsLogExpConvergent a) (s : ℤ) :
    (oneAddPowSeries a).evalAt (s : ℚ_[p]) = (1 + a) ^ s := by
  cases s with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast] using
      evalAt_oneAddPowSeries_natCast ha n
  | negSucc n =>
    have hn : ‖((n + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (p := p) ((n + 1 : ℕ) : ℤ)
    rw [Int.cast_negSucc, zpow_negSucc, evalAt_oneAddPowSeries_neg ha hn,
      evalAt_oneAddPowSeries_natCast ha (n + 1)]

/-- Distance to `1` for evaluations of `oneAddPowSeries a` on the closed unit disc:
`‖f_a(s) - 1‖ = ‖a‖ * ‖s‖`. -/
theorem norm_evalAt_oneAddPowSeries_sub_one_eq {a : ℚ_[p]} (ha : IsLogExpConvergent a)
    {s : ℚ_[p]} (hs : ‖s‖ ≤ 1) :
    ‖(oneAddPowSeries a).evalAt s - 1‖ = ‖a‖ * ‖s‖ := by
  have hLs : IsLogExpConvergent (padicLogOneAdd a * s) :=
    (isLogExpConvergent_padicLogOneAdd ha).mul_of_norm_le_one hs
  rw [evalAt_oneAddPowSeries_eq_exp,
    TauCeti.norm_exp_sub_one_of_norm_lt (p := p) hLs.norm_lt_amiceRadius,
    norm_mul, norm_padicLogOneAdd_eq ha]

/-- Every value of `oneAddPowSeries a` on the closed unit disc is a $p$-adic unit
(`‖f_a(s)‖ = 1`). -/
theorem norm_evalAt_oneAddPowSeries_eq_one {a : ℚ_[p]} (ha : IsLogExpConvergent a)
    {s : ℚ_[p]} (hs : ‖s‖ ≤ 1) :
    ‖(oneAddPowSeries a).evalAt s‖ = 1 := by
  have hlt : ‖(oneAddPowSeries a).evalAt s - 1‖ < 1 := by
    rw [norm_evalAt_oneAddPowSeries_sub_one_eq ha hs]
    exact (mul_le_of_le_one_right (norm_nonneg a) hs).trans_lt ha.norm_lt_one
  have hne : ‖(oneAddPowSeries a).evalAt s - 1‖ ≠ ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact hlt.ne
  rw [← sub_add_cancel ((oneAddPowSeries a).evalAt s) 1,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, max_eq_right hlt.le]

/-- Every value of `oneAddPowSeries a` on the closed unit disc has norm at most `1`. -/
theorem norm_evalAt_oneAddPowSeries_le_one {a : ℚ_[p]} (ha : IsLogExpConvergent a)
    {s : ℚ_[p]} (hs : ‖s‖ ≤ 1) :
    ‖(oneAddPowSeries a).evalAt s‖ ≤ 1 :=
  (norm_evalAt_oneAddPowSeries_eq_one ha hs).le

/-! ### 5. Strassmann bridge and concrete $p$-adic witnesses -/

/-- For nonzero `a` in `IsLogExpConvergent` and any `c : ℚ_[p]` with `‖1 - c‖ ≤ ‖a‖`, the
restricted power series `oneAddPowSeries a - C c` is distinguished of degree `1` at radius `1`. -/
theorem isDistinguished_oneAddPowSeries_sub_C {a c : ℚ_[p]} (ha : IsLogExpConvergent a)
    (ha0 : a ≠ 0) (hc : ‖1 - c‖ ≤ ‖a‖) :
    TauCeti.PowerSeries.IsDistinguished 1 1 (oneAddPowSeries a - PowerSeries.C c) := by
  set f : PowerSeries ℚ_[p] := oneAddPowSeries a - PowerSeries.C c
  have h1 : ‖f.coeff 1‖ * (1 : ℝ) ^ 1 = ‖a‖ := by
    simp [f, norm_padicLogOneAdd_eq ha]
  have hle : ∀ m : ℕ, ‖f.coeff m‖ * (1 : ℝ) ^ m ≤ ‖f.coeff 1‖ * (1 : ℝ) ^ 1 := by
    intro m
    rw [h1, one_pow, mul_one]
    match m with
    | 0 => simpa [f] using hc
    | 1 => simp [f, norm_padicLogOneAdd_eq ha]
    | m + 2 =>
      have hlt := norm_coeff_oneAddPowSeries_lt_norm ha ha0 (by omega : 2 ≤ m + 2)
      simpa [f, PowerSeries.coeff_C] using hlt.le
  have hgauss : f.gaussNorm norm 1 = ‖a‖ := by
    rw [TauCeti.PowerSeries.gaussNorm_eq_of_forall_le hle, h1]
  refine ⟨h1.trans hgauss.symm, fun m hm ↦ ?_⟩
  rw [hgauss, one_pow, mul_one]
  have hm0 : m ≠ 0 := by omega
  simpa [f, PowerSeries.coeff_C, hm0] using norm_coeff_oneAddPowSeries_lt_norm ha ha0 hm

/-- **Strassmann bridge**: for nonzero `a` in `IsLogExpConvergent` and `‖1 - c‖ ≤ ‖a‖`, the
exponential equation `(oneAddPowSeries a).evalAt s = c` has at most one solution `s ∈ ℚ_[p]` with
`‖s‖ ≤ 1`. -/
theorem encard_setOf_evalAt_oneAddPowSeries_eq_le_one {a c : ℚ_[p]} (ha : IsLogExpConvergent a)
    (ha0 : a ≠ 0) (hc : ‖1 - c‖ ≤ ‖a‖) :
    {s : ℚ_[p] | ‖s‖ ≤ 1 ∧ (oneAddPowSeries a).evalAt s = c}.encard ≤ 1 := by
  have hdist := isDistinguished_oneAddPowSeries_sub_C ha ha0 hc
  have hrest : (oneAddPowSeries a - PowerSeries.C c).IsRestricted 1 :=
    (isRestricted_one_oneAddPowSeries ha).sub (PowerSeries.isRestricted_C 1 c)
  have hstrass :
      {s : ℚ_[p] | ‖s‖ ≤ 1 ∧ (oneAddPowSeries a - PowerSeries.C c).evalAt s = 0}.encard ≤ 1 := by
    simpa only [Nat.cast_one] using
      hdist.encard_setOf_evalAt_eq_zero_le (L := ℚ_[p]) hrest
  convert hstrass using 2
  ext s
  constructor
  · rintro ⟨hs, heq⟩
    refine ⟨hs, ?_⟩
    rw [sub_eq_add_neg,
      (isRestricted_one_oneAddPowSeries ha).evalAt_add (PowerSeries.isRestricted_C 1 c).neg hs,
      PowerSeries.evalAt_neg, PowerSeries.evalAt_C, Algebra.algebraMap_self_apply, heq,
      add_neg_cancel]
  · rintro ⟨hs, hzero⟩
    refine ⟨hs, ?_⟩
    rw [sub_eq_add_neg,
      (isRestricted_one_oneAddPowSeries ha).evalAt_add (PowerSeries.isRestricted_C 1 c).neg hs,
      PowerSeries.evalAt_neg, PowerSeries.evalAt_C, Algebra.algebraMap_self_apply,
      add_neg_eq_zero] at hzero
    exact hzero

section Witnesses

/-- Local primality witness `Fact (Nat.Prime 7)` for $7$-adic witnesses over $\mathbb{Q}_7$. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Positive non-vacuity witness: `7 ∈ ℚ_[7]` lies in the convergence disc `IsLogExpConvergent`. -/
theorem isLogExpConvergent_seven : IsLogExpConvergent (7 : ℚ_[7]) := by
  refine isLogExpConvergent_of_norm_le_inv (by decide) ?_
  rw [show (7 : ℚ_[7]) = ((7 : ℕ) : ℚ_[7]) by norm_num, Padic.norm_p]

/-- Concrete $7$-adic interpolation witness: `oneAddPowSeries 7` evaluates at `s : ℤ` to `8 ^ s`. -/
theorem evalAt_oneAddPowSeries_seven_zpow (s : ℤ) :
    (oneAddPowSeries (7 : ℚ_[7])).evalAt (s : ℚ_[7]) = (8 : ℚ_[7]) ^ s := by
  simpa only [show (1 : ℚ_[7]) + 7 = 8 by norm_num] using
    evalAt_oneAddPowSeries_zpow isLogExpConvergent_seven s

/-- Concrete $7$-adic quadratic truncation witness:
`log(1 + 7) ≡ 7 - 49 / 2 (mod 7^3)` in `ℚ_[7]`. -/
theorem norm_padicLogOneAdd_seven_sub_quadratic_le :
    ‖padicLogOneAdd (7 : ℚ_[7]) - ((7 : ℚ_[7]) - (7 : ℚ_[7]) ^ 2 / 2)‖ ≤ (7 : ℝ)⁻¹ ^ 3 := by
  have hnorm : ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹ := by
    rw [show (7 : ℚ_[7]) = ((7 : ℕ) : ℚ_[7]) by norm_num, Padic.norm_p]
    norm_num
  simpa only [hnorm] using
    norm_padicLogOneAdd_sub_quadratic_le (p := 7) (by decide) hnorm.le

/-- Sharpness witness at `p = 2`: `2 ∈ ℚ_[2]` has `‖2‖ = 2⁻¹ > 4⁻¹` and fails
`IsLogExpConvergent`. -/
theorem not_isLogExpConvergent_two : ¬ IsLogExpConvergent (2 : ℚ_[2]) := by
  rw [isLogExpConvergent_two_iff, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
  norm_num

/-- Sharpness witness at `p = 7`: `1 ∈ ℚ_[7]` has `‖1‖ = 1 > 7⁻¹` and fails
`IsLogExpConvergent`. -/
theorem not_isLogExpConvergent_seven_one : ¬ IsLogExpConvergent (1 : ℚ_[7]) := by
  rw [isLogExpConvergent_iff_of_ne_two (by decide), norm_one]
  norm_num

end Witnesses

end Padic
