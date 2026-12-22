/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Squarefree
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import PaperLib.NumberTheory.Divisor.SquarefreeCore

/-!
# Asymptotic Density of Square-Free Numbers in Arithmetic Progressions

This module defines the closed-form Euler-product density `Nat.squarefreeProgressionDensity` of
square-free natural numbers in an arithmetic progression $n \equiv b \pmod{a}$ and proves,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), that
for every $a \neq 0$ and $b \in \mathbb{N}$, the set
$\{n \in \mathbb{N} \mid \mathrm{Squarefree}(n) \land n \equiv b \pmod{a}\}$ has asymptotic
natural density `Nat.squarefreeProgressionDensity a b`.

## Main definitions

* `Nat.squarefreeProgressionDensity`: closed-form Euler-product formula for the asymptotic
  natural density of square-free integers congruent to $b \pmod{a}$.

## Main results

* `Nat.not_squarefree_of_modEq_of_not_squarefree_gcd`: emptiness of the square-free progression
  when $a \neq 0$ and $\gcd(a, b)$ is not square-free.
* `ProbabilityTheory.hasAsymptoticDensity_setOf_squarefree_modEq`: Mirsky–Prachar asymptotic
  natural density of $\{n \in \mathbb{N} \mid \mathrm{Squarefree}(n) \land n \equiv b \pmod{a}\}$.
* `ProbabilityTheory.hasAsymptoticDensity_setOf_squarefree`: specialization $a = 1, b = 0$ giving
  asymptotic natural density $6 / \pi^2$ for the square-free natural numbers.
* `Nat.frequently_squarefree_modEq`, `Nat.exists_gt_squarefree_and_modEq`: infinitude of
  square-free integers in any arithmetic progression $b \pmod{a}$ with $a \neq 0$ and
  $\mathrm{Squarefree}(\gcd(a, b))$.
* `Nat.hasAsymptoticDensity_setOf_squarefree_modEq_two_one`,
  `Nat.hasAsymptoticDensity_setOf_squarefree_modEq_six_two`: explicit evaluations $4 / \pi^2$
  for $n \equiv 1 \pmod{2}$ and $3 / (4 \pi^2)$ for $n \equiv 2 \pmod{6}$.

## References

* L. Mirsky, *Note on an asymptotic formula connected with $r$-free integers*, Quart. J. Math.
  Oxford Ser. **18** (1947), 178–182, `doi:10.1093/qmath/os-18.1.178`.
* K. Prachar, *Über die kleinste quadratfreie Zahl einer arithmetischen Reihe*, Monatsh. Math.
  **62** (1958), 173–176, `doi:10.1007/bf01301288`.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  `doi:10.1007/978-3-662-28579-4`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. **163**, Amer. Math. Soc., 2015, `doi:10.1090/gsm/163`.
* Bhawesh Mishra, *Minimally Intersective Polynomials with Arbitrarily Many Quadratic Factors*,
  arXiv:2102.09129 (2021) (source licensed under CC BY 4.0).

## Tags

square-free, arithmetic progression, asymptotic density, Möbius sieve, Euler product
-/

public section

open Filter Set
open scoped Topology

/-! ### Section 1: Closed-form density `Nat.squarefreeProgressionDensity` -/

namespace Nat

/-- Closed-form asymptotic density of square-free natural numbers $n \equiv b \pmod{a}$:
$\frac{6}{\pi^2 a} \prod_{p \mid a} \left(1 - p^{-2}\right)^{-1}
\prod_{\substack{p \mid a \\ v_p(a) = 1,\, p \mid b}} \left(1 - p^{-1}\right)$
when $a \neq 0$ and $\gcd(a, b)$ is square-free, and $0$ otherwise. -/
@[expose] noncomputable def squarefreeProgressionDensity (a b : ℕ) : ℝ :=
  if a ≠ 0 ∧ Squarefree (Nat.gcd a b) then
    (6 / Real.pi ^ 2) / (a : ℝ) *
      (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
      (∏ p ∈ a.primeFactors.filter (fun p ↦ a.factorization p = 1 ∧ p ∣ b), (1 - 1 / (p : ℝ)))
  else 0

/-- Unfolding formula for `Nat.squarefreeProgressionDensity`. -/
lemma squarefreeProgressionDensity_def (a b : ℕ) :
    squarefreeProgressionDensity a b =
      if a ≠ 0 ∧ Squarefree (Nat.gcd a b) then
        (6 / Real.pi ^ 2) / (a : ℝ) *
          (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
          (∏ p ∈ a.primeFactors.filter (fun p ↦ a.factorization p = 1 ∧ p ∣ b), (1 - 1 / (p : ℝ)))
      else 0 := rfl

/-- When the modulus is $0$, `Nat.squarefreeProgressionDensity` vanishes. -/
@[simp, grind =]
lemma squarefreeProgressionDensity_zero_left (b : ℕ) :
    squarefreeProgressionDensity 0 b = 0 := by
  simp [squarefreeProgressionDensity]

/-- When $\gcd(a, b)$ is not square-free, `Nat.squarefreeProgressionDensity` vanishes. -/
lemma squarefreeProgressionDensity_of_not_squarefree {a b : ℕ}
    (h : ¬ Squarefree (Nat.gcd a b)) :
    squarefreeProgressionDensity a b = 0 := by
  simp [squarefreeProgressionDensity, h]

/-- At modulus $a = 1$, `Nat.squarefreeProgressionDensity` equals $6 / \pi^2$. -/
@[simp, grind =]
lemma squarefreeProgressionDensity_one (b : ℕ) :
    squarefreeProgressionDensity 1 b = 6 / Real.pi ^ 2 := by
  simp [squarefreeProgressionDensity]

/-- When $a \neq 0$ and $\gcd(a, b) = 1$, the second finite product reduces to $1$. -/
lemma squarefreeProgressionDensity_of_coprime {a b : ℕ} (ha : a ≠ 0) (hab : Nat.Coprime a b) :
    squarefreeProgressionDensity a b =
      (6 / Real.pi ^ 2) / (a : ℝ) * ∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  have hsq : Squarefree (Nat.gcd a b) := by rw [hab.gcd_eq_one]; exact squarefree_one
  have hfilt : a.primeFactors.filter (fun p ↦ a.factorization p = 1 ∧ p ∣ b) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp ⟨_, hpb⟩
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpb)
  simp [squarefreeProgressionDensity, ha, hsq, hfilt]

private lemma one_sub_inv_sq_pos_of_mem_primeFactors {a p : ℕ} (hp : p ∈ a.primeFactors) :
    0 < 1 - 1 / (p : ℝ) ^ 2 := by
  have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp_sq : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  rw [sub_pos, div_lt_one (by positivity)]
  exact hp_sq

private lemma one_sub_inv_pos_of_mem_primeFactors {a p : ℕ} (hp : p ∈ a.primeFactors) :
    0 < 1 - 1 / (p : ℝ) := by
  have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [sub_pos, div_lt_one (by positivity)]
  exact hp2

/-- `Nat.squarefreeProgressionDensity` is strictly positive whenever $a \neq 0$ and
$\gcd(a, b)$ is square-free. -/
lemma squarefreeProgressionDensity_pos {a b : ℕ} (ha : a ≠ 0) (hb : Squarefree (Nat.gcd a b)) :
    0 < squarefreeProgressionDensity a b := by
  rw [squarefreeProgressionDensity_def, ite_eq_left ⟨ha, hb⟩]
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hlead : (0 : ℝ) < (6 / Real.pi ^ 2) / (a : ℝ) := by positivity
  have hprod1 : 0 < ∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹ :=
    Finset.prod_pos fun p hp ↦ inv_pos.mpr (one_sub_inv_sq_pos_of_mem_primeFactors hp)
  have hprod2 :
      0 < ∏ p ∈ a.primeFactors.filter (fun p ↦ a.factorization p = 1 ∧ p ∣ b),
        (1 - 1 / (p : ℝ)) :=
    Finset.prod_pos fun p hp ↦
      one_sub_inv_pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact mul_pos (mul_pos hlead hprod1) hprod2

/-- `Nat.squarefreeProgressionDensity` is everywhere nonnegative. -/
lemma squarefreeProgressionDensity_nonneg (a b : ℕ) :
    0 ≤ squarefreeProgressionDensity a b := by
  by_cases h : a ≠ 0 ∧ Squarefree (Nat.gcd a b)
  · exact (squarefreeProgressionDensity_pos h.1 h.2).le
  · simp [squarefreeProgressionDensity, h]

/-! ### Section 2: Degenerate progressions, Möbius sieve, and congruence counting -/

/-- When $a \neq 0$ and $\gcd(a, b)$ is not square-free, no natural number congruent to
$b \pmod{a}$ is square-free. -/
theorem not_squarefree_of_modEq_of_not_squarefree_gcd {a b : ℕ} (ha : a ≠ 0)
    (hb : ¬ Squarefree (Nat.gcd a b)) :
    {n : ℕ | Squarefree n ∧ n ≡ b [MOD a]} = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn hmod
  have hgcd0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  rw [Squarefree, not_forall] at hb
  obtain ⟨d, hd⟩ := hb
  rw [not_imp] at hd
  have hd0 : d ≠ 0 := fun h0 ↦ hgcd0 (zero_dvd_iff.mp (by simpa [h0] using hd.1))
  have hd1 : d ≠ 1 := fun h1 ↦ hd.2 (h1 ▸ isUnit_one)
  have hge2 : 2 ≤ d := by omega
  have hda : d * d ∣ a := hd.1.trans (Nat.gcd_dvd_left a b)
  have hdb : d * d ∣ b := hd.1.trans (Nat.gcd_dvd_right a b)
  have hdn : d * d ∣ n := (Nat.ModEq.dvd_iff (hmod.of_dvd hda) dvd_rfl).mpr hdb
  have hd_eq_one : d = 1 := Nat.isUnit_iff.mp (hn d hdn)
  omega

private lemma dvd_sqfreeRoot_iff_sq_dvd {n d : ℕ} :
    d ^ 2 ∣ n ↔ d ∣ PaperLib.Nat.sqfreeRoot n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · conv at h => rhs; rw [← PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore n]
    exact PaperLib.Nat.dvd_of_sq_dvd_sq_mul_of_squarefree
      (PaperLib.Nat.squarefree_sqfreeCore n) h
  · calc d ^ 2 ∣ PaperLib.Nat.sqfreeRoot n ^ 2 := pow_dvd_pow_of_dvd h 2
      _ ∣ PaperLib.Nat.sqfreeRoot n ^ 2 * PaperLib.Nat.sqfreeCore n := dvd_mul_right _ _
      _ = n := PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore n

private lemma squarefree_iff_sqfreeRoot_eq_one {n : ℕ} :
    Squarefree n ↔ PaperLib.Nat.sqfreeRoot n = 1 := by
  refine ⟨PaperLib.Nat.sqfreeRoot_of_squarefree, fun h ↦ ?_⟩
  rw [← PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore n, h, one_pow, one_mul]
  exact PaperLib.Nat.squarefree_sqfreeCore n

private lemma filter_sq_dvd_eq_divisors_sqfreeRoot {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    (Finset.Icc 1 M).filter (fun d ↦ d ^ 2 ∣ n) = (PaperLib.Nat.sqfreeRoot n).divisors := by
  have hroot_pos : 0 < PaperLib.Nat.sqfreeRoot n := PaperLib.Nat.sqfreeRoot_pos hn1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, dvd_sqfreeRoot_iff_sq_dvd,
    hroot_pos.ne', ne_eq, not_false_eq_true, and_true]
  refine ⟨fun h ↦ h.2, fun hd ↦ ⟨⟨?_, ?_⟩, hd⟩⟩
  · exact Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact hroot_pos.ne' (zero_dvd_iff.mp hd)
  · exact (Nat.le_of_dvd hroot_pos hd).trans ((PaperLib.Nat.sqfreeRoot_le n).trans hnM)

private lemma sum_filter_sq_dvd_moebius {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    (∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ d ^ 2 ∣ n), (ArithmeticFunction.moebius d : ℝ)) =
      if Squarefree n then 1 else 0 := by
  rw [filter_sq_dvd_eq_divisors_sqfreeRoot hn1 hnM]
  simp only [squarefree_iff_sqfreeRoot_eq_one]
  have hsum :
      (∑ d ∈ (PaperLib.Nat.sqfreeRoot n).divisors, (ArithmeticFunction.moebius d : ℤ)) =
        if PaperLib.Nat.sqfreeRoot n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  split_ifs with h
  · rw [ite_eq_left h] at hsum; exact_mod_cast hsum
  · rw [ite_eq_right h] at hsum; exact_mod_cast hsum

private lemma sum_squarefree_modEq_Icc (a b M : ℕ) :
    (((Finset.Icc 1 M).filter (fun n ↦ Squarefree n ∧ n ≡ b [MOD a])).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        (((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ) := by
  have hfilter :
      (Finset.Icc 1 M).filter (fun n ↦ Squarefree n ∧ n ≡ b [MOD a]) =
        ((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a])).filter Squarefree := by
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  have hterm : ∀ n ∈ (Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a]),
      ((if Squarefree n then 1 else 0 : ℕ) : ℝ) =
        ∑ d ∈ Finset.Icc 1 M,
          if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    intro n hn
    have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    rw [← Finset.sum_filter, sum_filter_sq_dvd_moebius hn_Icc.1 hn_Icc.2]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hinner : (Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n) =
      ((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a])).filter (fun n ↦ d ^ 2 ∣ n) := by
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hinner, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp

private lemma card_Icc_dvd_eq_div {M m : ℕ} (hm : 0 < m) :
    ((Finset.Icc 1 M).filter (fun n ↦ m ∣ n)).card = M / m := by
  have himg : (Finset.Icc 1 M).filter (fun n ↦ m ∣ n) =
      (Finset.Icc 1 (M / m)).image (fun q ↦ q * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hn1, hnM⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨Nat.pos_of_ne_zero fun hq0 ↦ by subst hq0; omega, ?_⟩, mul_comm q m⟩
      rw [mul_comm] at hnM
      exact (Nat.le_div_iff_mul_le hm).mpr hnM
    · rintro ⟨q, ⟨hq1, hqM⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hq1 hm, (Nat.le_div_iff_mul_le hm).mp hqM⟩, ⟨q, mul_comm q m⟩⟩
  rw [himg, Finset.card_image_of_injective _ (mul_left_injective₀ hm.ne'), Nat.card_Icc,
    Nat.add_sub_cancel]

private lemma card_Icc_modEq_eq_div_add {M L r : ℕ} (hL : 0 < L) (hr : r < L) :
    ((Finset.Icc 1 M).filter (fun n ↦ n % L = r)).card =
      if r = 0 then M / L else if M < r then 0 else (M - r) / L + 1 := by
  split_ifs with hr0 hMr
  · subst hr0
    have hcongr : (Finset.Icc 1 M).filter (fun n ↦ n % L = 0) =
        (Finset.Icc 1 M).filter (fun n ↦ L ∣ n) := by
      ext n; simp [Nat.dvd_iff_mod_eq_zero]
    rw [hcongr, card_Icc_dvd_eq_div hL]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn hmod
    have hn_le : n ≤ M := (Finset.mem_Icc.mp hn).2
    have hn_lt : n < L := lt_of_le_of_lt hn_le (lt_trans hMr hr)
    rw [Nat.mod_eq_of_lt hn_lt] at hmod
    omega
  · have hMr_le : r ≤ M := not_lt.mp hMr
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have himg : (Finset.Icc 1 M).filter (fun n ↦ n % L = r) =
        (Finset.range ((M - r) / L + 1)).image (fun q ↦ q * L + r) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨_, hnM⟩, hmod⟩
        have hdiv := Nat.div_add_mod n L
        rw [hmod, Nat.mul_comm] at hdiv
        refine ⟨n / L, ?_, by linarith⟩
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hL]
        omega
      · rintro ⟨q, hq, rfl⟩
        have hqm : q * L ≤ M - r := (Nat.le_div_iff_mul_le hL).mp (Nat.lt_succ_iff.mp hq)
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
    rw [himg, Finset.card_image_of_injective _ (fun q₁ q₂ h ↦ ?_), Finset.card_range]
    exact mul_right_cancel₀ hL.ne' (by omega : q₁ * L = q₂ * L)

private lemma abs_card_Icc_modEq_sub_div_le_one (M L r : ℕ) (hL : 0 < L) :
    |(((Finset.Icc 1 M).filter (fun n ↦ n ≡ r [MOD L])).card : ℝ) - (M : ℝ) / (L : ℝ)| ≤ 1 := by
  have hcongr : (Finset.Icc 1 M).filter (fun n ↦ n ≡ r [MOD L]) =
      (Finset.Icc 1 M).filter (fun n ↦ n % L = r % L) := by
    ext n; simp only [Finset.mem_filter]; rfl
  rw [hcongr, card_Icc_modEq_eq_div_add hL (Nat.mod_lt r hL)]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hdiv_le : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    exact_mod_cast Nat.div_mul_le_self M L
  have hlt_div : (M : ℝ) / (L : ℝ) < ((M / L : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hL_pos]
    have hdm := Nat.div_add_mod M L
    have hrem := Nat.mod_lt M hL
    have hcast : (M : ℝ) < ((M / L : ℕ) : ℝ) * L + L := by exact_mod_cast (by nlinarith)
    linarith
  split_ifs with hr0 hMr
  · rw [abs_le]; constructor <;> linarith
  · have hM_lt_L : M < L := lt_of_lt_of_le hMr (Nat.mod_lt r hL).le
    have hML_lt : (M : ℝ) / (L : ℝ) < 1 := (div_lt_one hL_pos).mpr (by exact_mod_cast hM_lt_L)
    rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact hML_lt.le
  · have hlo : M / L ≤ (M - r % L) / L + 1 := by
      have hrem := (Nat.mod_lt r hL).le
      calc M / L ≤ ((M - r % L) + L) / L := Nat.div_le_div_right (by omega)
        _ = (M - r % L) / L + 1 := Nat.add_div_right (M - r % L) hL
    have hhi : (M - r % L) / L + 1 ≤ M / L + 1 :=
      Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le M _)) 1
    have hlo' : ((M / L : ℕ) : ℝ) ≤ (((M - r % L) / L + 1 : ℕ) : ℝ) := by exact_mod_cast hlo
    have hhi' : (((M - r % L) / L + 1 : ℕ) : ℝ) ≤ ((M / L : ℕ) : ℝ) + 1 := by
      exact_mod_cast hhi
    rw [abs_le]; constructor <;> linarith

private lemma card_Icc_modEq_and_dvd_eq_zero_of_not_dvd {a b d M : ℕ}
    (hndvd : ¬ Nat.gcd a (d ^ 2) ∣ b) :
    ((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _ ⟨hmod, hdvd⟩
  exact hndvd ((Nat.ModEq.dvd_iff (hmod.of_dvd (Nat.gcd_dvd_left a (d ^ 2))) dvd_rfl).mp
    ((Nat.gcd_dvd_right a (d ^ 2)).trans hdvd))

private lemma abs_card_Icc_modEq_and_dvd_sub_le_one {a b d M : ℕ} (ha : a ≠ 0) (hd : 0 < d)
    (hgcd : Nat.gcd a (d ^ 2) ∣ b) :
    |(((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ) -
        (M : ℝ) / (Nat.lcm a (d ^ 2) : ℝ)| ≤ 1 := by
  have hL_pos : 0 < Nat.lcm a (d ^ 2) := Nat.lcm_pos (Nat.pos_of_ne_zero ha) (pow_pos hd 2)
  have hmod_gcd : b ≡ 0 [MOD Nat.gcd a (d ^ 2)] := Nat.modEq_zero_iff_dvd.mpr hgcd
  let r := (Nat.chineseRemainder' hmod_gcd).val
  have hr_prop := (Nat.chineseRemainder' hmod_gcd).property
  have hcongr : (Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n) =
      (Finset.Icc 1 M).filter (fun n ↦ n ≡ r [MOD Nat.lcm a (d ^ 2)]) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hn, hna, hnd⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hnl⟩ ↦ ⟨hn, ?_, ?_⟩⟩
    · rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
      exact ⟨hna.trans hr_prop.1.symm, (Nat.modEq_zero_iff_dvd.mpr hnd).trans hr_prop.2.symm⟩
    · rw [← Nat.modEq_and_modEq_iff_modEq_lcm] at hnl
      exact hnl.1.trans hr_prop.1
    · rw [← Nat.modEq_and_modEq_iff_modEq_lcm] at hnl
      exact Nat.modEq_zero_iff_dvd.mp (hnl.2.trans hr_prop.2)
  rw [hcongr]
  exact abs_card_Icc_modEq_sub_div_le_one M (Nat.lcm a (d ^ 2)) r hL_pos

private lemma sum_Ioc_telescoping (Z M : ℕ) (hZM : Z ≤ M) :
    ∑ d ∈ Finset.Ioc Z M, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
      1 / (Z : ℝ) - 1 / (M : ℝ) := by
  induction M, hZM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc Z (k + 1) = insert (k + 1) (Finset.Ioc Z k) := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Ioc Z k := by simp
    rw [hIoc, Finset.sum_insert hnot, ih, Nat.add_sub_cancel]
    ring

private lemma sum_Ioc_one_div_sq_le (Z M : ℕ) (hZ : 0 < Z) :
    ∑ d ∈ Finset.Ioc Z M, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (Z : ℝ) := by
  by_cases hZM : Z ≤ M
  · have hterm : ∀ d ∈ Finset.Ioc Z M,
        (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
      intro d hd
      have hd_gt : Z < d := (Finset.mem_Ioc.mp hd).1
      have hd2 : 2 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := by positivity
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      rw [hcast]
      have hsub : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd_sub_pos.ne'
        field_simp
        ring
      rw [hsub]
      refine one_div_le_one_div_of_le (mul_pos hd_pos hd_sub_pos) ?_
      nlinarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [sum_Ioc_telescoping Z M hZM] at hsum_le
    linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-! ### Section 3: Sieve convergence and Euler product evaluation -/

private noncomputable def sqfreeModTerm (a b d : ℕ) : ℝ :=
  if d = 0 then 0 else
    if Nat.gcd a (d ^ 2) ∣ b then (ArithmeticFunction.moebius d : ℝ) / (Nat.lcm a (d ^ 2) : ℝ)
    else 0

private lemma abs_moebius_cast_le_one (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

private lemma norm_sqfreeModTerm_le {a b d : ℕ} (ha : a ≠ 0) :
    ‖sqfreeModTerm a b d‖ ≤ 1 / (d : ℝ) ^ 2 := by
  rw [Real.norm_eq_abs, sqfreeModTerm]
  split_ifs with hd0 hgcd
  · subst hd0; simp
  · have hL_pos : 0 < Nat.lcm a (d ^ 2) :=
      Nat.lcm_pos (Nat.pos_of_ne_zero ha) (pow_pos (Nat.pos_of_ne_zero hd0) 2)
    have hd_sq_le : (d : ℝ) ^ 2 ≤ (Nat.lcm a (d ^ 2) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hL_pos (Nat.dvd_lcm_right a (d ^ 2))
    rw [abs_div, Nat.abs_cast]
    calc |(ArithmeticFunction.moebius d : ℝ)| / (Nat.lcm a (d ^ 2) : ℝ)
      _ ≤ 1 / (Nat.lcm a (d ^ 2) : ℝ) :=
          div_le_div_of_nonneg_right (abs_moebius_cast_le_one d) (by positivity)
      _ ≤ 1 / (d : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) hd_sq_le
  · rw [abs_zero]
    positivity

private lemma summable_sqfreeModTerm {a b : ℕ} (ha : a ≠ 0) :
    Summable (sqfreeModTerm a b) :=
  Summable.of_norm_bounded hasSum_zeta_two.summable fun _ ↦ norm_sqfreeModTerm_le ha

private noncomputable def moebiusCongruenceSum (a b M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) *
    (((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ)

private lemma abs_head_moebius_sum_sub_le {a b M Z : ℕ} (ha : a ≠ 0) :
    |moebiusCongruenceSum a b M (Finset.Icc 1 Z) -
        (M : ℝ) * ∑ d ∈ Finset.Icc 1 Z, sqfreeModTerm a b d| ≤ (Z : ℝ) := by
  have hdiff_eq :
      moebiusCongruenceSum a b M (Finset.Icc 1 Z) -
          (M : ℝ) * ∑ d ∈ Finset.Icc 1 Z, sqfreeModTerm a b d =
        ∑ d ∈ Finset.Icc 1 Z, ((ArithmeticFunction.moebius d : ℝ) *
          (((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ) -
          (M : ℝ) * sqfreeModTerm a b d) := by
    simp only [moebiusCongruenceSum, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hdiff_eq]
  calc |∑ d ∈ Finset.Icc 1 Z, _|
    _ ≤ ∑ d ∈ Finset.Icc 1 Z, |(ArithmeticFunction.moebius d : ℝ) *
        (((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ) -
        (M : ℝ) * sqfreeModTerm a b d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 Z, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
        rw [sqfreeModTerm, ite_eq_right hd_pos.ne']
        by_cases hgcd : Nat.gcd a (d ^ 2) ∣ b
        · rw [ite_eq_left hgcd]
          have hfac : (ArithmeticFunction.moebius d : ℝ) *
              (((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ) -
              (M : ℝ) * ((ArithmeticFunction.moebius d : ℝ) / (Nat.lcm a (d ^ 2) : ℝ)) =
              (ArithmeticFunction.moebius d : ℝ) *
                ((((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ) -
                  (M : ℝ) / (Nat.lcm a (d ^ 2) : ℝ)) := by ring
          rw [hfac, abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| * _
            _ ≤ 1 * 1 := mul_le_mul (abs_moebius_cast_le_one d)
                (abs_card_Icc_modEq_and_dvd_sub_le_one ha hd_pos hgcd)
                (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · rw [ite_eq_right hgcd, card_Icc_modEq_and_dvd_eq_zero_of_not_dvd hgcd]
          simp
    _ = (Z : ℝ) := by simp [Nat.card_Icc]

private lemma abs_tail_moebius_sum_le (a b M Z : ℕ) (hZ : 0 < Z) :
    |moebiusCongruenceSum a b M (Finset.Ioc Z M)| ≤ (M : ℝ) / (Z : ℝ) := by
  calc |moebiusCongruenceSum a b M (Finset.Ioc Z M)|
    _ ≤ ∑ d ∈ Finset.Ioc Z M, |(ArithmeticFunction.moebius d : ℝ) *
        (((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ)| := by
        simp only [moebiusCongruenceSum]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Ioc Z M, (M : ℝ) * (1 / (d : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le Z) (Finset.mem_Ioc.mp hd).1
        rw [abs_mul, Nat.abs_cast]
        have hcard_le :
            (((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ) ≤
              (M : ℝ) / (d : ℝ) ^ 2 := by
          have hc1 : ((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card ≤
              M / d ^ 2 :=
            (Finset.card_le_card fun _ hn ↦ by
              simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩).trans_eq
              (card_Icc_dvd_eq_div (pow_pos hd_pos 2))
          have hc2 : ((M / d ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self M (d ^ 2)
          exact (Nat.cast_le.mpr hc1).trans hc2
        calc |(ArithmeticFunction.moebius d : ℝ)| *
            (((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ)
          _ ≤ 1 * ((M : ℝ) / (d : ℝ) ^ 2) :=
              mul_le_mul (abs_moebius_cast_le_one d) hcard_le (Nat.cast_nonneg _) zero_le_one
          _ = (M : ℝ) * (1 / (d : ℝ) ^ 2) := by ring
    _ = (M : ℝ) * ∑ d ∈ Finset.Ioc Z M, (1 : ℝ) / (d : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * (1 / (Z : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_one_div_sq_le Z M hZ) (Nat.cast_nonneg M)
    _ = (M : ℝ) / (Z : ℝ) := by ring

private lemma abs_Icc_card_div_sub_sum_le {a b M : ℕ} (ha : a ≠ 0) (hM : 1 ≤ M) :
    let Z := Nat.sqrt (Nat.sqrt M)
    |(((Finset.Icc 1 M).filter (fun n ↦ Squarefree n ∧ n ≡ b [MOD a])).card : ℝ) / (M : ℝ) -
        ∑ d ∈ Finset.Icc 1 Z, sqfreeModTerm a b d| ≤ 2 / (Z : ℝ) := by
  intro Z
  -- Step 1: Establish `1 ≤ Z ≤ M` and `Z ^ 4 ≤ M`, then split `[1, M]` at `Z`.
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hZ1 : 1 ≤ Z := Nat.le_sqrt.mpr (by simpa using Nat.le_sqrt.mpr (by simpa using hM))
  have hZ_sq : Z ^ 2 ≤ Nat.sqrt M := by simpa [sq] using Nat.sqrt_le (Nat.sqrt M)
  have hZ4 : Z ^ 4 ≤ M := by
    calc Z ^ 4 = (Z ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt M) ^ 2 := Nat.pow_le_pow_left hZ_sq 2
      _ ≤ M := by simpa [sq] using Nat.sqrt_le M
  have hZM : Z ≤ M := (Nat.le_self_pow (by decide : 4 ≠ 0) Z).trans hZ4
  have hIcc_split : Finset.Icc 1 M = Finset.Icc 1 Z ∪ Finset.Ioc Z M := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 Z) (Finset.Ioc Z M) := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    have h1 := (Finset.mem_Icc.mp hd₁).2
    have h2 := (Finset.mem_Ioc.mp hd₂).1
    omega
  have hsum_split :
      ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        (((Finset.Icc 1 M).filter (fun n ↦ n ≡ b [MOD a] ∧ d ^ 2 ∣ n)).card : ℝ) =
      moebiusCongruenceSum a b M (Finset.Icc 1 Z) +
        moebiusCongruenceSum a b M (Finset.Ioc Z M) := by
    simp only [moebiusCongruenceSum, ← Finset.sum_union hIcc_disj, ← hIcc_split]
  rw [sum_squarefree_modEq_Icc, hsum_split]
  -- Step 2: Combine the head error (`≤ Z`) and tail error (`≤ M / Z`).
  set head := moebiusCongruenceSum a b M (Finset.Icc 1 Z)
  set tail := moebiusCongruenceSum a b M (Finset.Ioc Z M)
  set mainSum := ∑ d ∈ Finset.Icc 1 Z, sqfreeModTerm a b d
  have hhead := abs_head_moebius_sum_sub_le (a := a) (b := b) (M := M) (Z := Z) ha
  have htail := abs_tail_moebius_sum_le a b M Z hZ1
  -- Step 3: Divide by `M` and use `Z ^ 4 ≤ M` to bound `Z / M ≤ 1 / Z`.
  have hZM_bound : (Z : ℝ) / (M : ℝ) ≤ 1 / (Z : ℝ) := by
    have hZ_pos' : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ1
    have hZ4' : (Z : ℝ) ^ 4 ≤ (M : ℝ) := by exact_mod_cast hZ4
    have h1 : (1 : ℝ) ≤ Z := by exact_mod_cast hZ1
    have hZ2 : (1 : ℝ) ≤ (Z : ℝ) ^ 2 := by nlinarith
    have hZ2_le : (Z : ℝ) ^ 2 ≤ (Z : ℝ) ^ 4 := by
      calc (Z : ℝ) ^ 2 = (Z : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (Z : ℝ) ^ 2 * (Z : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
        _ = (Z : ℝ) ^ 4 := by ring
    rw [div_le_div_iff₀ hM_pos hZ_pos']
    nlinarith
  have hsplit : (head + tail) / (M : ℝ) - mainSum =
      (head - (M : ℝ) * mainSum) / (M : ℝ) + tail / (M : ℝ) := by
    field_simp; ring
  rw [hsplit]
  calc |(head - (M : ℝ) * mainSum) / (M : ℝ) + tail / (M : ℝ)|
    _ ≤ |(head - (M : ℝ) * mainSum) / (M : ℝ)| + |tail / (M : ℝ)| := abs_add_le _ _
    _ = |head - (M : ℝ) * mainSum| / (M : ℝ) + |tail| / (M : ℝ) := by
        rw [abs_div, abs_div, abs_of_pos hM_pos]
    _ ≤ (Z : ℝ) / (M : ℝ) + ((M : ℝ) / (Z : ℝ)) / (M : ℝ) := by gcongr
    _ ≤ 1 / (Z : ℝ) + 1 / (Z : ℝ) := by
        have hMZ : ((M : ℝ) / (Z : ℝ)) / (M : ℝ) = 1 / (Z : ℝ) := by field_simp
        linarith [hZM_bound]
    _ = 2 / (Z : ℝ) := by ring

private lemma abs_natInitialDensity_sub_Icc_card_div_le (a b M : ℕ) (hM : 1 ≤ M) :
    let S : Set ℕ := {n : ℕ | Squarefree n ∧ n ≡ b [MOD a]}
    |ProbabilityTheory.natInitialDensity S M -
        (((Finset.Icc 1 M).filter (fun n ↦ Squarefree n ∧ n ≡ b [MOD a])).card : ℝ) / (M : ℝ)| ≤
      1 / (M : ℝ) := by
  classical
  intro S
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter]
  have hsub1 : (Finset.range M).filter (· ∈ S) ⊆
      (Finset.Icc 1 M).filter (fun n ↦ Squarefree n ∧ n ≡ b [MOD a]) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hn.1.le⟩, hn.2⟩
  have hsub2 : (Finset.Icc 1 M).filter (fun n ↦ Squarefree n ∧ n ≡ b [MOD a]) ⊆
      insert M ((Finset.range M).filter (· ∈ S)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases lt_or_eq_of_le hn.1.2 with hlt | hmeq
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hn.2⟩)
    · rw [hmeq]; exact Finset.mem_insert_self M _
  have hc1' : (((Finset.range M).filter (· ∈ S)).card : ℝ) ≤
      (((Finset.Icc 1 M).filter (fun n ↦ Squarefree n ∧ n ≡ b [MOD a])).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub1
  have hc2' : (((Finset.Icc 1 M).filter (fun n ↦ Squarefree n ∧ n ≡ b [MOD a])).card : ℝ) ≤
      (((Finset.range M).filter (· ∈ S)).card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
  rw [abs_le, ← sub_div]
  constructor
  · rw [← neg_div, div_le_div_iff_of_pos_right hM_pos]; linarith
  · rw [div_le_div_iff_of_pos_right hM_pos]; linarith

private lemma tendsto_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  exact ⟨K ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩

private lemma tendsto_natInitialDensity_sqfree_modEq_tsum {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    Tendsto (ProbabilityTheory.natInitialDensity {n : ℕ | Squarefree n ∧ n ≡ b [MOD a]})
      atTop (𝓝 (∑' d : ℕ, sqfreeModTerm a b d)) := by
  let S : Set ℕ := {n : ℕ | Squarefree n ∧ n ≡ b [MOD a]}
  let Z : ℕ → ℕ := fun M ↦ Nat.sqrt (Nat.sqrt M)
  have hZ_tend : Tendsto Z atTop atTop := tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  have hsum_tend :
      Tendsto (fun M ↦ ∑ d ∈ Finset.Icc 1 (Z M), sqfreeModTerm a b d) atTop
        (𝓝 (∑' d : ℕ, sqfreeModTerm a b d)) := by
    have h0 := (summable_sqfreeModTerm (a := a) (b := b) ha).hasSum.tendsto_sum_nat
    refine (h0.comp (tendsto_add_atTop_nat 1 |>.comp hZ_tend)).congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    have hrange : Finset.range (Z M + 1) = insert 0 (Finset.Icc 1 (Z M)) := by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), sqfreeModTerm, ite_eq_left rfl, zero_add]
  have herr_tend : Tendsto (fun M : ℕ ↦ 2 / (Z M : ℝ) + 1 / (M : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M ↦ 2 / (Z M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hZ_tend)
    have h2 : Tendsto (fun M : ℕ ↦ 1 / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    simpa using h1.add h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hsum_tend herr_tend
  obtain ⟨M₁, hM₁⟩ := hsum_tend (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := herr_tend (ε / 2) (by linarith)
  refine ⟨max 1 (max M₁ M₂), fun M hM ↦ ?_⟩
  have h1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hm1 : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hm2 : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hdist1 := abs_natInitialDensity_sub_Icc_card_div_le a b M h1
  have hdist2 := abs_Icc_card_div_sub_sum_le (a := a) (b := b) ha h1
  have hdist3 : |∑ d ∈ Finset.Icc 1 (Z M), sqfreeModTerm a b d - ∑' d : ℕ, sqfreeModTerm a b d| <
      ε / 2 := by simpa [Real.dist_eq] using hM₁ M hm1
  have hdist4 : 2 / (Z M : ℝ) + 1 / (M : ℝ) < ε / 2 := by
    have hlt := hM₂ M hm2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt
  rw [Real.dist_eq]
  set iccDiv : ℝ :=
    (((Finset.Icc 1 M).filter (fun n ↦ Squarefree n ∧ n ≡ b [MOD a])).card : ℝ) / (M : ℝ)
  have htri1 := abs_sub_le (ProbabilityTheory.natInitialDensity S M) iccDiv
    (∑' d : ℕ, sqfreeModTerm a b d)
  have htri2 := abs_sub_le iccDiv (∑ d ∈ Finset.Icc 1 (Z M), sqfreeModTerm a b d)
    (∑' d : ℕ, sqfreeModTerm a b d)
  linarith

private noncomputable def sqfreeEulerFactor (a b d : ℕ) : ℝ :=
  if d = 0 then 0 else
    if Nat.gcd a (d ^ 2) ∣ b then
      (ArithmeticFunction.moebius d : ℝ) * (Nat.gcd a (d ^ 2) : ℝ) / (d : ℝ) ^ 2
    else 0

private lemma mul_sqfreeModTerm_eq_sqfreeEulerFactor {a b d : ℕ} (ha : a ≠ 0) :
    (a : ℝ) * sqfreeModTerm a b d = sqfreeEulerFactor a b d := by
  rw [sqfreeModTerm, sqfreeEulerFactor]
  split_ifs with hd0 hgcd
  · simp
  · have hL_ne : (Nat.lcm a (d ^ 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.lcm_pos (Nat.pos_of_ne_zero ha)
        (pow_pos (Nat.pos_of_ne_zero hd0) 2)).ne'
    have hd_ne : (d : ℝ) ^ 2 ≠ 0 := by positivity
    have hgl : (Nat.gcd a (d ^ 2) : ℝ) * (Nat.lcm a (d ^ 2) : ℝ) = (a : ℝ) * (d : ℝ) ^ 2 := by
      exact_mod_cast Nat.gcd_mul_lcm a (d ^ 2)
    rw [mul_div_assoc', div_eq_div_iff hL_ne hd_ne]
    calc (a : ℝ) * (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ 2
      _ = (ArithmeticFunction.moebius d : ℝ) * ((a : ℝ) * (d : ℝ) ^ 2) := by ring
      _ = (ArithmeticFunction.moebius d : ℝ) *
          ((Nat.gcd a (d ^ 2) : ℝ) * (Nat.lcm a (d ^ 2) : ℝ)) := by rw [← hgl]
      _ = (ArithmeticFunction.moebius d : ℝ) * (Nat.gcd a (d ^ 2) : ℝ) *
          (Nat.lcm a (d ^ 2) : ℝ) := by ring
  · simp

private lemma sqfreeEulerFactor_mul_of_coprime (a b : ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    sqfreeEulerFactor a b (m * n) = sqfreeEulerFactor a b m * sqfreeEulerFactor a b n := by
  by_cases hm0 : m = 0
  · subst hm0; simp [sqfreeEulerFactor]
  by_cases hn0 : n = 0
  · subst hn0; simp [sqfreeEulerFactor]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  have hsq_cop : Nat.Coprime (m ^ 2) (n ^ 2) := hmn.pow 2 2
  have hgcd_eq : Nat.gcd a ((m * n) ^ 2) = Nat.gcd a (m ^ 2) * Nat.gcd a (n ^ 2) := by
    rw [mul_pow, hsq_cop.gcd_mul a]
  have hcop_g : Nat.Coprime (Nat.gcd a (m ^ 2)) (Nat.gcd a (n ^ 2)) :=
    (hsq_cop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
      (Nat.gcd_dvd_right _ _)
  have hdiv_iff :
      Nat.gcd a ((m * n) ^ 2) ∣ b ↔ Nat.gcd a (m ^ 2) ∣ b ∧ Nat.gcd a (n ^ 2) ∣ b := by
    rw [hgcd_eq]
    exact ⟨fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun ⟨h1, h2⟩ ↦ hcop_g.mul_dvd_of_dvd_of_dvd h1 h2⟩
  rw [sqfreeEulerFactor, ite_eq_right hmn0, sqfreeEulerFactor, ite_eq_right hm0,
    sqfreeEulerFactor, ite_eq_right hn0]
  by_cases hm_dvd : Nat.gcd a (m ^ 2) ∣ b
  · by_cases hn_dvd : Nat.gcd a (n ^ 2) ∣ b
    · have hmn_dvd : Nat.gcd a ((m * n) ^ 2) ∣ b := hdiv_iff.mpr ⟨hm_dvd, hn_dvd⟩
      rw [ite_eq_left hmn_dvd, ite_eq_left hm_dvd, ite_eq_left hn_dvd]
      have hmoeb : (ArithmeticFunction.moebius (m * n) : ℝ) =
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius n : ℝ) := by
        exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn
      rw [hmoeb, hgcd_eq]; push_cast; ring
    · have hmn_ndvd : ¬ Nat.gcd a ((m * n) ^ 2) ∣ b := fun h ↦ hn_dvd (hdiv_iff.mp h).2
      rw [ite_eq_right hmn_ndvd, ite_eq_left hm_dvd, ite_eq_right hn_dvd, mul_zero]
  · have hmn_ndvd : ¬ Nat.gcd a ((m * n) ^ 2) ∣ b := fun h ↦ hm_dvd (hdiv_iff.mp h).1
    rw [ite_eq_right hmn_ndvd, ite_eq_right hm_dvd, zero_mul]

private lemma summable_norm_sqfreeEulerFactor {a b : ℕ} (ha : a ≠ 0) :
    Summable (fun d ↦ ‖sqfreeEulerFactor a b d‖) := by
  have hsum_a : Summable (fun d : ℕ ↦ (a : ℝ) * (1 / (d : ℝ) ^ 2)) :=
    hasSum_zeta_two.summable.mul_left (a : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hsum_a
  rw [← mul_sqfreeModTerm_eq_sqfreeEulerFactor ha, norm_mul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_sqfreeModTerm_le ha) (Nat.cast_nonneg _)

private lemma tsum_prime_pow_sqfreeEulerFactor (a b : ℕ) (p : Nat.Primes) :
    (∑' e : ℕ, sqfreeEulerFactor a b ((p : ℕ) ^ e)) = 1 + sqfreeEulerFactor a b (p : ℕ) := by
  have hzero : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) → sqfreeEulerFactor a b ((p : ℕ) ^ e) = 0 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have he2 : 2 ≤ e := by omega
    have hnsq : ¬ Squarefree ((p : ℕ) ^ e) := fun hsq ↦ by
      have hp_dvd : (p : ℕ) * (p : ℕ) ∣ (p : ℕ) ^ e := by
        rw [← sq]; exact pow_dvd_pow (p : ℕ) he2
      exact p.prop.one_lt.ne' (Nat.isUnit_iff.mp (hsq (p : ℕ) hp_dvd))
    rw [sqfreeEulerFactor]
    split_ifs with h0 hgcd
    · rfl
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    · rfl
  rw [tsum_eq_sum hzero, Finset.sum_pair zero_ne_one, pow_zero, pow_one]
  simp [sqfreeEulerFactor]

private lemma one_add_sqfreeEulerFactor_prime {a b : ℕ} (ha : a ≠ 0)
    (hb : Squarefree (Nat.gcd a b)) {p : ℕ} (hp : p.Prime) :
    1 + sqfreeEulerFactor a b p =
      if p ∈ a.primeFactors then
        if a.factorization p = 1 ∧ p ∣ b then 1 - 1 / (p : ℝ) else 1
      else 1 - 1 / (p : ℝ) ^ 2 := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hp_cast_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  have hmoeb : (ArithmeticFunction.moebius p : ℝ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime hp]; norm_num
  by_cases hmem : p ∈ a.primeFactors
  · rw [ite_eq_left hmem]
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hmem
    have hfac_pos : 0 < a.factorization p := hp.factorization_pos_of_dvd ha hpa
    by_cases hfac1 : a.factorization p = 1
    · have hnp2a : ¬ p ^ 2 ∣ a := fun hdvd ↦ by
        have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp_ne) ha).mpr hdvd p
        simp only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          hp.factorization_self, mul_one] at hle
        omega
      have hgcd_eq : Nat.gcd a (p ^ 2) = p := by
        obtain ⟨k, hk2, hkeq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right a (p ^ 2))
        have hpdvd : p ∣ Nat.gcd a (p ^ 2) := Nat.dvd_gcd hpa (dvd_pow_self p (by decide : 2 ≠ 0))
        rw [hkeq] at hpdvd ⊢
        rcases Nat.lt_or_ge k 1 with hk0 | hk1
        · have hk_eq : k = 0 := by omega
          subst hk_eq; rw [pow_zero] at hpdvd; exact absurd hpdvd hp.not_dvd_one
        · rcases eq_or_lt_of_le hk2 with rfl | hk_lt2
          · exfalso; apply hnp2a
            have hgd : Nat.gcd a (p ^ 2) ∣ a := Nat.gcd_dvd_left a (p ^ 2)
            rwa [hkeq] at hgd
          · have hk_eq : k = 1 := by omega
            subst hk_eq; rw [pow_one]
      rw [sqfreeEulerFactor, ite_eq_right hp_ne, hgcd_eq]
      by_cases hpb : p ∣ b
      · rw [ite_eq_left hpb, ite_eq_left ⟨hfac1, hpb⟩, hmoeb]; field_simp; ring
      · rw [ite_eq_right hpb, ite_eq_right (fun h ↦ hpb h.2), add_zero]
    · have hfac2 : 2 ≤ a.factorization p := by omega
      have hp2a : p ^ 2 ∣ a := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp_ne) ha).mp fun q ↦ by
        by_cases hqp : q = p
        · subst hqp; simpa [hp.factorization_self] using hfac2
        · simp [Nat.factorization_pow, hqp, hp.factorization]
      have hndvd : ¬ Nat.gcd a (p ^ 2) ∣ b := fun hdvd ↦ by
        have hp2b : p ^ 2 ∣ b := (Nat.dvd_gcd hp2a dvd_rfl).trans hdvd
        exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hb p (by rw [← sq]; exact Nat.dvd_gcd hp2a hp2b)))
      rw [ite_eq_right (fun h ↦ hfac1 h.1), sqfreeEulerFactor, ite_eq_right hp_ne,
        ite_eq_right hndvd, add_zero]
  · rw [ite_eq_right hmem]
    have hnpa : ¬ p ∣ a := fun hpa ↦ hmem (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩)
    have hcop : Nat.Coprime a (p ^ 2) := ((hp.coprime_iff_not_dvd.mpr hnpa).symm).pow_right 2
    rw [sqfreeEulerFactor, ite_eq_right hp_ne, ite_eq_left (hcop.gcd_eq_one ▸ one_dvd b),
      hcop.gcd_eq_one, hmoeb]
    push_cast; ring

private lemma hasProd_primes_one_sub_inv_sq :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / ((p : ℕ) : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n ↦ 1 / (n : ℝ) ^ 2
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n ↦ by push_cast; ring }
  have hsum : Summable (fun n : ℕ ↦ ‖f n‖) := by
    refine hasSum_zeta_two.summable.congr fun n ↦ ?_
    change (1 : ℝ) / (n : ℝ) ^ 2 = ‖(1 : ℝ) / (n : ℝ) ^ 2‖
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have heuler := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  have htsum : (∑' n : ℕ, f n) = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  rw [htsum] at heuler
  have hdiv := (hasProd_one).div₀ heuler (by positivity)
  have hlim : (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 := by field_simp
  rw [hlim] at hdiv
  refine hdiv.congr_fun fun p ↦ ?_
  simp [f]

private lemma hasProd_of_mulSupport_subset {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i, i ∉ s → f i = 1) : HasProd f (∏ i ∈ s, f i) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop s] with t ht
  exact Finset.prod_subset ht fun i _ hi ↦ hf i hi

private lemma tsum_sqfreeEulerFactor_eq {a b : ℕ} (ha : a ≠ 0) (hb : Squarefree (Nat.gcd a b)) :
    (∑' d : ℕ, sqfreeEulerFactor a b d) =
      (6 / Real.pi ^ 2) *
        (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
        (∏ p ∈ a.primeFactors.filter (fun p ↦ a.factorization p = 1 ∧ p ∣ b),
          (1 - 1 / (p : ℝ))) := by
  -- Step 1: Express `∑' d, sqfreeEulerFactor a b d` as an Euler product over `Nat.Primes`.
  have hep := EulerProduct.eulerProduct_hasProd
    (f := sqfreeEulerFactor a b) (by simp [sqfreeEulerFactor])
    (fun {m n} hmn ↦ sqfreeEulerFactor_mul_of_coprime a b hmn)
    (summable_norm_sqfreeEulerFactor ha) (by simp [sqfreeEulerFactor])
  have hep' : HasProd (fun p : Nat.Primes ↦ 1 + sqfreeEulerFactor a b (p : ℕ))
      (∑' d : ℕ, sqfreeEulerFactor a b d) :=
    hep.congr_fun fun p ↦ (tsum_prime_pow_sqfreeEulerFactor a b p).symm
  -- Step 2: Factor out `∏_p (1 - p⁻²) = 6 / π²`, leaving a finite product over `p ∣ a`.
  have hprime_sq_ne : ∀ p : Nat.Primes, 1 - 1 / ((p : ℕ) : ℝ) ^ 2 ≠ 0 := fun p ↦ by
    have hp2 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
    have hp_sq : (1 : ℝ) < ((p : ℕ) : ℝ) ^ 2 := by nlinarith
    exact (sub_pos.mpr ((div_lt_one (by positivity)).mpr hp_sq)).ne'
  let ratio : Nat.Primes → ℝ :=
    fun p ↦ (1 + sqfreeEulerFactor a b (p : ℕ)) / (1 - 1 / ((p : ℕ) : ℝ) ^ 2)
  let F : Finset Nat.Primes :=
    a.primeFactors.attach.image fun p ↦
        (⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩ : Nat.Primes)
  have hF_mem : ∀ p : Nat.Primes, p ∈ F ↔ (p : ℕ) ∈ a.primeFactors := fun p ↦ by
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨q, _, hq⟩
      exact hq ▸ q.property
    · intro hp
      exact Finset.mem_image.mpr ⟨⟨p.val, hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hratio_one : ∀ p : Nat.Primes, p ∉ F → ratio p = 1 := fun p hp ↦ by
    have hp_not : (p : ℕ) ∉ a.primeFactors := fun hm ↦ hp ((hF_mem p).mpr hm)
    have hval := one_add_sqfreeEulerFactor_prime ha hb p.prop
    rw [ite_eq_right hp_not] at hval
    simp only [ratio, hval, div_self (hprime_sq_ne p)]
  have hprod_mul := hasProd_primes_one_sub_inv_sq.mul (hasProd_of_mulSupport_subset F hratio_one)
  have hprod_eq : (fun p : Nat.Primes ↦ (1 - 1 / ((p : ℕ) : ℝ) ^ 2) * ratio p) =
      fun p : Nat.Primes ↦ 1 + sqfreeEulerFactor a b (p : ℕ) := by
    ext p; have hne := hprime_sq_ne p; dsimp only [ratio]; field_simp
  rw [hprod_eq] at hprod_mul
  have htsum_eq := hep'.unique hprod_mul
  -- Step 3: Evaluate the finite correction product over `a.primeFactors`.
  have hF_prod :
      ∏ p ∈ F, ratio p =
        (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
          (∏ p ∈ a.primeFactors.filter (fun p ↦ a.factorization p = 1 ∧ p ∣ b),
            (1 - 1 / (p : ℝ))) := by
    have hbij : ∏ p ∈ F, ratio p =
        ∏ p ∈ a.primeFactors, (1 + sqfreeEulerFactor a b p) / (1 - 1 / (p : ℝ) ^ 2) := by
      refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ ?_
      · intro p hp; exact (hF_mem p).mp hp
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · intro p hp
        exact ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, (hF_mem _).mpr hp, rfl⟩
      · intro p _; rfl
    rw [hbij]
    have hsplit_div :
        (∏ p ∈ a.primeFactors, (1 + sqfreeEulerFactor a b p) / (1 - 1 / (p : ℝ) ^ 2)) =
          (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
            (∏ p ∈ a.primeFactors, (1 + sqfreeEulerFactor a b p)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [div_eq_mul_inv, mul_comm]
    rw [hsplit_div]
    congr 1
    have hcongr_num :
        (∏ p ∈ a.primeFactors, (1 + sqfreeEulerFactor a b p)) =
          ∏ p ∈ a.primeFactors,
            if a.factorization p = 1 ∧ p ∣ b then 1 - 1 / (p : ℝ) else 1 :=
      Finset.prod_congr rfl fun p hp ↦ by
        rw [one_add_sqfreeEulerFactor_prime ha hb (Nat.prime_of_mem_primeFactors hp),
          ite_eq_left hp]
    rw [hcongr_num, Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [htsum_eq, hF_prod]
  ring

private lemma tsum_sqfreeModTerm_eq_density {a b : ℕ} (ha : a ≠ 0)
    (hb : Squarefree (Nat.gcd a b)) :
    (∑' d : ℕ, sqfreeModTerm a b d) = squarefreeProgressionDensity a b := by
  have ha_real : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hmul : (a : ℝ) * (∑' d : ℕ, sqfreeModTerm a b d) =
      ∑' d : ℕ, sqfreeEulerFactor a b d := by
    rw [← tsum_mul_left]
    exact tsum_congr fun d ↦ mul_sqfreeModTerm_eq_sqfreeEulerFactor ha
  have htsum_eq : (∑' d : ℕ, sqfreeModTerm a b d) =
      (∑' d : ℕ, sqfreeEulerFactor a b d) / (a : ℝ) := by
    rw [eq_div_iff ha_real, mul_comm, hmul]
  rw [htsum_eq, tsum_sqfreeEulerFactor_eq ha hb, squarefreeProgressionDensity_def,
    ite_eq_left ⟨ha, hb⟩]
  ring

end Nat

/-! ### Section 4: Asymptotic density theorems and explicit evaluations -/

namespace ProbabilityTheory

/-- For every nonzero modulus $a \neq 0$ and residue $b \in \mathbb{N}$, the set of square-free
natural numbers congruent to $b \pmod{a}$ has asymptotic natural density
`Nat.squarefreeProgressionDensity a b`. -/
theorem hasAsymptoticDensity_setOf_squarefree_modEq {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    HasAsymptoticDensity {n : ℕ | Squarefree n ∧ n ≡ b [MOD a]}
      (Nat.squarefreeProgressionDensity a b) := by
  rw [hasAsymptoticDensity_iff]
  by_cases hb : Squarefree (Nat.gcd a b)
  · rw [← Nat.tsum_sqfreeModTerm_eq_density ha hb]
    exact Nat.tendsto_natInitialDensity_sqfree_modEq_tsum ha b
  · rw [Nat.not_squarefree_of_modEq_of_not_squarefree_gcd ha hb,
      Nat.squarefreeProgressionDensity_of_not_squarefree hb]
    exact hasAsymptoticDensity_empty

/-- The set of all square-free natural numbers has asymptotic natural density $6 / \pi^2$. -/
theorem hasAsymptoticDensity_setOf_squarefree :
    HasAsymptoticDensity {n : ℕ | Squarefree n} (6 / Real.pi ^ 2) := by
  have hset : {n : ℕ | Squarefree n} = {n : ℕ | Squarefree n ∧ n ≡ 0 [MOD 1]} := by
    ext n; simp [Nat.modEq_one]
  rw [hset, ← Nat.squarefreeProgressionDensity_one 0]
  exact hasAsymptoticDensity_setOf_squarefree_modEq one_ne_zero 0

end ProbabilityTheory

namespace Nat

/-- Whenever $a \neq 0$ and $\gcd(a, b)$ is square-free, there are infinitely many square-free
natural numbers congruent to $b \pmod{a}$. -/
theorem frequently_squarefree_modEq {a : ℕ} (ha : a ≠ 0) {b : ℕ}
    (hb : Squarefree (Nat.gcd a b)) :
    ∃ᶠ n in Filter.atTop, Squarefree n ∧ n ≡ b [MOD a] := by
  have hinf : {n : ℕ | Squarefree n ∧ n ≡ b [MOD a]}.Infinite :=
    (ProbabilityTheory.hasAsymptoticDensity_setOf_squarefree_modEq ha b).infinite_of_pos
      (squarefreeProgressionDensity_pos ha hb)
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn_mem, hn_not⟩ := hinf.exists_notMem_finset (Finset.range N)
  exact ⟨n, by rwa [Finset.mem_range, not_lt] at hn_not, hn_mem⟩

/-- Whenever $a \neq 0$ and $\gcd(a, b)$ is square-free, for every $N \in \mathbb{N}$ there exists
a square-free natural number $n > N$ with $n \equiv b \pmod{a}$. -/
theorem exists_gt_squarefree_and_modEq (N : ℕ) {a : ℕ} (ha : a ≠ 0) {b : ℕ}
    (hb : Squarefree (Nat.gcd a b)) :
    ∃ n > N, Squarefree n ∧ n ≡ b [MOD a] := by
  obtain ⟨n, hn_ge, hn_mem⟩ :=
    Filter.frequently_atTop.mp (frequently_squarefree_modEq ha hb) (N + 1)
  exact ⟨n, by omega, hn_mem⟩

/-- Explicit evaluation: the odd square-free natural numbers ($n \equiv 1 \pmod{2}$) have
asymptotic natural density $4 / \pi^2$. -/
theorem hasAsymptoticDensity_setOf_squarefree_modEq_two_one :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Squarefree n ∧ n ≡ 1 [MOD 2]}
      (4 / Real.pi ^ 2) := by
  have h := ProbabilityTheory.hasAsymptoticDensity_setOf_squarefree_modEq (by decide : 2 ≠ 0) 1
  have hdens : squarefreeProgressionDensity 2 1 = 4 / Real.pi ^ 2 := by
    rw [squarefreeProgressionDensity_of_coprime (by decide : 2 ≠ 0) (Nat.coprime_one_right 2),
      Nat.prime_two.primeFactors]; norm_num; ring
  rwa [hdens] at h

/-- Explicit evaluation: square-free natural numbers congruent to $2 \pmod{6}$ have asymptotic
natural density $3 / (4 \pi^2)$. -/
theorem hasAsymptoticDensity_setOf_squarefree_modEq_six_two :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Squarefree n ∧ n ≡ 2 [MOD 6]}
      (3 / (4 * Real.pi ^ 2)) := by
  have h := ProbabilityTheory.hasAsymptoticDensity_setOf_squarefree_modEq (by decide : 6 ≠ 0) 2
  have hdens : squarefreeProgressionDensity 6 2 = 3 / (4 * Real.pi ^ 2) := by
    have hgcd : Squarefree (Nat.gcd 6 2) := by
      have hg : Nat.gcd 6 2 = 2 := by decide
      rw [hg]; exact Nat.prime_two.squarefree
    have hpf : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      rfl
    have hfac2 : (6 : ℕ).factorization 2 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
    have hfilt : (6 : ℕ).primeFactors.filter (fun p ↦ (6 : ℕ).factorization p = 1 ∧ p ∣ 2) =
        {2} := by
      rw [hpf]; ext p
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, _, hpdvd⟩
        · rfl
        · exfalso; norm_num at hpdvd
      · rintro rfl; exact ⟨Or.inl rfl, hfac2, dvd_rfl⟩
    rw [squarefreeProgressionDensity_def, ite_eq_left ⟨by decide, hgcd⟩,
      hfilt, hpf, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), Finset.prod_singleton]
    norm_num; ring
  rwa [hdens] at h

end Nat
