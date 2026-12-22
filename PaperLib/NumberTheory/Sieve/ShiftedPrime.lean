module

public import PaperLib.NumberTheory.Sieve.LinearFormSieve

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shifted Prime-Pair Sieve and Halberstam--Richert Euler-Product Bounds

Unconditional Selberg $\Lambda^2$ upper-bound sieve for shifted prime pairs $p, p + h \le x$
(Nathanson, *Additive Number Theory: The Classical Bases*, Theorem 7.3) together with
Halberstam--Richert's $\log\log h$ upper bound for $\prod_{p \mid h} (1 + 1/p)$.

## Main declarations

- `Nat.prod_primeFactors_one_add_inv_*`, `Nat.exists_prod_primeFactors_one_add_inv_le*`:
  Halberstam--Richert Euler-product bounds.
- `Nat.shiftedPrimePairCount*`, `Nat.oddSiftingProd*`, `Int.linearFormSolutionCount_shifted_*`,
  `Int.sum_divisors_oddSiftingProd_lcm_le`: shifted prime-pair count and local/LCM bounds.
- `BoundingSieve.shiftedPrime*`, `BoundingSieve.log_sqrt_add_one_sq_le_mul_selbergSum_shiftedPrime`,
  `Nat.shiftedPrimePairCount_le`, `Nat.exists_shiftedPrimePairCount_le*`: Selberg sieve and bounds.

## References

* Yuchen Ding, *Solutions to a Romanoff type problem*, arXiv:2403.12874 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Halberstam--Richert Divisor Euler-Product Bounds -/

namespace Nat

/-- Every natural number $h$ satisfies $1 \le \prod_{p \mid h} (1 + p^{-1})$. -/
theorem prod_primeFactors_one_add_inv_ge_one (h : ℕ) : 1 ≤ ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) :=
  Finset.one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity)

/-- Every integer $h \ge 1$ satisfies $\prod_{p \mid h} (1 + p^{-1}) \le h$. -/
theorem prod_primeFactors_one_add_inv_le {h : ℕ} (hh : 1 ≤ h) :
    ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) ≤ (h : ℝ) := by
  calc ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) ≤ ∏ p ∈ h.primeFactors, (p : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ p)]
    _ = ((∏ p ∈ h.primeFactors, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd h)

/-- Explicit Halberstam--Richert divisor Euler-product bound for $h \ge 27$:
$\prod_{p \mid h} (1 + p^{-1}) \le e^7 \log\log h$. -/
theorem prod_primeFactors_one_add_inv_le_exp_seven_mul {h : ℕ} (hh : 27 ≤ h) :
    ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) ≤ Real.exp 7 * Real.log (Real.log (h : ℝ)) := by
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hexp3_lt : Real.exp 3 < (h : ℝ) := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have hpow := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 3 ≠ 0)
    have h27 : (27 : ℝ) ≤ h := by exact_mod_cast hh
    linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
  have hlog_pos : 0 < Real.log (h : ℝ) :=
    lt_trans (by norm_num) ((Real.lt_log_iff_exp_lt hh_pos).mpr hexp3_lt)
  have h1_lt_ll : 1 < Real.log (Real.log (h : ℝ)) := (Real.lt_log_iff_exp_lt hlog_pos).mpr
    (Real.exp_one_lt_three.trans ((Real.lt_log_iff_exp_lt hh_pos).mpr hexp3_lt))
  let L := Real.log (h : ℝ)
  let S_lo := h.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ L
  let S_hi := h.primeFactors.filter fun p : ℕ ↦ L < (p : ℝ)
  have hsum_split : ∑ p ∈ h.primeFactors, (p : ℝ)⁻¹ =
      (∑ p ∈ S_lo, (p : ℝ)⁻¹) + ∑ p ∈ S_hi, (p : ℝ)⁻¹ := by
    rw [show S_hi = h.primeFactors.filter fun p : ℕ ↦ ¬ (p : ℝ) ≤ L by ext p; simp [S_hi, not_le]]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS_lo : ∑ p ∈ S_lo, (p : ℝ)⁻¹ ≤ Real.log (Real.log L) + 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Nat.mem_primesLE.mpr ⟨Nat.le_floor
      (Finset.mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩)
      fun _ _ _ ↦ by positivity).trans (Nat.sum_primesLE_floor_inv_le
      (by linarith [(Real.lt_log_iff_exp_lt hh_pos).mpr hexp3_lt]))
  have hS_hi : ∑ p ∈ S_hi, (p : ℝ)⁻¹ ≤ 1 := by
    have hpow_le : L ^ S_hi.card ≤ (h : ℝ) := calc L ^ S_hi.card = ∏ _p ∈ S_hi, L := by simp
      _ ≤ ∏ p ∈ S_hi, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ hlog_pos.le)
          fun p hp ↦ (Finset.mem_filter.mp hp).2.le
      _ ≤ ∏ p ∈ h.primeFactors, (p : ℝ) := Finset.prod_le_prod_of_subset_of_one_le₀
          (Finset.filter_subset _ _) (fun _ _ ↦ by positivity)
          fun p hp _ ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      _ = ((∏ p ∈ h.primeFactors, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
      _ ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd h)
    have hcard_le : (S_hi.card : ℝ) ≤ L := (le_mul_of_one_le_right (Nat.cast_nonneg _)
      h1_lt_ll.le).trans (by
        simpa only [Real.log_pow] using Real.log_le_log (pow_pos hlog_pos S_hi.card) hpow_le)
    calc ∑ p ∈ S_hi, (p : ℝ)⁻¹ ≤ ∑ _p ∈ S_hi, L⁻¹ := Finset.sum_le_sum fun p hp ↦
          inv_anti₀ hlog_pos (Finset.mem_filter.mp hp).2.le
      _ = (S_hi.card : ℝ) / L := by simp [div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hlog_pos).mpr hcard_le
  calc ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) ≤ ∏ p ∈ h.primeFactors, Real.exp ((p : ℝ)⁻¹) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ by
          linarith [Real.add_one_le_exp ((p : ℝ)⁻¹)]
    _ = Real.exp (∑ p ∈ h.primeFactors, (p : ℝ)⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (Real.log L) + 7) :=
        Real.exp_le_exp.mpr (by linarith only [hsum_split, hS_lo, hS_hi])
    _ = Real.exp 7 * Real.log (Real.log (h : ℝ)) := by
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]

/-- Halberstam--Richert divisor Euler-product bound for $h \ge 3$: there exists $C > 0$ such that
$\prod_{p \mid h} (1 + p^{-1}) \le C \log\log h$ for all $h \ge 3$. -/
theorem exists_prod_primeFactors_one_add_inv_le_of_three_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, 3 ≤ h →
      ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) ≤ C * Real.log (Real.log (h : ℝ)) := by
  have hll3_pos := Real.log_pos ((Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three)
  refine ⟨max (Real.exp 7) (27 / Real.log (Real.log (3 : ℝ))), by positivity, fun {h} hh ↦ ?_⟩
  have hll_ge : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (h : ℝ)) := Real.log_le_log
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hh))
  by_cases hh27 : 27 ≤ h
  · exact (prod_primeFactors_one_add_inv_le_exp_seven_mul hh27).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hll3_pos.trans_le hll_ge).le)
  · calc ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) ≤ (h : ℝ) :=
          prod_primeFactors_one_add_inv_le (by omega)
      _ ≤ 27 := by exact_mod_cast (by omega : h ≤ 27)
      _ = (27 / Real.log (Real.log (3 : ℝ))) * Real.log (Real.log (3 : ℝ)) := by
          field_simp [hll3_pos.ne']
      _ ≤ max (Real.exp 7) (27 / Real.log (Real.log (3 : ℝ))) * Real.log (Real.log (h : ℝ)) :=
          mul_le_mul (le_max_right _ _) hll_ge hll3_pos.le (by positivity)

/-- Uniform Halberstam--Richert divisor Euler-product bound for all $h \ge 1$: there exists $C > 0$
such that $\prod_{p \mid h} (1 + p^{-1}) \le C \log\log(h + 2)$ for all $h \ge 1$. -/
theorem exists_prod_primeFactors_one_add_inv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, 1 ≤ h →
      ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) ≤ C * Real.log (Real.log ((h : ℝ) + 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_prod_primeFactors_one_add_inv_le_of_three_le
  have hll3_pos := Real.log_pos ((Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three)
  refine ⟨max C (2 / Real.log (Real.log (3 : ℝ))), by positivity, fun {h} hh ↦ ?_⟩
  have hll3_le : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log ((h : ℝ) + 2)) := Real.log_le_log
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega :
      3 ≤ h + 2)))
  by_cases hh3 : 3 ≤ h
  · have hll_h_le := Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < h)))
      (Real.log_le_log (by exact_mod_cast hh) (by linarith : (h : ℝ) ≤ h + 2))
    exact (hC hh3).trans ((mul_le_mul_of_nonneg_left hll_h_le hC_pos.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hll3_pos.trans_le hll3_le).le))
  · calc ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) ≤ (h : ℝ) := prod_primeFactors_one_add_inv_le hh
      _ ≤ 2 := by exact_mod_cast (by omega : h ≤ 2)
      _ = (2 / Real.log (Real.log (3 : ℝ))) * Real.log (Real.log (3 : ℝ)) := by
          field_simp [hll3_pos.ne']
      _ ≤ max C (2 / Real.log (Real.log (3 : ℝ))) * Real.log (Real.log ((h : ℝ) + 2)) :=
          mul_le_mul (le_max_right _ _) hll3_le hll3_pos.le (by positivity)

/-! ### Shifted Prime-Pair Counting Function and Sifting Product -/

/-- Shifted prime-pair counting function $\pi_2(x, h) := \#\{p \le x : p,\, p + h \text{ prime},\;
p + h \le x\}$. -/
noncomputable def shiftedPrimePairCount (x : ℝ) (h : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p + h ≤ ⌊x⌋₊ ∧ (p + h).Prime).card

/-- Definitional unfolding of `Nat.shiftedPrimePairCount`. -/
lemma shiftedPrimePairCount_def (x : ℝ) (h : ℕ) : shiftedPrimePairCount x h =
    ((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p + h ≤ ⌊x⌋₊ ∧ (p + h).Prime).card := rfl

/-- At cutoff $x = 0$, `Nat.shiftedPrimePairCount` vanishes. -/
@[simp, grind =] lemma shiftedPrimePairCount_zero_left (h : ℕ) :
    shiftedPrimePairCount 0 h = 0 := by simp [shiftedPrimePairCount_def]

/-- For cutoffs $x < 2$, `Nat.shiftedPrimePairCount` vanishes. -/
theorem shiftedPrimePairCount_of_lt_two {x : ℝ} (hx : x < 2) (h : ℕ) :
    shiftedPrimePairCount x h = 0 := by
  rw [shiftedPrimePairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp ⟨hp_pr, _⟩; have hp_le := (Finset.mem_Icc.mp hp).2; have hp2 := hp_pr.two_le
  have hfl : ⌊x⌋₊ < 2 := if hx0 : 0 ≤ x then (Nat.floor_lt hx0).mpr (by exact_mod_cast hx)
    else by rw [Nat.floor_of_nonpos (not_le.mp hx0).le]; decide
  omega

/-- Monotonicity of `Nat.shiftedPrimePairCount` in the real cutoff $x$. -/
theorem shiftedPrimePairCount_mono_left {x y : ℝ} (hxy : x ≤ y) (h : ℕ) :
    shiftedPrimePairCount x h ≤ shiftedPrimePairCount y h := by
  rw [shiftedPrimePairCount_def, shiftedPrimePairCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hph_le, hph_pr⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
    (Finset.mem_Icc.mp hI).2.trans (Nat.floor_mono hxy)⟩, hpr, hph_le.trans (Nat.floor_mono hxy),
    hph_pr⟩

/-- Linear-form embedding bounding `Nat.shiftedPrimePairCount x h` by `Int.linearFormsPrimeCount`
for the two linear forms $L_0(n) = n$ and $L_1(n) = n + h$. -/
theorem shiftedPrimePairCount_le_linearFormsPrimeCount (x : ℝ) (h : ℕ) :
    shiftedPrimePairCount x h ≤ Int.linearFormsPrimeCount 2 (Fin.cons 1 (fun _ ↦ (1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (h : ℤ))) x := by
  rw [shiftedPrimePairCount_def, Int.linearFormsPrimeCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _, hph_pr⟩
  rw [Int.mem_linearFormsPrimeFinset_iff, Fin.forall_fin_two]
  exact ⟨Finset.mem_Icc.mp hI, ⟨p, hpr, by simp⟩, ⟨p + h, hph_pr, by simp⟩⟩

/-- For any odd shift $h \in \mathbb{N}$, at most one shifted prime pair exists, namely $p = 2$. -/
theorem shiftedPrimePairCount_le_one_of_odd (x : ℝ) {h : ℕ} (hh : Odd h) :
    shiftedPrimePairCount x h ≤ 1 := by
  rw [shiftedPrimePairCount_def]
  refine (Finset.card_le_card (t := {2}) fun p hp ↦ ?_).trans (by simp)
  rcases Finset.mem_filter.mp hp with ⟨_, hp_pr, _, hph_pr⟩; rw [Finset.mem_singleton]
  rcases hp_pr.eq_two_or_odd with rfl | hp_odd; · rfl
  exfalso; have h2dvd : 2 ∣ p + h := (Odd.add_odd (Nat.odd_iff.mpr hp_odd) hh).two_dvd
  have hgt : 2 < p + h := by have := hp_pr.two_le; omega
  exact hgt.ne' ((hph_pr.dvd_iff_eq (by decide)).mp h2dvd)

/-- Concrete witness: $\pi_2(7, 2) = 2$ (counting $(3, 5)$ and $(5, 7)$). -/
theorem shiftedPrimePairCount_seven_two : shiftedPrimePairCount 7 2 = 2 := by
  rw [shiftedPrimePairCount_def, show ⌊(7 : ℝ)⌋₊ = 7 by norm_num]; decide

/-- Concrete witness: $\pi_2(4, 2) = 0$. -/
theorem shiftedPrimePairCount_four_two : shiftedPrimePairCount 4 2 = 0 := by
  rw [shiftedPrimePairCount_def, show ⌊(4 : ℝ)⌋₊ = 4 by norm_num]; decide

/-- Product of all odd primes $3 \le p \le z$: $P_{\mathrm{odd}}(z) := \prod_{3 \le p \le z} p$. -/
def oddSiftingProd (z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ 3 ≤ p), p

/-- Definitional unfolding of `Nat.oddSiftingProd`. -/
lemma oddSiftingProd_def (z : ℕ) :
    oddSiftingProd z = ∏ p ∈ (Finset.Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ 3 ≤ p), p := rfl

/-- At sifting level $z = 0$, `Nat.oddSiftingProd` equals $1$. -/
@[simp, grind =] lemma oddSiftingProd_zero : oddSiftingProd 0 = 1 := by decide

/-- At sifting level $z = 1$, `Nat.oddSiftingProd` equals $1$. -/
@[simp, grind =] lemma oddSiftingProd_one : oddSiftingProd 1 = 1 := by decide

/-- At sifting level $z = 2$, `Nat.oddSiftingProd` equals $1$. -/
@[simp, grind =] lemma oddSiftingProd_two : oddSiftingProd 2 = 1 := by decide

/-- Being a product of distinct primes, `Nat.oddSiftingProd z` is squarefree. -/
theorem squarefree_oddSiftingProd (z : ℕ) : Squarefree (oddSiftingProd z) :=
  Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hne ↦ Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1).mpr hne))
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree)

private lemma prime_dvd_oddSiftingProd_iff {z p : ℕ} (hp : p.Prime) :
    p ∣ oddSiftingProd z ↔ p ≤ z ∧ 3 ≤ p := by
  rw [oddSiftingProd_def, hp.prime.dvd_finsetProd_iff (fun q : ℕ ↦ q)]
  refine ⟨fun ⟨q, hqS, hpq⟩ ↦ ?_, fun ⟨hpz, hp3⟩ ↦ ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpz⟩, hp, hp3⟩, dvd_rfl⟩⟩
  have hpeq : p = q := (((Finset.mem_filter.mp hqS).2.1.dvd_iff_eq hp.ne_one).mp hpq).symm
  subst hpeq
  exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hqS).1).2, (Finset.mem_filter.mp hqS).2.2⟩

/-- Every prime divisor $p$ of `Nat.oddSiftingProd z` satisfies $3 \le p$. -/
theorem three_le_of_prime_dvd_oddSiftingProd {z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ oddSiftingProd z) : 3 ≤ p := ((prime_dvd_oddSiftingProd_iff hp).mp hpP).2

/-- Every prime divisor $p$ of `Nat.oddSiftingProd z` satisfies $p \le z$. -/
theorem le_of_prime_dvd_oddSiftingProd {z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ oddSiftingProd z) : p ≤ z := ((prime_dvd_oddSiftingProd_iff hp).mp hpP).1

end Nat

/-! ### Local Congruence Solution Counts and LCM Remainder Sum -/

namespace Int

/-- Local prime solution count for $n(n + h) \equiv 0 \pmod p$: $\rho(p) = 1$ if $p \mid h$ and
$\rho(p) = 2$ if $p \nmid h$. -/
theorem linearFormSolutionCount_shifted_eq_ite {h p : ℕ} (hp : p.Prime) :
    linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (h : ℤ))) p = if p ∣ h then 1 else 2 := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (1 : ℤ))
  let b₂ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ (h : ℤ))
  have hsol : ∀ x : ZMod p, (∏ i : Fin 2, ((a₂ i : ZMod p) * x + (b₂ i : ZMod p)) = 0) ↔
      x = 0 ∨ x = -(h : ZMod p) := fun x ↦ by
    dsimp only [a₂, b₂]; simp [Fin.prod_univ_two, mul_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs with hph
  · have hh0 : (h : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff h p).mpr hph
    rw [show (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p ↦ ∏ i : Fin 2,
        ((a₂ i : ZMod p) * x + (b₂ i : ZMod p)) = 0) = {0} by ext x; simp only [Finset.mem_filter,
      Finset.mem_univ, true_and, hsol, hh0, neg_zero, or_self, Finset.mem_singleton],
      Finset.card_singleton]
  · have hh0 : -(h : ZMod p) ≠ 0 :=
      neg_ne_zero.mpr fun h0 ↦ hph ((ZMod.natCast_eq_zero_iff h p).mp h0)
    rw [show (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p ↦ ∏ i : Fin 2,
        ((a₂ i : ZMod p) * x + (b₂ i : ZMod p)) = 0) = {0, -(h : ZMod p)} by ext x; simp only
      [Finset.mem_filter, Finset.mem_univ, true_and, hsol, Finset.mem_insert,
      Finset.mem_singleton], Finset.card_pair hh0.symm]

/-- Positivity $\rho(p) > 0$ for every prime $p$. -/
theorem linearFormSolutionCount_shifted_pos (h : ℕ) {p : ℕ} (hp : p.Prime) :
    0 < linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (h : ℤ))) p := by
  rw [linearFormSolutionCount_shifted_eq_ite hp]; split_ifs <;> decide

/-- Strict bound $\rho(p) < p$ for every prime divisor $p$ of `Nat.oddSiftingProd z`. -/
theorem linearFormSolutionCount_shifted_lt_of_dvd (h : ℕ) {z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ Nat.oddSiftingProd z) : linearFormSolutionCount 2
      (Fin.cons 1 (fun _ ↦ (1 : ℤ))) (Fin.cons 0 (fun _ ↦ (h : ℤ))) p < p := by
  have hp3 := Nat.three_le_of_prime_dvd_oddSiftingProd hp hpP
  rw [linearFormSolutionCount_shifted_eq_ite hp]; split_ifs <;> omega

/-- Divisor-count upper bound $\rho(d) \le \tau(d)$ for every squarefree $d \in \mathbb{N}$. -/
theorem linearFormSolutionCount_shifted_le_card_divisors {h d : ℕ} (hd : Squarefree d) :
    linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (h : ℤ))) d ≤ d.divisors.card := by
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (1 : ℤ))
  let b₂ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ (h : ℤ))
  have hpf : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      linearFormSolutionCount 2 a₂ b₂ (∏ p ∈ S, p) ≤ (∏ p ∈ S, p).divisors.card := fun S hS ↦ by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons p T hpT ih =>
      have hp := hS p (Finset.mem_cons_self p T)
      have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
      have hcop := Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hp (hT q hq)).mpr
        fun heq ↦ hpT (heq ▸ hq)
      rw [Finset.prod_cons, linearFormSolutionCount_mul_of_coprime _ _ _ hcop,
        linearFormSolutionCount_shifted_eq_ite hp, hcop.card_divisors_mul, hp.divisors,
        Finset.card_pair hp.ne_one.symm]
      exact Nat.mul_le_mul (by split_ifs <;> decide) (ih hT)
  simpa only [Nat.prod_primeFactors_of_squarefree hd] using
    hpf d.primeFactors fun _ hp ↦ Nat.prime_of_mem_primeFactors hp

private lemma sum_Icc_card_divisors_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ)) ≤
      (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) := by
  have heq : (∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ)) =
      ∑ d ∈ Finset.Icc 1 M, ((M / d : ℕ) : ℝ) := by
    calc (∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ)) = ∑ m ∈ Finset.Icc 1 M,
          ∑ _d ∈ m.divisors, (1 : ℝ) := by simp
      _ = ∑ d ∈ Finset.Icc 1 M, ∑ _q ∈ Finset.Icc 1 (M / d), (1 : ℝ) :=
          Nat.sum_Icc_sum_divisors M fun _ _ ↦ (1 : ℝ)
      _ = ∑ d ∈ Finset.Icc 1 M, ((M / d : ℕ) : ℝ) := by simp
  have hlog : (∑ d ∈ Finset.Icc 1 M, (d : ℝ)⁻¹) ≤ 1 + Real.log (2 * (M : ℝ)) := by
    linarith [Nat.sum_Icc_inv_le_log_add_one hM, Real.log_le_log (Nat.cast_pos.mpr hM)
      (by linarith : (M : ℝ) ≤ 2 * M)]
  rw [heq]
  calc (∑ d ∈ Finset.Icc 1 M, ((M / d : ℕ) : ℝ)) ≤ ∑ d ∈ Finset.Icc 1 M, (M : ℝ) * (d : ℝ)⁻¹ :=
        Finset.sum_le_sum fun d _ ↦ by rw [← div_eq_mul_inv]; exact Nat.cast_div_le
    _ = (M : ℝ) * ∑ d ∈ Finset.Icc 1 M, (d : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg M)

/-- Upper bound $z^2 (1 + \log(2 z))^3$ for the shifted-prime Selberg remainder sum over divisors
$d_1, d_2 \mid P_{\mathrm{odd}}(z)$ with $d_1, d_2 \le z$ ($z \ge 1$). -/
theorem sum_divisors_oddSiftingProd_lcm_le (h : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d₁ ∈ (Nat.oddSiftingProd z).divisors.filter (fun d : ℕ ↦ d ≤ z),
      ∑ d₂ ∈ (Nat.oddSiftingProd z).divisors.filter (fun d : ℕ ↦ d ≤ z),
        (linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (1 : ℤ)))
          (Fin.cons 0 (fun _ ↦ (h : ℤ))) (d₁.lcm d₂) : ℝ)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 := by
  let P := Nat.oddSiftingProd z; have hP_sq := Nat.squarefree_oddSiftingProd z
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (1 : ℤ))
  let b₂ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ (h : ℤ))
  have hpt : ∀ d₁ ∈ P.divisors.filter (· ≤ z), ∀ d₂ ∈ P.divisors.filter (· ≤ z),
      (linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ) ≤ (d₁.divisors.card : ℝ) *
        d₂.divisors.card := fun d₁ hd₁ d₂ hd₂ ↦ by
    have hdvd : d₁.lcm d₂ ∣ P := Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1)
    exact_mod_cast (linearFormSolutionCount_shifted_le_card_divisors (h := h)
      (hP_sq.squarefree_of_dvd hdvd)).trans ((Finset.card_le_card (Nat.divisors_subset_of_dvd
        (mul_ne_zero (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₁).1).ne'
          (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₂).1).ne')
        (Nat.lcm_dvd_mul d₁ d₂))).trans (Nat.card_divisors_mul_le d₁ d₂))
  have hsum_d : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (d.divisors.card : ℝ)) ≤
      (z : ℝ) * (1 + Real.log (2 * (z : ℝ))) := (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,
      (Finset.mem_filter.mp hd).2⟩) fun _ _ _ ↦ by positivity).trans (sum_Icc_card_divisors_le hz)
  have h1log : 1 ≤ 1 + Real.log (2 * (z : ℝ)) := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * z) : (1 : ℝ) ≤ 2 * z)]
  calc (∑ d₁ ∈ P.divisors.filter (· ≤ z), ∑ d₂ ∈ P.divisors.filter (· ≤ z),
          (linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ)) ≤ (∑ d ∈ P.divisors.filter (· ≤ z),
        (d.divisors.card : ℝ)) ^ 2 := by
        refine (Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum (hpt d₁ hd₁)).trans_eq ?_
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ((z : ℝ) * (1 + Real.log (2 * (z : ℝ)))) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_d 2
    _ = (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 2 := by ring
    _ ≤ (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1log (by decide)) (sq_nonneg _)

end Int

/-! ### Shifted-Prime Bounding Sieve and Quadratic Selberg Denominator Bound -/

namespace BoundingSieve

/-- Selberg upper-bound sieve associated to the shifted-prime linear forms $L_0(n) = n$ and
$L_1(n) = n + h$, upper cutoff $y$, and odd-prime sifting product `Nat.oddSiftingProd z`. -/
noncomputable def shiftedPrime (h : ℕ) (y : ℝ) (z : ℕ) : BoundingSieve :=
  Int.linearFormsBoundingSieve 2 (Fin.cons 1 (fun _ ↦ (1 : ℤ))) (Fin.cons 0 (fun _ ↦ (h : ℤ)))
    y (Nat.oddSiftingProd z) (Nat.squarefree_oddSiftingProd z) (fun _ hp _ ↦
      Int.linearFormSolutionCount_shifted_pos h hp) (fun _ hp hpP ↦
      Int.linearFormSolutionCount_shifted_lt_of_dvd h hp hpP)

/-- Definitional unfolding of `BoundingSieve.shiftedPrime`. -/
lemma shiftedPrime_def (h : ℕ) (y : ℝ) (z : ℕ) : shiftedPrime h y z =
    Int.linearFormsBoundingSieve 2 (Fin.cons 1 (fun _ ↦ (1 : ℤ))) (Fin.cons 0 (fun _ ↦ (h : ℤ)))
      y (Nat.oddSiftingProd z) (Nat.squarefree_oddSiftingProd z) (fun _ hp _ ↦
        Int.linearFormSolutionCount_shifted_pos h hp) (fun _ hp hpP ↦
        Int.linearFormSolutionCount_shifted_lt_of_dvd h hp hpP) := rfl

/-- Sifting product of `BoundingSieve.shiftedPrime`. -/
@[simp, grind =] lemma shiftedPrime_prodPrimes (h : ℕ) (y : ℝ) (z : ℕ) :
    (shiftedPrime h y z).prodPrimes = Nat.oddSiftingProd z :=
  Int.linearFormsBoundingSieve_prodPrimes ..

/-- Total mass of `BoundingSieve.shiftedPrime`. -/
@[simp, grind =] lemma shiftedPrime_totalMass (h : ℕ) (y : ℝ) (z : ℕ) :
    (shiftedPrime h y z).totalMass = max y 0 := Int.linearFormsBoundingSieve_totalMass ..

/-- Multiplicative local density of `BoundingSieve.shiftedPrime`. -/
@[simp, grind =] lemma shiftedPrime_nu (h : ℕ) (y : ℝ) (z : ℕ) : (shiftedPrime h y z).nu =
    Int.linearFormNu 2 (Fin.cons 1 (fun _ ↦ (1 : ℤ))) (Fin.cons 0 (fun _ ↦ (h : ℤ))) :=
  Int.linearFormsBoundingSieve_nu ..

/-- Sifted sum of `BoundingSieve.shiftedPrime`. -/
@[simp, grind =] lemma shiftedPrime_siftedSum (h : ℕ) (y : ℝ) (z : ℕ) :
    (shiftedPrime h y z).siftedSum = (Int.linearFormsSiftedCount 2 (Fin.cons 1 (fun _ ↦ (1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (h : ℤ))) y (Nat.oddSiftingProd z) : ℝ) :=
  Int.linearFormsBoundingSieve_siftedSum ..

/-- Explicit Selberg-term evaluation for `BoundingSieve.shiftedPrime`: for every divisor
$l \mid P_{\mathrm{odd}}(z)$,
$g(l) = \prod_{p \mid l} \bigl(\text{if } p \mid h \text{ then } (p - 1)^{-1} \text{ else }
2 / (p - 2)\bigr)$. -/
theorem shiftedPrime_selbergTerms_eq (h : ℕ) (y : ℝ) (z : ℕ) {l : ℕ}
    (hl : l ∣ Nat.oddSiftingProd z) : (shiftedPrime h y z).selbergTerms l =
      ∏ p ∈ l.primeFactors, (if p ∣ h then ((p : ℝ) - 1)⁻¹ else 2 / ((p : ℝ) - 2)) := by
  have hl' : l ∣ (shiftedPrime h y z).prodPrimes := by rwa [shiftedPrime_prodPrimes]
  rw [BoundingSieve.selbergTerms_apply, ← (shiftedPrime h y z).prod_primeFactors_nu hl',
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast
    Nat.three_le_of_prime_dvd_oddSiftingProd hp_pr ((Nat.dvd_of_mem_primeFactors hp).trans hl)
  have hnu_p : (shiftedPrime h y z).nu p = (if p ∣ h then (1 : ℝ) else 2) / (p : ℝ) := by
    rw [shiftedPrime_nu, Int.linearFormNu_apply, ite_eq_right_iff.mpr (hp_pr.ne_zero · |>.elim),
      Int.linearFormSolutionCount_shifted_eq_ite hp_pr]; split_ifs <;> norm_num
  rw [hnu_p]; split_ifs <;> field_simp [show (0 : ℝ) < p by linarith,
    show (0 : ℝ) < p - 1 by linarith, show (0 : ℝ) < p - 2 by linarith]

private lemma sum_range_add_one_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (z : ℕ) :
    (∑ e ∈ Finset.range (z + 1), ((e + 1 : ℕ) : ℝ) * x ^ e) ≤ (1 - x)⁻¹ ^ 2 := by
  have hid : ∀ n : ℕ, (1 - x) ^ 2 * (∑ e ∈ Finset.range (n + 1), ((e + 1 : ℕ) : ℝ) * x ^ e) =
      1 - ((n + 2 : ℕ) : ℝ) * x ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * x ^ (n + 2) := fun n ↦ by
    induction n with
    | zero => simp; ring
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (sub_pos.mpr hx1) 2), mul_comm, hid z,
    show 1 - ((z + 2 : ℕ) : ℝ) * x ^ (z + 1) + ((z + 1 : ℕ) : ℝ) * x ^ (z + 2) =
      1 - x ^ (z + 1) * (1 + ((z + 1 : ℕ) : ℝ) * (1 - x)) by push_cast; ring]
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le
  linarith only [show 0 ≤ x ^ (z + 1) * (1 + ((z + 1 : ℕ) : ℝ) * (1 - x)) by positivity]

private lemma sum_range_add_two_mul_pow_succ_le {p : ℕ} (hp : 3 ≤ p) (z : ℕ) :
    (∑ e ∈ Finset.range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) ≤
      2 / ((p : ℝ) - 2) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [show (∑ e ∈ Finset.range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) =
      (∑ k ∈ Finset.range (z + 2), ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k) - 1 by
    rw [Finset.sum_range_succ' (fun k ↦ ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k) (z + 1)]
    simp only [zero_add, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_right]]
  refine (sub_le_sub_right
    (sum_range_add_one_mul_pow_le (by positivity) hinv_lt1 (z + 1)) 1).trans ?_
  rw [show (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 by
    field_simp [show (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 by linarith, show (p : ℝ) ≠ 0 by linarith,
      show (p : ℝ) - 1 ≠ 0 by linarith]; ring,
    div_le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < p - 1) 2) (by linarith)]
  nlinarith only [hp3]

private lemma filter_primeFactors_subset_empty_subset (z : ℕ) :
    (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ ∅) ⊆ {1} := fun u hu ↦ by
  have hu1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
  rw [Finset.mem_singleton]; by_contra hne
  obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  exact Finset.notMem_empty p ((Finset.mem_filter.mp hu).2
    (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩))

private lemma sum_filter_primeFactors_cons_mul_le {p : ℕ} (hp : p.Prime) {T : Finset ℕ}
    (hpT : p ∉ T) (b z : ℕ) :
    (∑ u ∈ (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ Finset.cons p T hpT),
      (((p * b) * u).divisors.card : ℝ) / (((p * b) * u : ℕ) : ℝ)) ≤
      (∑ e ∈ Finset.range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) *
        (∑ v ∈ (Finset.Icc 1 z).filter (fun v : ℕ ↦ v.primeFactors ⊆ T),
          ((b * v).divisors.card : ℝ) / ((b * v : ℕ) : ℝ)) := by
  let U_T := (Finset.Icc 1 z).filter (fun v : ℕ ↦ v.primeFactors ⊆ T)
  have hsub : (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ Finset.cons p T hpT) ⊆
      (Finset.range (z + 1) ×ˢ U_T).image (fun ev : ℕ × ℕ ↦ p ^ ev.1 * ev.2) := fun u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨huI, hpf⟩; rcases Finset.mem_Icc.mp huI with ⟨hu1, huz⟩
    let e := u.factorization p; let v := u / p ^ e
    have huv : p ^ e * v = u := Nat.mul_div_cancel' (Nat.ordProj_dvd u p)
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun hv0 ↦ by rw [hv0, mul_zero] at huv; omega
    have he_lt : e < z + 1 := by
      have hpe_le : p ^ e ≤ z := (Nat.le_of_dvd hu1 (Nat.ordProj_dvd u p)).trans huz
      have he_le : e < 2 ^ e := Nat.lt_pow_self (by decide)
      have h2p : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e; omega
    have hv_pf : v.primeFactors ⊆ T := fun q hq ↦ (Finset.mem_cons.mp (hpf (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans
        (Nat.div_dvd_of_dvd (Nat.ordProj_dvd u p)), by omega⟩))).resolve_left fun hqp ↦
      Nat.not_dvd_ordCompl hp (by omega) (hqp ▸ Nat.dvd_of_mem_primeFactors hq)
    exact Finset.mem_image.mpr ⟨(e, v), Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv_pos, (Nat.le_mul_of_pos_left v
        (pow_pos hp.pos e)).trans (huv ▸ huz)⟩, hv_pf⟩⟩, huv⟩
  calc (∑ u ∈ (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ Finset.cons p T hpT),
        (((p * b) * u).divisors.card : ℝ) / (((p * b) * u : ℕ) : ℝ)) ≤ ∑ ev ∈ Finset.range
          (z + 1) ×ˢ U_T, (((p * b * (p ^ ev.1 * ev.2)).divisors.card : ℝ) /
            ((p * b * (p ^ ev.1 * ev.2) : ℕ) : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
    _ ≤ ∑ ev ∈ Finset.range (z + 1) ×ˢ U_T, ((((ev.1 + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (ev.1 + 1)) *
          (((b * ev.2).divisors.card : ℝ) / ((b * ev.2 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun ⟨e, v⟩ _ ↦ by
          have hcard : ((p ^ (e + 1) * (b * v)).divisors.card : ℝ) ≤ ((e + 2 : ℕ) : ℝ) *
              (b * v).divisors.card := by
            have h1 := Nat.card_divisors_mul_le (p ^ (e + 1)) (b * v)
            rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at h1
            exact_mod_cast h1
          rw [show p * b * (p ^ e * v) = p ^ (e + 1) * (b * v) by ring, Nat.cast_mul,
            Nat.cast_pow, show (((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) * (((b * v).divisors.card
              : ℝ) / ((b * v : ℕ) : ℝ)) = (((e + 2 : ℕ) : ℝ) * (b * v).divisors.card) /
              ((p : ℝ) ^ (e + 1) * ((b * v : ℕ) : ℝ)) by rw [inv_pow]; ring]
          exact div_le_div_of_nonneg_right hcard (by positivity)
    _ = (∑ e ∈ Finset.range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) *
          (∑ v ∈ U_T, ((b * v).divisors.card : ℝ) / ((b * v : ℕ) : ℝ)) := by
        rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_divisors_card_div_mul_primeFactors_subset_le {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) (z : ℕ) : (∑ w ∈ (Finset.Icc 1 z).filter (fun w : ℕ ↦
      w.primeFactors ⊆ T), (((∏ p ∈ T, p) * w).divisors.card : ℝ) /
      (((∏ p ∈ T, p) * w : ℕ) : ℝ)) ≤ ∏ p ∈ T, (2 / ((p : ℝ) - 2)) := by
  induction T using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact (Finset.sum_le_sum_of_subset_of_nonneg
      (filter_primeFactors_subset_empty_subset z) fun _ _ _ ↦ by positivity).trans (by simp)
  | cons p R hpR ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (sum_filter_primeFactors_cons_mul_le (hT p (Finset.mem_cons_self p R)).1 hpR
      (∏ q ∈ R, q) z).trans (mul_le_mul (sum_range_add_two_mul_pow_succ_le
        (hT p (Finset.mem_cons_self p R)).2 z) (ih fun q hq ↦ hT q (Finset.mem_cons_of_mem hq))
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (div_nonneg (by norm_num) (by
          linarith [show (3 : ℝ) ≤ p by exact_mod_cast (hT p (Finset.mem_cons_self p R)).2])))

private lemma prime_mem_of_dvd_prod_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (f : ℕ → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q ^ f q) : p ∈ S := by
  rcases (hp.prime.dvd_finsetProd_iff (fun q ↦ q ^ f q)).mp hdvd with ⟨q, hqS, hpq⟩
  exact (((hS q hqS).dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)).symm ▸ hqS

private lemma prod_primeFactors_one_sub_inv_inv_nonneg (n : ℕ) :
    0 ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
  Finset.prod_nonneg fun _ hp ↦ inv_nonneg.mpr (sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))

private lemma sum_Icc_inv_le_prod_primeFactors_mul_sum_coprime {q : ℕ} (hq : 1 ≤ q) (W : ℕ) :
    (∑ m ∈ Finset.Icc 1 W, (m : ℝ)⁻¹) ≤ (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) *
        ∑ a ∈ (Finset.Icc 1 W).filter (fun a : ℕ ↦ a.Coprime q), (a : ℝ)⁻¹ := by
  classical
  let U := (Finset.Icc 1 W).filter (fun u : ℕ ↦ u.primeFactors ⊆ q.primeFactors)
  let A := (Finset.Icc 1 W).filter (fun a : ℕ ↦ a.Coprime q)
  have hsub : Finset.Icc 1 W ⊆ (U ×ˢ A).image (fun p : ℕ × ℕ ↦ p.1 * p.2) := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmW⟩
    let u := ∏ p ∈ m.primeFactors ∩ q.primeFactors, p ^ m.factorization p
    let a := ∏ p ∈ m.primeFactors \ q.primeFactors, p ^ m.factorization p
    have hua : u * a = m := by dsimp only [u, a]; rw [mul_comm, ← Finset.prod_union
      (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]; exact
      (Nat.prod_primeFactors_pow_factorization (by omega)).symm
    have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hua; omega
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hua; omega
    exact Finset.mem_image.mpr ⟨(u, a), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hu1, (Nat.le_mul_of_pos_right u ha1).trans (hua.le.trans hmW)⟩,
        fun p hp ↦ (Finset.mem_inter.mp (prime_mem_of_dvd_prod_pow (fun _ hq' ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq').1) m.factorization
          (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, (Nat.le_mul_of_pos_left a hu1).trans
        (hua.le.trans hmW)⟩, Nat.coprime_of_dvd fun p hp hpa hpq ↦ (Finset.mem_sdiff.mp
          (prime_mem_of_dvd_prod_pow (fun _ hq' ↦ Nat.prime_of_mem_primeFactors
            (Finset.mem_sdiff.mp hq').1) m.factorization hp hpa)).2
          (Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩)⟩⟩, hua⟩
  calc (∑ m ∈ Finset.Icc 1 W, (m : ℝ)⁻¹) ≤ ∑ p ∈ U ×ˢ A, ((p.1 * p.2 : ℕ) : ℝ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
    _ = (∑ u ∈ U, (u : ℝ)⁻¹) * (∑ a ∈ A, (a : ℝ)⁻¹) := by
        rw [Finset.sum_product]
        simp only [Nat.cast_mul, mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * ∑ a ∈ A, (a : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
        (Finset.sum_inv_primeFactors_subset_le (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) W)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma prod_primeFactors_two_mul_inv_one_sub_inv_mul_two_le {h : ℕ} (hh : 1 ≤ h) :
    (∏ p ∈ (2 * h).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ (2 : ℕ).primeFactors,
      (1 - (p : ℝ)⁻¹)⁻¹) ≤ 8 * ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) := by
  have h2pf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  have h2val : (∏ p ∈ (2 : ℕ).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) = 2 := by
    rw [h2pf, Finset.prod_singleton]; norm_num
  have h2h_sub : (2 * h).primeFactors ⊆ insert 2 h.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) (by omega), h2pf]; intro p hp; simpa using hp
  have hfac_ge1 : ∀ p ∈ insert 2 h.primeFactors, (1 : ℝ) ≤ (1 - (p : ℝ)⁻¹)⁻¹ := fun p hp ↦
    (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast ((Finset.mem_insert.mp
      hp).elim (· ▸ Nat.prime_two) Nat.prime_of_mem_primeFactors).one_lt)))).mpr
      (sub_le_self 1 (by positivity))
  have hprod_le : ∏ p ∈ (2 * h).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      2 * ∏ p ∈ h.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    refine (Finset.prod_le_prod_of_subset_of_one_le₀ h2h_sub
      (fun p hp ↦ zero_le_one.trans (hfac_ge1 p (h2h_sub hp))) fun p hp _ ↦ hfac_ge1 p hp).trans ?_
    by_cases h2 : 2 ∈ h.primeFactors
    · rw [Finset.insert_eq_of_mem h2]; exact le_mul_of_one_le_left
        (prod_primeFactors_one_sub_inv_inv_nonneg h) (by norm_num)
    · rw [Finset.prod_insert h2]; norm_num
  have hinv_le : ∏ p ∈ h.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      2 * ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) := by
    have h2' := Finset.prod_one_sub_inv_zpow_neg_le (S := h.primeFactors)
      (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le) 1
    simpa [zpow_neg, zpow_natCast, one_div] using h2'
  rw [h2val]
  calc (∏ p ∈ (2 * h).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * 2
      ≤ (2 * (2 * ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹))) * 2 := mul_le_mul_of_nonneg_right
          (hprod_le.trans (mul_le_mul_of_nonneg_left hinv_le (by norm_num))) (by norm_num)
    _ = 8 * ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) := by ring

private lemma dvd_prod_prime_of_forall_mem {S : Finset ℕ} {m : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ m) : ∏ p ∈ S, p ∣ m := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p R hpR ih =>
    have hcop := Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes
      (hS p (Finset.mem_cons_self p R)).1 (hS q (Finset.mem_cons_of_mem hq)).1).mpr
      fun heq ↦ hpR (heq ▸ hq)
    rw [Finset.prod_cons]; exact hcop.mul_dvd_of_dvd_of_dvd
      (hS p (Finset.mem_cons_self p R)).2 (ih fun q hq ↦ hS q (Finset.mem_cons_of_mem hq))

private lemma shiftedPrime_fiber_sum_le_selbergTerms {h : ℕ} (y : ℝ) {z l : ℕ}
    (hl : l ∈ (Nat.oddSiftingProd z).divisors.filter (fun l : ℕ ↦ l ≤ z)) :
    (∑ x ∈ ((Finset.Icc 1 ⌊Real.sqrt z⌋₊).filter (fun a : ℕ ↦ a.Coprime (2 * h)) ×ˢ
        (Finset.Icc 1 ⌊Real.sqrt z⌋₊).filter (fun b : ℕ ↦ b.Coprime 2)).filter
        (fun x ↦ ∏ p ∈ (x.1 * x.2).primeFactors, p = l), (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) ≤
      (shiftedPrime h y z).selbergTerms l := by
  classical
  let W := ⌊Real.sqrt z⌋₊
  have hl_dvd_P : l ∣ Nat.oddSiftingProd z := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
  have hW_sq : W * W ≤ z := by
    have hm := _root_.mul_self_le_mul_self (Nat.cast_nonneg W) (Nat.floor_le (Real.sqrt_nonneg z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z)] at hm; exact_mod_cast hm
  let T₁ := l.primeFactors.filter (fun p ↦ p ∣ h)
  let T₂ := l.primeFactors.filter (fun p ↦ ¬ p ∣ h)
  have hT_disj : Disjoint T₁ T₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hT_union : T₁ ∪ T₂ = l.primeFactors := by
    ext p; simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter]; tauto
  let l₁ := ∏ p ∈ T₁, p; let l₂ := ∏ p ∈ T₂, p
  let U₁ := (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ T₁)
  let W₂ := (Finset.Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ T₂)
  let b₁ : ℕ → ℕ := fun b ↦ ∏ p ∈ T₁, p ^ b.factorization p
  let b₂ : ℕ → ℕ := fun b ↦ ∏ p ∈ T₂, p ^ b.factorization p
  let φ : ℕ × ℕ → (Σ _ : ℕ × ℕ, ℕ) := fun x ↦ ⟨(b₁ x.2 / l₁, (x.1 * b₂ x.2) / l₂), x.1⟩
  let g : (Σ _ : ℕ × ℕ, ℕ) → ℝ := fun s ↦ ((l₁ * s.1.1 : ℕ) : ℝ)⁻¹ * ((l₂ * s.1.2 : ℕ) : ℝ)⁻¹
  let A := (Finset.Icc 1 W).filter (fun a : ℕ ↦ a.Coprime (2 * h))
  let B := (Finset.Icc 1 W).filter (fun b : ℕ ↦ b.Coprime 2)
  let F_l := (A ×ˢ B).filter (fun x ↦ ∏ p ∈ (x.1 * x.2).primeFactors, p = l)
  have hfactor : ∀ x ∈ F_l, l₁ ∣ b₁ x.2 ∧ l₂ ∣ x.1 * b₂ x.2 ∧ b₁ x.2 * b₂ x.2 = x.2 ∧
      φ x ∈ (U₁ ×ˢ W₂).sigma (fun p ↦ (l₂ * p.2).divisors) ∧
      (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ = g (φ x) := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxAB, hrad_eq⟩
    rcases Finset.mem_product.mp hxAB with ⟨ha, hb⟩
    rcases Finset.mem_filter.mp ha with ⟨haI, ha_cop⟩; rcases Finset.mem_Icc.mp haI with ⟨ha1, haW⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1 with ⟨hb1, hbW⟩
    have ha0 : x.1 ≠ 0 := Nat.ne_of_gt ha1; have hb0 : x.2 ≠ 0 := Nat.ne_of_gt hb1
    have hab_le : x.1 * x.2 ≤ z := (Nat.mul_le_mul haW hbW).trans hW_sq
    have hpf_eq : (x.1 * x.2).primeFactors = l.primeFactors := by
      have h1 := Nat.primeFactors_prod fun p (hp : p ∈ (x.1 * x.2).primeFactors) ↦
        Nat.prime_of_mem_primeFactors hp
      rw [← h1, hrad_eq]
    have ha_pf : x.1.primeFactors ⊆ T₂ := fun p hp ↦ Finset.mem_filter.mpr ⟨hpf_eq ▸
      (Nat.primeFactors_mul ha0 hb0 ▸ Finset.mem_union_left _ hp), fun hph ↦ absurd (Nat.dvd_gcd
        (Nat.dvd_of_mem_primeFactors hp) (dvd_mul_of_dvd_right hph 2))
        (by rw [ha_cop]; exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one)⟩
    have hb_pf : x.2.primeFactors ⊆ l.primeFactors := fun p hp ↦ by
      rw [← hpf_eq, Nat.primeFactors_mul ha0 hb0]; exact Finset.mem_union_right _ hp
    have hb12 : b₁ x.2 * b₂ x.2 = x.2 := by
      dsimp only [b₁, b₂]; rw [← Finset.prod_union hT_disj, hT_union, ← Finset.prod_subset hb_pf
        fun p _ hp_not ↦ by rw [Finsupp.notMem_support_iff.mp hp_not, pow_zero]]
      exact (Nat.prod_primeFactors_pow_factorization hb0).symm
    have hl1_dvd : l₁ ∣ b₁ x.2 := Finset.prod_dvd_prod_of_dvd id _ fun p hp ↦ by
      have hpl : p ∈ (x.1 * x.2).primeFactors := hpf_eq ▸ (Finset.mem_filter.mp hp).1
      have hp_pr := Nat.prime_of_mem_primeFactors hpl
      have hnot_a : ¬ p ∣ x.1 := fun hpa ↦ absurd (Nat.dvd_gcd hpa (dvd_mul_of_dvd_right
        (Finset.mem_filter.mp hp).2 2)) (by rw [ha_cop]; exact hp_pr.not_dvd_one)
      exact dvd_pow_self p (hp_pr.factorization_pos_of_dvd hb0
        ((hp_pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hpl)).resolve_left hnot_a)).ne'
    have hl2_dvd : l₂ ∣ x.1 * b₂ x.2 := dvd_prod_prime_of_forall_mem fun p hp ↦ by
      have hpl : p ∈ (x.1 * x.2).primeFactors := hpf_eq ▸ (Finset.mem_filter.mp hp).1
      have hp_pr := Nat.prime_of_mem_primeFactors hpl
      have hpx : p ∣ b₁ x.2 * (x.1 * b₂ x.2) := by
        rw [show b₁ x.2 * (x.1 * b₂ x.2) = x.1 * (b₁ x.2 * b₂ x.2) by ring, hb12]
        exact Nat.dvd_of_mem_primeFactors hpl
      have hnot_b1 : ¬ p ∣ b₁ x.2 := fun hpb1 ↦ (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp
        (prime_mem_of_dvd_prod_pow (fun q hq ↦ Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp hq).1) x.2.factorization hp_pr hpb1)).2
      exact ⟨hp_pr, (hp_pr.dvd_mul.mp hpx).resolve_left hnot_b1⟩
    have hb1_pos : 1 ≤ b₁ x.2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hb12; omega
    have hb2_pos : 1 ≤ b₂ x.2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb12; omega
    have hl1_pos : 1 ≤ l₁ := Finset.one_le_prod fun _ hp ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
    have hl2_pos : 1 ≤ l₂ := Finset.one_le_prod fun _ hp ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
    have hu1_mul := Nat.mul_div_cancel' hl1_dvd; have hw_mul := Nat.mul_div_cancel' hl2_dvd
    have hu1_pos : 1 ≤ b₁ x.2 / l₁ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hu1_mul; omega
    have hw_pos : 1 ≤ (x.1 * b₂ x.2) / l₂ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hw_mul; have := Nat.mul_pos ha1 hb2_pos; omega
    have hprod_eq : x.1 * x.2 = (l₁ * (b₁ x.2 / l₁)) * (l₂ * ((x.1 * b₂ x.2) / l₂)) := by
      calc x.1 * x.2 = x.1 * (b₁ x.2 * b₂ x.2) := by rw [hb12]
        _ = (l₁ * (b₁ x.2 / l₁)) * (l₂ * ((x.1 * b₂ x.2) / l₂)) := by rw [hu1_mul, hw_mul]; ring
    have hg_eq : (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ = g (φ x) := by
      dsimp only [g, φ]; rw [← mul_inv, ← Nat.cast_mul, hprod_eq, Nat.cast_mul, mul_inv]
    exact ⟨hl1_dvd, hl2_dvd, hb12, Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1_pos, ((Nat.le_mul_of_pos_left _ hl1_pos).trans
        hu1_mul.le).trans (((Nat.le_mul_of_pos_right _ hb2_pos).trans hb12.le).trans
          ((Nat.le_mul_of_pos_left _ ha1).trans hab_le))⟩, fun p hp ↦ prime_mem_of_dvd_prod_pow
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) x.2.factorization
        (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans
          (Nat.div_dvd_of_dvd hl1_dvd))⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw_pos,
        ((Nat.le_mul_of_pos_left _ hl2_pos).trans hw_mul.le).trans ((Nat.mul_le_mul_left x.1
          ((Nat.le_mul_of_pos_left _ hb1_pos).trans hb12.le)).trans hab_le)⟩, fun p hp ↦ by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        rcases hp_pr.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans
            (Nat.div_dvd_of_dvd hl2_dvd)) with hpa | hpb2
        · exact ha_pf (Nat.mem_primeFactors.mpr ⟨hp_pr, hpa, ha0⟩)
        · exact prime_mem_of_dvd_prod_pow (fun q hq ↦ Nat.prime_of_mem_primeFactors
            (Finset.mem_filter.mp hq).1) x.2.factorization hp_pr hpb2⟩⟩,
      Nat.mem_divisors.mpr ⟨hw_mul.symm ▸ dvd_mul_right x.1 (b₂ x.2),
        (hw_mul.symm ▸ Nat.mul_pos ha1 hb2_pos).ne'⟩⟩, hg_eq⟩
  have hinj : Set.InjOn φ (F_l : Set (ℕ × ℕ)) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have ha_eq : x₁.1 = x₂.1 := congrArg Sigma.snd heq
    have hf1 := hfactor x₁ (Finset.mem_coe.mp hx₁); have hf2 := hfactor x₂ (Finset.mem_coe.mp hx₂)
    have hp1 : b₁ x₁.2 / l₁ = b₁ x₂.2 / l₁ := congrArg (fun s ↦ s.1.1) heq
    have hp2 : x₁.1 * b₂ x₁.2 / l₂ = x₂.1 * b₂ x₂.2 / l₂ := congrArg (fun s ↦ s.1.2) heq
    have hb1_eq : b₁ x₁.2 = b₁ x₂.2 := by
      rw [← Nat.mul_div_cancel' hf1.1, hp1, Nat.mul_div_cancel' hf2.1]
    have ha1_pos : 0 < x₁.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).1).1).1).1
    have hb2_eq : b₂ x₁.2 = b₂ x₂.2 := mul_left_cancel₀ ha1_pos.ne' (by
      rw [← Nat.mul_div_cancel' hf1.2.1, hp2, ha_eq, Nat.mul_div_cancel' hf2.2.1])
    exact Prod.ext ha_eq (by rw [← hf1.2.2.1, ← hf2.2.2.1, hb1_eq, hb2_eq])
  calc (∑ x ∈ F_l, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) = ∑ x ∈ F_l, g (φ x) :=
        Finset.sum_congr rfl fun x hx ↦ (hfactor x hx).2.2.2.2
    _ = ∑ y ∈ F_l.image φ, g y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ (U₁ ×ˢ W₂).sigma (fun p ↦ (l₂ * p.2).divisors), g y :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (hfactor x hx).2.2.2.1)
          fun _ _ _ ↦ by dsimp only [g]; positivity
    _ = (∑ u₁ ∈ U₁, (l₁ : ℝ)⁻¹ * (u₁ : ℝ)⁻¹) * (∑ w ∈ W₂, ((l₂ * w).divisors.card : ℝ) /
          ((l₂ * w : ℕ) : ℝ)) := by
        rw [Finset.sum_sigma, Finset.sum_product]; simp only [Finset.sum_const, nsmul_eq_mul, g]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        push_cast [div_eq_mul_inv]; ring
    _ ≤ (∏ p ∈ T₁, ((p : ℝ) - 1)⁻¹) * (∏ p ∈ T₂, (2 / ((p : ℝ) - 2))) := by
        have hT1_sub : (∑ u₁ ∈ U₁, (l₁ : ℝ)⁻¹ * (u₁ : ℝ)⁻¹) ≤ ∏ p ∈ T₁, ((p : ℝ) - 1)⁻¹ := by
          rw [← Finset.mul_sum]
          calc (l₁ : ℝ)⁻¹ * ∑ u₁ ∈ U₁, (u₁ : ℝ)⁻¹ ≤ (l₁ : ℝ)⁻¹ * ∏ p ∈ T₁, (1 - (p : ℝ)⁻¹)⁻¹ :=
                mul_le_mul_of_nonneg_left (Finset.sum_inv_primeFactors_subset_le (S := T₁)
                  (fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) z)
                  (by positivity)
            _ = ∏ p ∈ T₁, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) := by
                dsimp only [l₁]
                rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
            _ = ∏ p ∈ T₁, ((p : ℝ) - 1)⁻¹ := Finset.prod_congr rfl fun p hp ↦ by
                have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
                field_simp [show (p : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp_pr.ne_zero,
                  show (p : ℝ) - 1 ≠ 0 from sub_ne_zero.mpr (by exact_mod_cast hp_pr.ne_one)]
        exact mul_le_mul hT1_sub (sum_divisors_card_div_mul_primeFactors_subset_le (T := T₂)
          (fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
            Nat.three_le_of_prime_dvd_oddSiftingProd (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp).1) ((Nat.dvd_of_mem_primeFactors
              (Finset.mem_filter.mp hp).1).trans hl_dvd_P)⟩) z)
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.prod_nonneg fun p hp ↦ inv_nonneg.mpr
            (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp).1).one_le)))
    _ = (shiftedPrime h y z).selbergTerms l := by
        rw [shiftedPrime_selbergTerms_eq h y z hl_dvd_P, ← hT_union, Finset.prod_union hT_disj]
        congr 1 <;> exact Finset.prod_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]

private lemma sum_coprime_mul_sum_odd_le_selbergSum {h : ℕ} (y : ℝ) (z : ℕ) :
    (∑ a ∈ (Finset.Icc 1 ⌊Real.sqrt z⌋₊).filter (fun a : ℕ ↦ a.Coprime (2 * h)), (a : ℝ)⁻¹) *
        (∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt z⌋₊).filter (fun b : ℕ ↦ b.Coprime 2), (b : ℝ)⁻¹) ≤
      (shiftedPrime h y z).selbergSum z := by
  classical
  let W := ⌊Real.sqrt z⌋₊; let P := Nat.oddSiftingProd z
  have hP_sq := Nat.squarefree_oddSiftingProd z
  let A := (Finset.Icc 1 W).filter (fun a : ℕ ↦ a.Coprime (2 * h))
  let B := (Finset.Icc 1 W).filter (fun b : ℕ ↦ b.Coprime 2)
  have hW_sq : W * W ≤ z := by
    have hm := _root_.mul_self_le_mul_self (Nat.cast_nonneg W) (Nat.floor_le (Real.sqrt_nonneg z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z)] at hm; exact_mod_cast hm
  let rad : ℕ × ℕ → ℕ := fun x ↦ ∏ p ∈ (x.1 * x.2).primeFactors, p
  have hrad_maps : ∀ x ∈ A ×ˢ B, rad x ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) := fun x hx ↦ by
    rcases Finset.mem_product.mp hx with ⟨ha, hb⟩; rcases Finset.mem_filter.mp ha with ⟨haI, ha_cop⟩
    rcases Finset.mem_filter.mp hb with ⟨hbI, hb_cop⟩
    rcases Finset.mem_Icc.mp haI with ⟨ha1, haW⟩; rcases Finset.mem_Icc.mp hbI with ⟨hb1, hbW⟩
    have hab_le : x.1 * x.2 ≤ z := (Nat.mul_le_mul haW hbW).trans hW_sq
    have hab_pos : 1 ≤ x.1 * x.2 := Nat.mul_pos ha1 hb1
    have hsub_P : (x.1 * x.2).primeFactors ⊆ P.primeFactors := fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp; have hp_ab := Nat.dvd_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h2 ↦ (hp_pr.dvd_mul.mp hp_ab).elim
        (fun hpa ↦ absurd (Nat.dvd_gcd (h2 ▸ hpa) ⟨h, rfl⟩) (by rw [ha_cop]; decide))
        (fun hpb ↦ absurd (Nat.dvd_gcd (h2 ▸ hpb) dvd_rfl) (by rw [hb_cop]; decide))
      have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, (Nat.prime_dvd_oddSiftingProd_iff hp_pr).mpr
        ⟨(Nat.le_of_dvd hab_pos hp_ab).trans hab_le, hp3⟩, hP_sq.ne_zero⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id
      hsub_P).trans (Nat.prod_primeFactors_of_squarefree hP_sq).dvd, hP_sq.ne_zero⟩,
      (Nat.le_of_dvd hab_pos (Nat.prod_primeFactors_dvd (x.1 * x.2))).trans hab_le⟩
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to hrad_maps, BoundingSieve.selbergSum_def,
    shiftedPrime_prodPrimes]
  exact Finset.sum_le_sum fun l hl ↦ shiftedPrime_fiber_sum_le_selbergTerms y hl

/-- Quadratic harmonic lower bound
$(\log(\lfloor \sqrt{z} \rfloor_+ + 1))^2 \le 8 \bigl(\prod_{p \mid h} (1 + p^{-1})\bigr) S(z)$
for `BoundingSieve.shiftedPrime` ($h \ge 1$). -/
theorem log_sqrt_add_one_sq_le_mul_selbergSum_shiftedPrime {h : ℕ} (hh : 1 ≤ h) (y : ℝ) (z : ℕ) :
    (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 ≤
      8 * (∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹)) * (shiftedPrime h y z).selbergSum z := by
  let W := ⌊Real.sqrt z⌋₊
  have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) W]))
    (Nat.log_one_add_le_sum_Icc_inv W) 2
  have h2 : (∑ m ∈ Finset.Icc 1 W, (m : ℝ)⁻¹) ^ 2 ≤ ((∏ p ∈ (2 * h).primeFactors,
      (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ (2 : ℕ).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)) *
      ((∑ a ∈ (Finset.Icc 1 W).filter (fun a : ℕ ↦ a.Coprime (2 * h)), (a : ℝ)⁻¹) *
        (∑ b ∈ (Finset.Icc 1 W).filter (fun b : ℕ ↦ b.Coprime 2), (b : ℝ)⁻¹)) := by
    rw [sq]
    have hm1 := sum_Icc_inv_le_prod_primeFactors_mul_sum_coprime (by omega : 1 ≤ 2 * h) W
    have hm2 := sum_Icc_inv_le_prod_primeFactors_mul_sum_coprime (by decide : 1 ≤ 2) W
    calc (∑ m ∈ Finset.Icc 1 W, (m : ℝ)⁻¹) * (∑ m ∈ Finset.Icc 1 W, (m : ℝ)⁻¹) ≤ ((∏ p ∈
          (2 * h).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * ∑ a ∈ (Finset.Icc 1 W).filter
          (fun a : ℕ ↦ a.Coprime (2 * h)), (a : ℝ)⁻¹) * ((∏ p ∈ (2 : ℕ).primeFactors,
          (1 - (p : ℝ)⁻¹)⁻¹) * ∑ b ∈ (Finset.Icc 1 W).filter (fun b : ℕ ↦ b.Coprime 2),
          (b : ℝ)⁻¹) := mul_le_mul hm1 hm2 (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (mul_nonneg (prod_primeFactors_one_sub_inv_inv_nonneg (2 * h))
            (Finset.sum_nonneg fun _ _ ↦ by positivity))
      _ = _ := by ring
  exact h1.trans (h2.trans (mul_le_mul (prod_primeFactors_two_mul_inv_one_sub_inv_mul_two_le hh)
    (sum_coprime_mul_sum_odd_le_selbergSum (h := h) y z) (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by
      positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)))

end BoundingSieve

/-! ### Nathanson Theorem 7.3 Shifted Prime-Pair Upper Bound -/

namespace Nat

private lemma two_mul_add_sq_mul_log_le {x : ℝ} (hx : 3 ≤ x) : 2 * (⌊x ^ (1 / 4 : ℝ)⌋₊ : ℝ) +
      (⌊x ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ 2 * (1 + Real.log (2 * (⌊x ^ (1 / 4 : ℝ)⌋₊ : ℝ))) ^ 3 ≤
    38400 * (x / (Real.log x) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr
    (Real.exp_one_lt_three.le.trans hx)
  have hlog_pos : 0 < Real.log x := by linarith
  let R := x ^ (1 / 4 : ℝ); let z := ⌊R⌋₊
  have hz1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast (Real.one_lt_rpow (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 4)).le)
  have hz_le_R : (z : ℝ) ≤ R := Nat.floor_le (by positivity)
  have hz_sq_sqrt : (z : ℝ) ^ 2 ≤ Real.sqrt x := (pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_R
    2).trans_eq <| by dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
      Real.sqrt_eq_rpow]; norm_num
  have hz_sqrt := (le_self_pow₀ (by exact_mod_cast hz1 : (1 : ℝ) ≤ z) (by decide)).trans hz_sq_sqrt
  have hlog_2z : 1 + Real.log (2 * (z : ℝ)) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : z ≠ 0))]
    have hlogz : Real.log z ≤ Real.log x / 4 := (Real.log_le_log (by exact_mod_cast hz1)
      hz_le_R).trans_eq <| by dsimp only [R]; rw [Real.log_rpow hx_pos]; ring
    linarith [Real.log_two_lt_d9]
  have h1log_nn : 0 ≤ 1 + Real.log (2 * (z : ℝ)) := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * z) : (1 : ℝ) ≤ 2 * z)]
  have hpoly : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
      10 * Real.sqrt x * (Real.log x) ^ 3 := by
    have ht2 := mul_le_mul hz_sq_sqrt (pow_le_pow_left₀ h1log_nn hlog_2z 3)
      (pow_nonneg h1log_nn 3) (Real.sqrt_nonneg x)
    have ht1 : 2 * (z : ℝ) ≤ 2 * Real.sqrt x * (Real.log x) ^ 3 := (by linarith only [hz_sqrt] :
      2 * (z : ℝ) ≤ 2 * Real.sqrt x * 1).trans (mul_le_mul_of_nonneg_left (one_le_pow₀ hlog1)
        (by positivity))
    linarith only [ht1, ht2, show Real.sqrt x * (2 * Real.log x) ^ 3 =
      8 * Real.sqrt x * (Real.log x) ^ 3 by ring]
  have hexp5 : (Real.log x) ^ 5 ≤ 3840 * Real.sqrt x := by
    have h1 := Real.pow_div_factorial_le_exp (Real.log x / 2) (by positivity) 5
    have hexp : Real.exp (Real.log x / 2) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; ring
    rw [hexp, div_pow, show (5 : ℕ).factorial = 120 by decide, Nat.cast_ofNat] at h1
    linarith [(div_le_iff₀ (by norm_num)).mp ((div_le_iff₀ (by norm_num)).mp h1)]
  refine hpoly.trans ?_; rw [mul_div_assoc', le_div_iff₀ (pow_pos hlog_pos 2)]
  calc 10 * Real.sqrt x * (Real.log x) ^ 3 * (Real.log x) ^ 2 = 10 * Real.sqrt x *
        (Real.log x) ^ 5 := by ring
    _ ≤ 10 * Real.sqrt x * (3840 * Real.sqrt x) := mul_le_mul_of_nonneg_left hexp5 (by positivity)
    _ = 38400 * (Real.sqrt x * Real.sqrt x) := by ring
    _ = 38400 * x := by rw [Real.mul_self_sqrt hx_pos.le]

/-- Explicit Nathanson Theorem 7.3 shifted prime-pair upper bound: for every integer $h \ge 1$ and
real $x \ge 3$,
$\pi_2(x, h) \le 2^{16} \frac{x}{(\log x)^2} \prod_{p \mid h} \bigl(1 + \frac{1}{p}\bigr)$. -/
theorem shiftedPrimePairCount_le {h : ℕ} (hh : 1 ≤ h) {x : ℝ} (hx : 3 ≤ x) :
    (shiftedPrimePairCount x h : ℝ) ≤
      (2 : ℝ) ^ 16 * (x / (Real.log x) ^ 2) * ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one
    ((Real.le_log_iff_exp_le hx_pos).mpr (Real.exp_one_lt_three.le.trans hx))
  let E := ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹)
  have hE_ge1 := prod_primeFactors_one_add_inv_ge_one h
  rcases Nat.even_or_odd h with _ | hh_odd
  · let R := x ^ (1 / 4 : ℝ); let z := ⌊R⌋₊; let W := ⌊Real.sqrt z⌋₊
    have hz1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast (Real.one_lt_rpow (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 4)).le)
    have hlog_W : Real.log x / 8 ≤ Real.log ((W : ℝ) + 1) := by
      have hm := _root_.mul_self_lt_mul_self (Real.sqrt_nonneg z)
        (Nat.lt_floor_add_one (Real.sqrt z))
      rw [Real.mul_self_sqrt (Nat.cast_nonneg z), ← sq] at hm
      have hlog_R := Real.log_lt_log (by positivity) ((Nat.lt_floor_add_one R).trans_le (by
        exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hm) : (z : ℝ) + 1 ≤ ((W : ℝ) + 1) ^ 2))
      dsimp only [R] at hlog_R; rw [Real.log_rpow hx_pos, Real.log_pow, Nat.cast_ofNat] at hlog_R
      linarith only [hlog_R]
    let P := oddSiftingProd z; let s := BoundingSieve.shiftedPrime h x z
    let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (1 : ℤ))
    let b₂ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ (h : ℤ))
    have hmain : x / s.selbergSum z ≤ 512 * E * (x / (Real.log x) ^ 2) := by
      have h1 := ((show (Real.log x) ^ 2 / 64 = (Real.log x / 8) ^ 2 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) hlog_W 2)).trans
        (BoundingSieve.log_sqrt_add_one_sq_le_mul_selbergSum_shiftedPrime hh x z)
      rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz1))]
      calc x = (64 * x / (Real.log x) ^ 2) * ((Real.log x) ^ 2 / 64) := by field_simp
        _ ≤ (64 * x / (Real.log x) ^ 2) * (8 * E * s.selbergSum z) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 512 * E * (x / (Real.log x) ^ 2) * s.selbergSum z := by ring
    have herr : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
        38400 * E * (x / (Real.log x) ^ 2) := (two_mul_add_sq_mul_log_le hx).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_ge1
        (by norm_num : (0 : ℝ) ≤ 38400)) (by positivity : 0 ≤ x / (Real.log x) ^ 2))
    have hsift := Int.linearFormsSiftedCount_le_div_selbergSum_add 2 a₂ b₂ x P
      (squarefree_oddSiftingProd z) (fun _ hp _ ↦ Int.linearFormSolutionCount_shifted_pos h hp)
      (fun _ hp hpP ↦ Int.linearFormSolutionCount_shifted_lt_of_dvd h hp hpP) hz1
    rw [max_eq_left hx_pos.le, ← BoundingSieve.shiftedPrime_def] at hsift
    have hred : (shiftedPrimePairCount x h : ℝ) ≤ 2 * (z : ℝ) +
        (Int.linearFormsSiftedCount 2 a₂ b₂ x P : ℝ) := by
      exact_mod_cast (shiftedPrimePairCount_le_linearFormsPrimeCount x h).trans
        (Int.linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 2
          (Fin.cases one_ne_zero (fun _ ↦ one_ne_zero)) x
          fun _ hp hpP ↦ le_of_prime_dvd_oddSiftingProd hp hpP)
    have hrem_sum := Int.sum_divisors_oddSiftingProd_lcm_le h hz1
    have hcomb : (shiftedPrimePairCount x h : ℝ) ≤ (512 + 38400) * (x / (Real.log x) ^ 2) * E := by
      dsimp only [s] at hmain; linarith only [hred, hsift, hmain, hrem_sum, herr, show
        (512 + 38400) * (x / (Real.log x) ^ 2) * E = 512 * E * (x / (Real.log x) ^ 2) +
          38400 * E * (x / (Real.log x) ^ 2) by ring]
    exact hcomb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (512 + 38400 : ℝ) ≤ 2 ^ 16) (by positivity)) (by positivity))
  · have hlog_sq_le : (Real.log x) ^ 2 ≤ 4 * x := by
      have h1 := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)).trans
        (by linarith : Real.sqrt x - 1 ≤ Real.sqrt x)
      have h2 : Real.log x ≤ 2 * Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos] at h1; rw [Real.sqrt_eq_rpow]; linarith
      calc (Real.log x) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := pow_le_pow_left₀ hlog_pos.le h2 2
        _ = 4 * x := by rw [mul_pow, Real.sq_sqrt hx_pos.le]; norm_num
    calc (shiftedPrimePairCount x h : ℝ) ≤ 1 := by
          exact_mod_cast shiftedPrimePairCount_le_one_of_odd x hh_odd
      _ ≤ 4 * (x / (Real.log x) ^ 2) := by
          rw [← mul_div_assoc, one_le_div (pow_pos hlog_pos 2)]; exact hlog_sq_le
      _ ≤ (2 : ℝ) ^ 16 * (x / (Real.log x) ^ 2) * E := (mul_le_mul_of_nonneg_right
          (by norm_num : (4 : ℝ) ≤ 2 ^ 16) (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) hE_ge1)

/-- Existential Nathanson Theorem 7.3 shifted prime-pair upper bound: there exists $C > 0$ such
that for all $h \ge 1$ and $x \ge 3$,
$\pi_2(x, h) \le C \frac{x}{(\log x)^2} \prod_{p \mid h} \bigl(1 + \frac{1}{p}\bigr)$. -/
theorem exists_shiftedPrimePairCount_le : ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, 1 ≤ h → ∀ {x : ℝ}, 3 ≤ x →
    (shiftedPrimePairCount x h : ℝ) ≤ C * (x / (Real.log x) ^ 2) *
      ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) :=
  ⟨(2 : ℝ) ^ 16, by positivity, fun {h} hh {x} hx ↦ shiftedPrimePairCount_le hh hx⟩

/-- Combined Nathanson--Halberstam--Richert shifted prime-pair bound: there exists $C > 0$ such
that for all $h \ge 1$ and $x \ge 3$,
$\pi_2(x, h) \le C \frac{x}{(\log x)^2} \log\log(h + 2)$. -/
theorem exists_shiftedPrimePairCount_le_mul_log_log : ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, 1 ≤ h →
    ∀ {x : ℝ}, 3 ≤ x → (shiftedPrimePairCount x h : ℝ) ≤
      C * (x / (Real.log x) ^ 2) * Real.log (Real.log ((h : ℝ) + 2)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_shiftedPrimePairCount_le
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_prod_primeFactors_one_add_inv_le
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun {h} hh {x} hx ↦ ?_⟩
  calc (shiftedPrimePairCount x h : ℝ) ≤ C₁ * (x / (Real.log x) ^ 2) *
        ∏ p ∈ h.primeFactors, (1 + (p : ℝ)⁻¹) := hC₁ hh hx
    _ ≤ C₁ * (x / (Real.log x) ^ 2) * (C₂ * Real.log (Real.log ((h : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left (hC₂ hh) (by positivity)
    _ = C₁ * C₂ * (x / (Real.log x) ^ 2) * Real.log (Real.log ((h : ℝ) + 2)) := by ring

end Nat
