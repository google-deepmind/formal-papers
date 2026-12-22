module

public import PaperLib.NumberTheory.Jacobsthal.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Positivity

/-!
# Upper Bounds and Extremal Values for the Jacobsthal Function

This module proves Kanold's exponential upper bound $j(n) \le 2^{\omega(n)}$ for all positive
natural numbers $n$, defines the extremal Jacobsthal function $H(r) = \max_{\omega(n) = r} j(n)$
(`Nat.jacobsthalMax`), establishes its basic finiteness and attainment properties, and evaluates
$H(r)$ exactly for $r \le 3$.

## Main declarations

- `Nat.jacobsthal_le_two_pow_cardDistinctFactors`: Kanold's upper bound $j(n) \le 2^{\omega(n)}$
  for every $n \ge 1$.
- `Nat.jacobsthalMaxSet`: the set of Jacobsthal values $j(n)$ over positive $n$ with
  $\omega(n) = r$.
- `Nat.jacobsthalMax`: the extremal Jacobsthal value $\sup \{ j(n) \mid 1 \le n,\ \omega(n) = r \}$.
- `Nat.jacobsthalMax_def`, `Nat.jacobsthalMaxSet_nonempty`, `Nat.jacobsthalMaxSet_bddAbove`,
  `Nat.jacobsthal_le_jacobsthalMax`, `Nat.jacobsthal_primorialProd_le_jacobsthalMax`,
  `Nat.exists_eq_jacobsthalMax`, `Nat.jacobsthalMax_le_two_pow`: core API for `Nat.jacobsthalMax`.
- `Nat.jacobsthalMax_zero`, `Nat.jacobsthalMax_one`, `Nat.jacobsthalMax_two`,
  `Nat.jacobsthalMax_three`: exact small-rank evaluations $H(0) = 1$, $H(1) = 2$, $H(2) = 4$,
  and $H(3) = 6$.

## References

* Grace Natalie Jaffe, *Denominators in the Farey Sequence, the Stern Sequence, and the
  Frobenius Problem with Relatively Prime Multipliers*, arXiv:2610.17267 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

open scoped ArithmeticFunction.omega ArithmeticFunction.Moebius

namespace Nat

/-! ### Prime-factor indexing and interval divisibility counts -/

private lemma prime_nth_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nth_prime_le_orderEmb {n r : ℕ} (hcard : n.primeFactors.card = r) (j : Fin r) :
    Nat.nth Nat.Prime j.val ≤ n.primeFactors.orderEmbOfFin hcard j := by
  let s := n.primeFactors
  let f := s.orderEmbOfFin hcard
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two]
    exact (Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem hcard ⟨0, hj⟩)).two_le
  | succ j ih =>
    have hlt : Nat.nth Nat.Prime j < f ⟨j + 1, hj⟩ :=
      lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hj)) (f.strictMono (Nat.lt_succ_self j))
    have hp := Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem hcard ⟨j + 1, hj⟩)
    exact (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hlt

private lemma nth_prime_add_one_le_orderEmb {n r : ℕ} (hodd : ¬ 2 ∣ n)
    (hcard : n.primeFactors.card = r) (j : Fin r) :
    Nat.nth Nat.Prime (j.val + 1) ≤ n.primeFactors.orderEmbOfFin hcard j := by
  let s := n.primeFactors
  let f := s.orderEmbOfFin hcard
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    rw [zero_add, Nat.nth_prime_one_eq_three]
    have hmem := s.orderEmbOfFin_mem hcard ⟨0, hj⟩
    rcases (Nat.prime_of_mem_primeFactors hmem).two_le.lt_or_eq with hgt | heq
    · exact hgt
    · exact absurd (heq ▸ Nat.dvd_of_mem_primeFactors hmem) hodd
  | succ j ih =>
    have hlt : Nat.nth Nat.Prime (j + 1) < f ⟨j + 1, hj⟩ :=
      lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hj)) (f.strictMono (Nat.lt_succ_self j))
    have hp := Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem hcard ⟨j + 1, hj⟩)
    exact (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hlt

private lemma card_filter_dvd_le (a M d : ℕ) (hd : 1 ≤ d) :
    ((Finset.range M).filter fun z ↦ d ∣ a + z).card ≤ (M + d - 1) / d := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · set B := (Finset.range M).filter fun z ↦ d ∣ a + z
    have hmaps : Set.MapsTo (fun z ↦ z / d) (B : Set ℕ)
        (Finset.range ((M + d - 1) / d) : Set ℕ) := fun z hz ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, B] at hz ⊢
      have hdiv_le : z / d ≤ (M - 1) / d := Nat.div_le_div_right (by omega)
      rw [show M + d - 1 = (M - 1) + d by omega, Nat.add_div_right _ hd]; omega
    have hlt_ne : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ < z₂ → z₁ / d ≠ z₂ / d := fun z₁ hz₁ z₂ hz₂ hlt heq ↦ by
      simp only [Finset.mem_filter, B] at hz₁ hz₂
      have hdvd : d ∣ z₂ - z₁ :=
        (show (a + z₂) - (a + z₁) = z₂ - z₁ by omega) ▸ Nat.dvd_sub hz₂.2 hz₁.2
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hdiv : z₁ / d + 1 ≤ z₂ / d :=
        (Nat.add_div_right z₁ hd).symm ▸ Nat.div_le_div_right (by omega)
      omega
    have hinj : (B : Set ℕ).InjOn (fun z ↦ z / d) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      dsimp only at heq
      rcases Nat.lt_trichotomy z₁ z₂ with hlt | rfl | hlt
      · exact absurd heq (hlt_ne z₁ hz₁ z₂ hz₂ hlt)
      · rfl
      · exact absurd heq.symm (hlt_ne z₂ hz₂ z₁ hz₁ hlt)
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj

private lemma card_filter_dvd_ge (a M d : ℕ) (hd : 1 ≤ d) :
    M / d ≤ ((Finset.range M).filter fun z ↦ d ∣ a + z).card := by
  set r : ℕ := (d - a % d) % d
  have har_dvd : d ∣ a + r := by
    have hmod : (a + r) % d = 0 := by
      rw [Nat.add_mod]
      have h1 : a % d < d := Nat.mod_lt a hd
      rcases Nat.eq_zero_or_pos (a % d) with h0 | hpos
      · have hr0 : r = 0 := by dsimp only [r]; rw [h0, Nat.sub_zero, Nat.mod_self]
        rw [h0, hr0]; simp
      · have hr_eq : r = d - a % d := Nat.mod_eq_of_lt (by omega)
        have hlt_sub : d - a % d < d := by omega
        rw [hr_eq, Nat.mod_eq_of_lt hlt_sub, show a % d + (d - a % d) = d by omega, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hmod
  set B := (Finset.range M).filter fun z ↦ d ∣ a + z
  have hmaps : Set.MapsTo (fun k ↦ k * d + r) (Finset.range (M / d) : Set ℕ) (B : Set ℕ) :=
    fun k hk ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, B] at hk ⊢
      refine ⟨?_, ?_⟩
      · have hk1 : (k + 1) * d ≤ (M / d) * d := Nat.mul_le_mul_right d hk
        have hmul_le := Nat.div_mul_le_self M d
        have hkd : k * d + d = (k + 1) * d := by ring
        have hr_lt : r < d := Nat.mod_lt _ hd
        omega
      · rw [show a + (k * d + r) = (a + r) + k * d by omega]
        exact dvd_add har_dvd (dvd_mul_left d k)
  have hinj : (Finset.range (M / d) : Set ℕ).InjOn (fun k ↦ k * d + r) := fun k₁ _ k₂ _ heq ↦ by
    dsimp only at heq
    exact Nat.mul_right_cancel hd (by omega)
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj

private lemma div_add_sub_div_le (u L q : ℕ) (hq : 1 ≤ q) :
    (u + L) / q - u / q ≤ L / q + 1 := by
  have h1 := (Nat.div_add_mod u q).symm
  have h2 := (Nat.div_add_mod L q).symm
  have hm1 := Nat.mod_lt u hq
  have hm2 := Nat.mod_lt L hq
  have hdiv_lt : (u + L) / q < u / q + L / q + 2 := Nat.div_lt_of_lt_mul (by nlinarith)
  exact Nat.sub_le_of_le_add (by linarith [hdiv_lt])

private lemma coprime_of_forall_primeFactor_not_dvd {x n : ℕ} (hn : 1 ≤ n)
    (hnot : ∀ p ∈ n.primeFactors, ¬ p ∣ x) : Nat.Coprime x n := by
  by_contra hnc
  set g := Nat.gcd x n
  have hg0 : g ≠ 0 := fun h0 ↦ by have : n = 0 := Nat.eq_zero_of_gcd_eq_zero_right h0; omega
  have hp : g.minFac.Prime := Nat.minFac_prime (by change g ≠ 1 at hnc; omega)
  have hpg : g.minFac ∣ g := Nat.minFac_dvd g
  exact hnot g.minFac
    (Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right x n), by omega⟩)
    (hpg.trans (Nat.gcd_dvd_left x n))

private lemma exists_coprime_of_sum_div_lt {a n L : ℕ} (hn : 1 ≤ n)
    (hsum : ∑ p ∈ n.primeFactors, (L + p - 1) / p < L) :
    ∃ i < L, Nat.Coprime (a + i) n := by
  set bad := n.primeFactors.biUnion fun p ↦ (Finset.range L).filter fun i ↦ p ∣ a + i
  have hbad_le : bad.card ≤ ∑ p ∈ n.primeFactors, (L + p - 1) / p :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hp ↦
      card_filter_dvd_le a L p (Nat.prime_of_mem_primeFactors hp).pos)
  have hdiff_pos : 0 < ((Finset.range L) \ bad).card := by
    have hle := Finset.card_sdiff_add_card_inter (Finset.range L) bad
    have hinter : ((Finset.range L) ∩ bad).card ≤ bad.card :=
      Finset.card_le_card Finset.inter_subset_right
    simp only [Finset.card_range] at hle; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion] at hi
  rcases hi with ⟨hiL, hnot⟩
  refine ⟨i, hiL, coprime_of_forall_primeFactor_not_dvd hn fun p hp hdvd ↦ ?_⟩
  exact hnot ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, hdvd⟩⟩

/-! ### Möbius sieve estimates on intervals -/

private def invRat : ArithmeticFunction ℚ where
  toFun n := if n = 0 then 0 else (n : ℚ)⁻¹
  map_zero' := ite_eq_left rfl

private lemma isMultiplicative_invRat : invRat.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [invRat], fun {a b} ha hb _ ↦ ?_⟩
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [invRat, ArithmeticFunction.coe_mk, hab, ha, hb, ↓reduceIte, Nat.cast_mul, mul_inv]

private lemma indicator_coprime_eq_sum_moebius (x P : ℕ) (hP : 0 < P) :
    (if Nat.Coprime x P then (1 : ℤ) else 0) =
      ∑ d ∈ P.divisors, if d ∣ x then μ d else 0 := by
  set g := Nat.gcd x P
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x hP
  have h1 : (if g = 1 then (1 : ℤ) else 0) = ((1 : ArithmeticFunction ℤ) g) := by
    simp [ArithmeticFunction.one_apply]
  have hmul : ((1 : ArithmeticFunction ℤ) g) = ∑ d ∈ g.divisors, μ d := by
    rw [← ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.coe_mul_zeta_apply]
  have hsum : ∑ d ∈ g.divisors, μ d = ∑ d ∈ P.divisors, if d ∣ x then μ d else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, g]; constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨hdvd.trans (Nat.gcd_dvd_right x P), hP.ne'⟩, hdvd.trans (Nat.gcd_dvd_left x P)⟩
    · rintro ⟨⟨hdP, _⟩, hdx⟩
      exact ⟨Nat.dvd_gcd hdx hdP, hg_pos.ne'⟩
  change (if g = 1 then (1 : ℤ) else 0) = _; rw [h1, hmul, hsum]

private lemma card_coprime_range_eq_sum_moebius (a M P : ℕ) (hP : 0 < P) :
    (((Finset.range M).filter fun z ↦ Nat.Coprime (a + z) P).card : ℚ) =
      ∑ d ∈ P.divisors, (μ d : ℚ) * (((Finset.range M).filter fun z ↦ d ∣ a + z).card : ℚ) := by
  have hint : (((Finset.range M).filter fun z ↦ Nat.Coprime (a + z) P).card : ℤ) =
      ∑ d ∈ P.divisors, μ d * (((Finset.range M).filter fun z ↦ d ∣ a + z).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, indicator_coprime_eq_sum_moebius _ P hP]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
  exact_mod_cast hint

private lemma card_divisors_of_squarefree {P : ℕ} (hP : Squarefree P) :
    P.divisors.card = 2 ^ P.primeFactors.card := by
  rw [Nat.card_divisors hP.ne_zero]
  calc
    ∏ p ∈ P.primeFactors, (P.factorization p + 1) = ∏ _p ∈ P.primeFactors, 2 :=
      Finset.prod_congr rfl fun p hp ↦ by
        rw [Nat.factorization_eq_one_of_squarefree hP
          (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    _ = 2 ^ P.primeFactors.card := Finset.prod_const _

private lemma abs_count_dvd_sub_div_le_one (a M d : ℕ) (hd : 1 ≤ d) :
    |(((Finset.range M).filter fun z ↦ d ∣ a + z).card : ℚ) - (M : ℚ) / (d : ℚ)| ≤ 1 := by
  set c := ((Finset.range M).filter fun z ↦ d ∣ a + z).card
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hupper : (c : ℚ) ≤ (M : ℚ) / (d : ℚ) + 1 := by
    have h1 := Nat.div_mul_le_self (M + d - 1) d
    have h2q : (((M + d - 1) / d : ℕ) : ℚ) * (d : ℚ) ≤ (M : ℚ) + (d : ℚ) := by
      exact_mod_cast (show ((M + d - 1) / d : ℕ) * d ≤ M + d by omega)
    have hcq : (c : ℚ) ≤ (((M + d - 1) / d : ℕ) : ℚ) := by
      exact_mod_cast card_filter_dvd_le a M d hd
    have hdiv := (le_div_iff₀ hd_pos).mpr h2q
    rw [add_div, div_self hd_pos.ne'] at hdiv; linarith
  have hlower : (M : ℚ) / (d : ℚ) - 1 ≤ (c : ℚ) := by
    have hlt_nat := Nat.lt_mul_div_succ M hd
    have hlt_q : (M : ℚ) ≤ (d : ℚ) * ((M / d : ℕ) : ℚ) + (d : ℚ) := by
      exact_mod_cast (show M ≤ d * (M / d) + d by nlinarith)
    have hdiv : (M : ℚ) / (d : ℚ) - 1 ≤ ((M / d : ℕ) : ℚ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]; linarith
    have hcq : ((M / d : ℕ) : ℚ) ≤ (c : ℚ) := by exact_mod_cast card_filter_dvd_ge a M d hd
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma card_coprime_range_bounds (a M P : ℕ) (hP : Squarefree P) :
    (M : ℚ) * (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℚ))) - (2 ^ P.primeFactors.card - 1 : ℚ) ≤
        (((Finset.range M).filter fun z ↦ Nat.Coprime (a + z) P).card : ℚ) ∧
      (((Finset.range M).filter fun z ↦ Nat.Coprime (a + z) P).card : ℚ) ≤
        (M : ℚ) * (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℚ))) +
          (2 ^ P.primeFactors.card - 1 : ℚ) := by
  have hP_pos : 0 < P := Nat.pos_of_ne_zero hP.ne_zero
  set C := (((Finset.range M).filter fun z ↦ Nat.Coprime (a + z) P).card : ℚ)
  set α := ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℚ))
  set f : ℕ → ℚ := fun d ↦ (((Finset.range M).filter fun z ↦ d ∣ a + z).card : ℚ)
  set E : ℕ → ℚ := fun d ↦ f d - (M : ℚ) / (d : ℚ)
  have hmain : α = ∑ d ∈ P.divisors, (μ d : ℚ) * (1 / (d : ℚ)) := by
    have hprod := isMultiplicative_invRat.prodPrimeFactors_one_sub invRat hP.ne_zero
    have hlhs : α = ∏ p ∈ P.primeFactors, (1 - invRat p) := Finset.prod_congr rfl fun p hp ↦ by
      simp [invRat, (Nat.prime_of_mem_primeFactors hp).ne_zero, one_div]
    have hrhs : ∑ d ∈ P.divisors, (μ d : ℚ) * invRat d =
        ∑ d ∈ P.divisors, (μ d : ℚ) * (1 / (d : ℚ)) := Finset.sum_congr rfl fun d hd ↦ by
      simp [invRat, (Nat.pos_of_mem_divisors hd).ne', one_div]
    rw [hlhs, hprod, hrhs]
  have hC_eq : C = (M : ℚ) * α + ∑ d ∈ P.divisors, (μ d : ℚ) * E d := by
    dsimp only [C]
    rw [card_coprime_range_eq_sum_moebius a M P hP_pos, hmain, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    change (μ d : ℚ) * f d =
      (M : ℚ) * ((μ d : ℚ) * (1 / (d : ℚ))) + (μ d : ℚ) * (f d - (M : ℚ) / (d : ℚ))
    ring
  have hE1 : E 1 = 0 := by
    have hf1 : f 1 = (M : ℚ) := by simp [f]
    simp [E, hf1]
  have h1mem : (1 : ℕ) ∈ P.divisors := Nat.one_mem_divisors.mpr hP.ne_zero
  have herr_abs : |∑ d ∈ P.divisors, (μ d : ℚ) * E d| ≤ (2 ^ P.primeFactors.card - 1 : ℚ) := by
    rw [← Finset.add_sum_erase P.divisors (fun d ↦ (μ d : ℚ) * E d) h1mem, hE1, mul_zero, zero_add]
    calc
      |∑ d ∈ P.divisors.erase 1, (μ d : ℚ) * E d|
          ≤ ∑ d ∈ P.divisors.erase 1, |(μ d : ℚ) * E d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ P.divisors.erase 1, (1 : ℚ) := Finset.sum_le_sum fun d hd ↦ by
          have hmu : |(μ d : ℚ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hEd := abs_count_dvd_sub_div_le_one a M d
            (Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd).2)
          rw [abs_mul]; nlinarith [abs_nonneg (μ d : ℚ), abs_nonneg (E d)]
      _ = ((P.divisors.erase 1).card : ℚ) := by simp
      _ = (2 ^ P.primeFactors.card - 1 : ℚ) := by
          rw [Finset.card_erase_of_mem h1mem, card_divisors_of_squarefree hP,
            Nat.cast_sub Nat.one_le_two_pow]
          simp
  rw [hC_eq]
  have hle := abs_le.mp herr_abs
  exact ⟨by linarith, by linarith⟩

private lemma card_filter_coprime_dvd_le (a L P q : ℕ) (hq : 1 ≤ q) (hL : 1 ≤ L) :
    ∃ y₀ M : ℕ, M ≤ L / q + 1 ∧
      ((Finset.range L).filter fun i ↦ Nat.Coprime (a + i) P ∧ q ∣ a + i).card ≤
        ((Finset.range M).filter fun z ↦ Nat.Coprime (y₀ + z) P).card := by
  set y₀ := (a + q - 1) / q
  set y₁ := (a + L + q - 1) / q
  set M := y₁ - y₀
  have hy0_le_of : ∀ i y : ℕ, a + i = q * y → y₀ ≤ y := fun i y hy ↦ by
    have hmul : q * (y + 1) = q * y + q := by ring
    have hdiv_lt : y₀ < y + 1 := Nat.div_lt_of_lt_mul (by omega)
    omega
  refine ⟨y₀, M, ?_, ?_⟩
  · change (a + L + q - 1) / q - (a + q - 1) / q ≤ L / q + 1
    rw [show a + L + q - 1 = (a + q - 1) + L by omega]
    exact div_add_sub_div_le (a + q - 1) L q hq
  · set B := (Finset.range L).filter fun i ↦ Nat.Coprime (a + i) P ∧ q ∣ a + i
    set T := (Finset.range M).filter fun z ↦ Nat.Coprime (y₀ + z) P
    have hmaps : Set.MapsTo (fun i ↦ (a + i) / q - y₀) (B : Set ℕ) (T : Set ℕ) := fun i hi ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, B, T] at hi ⊢
      rcases hi with ⟨hiL, hcop, ⟨y, hy⟩⟩
      have hdiv_eq : (a + i) / q = y := (mul_comm q y ▸ hy) ▸ Nat.mul_div_left y hq
      have hy0_le := hy0_le_of i y hy
      have hmul : (y + 1) * q = q * y + q := by ring
      have hle_mul : (y + 1) * q ≤ a + L + q - 1 := by omega
      have hy_lt : y < y₁ :=
        lt_of_lt_of_le (Nat.lt_succ_self y) ((Nat.le_div_iff_mul_le hq).mpr hle_mul)
      have hcop_z : Nat.Coprime (y₀ + (y - y₀)) P := by
        rw [show y₀ + (y - y₀) = y by omega]
        exact (hy ▸ hcop).coprime_dvd_left (dvd_mul_left y q)
      rw [hdiv_eq]; exact ⟨by omega, hcop_z⟩
    have hinj : (B : Set ℕ).InjOn (fun i ↦ (a + i) / q - y₀) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, B] at hi₁ hi₂
      rcases hi₁ with ⟨_, _, ⟨y₁', hy₁'⟩⟩; rcases hi₂ with ⟨_, _, ⟨y₂', hy₂'⟩⟩
      have hd₁ : (a + i₁) / q = y₁' := (mul_comm q y₁' ▸ hy₁') ▸ Nat.mul_div_left y₁' hq
      have hd₂ : (a + i₂) / q = y₂' := (mul_comm q y₂' ▸ hy₂') ▸ Nat.mul_div_left y₂' hq
      have hy0₁ := hy0_le_of i₁ y₁' hy₁'; have hy0₂ := hy0_le_of i₂ y₂' hy₂'
      dsimp only at heq; rw [hd₁, hd₂] at heq
      have hy_eq : y₁' = y₂' := by omega
      rw [hy_eq] at hy₁'; omega
    exact Finset.card_le_card_of_injOn _ hmaps hinj

private lemma card_filter_coprime_prime_dvd_le (a L P q : ℕ) (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hP : Squarefree P) :
    (((Finset.range L).filter fun i ↦ Nat.Coprime (a + i) P ∧ q ∣ a + i).card : ℚ) ≤
      ((L : ℚ) / (q : ℚ) + 1) * (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℚ))) +
        (2 ^ P.primeFactors.card - 1 : ℚ) := by
  obtain ⟨y₀, M, hM_le, hcard_le⟩ := card_filter_coprime_dvd_le a L P q hq hL
  have hM_bound := (card_coprime_range_bounds y₀ M P hP).2
  have hMq : (M : ℚ) ≤ (L : ℚ) / (q : ℚ) + 1 := by
    have hM_cast : (M : ℚ) ≤ ((L / q : ℕ) : ℚ) + 1 := by exact_mod_cast hM_le
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    have hdiv_le : ((L / q : ℕ) : ℚ) ≤ (L : ℚ) / (q : ℚ) :=
      (le_div_iff₀ hq_pos).mpr (by exact_mod_cast Nat.div_mul_le_self L q)
    linarith
  have hα_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℚ)) := Finset.prod_nonneg fun p hp ↦ by
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hcard_q :
      (((Finset.range L).filter fun i ↦ Nat.Coprime (a + i) P ∧ q ∣ a + i).card : ℚ) ≤
        (((Finset.range M).filter fun z ↦ Nat.Coprime (y₀ + z) P).card : ℚ) := by
    exact_mod_cast hcard_le
  have hmul := mul_le_mul_of_nonneg_right hMq hα_nn
  linarith

/-! ### Prime lists and numeric bounds for Kanold's theorem -/

private def primes21 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private lemma nth_prime_eq_primes21 (j : Fin 21) :
    Nat.nth Nat.Prime j.val = primes21[j.val]'(by simp [primes21]) := by
  have hcount : ∀ i : Fin 21,
      Nat.Prime (primes21[i.val]'(by simp [primes21])) ∧
        Nat.count Nat.Prime (primes21[i.val]'(by simp [primes21])) = i.val := by decide
  obtain ⟨hp, hc⟩ := hcount j
  have hnth := Nat.nth_count hp
  rw [hc] at hnth; exact hnth

private lemma odd_small_union_bound {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7) :
    ∑ j ∈ Finset.range r,
      (2 ^ r + Nat.nth Nat.Prime (j + 1) - 1) / Nat.nth Nat.Prime (j + 1) < 2 ^ r := by
  have hdec : ∀ k ∈ Finset.Ico 1 8,
      ∑ j ∈ Finset.range k,
        (2 ^ k + primes21[j + 1]! - 1) / primes21[j + 1]! < 2 ^ k := by decide
  have hspec := hdec r (Finset.mem_Ico.mpr ⟨hr1, by omega⟩)
  have hsum_eq : ∑ j ∈ Finset.range r,
      (2 ^ r + Nat.nth Nat.Prime (j + 1) - 1) / Nat.nth Nat.Prime (j + 1) =
      ∑ j ∈ Finset.range r, (2 ^ r + primes21[j + 1]! - 1) / primes21[j + 1]! :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj_lt : j + 1 < 21 := by rw [Finset.mem_range] at hj; omega
      have hget : primes21[j + 1]! = primes21[j + 1]'(by simp [primes21]; omega) := by
        simp [primes21, hj_lt]
      rw [nth_prime_eq_primes21 ⟨j + 1, hj_lt⟩, hget]
  exact hsum_eq ▸ hspec

private def ceil1000Inv21 : List ℕ :=
  [500, 334, 200, 143, 91, 77, 59, 53, 44, 35, 33, 28, 25, 24, 22, 19, 17, 17, 15, 15, 14]

private lemma mid_sieve_ineq {r : ℕ} (hr8 : 8 ≤ r) (hr21 : r ≤ 21) :
    (10 * r - 11 : ℚ) <
      (2 ^ r : ℚ) * (1 - ∑ j ∈ Finset.Ico 2 r, (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ)) := by
  have hceil : ∀ i : Fin 21,
      1000 ≤ (ceil1000Inv21[i.val]'(by simp [ceil1000Inv21])) *
        (primes21[i.val]'(by simp [primes21])) := by decide
  have hdec : ∀ k ∈ Finset.Ico 8 22,
      1000 * (10 * k - 11) + 2 ^ k * (∑ j ∈ Finset.Ico 2 k, ceil1000Inv21[j]!) <
        2 ^ k * 1000 := by decide
  have hsum_le : ∑ j ∈ Finset.Ico 2 r, (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ) ≤
      ((∑ j ∈ Finset.Ico 2 r, ceil1000Inv21[j]! : ℕ) : ℚ) / 1000 := by
    rw [Nat.cast_sum]; simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < 21 := by rw [Finset.mem_Ico] at hj; omega
    have hnth := nth_prime_eq_primes21 ⟨j, hj_lt⟩
    have hget : ceil1000Inv21[j]! = ceil1000Inv21[j]'(by simp [ceil1000Inv21]; omega) := by
      simp [ceil1000Inv21, hj_lt]
    rw [hnth, hget]
    have hp_pos : (0 : ℚ) < (primes21[j]'(by simp [primes21]; omega) : ℚ) := by
      exact_mod_cast (hnth ▸ (prime_nth_prime j).pos)
    have hcq : (1000 : ℚ) ≤
        (ceil1000Inv21[j]'(by simp [ceil1000Inv21]; omega) : ℚ) *
          (primes21[j]'(by simp [primes21]; omega) : ℚ) := by
      exact_mod_cast hceil ⟨j, hj_lt⟩
    simp only [← div_eq_mul_inv]; rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
  have hkq : (1000 : ℚ) * ((10 * r - 11 : ℕ) : ℚ) +
      (2 ^ r : ℚ) * ((∑ j ∈ Finset.Ico 2 r, ceil1000Inv21[j]! : ℕ) : ℚ) <
      (2 ^ r : ℚ) * 1000 := by
    exact_mod_cast hdec r (Finset.mem_Ico.mpr ⟨hr8, by omega⟩)
  have hr_cast : ((10 * r - 11 : ℕ) : ℚ) = (10 * r - 11 : ℚ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hr_cast] at hkq
  have h2r_nonneg : (0 : ℚ) ≤ (2 ^ r : ℚ) := by positivity
  have hmul : (2 ^ r : ℚ) *
      (1 - ((∑ j ∈ Finset.Ico 2 r, ceil1000Inv21[j]! : ℕ) : ℚ) / 1000) ≤
      (2 ^ r : ℚ) * (1 - ∑ j ∈ Finset.Ico 2 r, (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ)) := by gcongr
  linarith

private lemma two_mul_add_one_le_nth_prime (j : ℕ) : 2 * j + 1 ≤ Nat.nth Nat.Prime j := by
  induction j with
  | zero => rw [Nat.nth_prime_zero_eq_two]; omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [zero_add, Nat.nth_prime_one_eq_three]
    · have hpj : (Nat.nth Nat.Prime j).Prime := prime_nth_prime j
      have hps : (Nat.nth Nat.Prime (j + 1)).Prime := prime_nth_prime (j + 1)
      have h3le : 3 ≤ Nat.nth Nat.Prime j :=
        Nat.nth_prime_one_eq_three ▸ strictMono_nth_prime.monotone hj
      have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
        strictMono_nth_prime (Nat.lt_succ_self j)
      have hoddj : Nat.nth Nat.Prime j % 2 = 1 := hpj.eq_two_or_odd.resolve_left (by omega)
      have hodds : Nat.nth Nat.Prime (j + 1) % 2 = 1 := hps.eq_two_or_odd.resolve_left (by omega)
      omega

private lemma add_two_le_nth_prime (j : ℕ) : j + 2 ≤ Nat.nth Nat.Prime j := by
  induction j with
  | zero => rw [Nat.nth_prime_zero_eq_two]
  | succ j ih =>
    have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
      strictMono_nth_prime (Nat.lt_succ_self j)
    omega

private lemma prod_one_sub_ge_inv_succ (t : ℕ) :
    (1 : ℚ) / (t + 1 : ℚ) ≤ ∏ j ∈ Finset.range t, (1 - (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ)) := by
  have htele : ∀ m : ℕ, ∏ j ∈ Finset.range m, ((j + 1 : ℚ) / (j + 2 : ℚ)) =
      (1 : ℚ) / (m + 1 : ℚ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]; push_cast
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      rw [show (m : ℚ) + 1 + 1 = (m : ℚ) + 2 by ring, div_mul_div_cancel₀ hm1]
  rw [← htele t]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  have hj2 : (j : ℚ) + 2 ≤ (Nat.nth Nat.Prime j : ℚ) := by exact_mod_cast add_two_le_nth_prime j
  have hj2_pos : (0 : ℚ) < (j : ℚ) + 2 := by positivity
  have hinv := one_div_le_one_div_of_le hj2_pos hj2
  rw [show (j : ℚ) + 1 = ((j : ℚ) + 2) - 1 by ring, sub_div, div_self hj2_pos.ne']
  linarith

private lemma large_sieve_nat_ineq : ∀ r : ℕ, 22 ≤ r →
    let t := (2 * r) / 3
    8 * (r - t) + 8 * (t + 1) * (r - t + 1) * 2 ^ t < 5 * 2 ^ r
  | 22, _ => by decide
  | 23, _ => by decide
  | 24, _ => by decide
  | r + 3, hr => by
    by_cases h22 : r < 22
    · have hcases : r = 19 ∨ r = 20 ∨ r = 21 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
    · have ih := large_sieve_nat_ineq r (by omega)
      dsimp only at ih ⊢; set t := (2 * r) / 3
      have ht_step : (2 * (r + 3)) / 3 = t + 2 := by omega
      have ht14 : 14 ≤ t := by omega
      have hrt8 : 8 ≤ r - t := by omega
      have hpoly : (t + 3) * (r - t + 2) ≤ 2 * (t + 1) * (r - t + 1) := by nlinarith
      have hmul : 8 * (t + 3) * (r - t + 2) * (4 * 2 ^ t) ≤
          8 * (8 * (t + 1) * (r - t + 1) * 2 ^ t) := by
        have h32 := Nat.mul_le_mul_right (32 * 2 ^ t) hpoly; linarith
      have hpow : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
      have hpow_r : 2 ^ (r + 3) = 8 * 2 ^ r := by ring
      rw [ht_step, hpow, hpow_r, show r + 3 - (t + 2) = r - t + 1 by omega,
        show t + 2 + 1 = t + 3 by omega, show r - t + 1 + 1 = r - t + 2 by omega]
      linarith

/-! ### Kanold's exponential upper bound -/

private lemma sieve_margin_ineq {r t : ℕ} (hr8 : 8 ≤ r)
    (ht_def : t = if r ≤ 21 then 2 else (2 * r) / 3) {α S_q : ℚ} (hα_pos : 0 < α)
    (hα_min : ∏ j ∈ Finset.range t, (1 - (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ)) ≤ α)
    (hS_le : S_q ≤ ∑ j ∈ Finset.Ico t r, (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ)) :
    ((r - t + 1 : ℕ) : ℚ) * (2 ^ t - 1 : ℚ) <
      α * ((2 ^ r : ℚ) * (1 - S_q) - ((r - t : ℕ) : ℚ)) := by
  by_cases hr21 : r ≤ 21
  · have ht2 : t = 2 := ht_def.trans (ite_eq_left hr21)
    subst ht2
    have hPmin_eq : ∏ j ∈ Finset.range 2, (1 - (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ)) = 1 / 3 := by
      rw [Finset.prod_range_succ, Finset.prod_range_one, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three]; norm_num
    have hα_ge : (1 : ℚ) / 3 ≤ α := hPmin_eq ▸ hα_min
    have hL_ge : (10 * r - 11 : ℚ) < (2 ^ r : ℚ) * (1 - S_q) := by
      have h1 : (2 ^ r : ℚ) * (1 - ∑ j ∈ Finset.Ico 2 r, (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ)) ≤
          (2 ^ r : ℚ) * (1 - S_q) := by gcongr
      exact lt_of_lt_of_le (mid_sieve_ineq hr8 hr21) h1
    have hrq : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr8
    have hr_sub : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hr_sub1 : ((r - 2 + 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_add, hr_sub]; push_cast; ring
    have hcoeff_pos : (0 : ℚ) ≤ (2 ^ r : ℚ) * (1 - S_q) - ((r - 2 : ℕ) : ℚ) := by
      rw [hr_sub]; linarith
    have h1 : (1 / 3 : ℚ) * ((2 ^ r : ℚ) * (1 - S_q) - ((r - 2 : ℕ) : ℚ)) ≤
        α * ((2 ^ r : ℚ) * (1 - S_q) - ((r - 2 : ℕ) : ℚ)) := by gcongr
    rw [hr_sub1, hr_sub]; rw [hr_sub] at h1; linarith
  · have hr22 : 22 ≤ r := by omega
    have ht_eq : t = (2 * r) / 3 := ht_def.trans (ite_eq_right hr21)
    have hS_bound : ∑ j ∈ Finset.Ico t r, (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ) ≤ 3 / 8 := by
      have hterm := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico t r) ↦ by
        have hjt := (Finset.mem_Ico.mp hj).1
        have hle : ((2 * t + 1 : ℕ) : ℚ) ≤ (Nat.nth Nat.Prime j : ℚ) := by
          exact_mod_cast (show 2 * t + 1 ≤ 2 * j + 1 by omega).trans
            (two_mul_add_one_le_nth_prime j)
        exact one_div_le_one_div_of_le (by positivity) hle
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div] at hterm
      have h83q : (8 : ℚ) * ((r - t : ℕ) : ℚ) ≤ 3 * ((2 * t + 1 : ℕ) : ℚ) := by
        exact_mod_cast (show 8 * (r - t) ≤ 3 * (2 * t + 1) by omega)
      have hdiv : ((r - t : ℕ) : ℚ) / ((2 * t + 1 : ℕ) : ℚ) ≤ 3 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact hterm.trans hdiv
    have hS_q : S_q ≤ 3 / 8 := hS_le.trans hS_bound
    have hα_ge : (1 : ℚ) / ((t + 1 : ℕ) : ℚ) ≤ α := by
      simpa using (prod_one_sub_ge_inv_succ t).trans hα_min
    have hnat := large_sieve_nat_ineq r hr22
    dsimp only at hnat; rw [← ht_eq] at hnat
    have hnat_q : (8 : ℚ) * ((r - t : ℕ) : ℚ) +
        8 * ((t + 1 : ℕ) : ℚ) * ((r - t + 1 : ℕ) : ℚ) * (2 ^ t : ℚ) < 5 * (2 ^ r : ℚ) := by
      exact_mod_cast hnat
    have hcoeff_ge : (2 ^ r : ℚ) * (5 / 8) - ((r - t : ℕ) : ℚ) ≤
        (2 ^ r : ℚ) * (1 - S_q) - ((r - t : ℕ) : ℚ) := by
      have h2r : (0 : ℚ) ≤ (2 ^ r : ℚ) := by positivity
      nlinarith
    have hcoeff_pos : (0 : ℚ) ≤ (2 ^ r : ℚ) * (5 / 8) - ((r - t : ℕ) : ℚ) := by
      have hprod_nn : (0 : ℚ) ≤ 8 * ((t + 1 : ℕ) : ℚ) * ((r - t + 1 : ℕ) : ℚ) * (2 ^ t : ℚ) := by
        positivity
      linarith
    have h1 := mul_le_mul hα_ge hcoeff_ge hcoeff_pos (le_of_lt hα_pos)
    have h2 : ((r - t + 1 : ℕ) : ℚ) * (2 ^ t - 1 : ℚ) <
        (1 / ((t + 1 : ℕ) : ℚ)) * ((2 ^ r : ℚ) * (5 / 8) - ((r - t : ℕ) : ℚ)) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
      have hrt1_nn : (0 : ℚ) ≤ ((r - t + 1 : ℕ) : ℚ) := by positivity
      nlinarith
    exact lt_of_lt_of_le h2 h1

private lemma jacobsthal_le_of_sieve_margin {n L r t : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    {P Q : ℕ} (hPQ : P * Q = n) (hP_sq : Squarefree P) (hP_card : P.primeFactors.card = t)
    {I₂ : Finset (Fin r)} (hI₂_card : I₂.card = r - t) (f : Fin r → ℕ)
    (hf_prime : ∀ j ∈ I₂, (f j).Prime) (hQ_eq : Q = ∏ j ∈ I₂, f j)
    (hineq : ((r - t + 1 : ℕ) : ℚ) * (2 ^ t - 1 : ℚ) <
      (∏ p ∈ P.primeFactors, (1 - (1 : ℚ) / (p : ℚ))) *
        ((L : ℚ) * (1 - ∑ j ∈ I₂, (1 : ℚ) / (f j : ℚ)) - ((r - t : ℕ) : ℚ))) :
    jacobsthal n ≤ L := by
  set α : ℚ := ∏ p ∈ P.primeFactors, (1 - (1 : ℚ) / (p : ℚ))
  set S_q : ℚ := ∑ j ∈ I₂, (1 : ℚ) / (f j : ℚ)
  rw [jacobsthal_le_iff_forall_nat hn]; intro a
  set S := (Finset.range L).filter fun i ↦ Nat.Coprime (a + i) P
  let B : Fin r → Finset ℕ :=
    fun j ↦ (Finset.range L).filter fun i ↦ Nat.Coprime (a + i) P ∧ f j ∣ a + i
  have hS_lower : (L : ℚ) * α - (2 ^ t - 1 : ℚ) ≤ (S.card : ℚ) := by
    simpa only [S, hP_card] using (card_coprime_range_bounds a L P hP_sq).1
  have hB_upper : ∀ j ∈ I₂, ((B j).card : ℚ) ≤
      (L : ℚ) * α * (1 / (f j : ℚ)) + α + (2 ^ t - 1 : ℚ) := fun j hj ↦ by
    have h := card_filter_coprime_prime_dvd_le a L P (f j) (hf_prime j hj).pos hL hP_sq
    dsimp only [α] at *; rw [hP_card] at h
    have hrw : ((L : ℚ) / (f j : ℚ) + 1) * α = (L : ℚ) * α * (1 / (f j : ℚ)) + α := by ring
    dsimp only [B]; linarith
  have hsum_B : ∑ j ∈ I₂, ((B j).card : ℚ) ≤
      (L : ℚ) * α * S_q + ((r - t : ℕ) : ℚ) * (α + (2 ^ t - 1 : ℚ)) :=
    (Finset.sum_le_sum hB_upper).trans_eq (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        hI₂_card]; dsimp only [S_q]; ring)
  have hS_gt : ∑ j ∈ I₂, (B j).card < S.card := by
    have hS_gt_q : ((∑ j ∈ I₂, (B j).card : ℕ) : ℚ) < (S.card : ℚ) := by
      rw [Nat.cast_sum]
      have hcast : ((r - t + 1 : ℕ) : ℚ) = ((r - t : ℕ) : ℚ) + 1 := by push_cast; ring
      rw [hcast] at hineq; linarith
    exact_mod_cast hS_gt_q
  set U := I₂.biUnion B
  have hU_le : U.card ≤ ∑ j ∈ I₂, (B j).card := Finset.card_biUnion_le
  have hdiff_pos : 0 < (S \ U).card := by
    have hle := Finset.card_sdiff_add_card_inter S U
    have hinter : (S ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hi; rcases hi with ⟨hiS, hiU⟩
  simp only [Finset.mem_filter, Finset.mem_range, S] at hiS; rcases hiS with ⟨hiL, hcopP⟩
  have hcopQ : Nat.Coprime (a + i) Q := by
    rw [hQ_eq]
    refine Nat.Coprime.prod_right fun j hjI₂ ↦ ((hf_prime j hjI₂).coprime_iff_not_dvd.mpr
      fun hdvd ↦ hiU (Finset.mem_biUnion.mpr ⟨j, hjI₂,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, hcopP, hdvd⟩⟩)).symm
  exact ⟨i, hiL, hPQ ▸ hcopP.mul_right hcopQ⟩

private lemma jacobsthal_le_two_pow_of_squarefree_ge_eight {n : ℕ} (hsq : Squarefree n)
    (hr : 8 ≤ ω n) : jacobsthal n ≤ 2 ^ ω n := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  set r := ω n; set L := 2 ^ r; have hL : 1 ≤ L := Nat.one_le_two_pow
  set t := if r ≤ 21 then 2 else (2 * r) / 3
  have ht_le : t ≤ r := by dsimp only [t]; split_ifs <;> omega
  let s := n.primeFactors
  have hs_card : s.card = r := (ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors).symm
  let f := s.orderEmbOfFin hs_card
  let I₁ : Finset (Fin r) := Finset.univ.filter fun j ↦ j.val < t
  let I₂ : Finset (Fin r) := Finset.univ.filter fun j ↦ t ≤ j.val
  have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun ⟨j, _⟩ hj₁ hj₂ ↦ by
    simp only [I₁, I₂, Finset.mem_filter] at hj₁ hj₂; omega
  have hunion : I₁ ∪ I₂ = Finset.univ := by
    ext ⟨j, _⟩
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge j t
  have himg : I₁ = Finset.image (Fin.castLE ht_le) Finset.univ := by
    ext ⟨j, _⟩
    simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hlt ↦ ⟨⟨j, hlt⟩, rfl⟩, fun ⟨⟨k, hk⟩, he⟩ ↦ he ▸ hk⟩
  have hI₁_card : I₁.card = t := by
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective ht_le), Finset.card_univ,
      Fintype.card_fin]
  have hI₂_card : I₂.card = r - t := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hI₁_card] at hsum; omega
  set P := ∏ j ∈ I₁, f j; set Q := ∏ j ∈ I₂, f j
  have hPQ : P * Q = n := by
    have hprod_PQ : P * Q = ∏ j : Fin r, f j := by
      dsimp only [P, Q]; rw [← Finset.prod_union hdisj, hunion]
    have hfull : ∏ j : Fin r, f j = ∏ p ∈ n.primeFactors, p := by
      change ∏ j : Fin r, f j = ∏ p ∈ s, p
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s hs_card, Finset.prod_map]
      rfl
    rw [hprod_PQ, hfull, Nat.prod_primeFactors_of_squarefree hsq]
  have hP_sq : Squarefree P := hsq.squarefree_of_dvd (hPQ ▸ dvd_mul_right P Q)
  have hP_pf : P.primeFactors = I₁.image f := by
    ext p; rw [Finset.mem_image, Nat.mem_primeFactors]; constructor
    · rintro ⟨hp, hpP, _⟩
      rcases (hp.prime.dvd_finsetProd_iff f).mp hpP with ⟨j, hjI₁, hpj⟩
      have hfj_prime := Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem hs_card j)
      exact ⟨j, hjI₁, ((Nat.prime_dvd_prime_iff_eq hp hfj_prime).mp hpj).symm⟩
    · rintro ⟨j, hjI₁, rfl⟩
      exact ⟨Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem hs_card j),
        Finset.dvd_prod_of_mem f hjI₁, hP_sq.ne_zero⟩
  have hP_card : P.primeFactors.card = t := by
    rw [hP_pf, Finset.card_image_of_injective _ f.injective, hI₁_card]
  have hf_ge : ∀ j : Fin r, Nat.nth Nat.Prime j.val ≤ f j := fun j ↦ nth_prime_le_orderEmb hs_card j
  set α : ℚ := ∏ p ∈ P.primeFactors, (1 - (1 : ℚ) / (p : ℚ))
  have hα_eq : α = ∏ j ∈ I₁, (1 - (1 : ℚ) / (f j : ℚ)) := by
    dsimp only [α]; rw [hP_pf, Finset.prod_image (fun x _ y _ h ↦ f.injective h)]
  have hα_pos : 0 < α := by
    rw [hα_eq]; refine Finset.prod_pos fun j _ ↦ ?_
    have h2 : (2 : ℚ) ≤ (f j : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem hs_card j)).two_le
    have hlt : (1 : ℚ) / (f j : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hα_min : ∏ j ∈ Finset.range t, (1 - (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ)) ≤ α := by
    rw [hα_eq]
    have hbij : ∏ j ∈ Finset.range t, (1 - (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ)) =
        ∏ j ∈ I₁, (1 - (1 : ℚ) / (Nat.nth Nat.Prime j.val : ℚ)) := by
      rw [himg, Finset.prod_image (fun x _ y _ h ↦ Fin.castLE_injective ht_le h),
        ← Fin.prod_univ_eq_prod_range]; rfl
    rw [hbij]
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have h2 : (2 : ℚ) ≤ (Nat.nth Nat.Prime j.val : ℚ) := by
        exact_mod_cast (prime_nth_prime j.val).two_le
      have h1 : (1 : ℚ) / (Nat.nth Nat.Prime j.val : ℚ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    · have hp_pos : (0 : ℚ) < (Nat.nth Nat.Prime j.val : ℚ) := by
        exact_mod_cast (prime_nth_prime j.val).pos
      have hfj : (Nat.nth Nat.Prime j.val : ℚ) ≤ (f j : ℚ) := by exact_mod_cast hf_ge j
      linarith [one_div_le_one_div_of_le hp_pos hfj]
  have hS_le : ∑ j ∈ I₂, (1 : ℚ) / (f j : ℚ) ≤
      ∑ j ∈ Finset.Ico t r, (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ) := by
    have hbij : ∑ j ∈ Finset.Ico t r, (1 : ℚ) / (Nat.nth Nat.Prime j : ℚ) =
        ∑ j ∈ I₂, (1 : ℚ) / (Nat.nth Nat.Prime j.val : ℚ) := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_Ico.mp hj).2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_Ico.mp hj).1
      · intro j₁ _ j₂ _ h; simpa [Fin.ext_iff] using h
      · intro j hj; simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.val, Finset.mem_Ico.mpr ⟨hj, j.isLt⟩, by simp⟩
    rw [hbij]
    refine Finset.sum_le_sum fun j _ ↦ one_div_le_one_div_of_le
      (by exact_mod_cast (prime_nth_prime j.val).pos) (by exact_mod_cast hf_ge j)
  have hineq := sieve_margin_ineq hr rfl hα_pos hα_min hS_le
  have hLq : (2 ^ r : ℚ) = (L : ℚ) := by dsimp only [L]; push_cast; rfl
  rw [show (if r ≤ 21 then 2 else 2 * r / 3) = t from rfl, hLq] at hineq
  exact jacobsthal_le_of_sieve_margin hn hL hPQ hP_sq hP_card hI₂_card f
    (fun j _ ↦ Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem hs_card j)) rfl hineq

private lemma jacobsthal_le_two_pow_of_squarefree (r : ℕ) :
    ∀ n : ℕ, 1 ≤ n → Squarefree n → ω n = r → jacobsthal n ≤ 2 ^ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro n hn hsq hr_eq
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hn1 := ArithmeticFunction.cardDistinctFactors_eq_zero.mp hr_eq
      have : n = 1 := by omega
      subst this; simp
    · by_cases h2 : 2 ∣ n
      · obtain ⟨m, rfl⟩ := h2
        have hm1 : 1 ≤ m := by omega
        have hodd : ¬ 2 ∣ m := fun h2m ↦
          (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 Nat.prime_two (Nat.mul_dvd_mul_left 2 h2m)
        have hsq_m := hsq.squarefree_of_dvd (dvd_mul_left m 2)
        have hrm : ω m = r - 1 := by
          have hm_eq := ArithmeticFunction.cardDistinctFactors_mul
            (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
          rw [ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two] at hm_eq; omega
        calc
          jacobsthal (2 * m) ≤ 2 * jacobsthal m := jacobsthal_two_mul_le hm1 hodd
          _ ≤ 2 * 2 ^ (r - 1) := Nat.mul_le_mul_left 2 (ih (r - 1) (by omega) m hm1 hsq_m hrm)
          _ = 2 ^ r := by conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      · by_cases hr7 : r ≤ 7
        · rw [jacobsthal_le_iff_forall_nat hn]; intro a
          refine exists_coprime_of_sum_div_lt hn ?_
          set s := n.primeFactors
          have hs_card : s.card = r :=
            (ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors).symm.trans hr_eq
          let f := s.orderEmbOfFin hs_card
          have hsum_eq : ∑ p ∈ n.primeFactors, (2 ^ r + p - 1) / p =
              ∑ j : Fin r, (2 ^ r + f j - 1) / f j := by
            change ∑ p ∈ s, (2 ^ r + p - 1) / p = ∑ j : Fin r, (2 ^ r + f j - 1) / f j
            conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs_card, Finset.sum_map]
            rfl
          have hle_sum : ∑ j : Fin r, (2 ^ r + f j - 1) / f j ≤
              ∑ j ∈ Finset.range r,
                (2 ^ r + Nat.nth Nat.Prime (j + 1) - 1) / Nat.nth Nat.Prime (j + 1) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hge := nth_prime_add_one_le_orderEmb h2 hs_card j
            have hp_pos := (prime_nth_prime (j.val + 1)).pos
            have hL1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
            rw [show 2 ^ r + f j - 1 = (2 ^ r - 1) + f j by omega,
              Nat.add_div_right _ (lt_of_lt_of_le hp_pos hge),
              show 2 ^ r + Nat.nth Nat.Prime (j.val + 1) - 1 =
                (2 ^ r - 1) + Nat.nth Nat.Prime (j.val + 1) by omega,
              Nat.add_div_right _ hp_pos]
            exact Nat.add_le_add_right (Nat.div_le_div_left hge hp_pos) 1
          exact lt_of_le_of_lt (hsum_eq ▸ hle_sum) (odd_small_union_bound hr_pos hr7)
        · exact hr_eq ▸ jacobsthal_le_two_pow_of_squarefree_ge_eight hsq (by omega)

/-- Kanold's exponential upper bound on the Jacobsthal function:
$j(n) \le 2^{\omega(n)}$ for every $n \ge 1$. -/
theorem jacobsthal_le_two_pow_cardDistinctFactors {n : ℕ} (hn : 1 ≤ n) :
    jacobsthal n ≤ 2 ^ ω n := by
  set m := UniqueFactorizationMonoid.radical n
  have hω : ω m = ω n := by
    simp only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, m,
      Nat.primeFactors_radical]
  rw [← jacobsthal_radical hn, ← hω]
  exact jacobsthal_le_two_pow_of_squarefree (ω m) m (Nat.radical_pos n)
    UniqueFactorizationMonoid.squarefree_radical rfl

/-! ### Extremal Jacobsthal function `Nat.jacobsthalMax` -/

/-- The set of Jacobsthal values $j(n)$ realized by positive integers $n$ having
$\omega(n) = r$ distinct prime factors. -/
def jacobsthalMaxSet (r : ℕ) : Set ℕ :=
  { j : ℕ | ∃ n : ℕ, 1 ≤ n ∧ ω n = r ∧ jacobsthal n = j }

/-- The extremal Jacobsthal function $H(r) = \max \{ j(n) \mid 1 \le n,\ \omega(n) = r \}$. -/
noncomputable def jacobsthalMax (r : ℕ) : ℕ :=
  sSup (jacobsthalMaxSet r)

/-- Definitional formula for `Nat.jacobsthalMax`. -/
theorem jacobsthalMax_def (r : ℕ) : jacobsthalMax r = sSup (jacobsthalMaxSet r) :=
  rfl

/-- `Nat.jacobsthalMaxSet r` is nonempty for every $r \in \mathbb{N}$. -/
theorem jacobsthalMaxSet_nonempty (r : ℕ) : (jacobsthalMaxSet r).Nonempty :=
  ⟨jacobsthal (primorialProd r), primorialProd r, primorialProd_pos r,
    cardDistinctFactors_primorialProd r, rfl⟩

/-- `Nat.jacobsthalMaxSet r` is bounded above by $2^r$ for every $r \in \mathbb{N}$. -/
theorem jacobsthalMaxSet_bddAbove (r : ℕ) : BddAbove (jacobsthalMaxSet r) :=
  ⟨2 ^ r, by rintro j ⟨n, hn, hr, rfl⟩; exact hr ▸ jacobsthal_le_two_pow_cardDistinctFactors hn⟩

/-- Every positive $n$ satisfies $j(n) \le H(\omega(n))$. -/
theorem jacobsthal_le_jacobsthalMax {n : ℕ} (hn : 1 ≤ n) :
    jacobsthal n ≤ jacobsthalMax (ω n) :=
  le_csSup (jacobsthalMaxSet_bddAbove (ω n)) ⟨n, hn, rfl, rfl⟩

/-- The primorial value $j(p_0 \cdots p_{r-1})$ is at most `jacobsthalMax r`. -/
theorem jacobsthal_primorialProd_le_jacobsthalMax (r : ℕ) :
    jacobsthal (primorialProd r) ≤ jacobsthalMax r := by
  simpa only [cardDistinctFactors_primorialProd] using
    jacobsthal_le_jacobsthalMax (primorialProd_pos r)

/-- The supremum `jacobsthalMax r` is attained by some $n \ge 1$ with $\omega(n) = r$. -/
theorem exists_eq_jacobsthalMax (r : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ω n = r ∧ jacobsthal n = jacobsthalMax r :=
  Nat.sSup_mem (jacobsthalMaxSet_nonempty r) (jacobsthalMaxSet_bddAbove r)

/-- Kanold's exponential bound for the extremal Jacobsthal function:
`jacobsthalMax r ≤ 2 ^ r` for every $r \in \mathbb{N}$. -/
theorem jacobsthalMax_le_two_pow (r : ℕ) : jacobsthalMax r ≤ 2 ^ r :=
  csSup_le (jacobsthalMaxSet_nonempty r)
    (by rintro j ⟨n, hn, hr, rfl⟩; exact hr ▸ jacobsthal_le_two_pow_cardDistinctFactors hn)

/-! ### Exact small-rank evaluations -/

/-- Exact extremal value `jacobsthalMax 0 = 1`. -/
@[simp, grind =]
theorem jacobsthalMax_zero : jacobsthalMax 0 = 1 :=
  le_antisymm (by simpa using jacobsthalMax_le_two_pow 0)
    ((by simp [primorialProd_zero] : 1 = jacobsthal (primorialProd 0)).trans_le
      (jacobsthal_primorialProd_le_jacobsthalMax 0))

/-- Exact extremal value `jacobsthalMax 1 = 2`. -/
@[simp, grind =]
theorem jacobsthalMax_one : jacobsthalMax 1 = 2 :=
  le_antisymm (by simpa using jacobsthalMax_le_two_pow 1)
    ((by rw [primorialProd_one, jacobsthal_two] : 2 = jacobsthal (primorialProd 1)).trans_le
      (jacobsthal_primorialProd_le_jacobsthalMax 1))

/-- Exact extremal value `jacobsthalMax 2 = 4`. -/
@[simp, grind =]
theorem jacobsthalMax_two : jacobsthalMax 2 = 4 :=
  le_antisymm (by simpa using jacobsthalMax_le_two_pow 2)
    ((by rw [primorialProd_two, jacobsthal_six] : 4 = jacobsthal (primorialProd 2)).trans_le
      (jacobsthal_primorialProd_le_jacobsthalMax 2))

private lemma jacobsthal_six_mul_prime_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    jacobsthal (6 * p) ≤ 6 := by
  rw [jacobsthal_le_iff_forall_nat (by omega)]; intro a
  set S := (Finset.range 6).filter fun i ↦ Nat.Coprime (a + i) 6
  set B := S.filter fun i ↦ p ∣ a + i
  have hS_ge : 2 ≤ S.card := by
    have hmod_eq : S = (Finset.range 6).filter fun i ↦ Nat.Coprime (a % 6 + i) 6 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, S]
      have hmod : a + i ≡ a % 6 + i [MOD 6] := (Nat.mod_modEq a 6).symm.add_right i
      simp only [Nat.Coprime, hmod.gcd_eq]
    have hcount : ∀ r < 6, 2 ≤ ((Finset.range 6).filter fun i ↦ Nat.Coprime (r + i) 6).card := by
      decide
    rw [hmod_eq]; exact hcount (a % 6) (Nat.mod_lt a (by decide))
  have hB_le : B.card ≤ 1 := by
    have hlt_false : ∀ i₁ ∈ B, ∀ i₂ ∈ B, i₁ < i₂ → False := fun i₁ hi₁ i₂ hi₂ hlt ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, B, S] at hi₁ hi₂
      rcases hi₁ with ⟨⟨_, hcop₁⟩, hdvd₁⟩; rcases hi₂ with ⟨⟨_, hcop₂⟩, hdvd₂⟩
      have hp_diff : p ∣ i₂ - i₁ :=
        (show (a + i₂) - (a + i₁) = i₂ - i₁ by omega) ▸ Nat.dvd_sub hdvd₂ hdvd₁
      have hodd : ∀ x : ℕ, Nat.Coprime x 6 → x % 2 = 1 := fun x hx ↦ by
        have h2 := hx.coprime_dvd_right (by decide : 2 ∣ 6)
        by_contra hnot
        exact Nat.prime_two.not_dvd_one (h2 ▸ Nat.dvd_gcd (by omega) (dvd_refl 2))
      have h2_diff : 2 ∣ i₂ - i₁ := by have := hodd _ hcop₁; have := hodd _ hcop₂; omega
      have h2p_diff : 2 * p ∣ i₂ - i₁ := mul_comm p 2 ▸
        ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).mul_dvd_of_dvd_of_dvd hp_diff h2_diff
      have hle := Nat.le_of_dvd (by omega) h2p_diff; omega
    rw [Finset.card_le_one]; intro i₁ hi₁ i₂ hi₂
    rcases Nat.lt_trichotomy i₁ i₂ with h | rfl | h
    · exact absurd h (hlt_false i₁ hi₁ i₂ hi₂)
    · rfl
    · exact absurd h (hlt_false i₂ hi₂ i₁ hi₁)
  have hB_sub : B ⊆ S := Finset.filter_subset _ S
  have hdiff_pos : 0 < (S \ B).card := by rw [Finset.card_sdiff_of_subset hB_sub]; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hi; simp only [Finset.mem_filter, Finset.mem_range, B, S] at hi
  rcases hi with ⟨⟨hi6, hcop6⟩, hnotB⟩
  have hnotp : ¬ p ∣ a + i := fun hd ↦ hnotB ⟨⟨hi6, hcop6⟩, hd⟩
  exact ⟨i, hi6, hcop6.mul_right (hp.coprime_iff_not_dvd.mpr hnotp).symm⟩

private lemma five_le_prime_of_ne_two_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    5 ≤ p := by
  have h2le := hp.two_le; by_contra hlt; exact absurd (show p = 4 by omega ▸ hp) (by decide)

private lemma jacobsthal_le_six_of_omega_eq_three {n : ℕ} (hn : 1 ≤ n) (hω : ω n = 3) :
    jacobsthal n ≤ 6 := by
  set m := UniqueFactorizationMonoid.radical n
  have hm1 : 1 ≤ m := Nat.radical_pos n
  have hmsq : Squarefree m := UniqueFactorizationMonoid.squarefree_radical
  have hmω : ω m = 3 := by
    simpa only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, m,
      Nat.primeFactors_radical] using hω
  rw [← jacobsthal_radical hn]; change jacobsthal m ≤ 6
  by_cases h2 : 2 ∣ m
  · obtain ⟨k, hk_eq⟩ := h2; have hk1 : 1 ≤ k := by omega
    have hodd_k : ¬ 2 ∣ k := fun h2k ↦ (Nat.squarefree_iff_prime_squarefree.mp hmsq) 2
      Nat.prime_two (hk_eq ▸ Nat.mul_dvd_mul_left 2 h2k)
    have hsq_k := hmsq.squarefree_of_dvd (hk_eq ▸ dvd_mul_left k 2)
    have hkω : ω k = 2 := by
      have hmul := ArithmeticFunction.cardDistinctFactors_mul
        (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_k)
      rw [← hk_eq, hmω, ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two] at hmul
      omega
    by_cases h3 : 3 ∣ k
    · obtain ⟨p, rfl⟩ := h3
      have hcop3p : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun h3p ↦
        (Nat.squarefree_iff_prime_squarefree.mp hsq_k) 3 Nat.prime_three
          (Nat.mul_dvd_mul_left 3 h3p)
      have hpω : ω p = 1 := by
        have hmul := ArithmeticFunction.cardDistinctFactors_mul hcop3p
        rw [hkω, ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three] at hmul; omega
      have hp : p.Prime := Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨hsq_k.squarefree_of_dvd (dvd_mul_left p 3),
          ArithmeticFunction.cardDistinctFactors_eq_one_iff.mp hpω⟩
      have hp5 := five_le_prime_of_ne_two_three hp (fun h ↦ hodd_k (h ▸ dvd_mul_left p 3))
        (fun h ↦ (Nat.squarefree_iff_prime_squarefree.mp hsq_k) 3 Nat.prime_three (h ▸ dvd_rfl))
      rw [show m = 6 * p by omega]; exact jacobsthal_six_mul_prime_le hp hp5
    · have hk_le : jacobsthal k ≤ 3 := by
        rw [jacobsthal_le_iff_forall_nat hk1]; intro a
        refine exists_coprime_of_sum_div_lt hk1 ?_
        have hterm : ∀ p ∈ k.primeFactors, (3 + p - 1) / p ≤ 1 := fun p hp ↦ by
          have hp5 := five_le_prime_of_ne_two_three (Nat.prime_of_mem_primeFactors hp)
            (fun h ↦ hodd_k (h ▸ Nat.dvd_of_mem_primeFactors hp))
            (fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hp))
          have hdiv_lt : (3 + p - 1) / p < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        calc
          ∑ p ∈ k.primeFactors, (3 + p - 1) / p ≤ ∑ _p ∈ k.primeFactors, 1 :=
            Finset.sum_le_sum hterm
          _ = ω k := by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
              ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
          _ < 3 := by omega
      exact (show jacobsthal m = jacobsthal (2 * k) by rw [hk_eq]).trans_le
        ((jacobsthal_two_mul_le hk1 hodd_k).trans (by omega))
  · rw [jacobsthal_le_iff_forall_nat hm1]; intro a
    refine exists_coprime_of_sum_div_lt hm1 ?_
    set s := m.primeFactors
    have hs_card : s.card = 3 :=
      (ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors).symm.trans hmω
    let f := s.orderEmbOfFin hs_card
    have hsum_eq : ∑ p ∈ m.primeFactors, (6 + p - 1) / p = ∑ j : Fin 3, (6 + f j - 1) / f j := by
      change ∑ p ∈ s, (6 + p - 1) / p = ∑ j : Fin 3, (6 + f j - 1) / f j
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs_card, Finset.sum_map]
      rfl
    have h0 : 3 ≤ f 0 := by
      simpa [Nat.nth_prime_one_eq_three] using nth_prime_add_one_le_orderEmb h2 hs_card 0
    have h1 : 5 ≤ f 1 := by
      simpa [Nat.nth_prime_two_eq_five] using nth_prime_add_one_le_orderEmb h2 hs_card 1
    have h2' : 7 ≤ f 2 := by
      simpa [Nat.nth_prime_three_eq_seven] using nth_prime_add_one_le_orderEmb h2 hs_card 2
    have hdiv_le : ∀ {q b : ℕ}, 1 ≤ q → 1 ≤ b → b ≤ q → (6 + q - 1) / q ≤ 5 / b + 1 := by
      intro q b hq hb0 hb
      rw [show 6 + q - 1 = 5 + q by omega, Nat.add_div_right _ hq]
      exact Nat.add_le_add_right (Nat.div_le_div_left hb hb0) 1
    have ht0 : (6 + f 0 - 1) / f 0 ≤ 2 := (hdiv_le (by omega) (by decide) h0).trans (by decide)
    have ht1 : (6 + f 1 - 1) / f 1 ≤ 2 := (hdiv_le (by omega) (by decide) h1).trans (by decide)
    have ht2 : (6 + f 2 - 1) / f 2 ≤ 1 := (hdiv_le (by omega) (by decide) h2').trans (by decide)
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [hsum_eq, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; omega

/-- Exact extremal value `jacobsthalMax 3 = 6`. -/
@[simp, grind =]
theorem jacobsthalMax_three : jacobsthalMax 3 = 6 :=
  le_antisymm
    (csSup_le (jacobsthalMaxSet_nonempty 3)
      (by rintro j ⟨n, hn, hr, rfl⟩; exact jacobsthal_le_six_of_omega_eq_three hn hr))
    ((by rw [primorialProd_three, jacobsthal_thirty] : 6 = jacobsthal (primorialProd 3)).trans_le
      (jacobsthal_primorialProd_le_jacobsthalMax 3))

end Nat
