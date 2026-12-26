/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.Lemma1

import Mathlib.Analysis.Convex.Mul

/-!
# Estimates for Iwaniec's appendix

These estimates control the squarefree-divisor expansion of the Jacobi products used in
H. Iwaniec's appendix to A. Zaharescu, *Small values of $n^2 α$ modulo one*,
*Invent. Math.* **121** (1995), 386–387.
-/

public section

open scoped BigOperators

namespace Zaharescu

/-! ### Divisors, power means and character sums -/

private lemma finset_prod_rpow_local {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- The number of positive divisors is bounded by a small power, up to a constant. -/
lemma card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := max 1 (1 / (ε * Real.log 2))
  have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < K := by positivity
  let P : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 2
  let C : ℝ := K ^ P
  have hC_pos : (0 : ℝ) < C := pow_pos hK_pos P
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : ((n.divisors.card : ℕ) : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0]
    push_cast
    rfl
  rw [hcard]
  have hn_prod : ((n : ℕ) : ℝ) ^ ε =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    conv_lhs => rw [← hfac]
    push_cast
    rw [finset_prod_rpow_local _ _ _ (fun p _ => by positivity)]
  rw [hn_prod]
  let sSmall := n.primeFactors.filter (fun p => p < P)
  let sLarge := n.primeFactors.filter (fun p => ¬ p < P)
  have hsplit : ∀ f : ℕ → ℝ,
      ∏ p ∈ n.primeFactors, f p = (∏ p ∈ sSmall, f p) * (∏ p ∈ sLarge, f p) := by
    intro f
    exact (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < P) f).symm
  rw [hsplit, hsplit]
  have hLarge : ∏ p ∈ sLarge, ((n.factorization p : ℝ) + 1) ≤
      ∏ p ∈ sLarge, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    refine prod_le_prod_nonneg _ _ _ (fun p _ => by positivity) (fun p hp => ?_)
    have hp_geP : P ≤ p := by
      have := (Finset.mem_filter.mp hp).2
      omega
    have hp_ge2pow : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / ε) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) ≤ (P : ℝ) := by
        dsimp only [P]; push_cast; linarith
      have h3 : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_geP
      linarith
    have h2_le_pε : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have h := Real.rpow_le_rpow (by positivity) hp_ge2pow hε.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
        Real.rpow_one] at h
      exact h
    let e := n.factorization p
    have he1 : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
      clear h2_le_pε hp_ge2pow hp_geP hp
      induction e with
      | zero => norm_num
      | succ m ih =>
        push_cast
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        linarith
    have h2e : (2 : ℝ) ^ e ≤ ((p : ℝ) ^ e) ^ ε := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
      calc
        (2 : ℝ) ^ e ≤ ((p : ℝ) ^ ε) ^ e := pow_le_pow_left₀ (by norm_num) h2_le_pε e
        _ = (p : ℝ) ^ (ε * (e : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
        _ = (p : ℝ) ^ ((e : ℝ) * ε) := by rw [mul_comm]
        _ = ((p : ℝ) ^ e) ^ ε := by rw [Real.rpow_mul hp0, Real.rpow_natCast]
    exact he1.trans h2e
  have hSmall : ∏ p ∈ sSmall, ((n.factorization p : ℝ) + 1) ≤
      C * ∏ p ∈ sSmall, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    have hstep : ∏ p ∈ sSmall, ((n.factorization p : ℝ) + 1) ≤
        ∏ p ∈ sSmall, (K * ((p : ℝ) ^ (n.factorization p)) ^ ε) := by
      refine prod_le_prod_nonneg _ _ _ (fun p _ => by positivity) (fun p hp => ?_)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      let e := n.factorization p
      have hexp : 1 + (e : ℝ) * (ε * Real.log 2) ≤ (2 : ℝ) ^ ((e : ℝ) * ε) := by
        have h1 := Real.add_one_le_exp ((e : ℝ) * (ε * Real.log 2))
        have h2 : Real.exp ((e : ℝ) * (ε * Real.log 2)) = (2 : ℝ) ^ ((e : ℝ) * ε) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        linarith
      have h2pe : (2 : ℝ) ^ ((e : ℝ) * ε) ≤ ((p : ℝ) ^ e) ^ ε := by
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
        exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have hK_ge : 1 / (ε * Real.log 2) ≤ K := le_max_right _ _
      have hmul : (e : ℝ) + 1 ≤ K * (1 + (e : ℝ) * (ε * Real.log 2)) := by
        have he0 : (0 : ℝ) ≤ (e : ℝ) := by positivity
        have h1 : (e : ℝ) ≤ K * ((e : ℝ) * (ε * Real.log 2)) := by
          have hpos : (0 : ℝ) < ε * Real.log 2 := mul_pos hε hlog2
          have hinv : 1 ≤ K * (ε * Real.log 2) := by
            calc
              (1 : ℝ) = (1 / (ε * Real.log 2)) * (ε * Real.log 2) := by field_simp
              _ ≤ K * (ε * Real.log 2) := mul_le_mul_of_nonneg_right hK_ge hpos.le
          calc
            (e : ℝ) = (e : ℝ) * 1 := by ring
            _ ≤ (e : ℝ) * (K * (ε * Real.log 2)) := mul_le_mul_of_nonneg_left hinv he0
            _ = K * ((e : ℝ) * (ε * Real.log 2)) := by ring
        linarith
      calc
        (e : ℝ) + 1 ≤ K * (1 + (e : ℝ) * (ε * Real.log 2)) := hmul
        _ ≤ K * (2 : ℝ) ^ ((e : ℝ) * ε) := mul_le_mul_of_nonneg_left hexp hK_pos.le
        _ ≤ K * ((p : ℝ) ^ e) ^ ε := mul_le_mul_of_nonneg_left h2pe hK_pos.le
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hstep
    have hcard_le : sSmall.card ≤ P := by
      have hsub : sSmall ⊆ Finset.range P := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hKpow : K ^ sSmall.card ≤ C := pow_le_pow_right₀ hK1 hcard_le
    exact hstep.trans (mul_le_mul_of_nonneg_right hKpow
      (Finset.prod_nonneg (fun _ _ => by positivity)))
  calc
    (∏ p ∈ sSmall, ((n.factorization p : ℝ) + 1)) *
        (∏ p ∈ sLarge, ((n.factorization p : ℝ) + 1))
      ≤ (C * ∏ p ∈ sSmall, ((p : ℝ) ^ (n.factorization p)) ^ ε) *
        (∏ p ∈ sLarge, ((p : ℝ) ^ (n.factorization p)) ^ ε) :=
      mul_le_mul hSmall hLarge (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = C * ((∏ p ∈ sSmall, ((p : ℝ) ^ (n.factorization p)) ^ ε) *
        (∏ p ∈ sLarge, ((p : ℝ) ^ (n.factorization p)) ^ ε)) := by ring

/-- The discrete power mean inequality for nonnegative functions. -/
lemma pow_sum_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ s, f i) ^ k ≤ (s.card : ℝ) ^ (k - 1) * ∑ i ∈ s, f i ^ k := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    rw [Finset.sum_empty, zero_pow (by omega : k ≠ 0), Finset.sum_empty, mul_zero]
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
    have hconv := (convexOn_pow k).map_sum_le (t := s)
      (w := fun _ => (1 : ℝ) / (s.card : ℝ)) (p := f)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne'])
      (fun i hi => hf i hi)
    simp only [smul_eq_mul] at hconv
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, one_div, inv_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hcard_pos.le k)
    have h1 : (s.card : ℝ) ^ k * (((s.card : ℝ) ^ k)⁻¹ * (∑ i ∈ s, f i) ^ k) =
        (∑ i ∈ s, f i) ^ k := by
      field_simp [hcard_pos.ne']
    have h2 : (s.card : ℝ) ^ k * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ^ k) =
        (s.card : ℝ) ^ (k - 1) * ∑ i ∈ s, f i ^ k := by
      have hpow_k : (s.card : ℝ) ^ k = (s.card : ℝ) ^ (k - 1) * (s.card : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hpow_k, mul_assoc, ← mul_assoc (s.card : ℝ), mul_inv_cancel₀ hcard_pos.ne', one_mul]
    linarith

/-- Each factor in the relative density of reduced residues is at least one half. -/
lemma prod_one_sub_inv_ge (b : ℕ) :
    (1 / (2 : ℝ) ^ b.primeFactors.card) ≤ ∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h1 : (1 / (2 : ℝ) ^ b.primeFactors.card) = ∏ _p ∈ b.primeFactors, (1 / 2 : ℝ) := by
    rw [Finset.prod_const, one_div_pow]
  rw [h1]
  refine prod_le_prod_nonneg _ _ _ (fun _ _ => by positivity) (fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

/-- Equation (19) of Iwaniec's Appendix for `d = 1`:
`# {a ∈ [1, A] : (a, b) = 1} = A * ∏_{p | b} (1 - 1/p) + O(2^{ω(b)})`. -/
lemma abs_coprime_Icc_sub_le {b : ℕ} (hb : 1 ≤ b) (A : ℕ) :
    |(((Finset.Icc (1 : ℕ) A).filter (fun a => Nat.Coprime a b)).card : ℝ) -
      (A : ℝ) * ∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ))| ≤
      (2 : ℝ) ^ b.primeFactors.card := by
  have hb0 : b ≠ 0 := by omega
  have hfilt : (Finset.Icc (1 : ℕ) A).filter (fun a => Nat.Coprime a b) =
      (Finset.Icc (1 : ℕ) A).filter (fun a : ℕ =>
        ∀ p ∈ b.primeFactors, ¬ ((p : ℤ) ∣ (0 + (a : ℤ)))) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_add, Int.ofNat_dvd, and_congr_right_iff]
    intro _
    constructor
    · intro hcop p hp hpa
      have hp_dvd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa (Nat.dvd_of_mem_primeFactors hp)
      rw [hcop] at hp_dvd
      exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hp_dvd)
    · intro hall
      by_contra hncop
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hncop
      have hp_a : p ∣ a := hp_dvd.trans (Nat.gcd_dvd_left a b)
      have hp_b : p ∣ b := hp_dvd.trans (Nat.gcd_dvd_right a b)
      exact hall p (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_b, hb0⟩) hp_a
  have hcnt : ((Finset.Icc (1 : ℕ) A).filter (fun a => Nat.Coprime a b)).card =
      shiftedCoprimeCount b.primeFactors 0 A := by
    unfold shiftedCoprimeCount
    rw [hfilt]
  rw [hcnt]
  have h := abs_shiftedCoprimeCount_sub_le b.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) 0 A
  linarith

/-- Equation (19) of Iwaniec's Appendix for odd squarefree `d > 1`, `d ∣ b`:
`|∑_{a ∈ [1, A], (a, b) = 1} (a / d)| ≤ 2^{ω(b)} * d`. -/
lemma abs_sum_coprime_jacobiSym_le {b d : ℕ} (hb : 1 ≤ b) (hd1 : 1 < d)
    (hdsqf : Squarefree d) (hdodd : Odd d) (_hdb : d ∣ b) (A : ℕ) :
    |∑ a ∈ (Finset.Icc (1 : ℕ) A).filter (fun a => Nat.Coprime a b),
      (jacobiSym (a : ℤ) d : ℝ)| ≤ (2 : ℝ) ^ b.primeFactors.card * (d : ℝ) := by
  have hb0 : b ≠ 0 := by omega
  have hd0 : d ≠ 0 := by omega
  let s := b.primeFactors \ d.primeFactors
  have hs_props : ∀ p ∈ s, p.Prime ∧ Nat.Coprime p d := by
    intro p hp
    have hp_b : p ∈ b.primeFactors := (Finset.mem_sdiff.mp hp).1
    have hp_nd : p ∉ d.primeFactors := (Finset.mem_sdiff.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_b
    refine ⟨hp_prime, ?_⟩
    rw [Nat.Prime.coprime_iff_not_dvd hp_prime]
    intro hpd
    exact hp_nd (Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, hd0⟩)
  have hsum_eq :
      ∑ a ∈ (Finset.Icc (1 : ℕ) A).filter (fun a => Nat.Coprime a b), (jacobiSym (a : ℤ) d : ℝ) =
      ∑ a ∈ (Finset.Icc (1 : ℕ) A).filter (fun a : ℕ => ∀ p ∈ s, ¬ ((p : ℤ) ∣ (0 + (a : ℤ)))),
        (jacobiSym (0 + (a : ℤ)) d : ℝ) := by
    simp only [zero_add]
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      have ha1 := (Finset.mem_filter.mp ha).1
      have hcop := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨ha1, fun p hp hpa => ?_⟩
      have hp_b : p ∈ b.primeFactors := (Finset.mem_sdiff.mp hp).1
      have hpaN : p ∣ a := Int.ofNat_dvd.mp hpa
      have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpaN (Nat.dvd_of_mem_primeFactors hp_b)
      rw [hcop] at hpg
      exact (Nat.prime_of_mem_primeFactors hp_b).ne_one (Nat.dvd_one.mp hpg)
    · intro a ha hnot
      have ha1 := (Finset.mem_filter.mp ha).1
      have hall := (Finset.mem_filter.mp ha).2
      have hncop : ¬ Nat.Coprime a b := fun hc => hnot (Finset.mem_filter.mpr ⟨ha1, hc⟩)
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hncop
      have hp_a : p ∣ a := hp_dvd.trans (Nat.gcd_dvd_left a b)
      have hp_b : p ∣ b := hp_dvd.trans (Nat.gcd_dvd_right a b)
      have hp_mem_b : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_b, hb0⟩
      have hp_mem_d : p ∈ d.primeFactors := by
        by_contra hnd
        exact hall p (Finset.mem_sdiff.mpr ⟨hp_mem_b, hnd⟩) (Int.ofNat_dvd.mpr hp_a)
      have hp_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem_d
      have hj0 : jacobiSym (a : ℤ) d = 0 := by
        rw [jacobiSym.eq_zero_iff]
        refine ⟨hd0, ?_⟩
        intro h1
        have hpg : p ∣ Int.gcd (a : ℤ) d := Nat.dvd_gcd (by simpa using hp_a) hp_d
        rw [h1] at hpg
        exact hp_prime.ne_one (Nat.dvd_one.mp hpg)
      simp [hj0]
  rw [hsum_eq]
  have hbound := abs_sum_shifted_coprime_le s hs_props (B := (d : ℝ)) (by positivity) 0 A
    (fun M' Y _ => abs_shiftedCharSum_le_period hdsqf hdodd hd1 M' Y)
  have hcard : s.card ≤ b.primeFactors.card := Finset.card_le_card Finset.sdiff_subset
  have hpow : (2 : ℝ) ^ s.card ≤ (2 : ℝ) ^ b.primeFactors.card :=
    pow_le_pow_right₀ (by norm_num) hcard
  exact hbound.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

/-! ### Squarefree divisors and divisibility in arithmetic progressions -/

/-- Expand the product of the local square indicators over squarefree divisors. -/
lemma prod_one_add_jacobiSym_eq_sum_sfDivs {b : ℕ} (hb : 1 ≤ b) (x : ℤ) :
    ∏ p ∈ b.primeFactors, (1 + (jacobiSym x p : ℝ)) =
      ∑ d ∈ b.divisors.filter Squarefree, (jacobiSym x d : ℝ) := by
  have hb0 : b ≠ 0 := by omega
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub : s ⊆ b.primeFactors := Finset.mem_powerset.mp hs
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hb0⟩, ?_⟩
    · calc
        ∏ p ∈ s, p ∣ ∏ p ∈ b.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ ∣ b := Nat.prod_primeFactors_dvd b
    · clear hb hb0 hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        rw [Finset.prod_insert hp]
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))
        have hsub' : s ⊆ b.primeFactors := fun q hq => hsub (Finset.mem_insert_of_mem hq)
        have hsq_s : Squarefree (∏ q ∈ s, q) := ih hsub'
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub' hq)
          exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun h => hp (h ▸ hq))
        exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp_prime.squarefree, hsq_s⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hpf : ∀ s : Finset ℕ, s ⊆ b.primeFactors → (∏ p ∈ s, p).primeFactors = s := by
      intro s hsub
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))
        have hsub' : s ⊆ b.primeFactors := fun q hq => hsub (Finset.mem_insert_of_mem hq)
        have hprod_ne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr
          (fun q hq => (Nat.prime_of_mem_primeFactors (hsub' hq)).ne_zero)
        rw [Finset.prod_insert hp, Nat.primeFactors_mul hp_prime.ne_zero hprod_ne,
          hp_prime.primeFactors, ih hsub']
        ext q; simp
    have h1 := hpf s₁ (Finset.mem_powerset.mp hs₁)
    have h2 := hpf s₂ (Finset.mem_powerset.mp hs₂)
    rw [← h1, heq, h2]
  · intro d hd
    have hd_dvd : d ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hd_sqf : Squarefree d := (Finset.mem_filter.mp hd).2
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hb0), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hd_sqf
  · intro s hs
    have hsub : s ⊆ b.primeFactors := Finset.mem_powerset.mp hs
    clear hb hb0 hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hp_ne : p ≠ 0 :=
        (Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))).ne_zero
      have hs_ne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun q hq => (Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_of_mem hq))).ne_zero)
      have : NeZero p := ⟨hp_ne⟩
      have : NeZero (∏ q ∈ s, q) := ⟨hs_ne⟩
      rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right]
      push_cast
      rw [ih (fun q hq => hsub (Finset.mem_insert_of_mem hq))]

/-- Squarefree divisors of a positive integer correspond to subsets of its prime factors. -/
lemma card_sfDivs_eq {b : ℕ} (hb : 1 ≤ b) :
    (b.divisors.filter Squarefree).card = 2 ^ b.primeFactors.card := by
  have hb0 : b ≠ 0 := by omega
  rw [← Finset.card_powerset b.primeFactors]
  symm
  refine Finset.card_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_
  · intro s hs
    have hsub : s ⊆ b.primeFactors := Finset.mem_powerset.mp hs
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hb0⟩, ?_⟩
    · calc
        ∏ p ∈ s, p ∣ ∏ p ∈ b.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ ∣ b := Nat.prod_primeFactors_dvd b
    · clear hb hb0 hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        rw [Finset.prod_insert hp]
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))
        have hsub' : s ⊆ b.primeFactors := fun q hq => hsub (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub' hq)
          exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun h => hp (h ▸ hq))
        exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp_prime.squarefree, ih hsub'⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hpf : ∀ s : Finset ℕ, s ⊆ b.primeFactors → (∏ p ∈ s, p).primeFactors = s := by
      intro s hsub
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))
        have hsub' : s ⊆ b.primeFactors := fun q hq => hsub (Finset.mem_insert_of_mem hq)
        have hprod_ne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr
          (fun q hq => (Nat.prime_of_mem_primeFactors (hsub' hq)).ne_zero)
        rw [Finset.prod_insert hp, Nat.primeFactors_mul hp_prime.ne_zero hprod_ne,
          hp_prime.primeFactors, ih hsub']
        ext q; simp
    rw [← hpf s₁ (Finset.mem_powerset.mp hs₁), heq, hpf s₂ (Finset.mem_powerset.mp hs₂)]
  · intro d hd
    have hd_dvd : d ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hd_sqf : Squarefree d := (Finset.mem_filter.mp hd).2
    exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hb0),
      Nat.prod_primeFactors_of_squarefree hd_sqf⟩

/-- For coprime `b₁, b₂` with `1 ≤ b₁`, the number of `m ∈ [1, M]` with `d ∣ b₁ * m + b₂`
is at most `M / d + 1`. -/
lemma card_ap_dvd_le {b₁ b₂ M d : ℕ} (hcop : Nat.Coprime b₁ b₂) (_hd : 1 ≤ d) :
    ((Finset.Icc (1 : ℕ) M).filter (fun m => d ∣ b₁ * m + b₂)).card ≤ M / d + 1 := by
  by_cases hcd : Nat.Coprime d b₁
  · have hcard : ((Finset.Icc (1 : ℕ) M).filter (fun m => d ∣ b₁ * m + b₂)).card ≤
        (Finset.range (M / d + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun m => (m - 1) / d) ?_ ?_
      · intro m hm
        have hm_le : m ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        simp only [Finset.mem_coe, Finset.mem_range]
        have : (m - 1) / d ≤ M / d := Nat.div_le_div_right (by omega)
        omega
      · intro m₁ hm₁ m₂ hm₂ hdiv
        dsimp only at hdiv
        have hm₁_ge : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
        have hm₂_ge : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
        have hd₁ : d ∣ b₁ * m₁ + b₂ := (Finset.mem_filter.mp hm₁).2
        have hd₂ : d ∣ b₁ * m₂ + b₂ := (Finset.mem_filter.mp hm₂).2
        have hmod : m₁ ≡ m₂ [MOD d] := by
          have hZ : (d : ℤ) ∣ (b₁ : ℤ) * ((m₁ : ℤ) - (m₂ : ℤ)) := by
            have h1 : (d : ℤ) ∣ (b₁ : ℤ) * (m₁ : ℤ) + (b₂ : ℤ) := by exact_mod_cast hd₁
            have h2 : (d : ℤ) ∣ (b₁ : ℤ) * (m₂ : ℤ) + (b₂ : ℤ) := by exact_mod_cast hd₂
            have h3 := dvd_sub h1 h2
            simpa [mul_sub] using h3
          have hcopZ : IsCoprime (d : ℤ) (b₁ : ℤ) := by
            rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd] using hcd
          have hd_sub : (d : ℤ) ∣ (m₁ : ℤ) - (m₂ : ℤ) := hcopZ.dvd_of_dvd_mul_left hZ
          have hmodZ : (m₁ : ℤ) ≡ (m₂ : ℤ) [ZMOD (d : ℤ)] := Int.modEq_iff_dvd.mpr (by
            obtain ⟨k, hk⟩ := hd_sub; exact ⟨-k, by linarith⟩)
          exact Int.natCast_modEq_iff.mp hmodZ
        have hmod1 : (m₁ - 1) % d = (m₂ - 1) % d := by
          have h1 : (m₁ - 1) + 1 = m₁ := by omega
          have h2 : (m₂ - 1) + 1 = m₂ := by omega
          have hmod' : (m₁ - 1) + 1 ≡ (m₂ - 1) + 1 [MOD d] := by rwa [h1, h2]
          exact Nat.ModEq.add_right_cancel' 1 hmod'
        have heq1 : m₁ - 1 = d * ((m₁ - 1) / d) + (m₁ - 1) % d := (Nat.div_add_mod (m₁ - 1) d).symm
        have heq2 : m₂ - 1 = d * ((m₂ - 1) / d) + (m₂ - 1) % d := (Nat.div_add_mod (m₂ - 1) d).symm
        rw [hdiv, hmod1] at heq1
        omega
    simpa using hcard
  · have hempty : (Finset.Icc (1 : ℕ) M).filter (fun m => d ∣ b₁ * m + b₂) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m _ hdvd
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hcd
      have hp_d : p ∣ d := hp_dvd.trans (Nat.gcd_dvd_left d b₁)
      have hp_b₁ : p ∣ b₁ := hp_dvd.trans (Nat.gcd_dvd_right d b₁)
      have hp_sum : p ∣ b₁ * m + b₂ := hp_d.trans hdvd
      have hp_b₂ : p ∣ b₂ := (Nat.dvd_add_right (dvd_mul_of_dvd_left hp_b₁ m)).mp hp_sum
      have hp_g : p ∣ Nat.gcd b₁ b₂ := Nat.dvd_gcd hp_b₁ hp_b₂
      rw [hcop] at hp_g
      exact hp_prime.ne_one (Nat.dvd_one.mp hp_g)
    rw [hempty]
    simp

/-- At least `M / 2` values of `m ∈ [1, M]` make `b₁ * m + b₂` odd when `Nat.Coprime b₁ b₂`. -/
lemma card_ap_odd_ge {b₁ b₂ M : ℕ} (hcop : Nat.Coprime b₁ b₂) :
    M / 2 ≤ ((Finset.Icc (1 : ℕ) M).filter (fun m => Odd (b₁ * m + b₂))).card := by
  by_cases hb₁ : Even b₁
  · have hb₂ : Odd b₂ := by
      rw [Nat.odd_iff]
      by_contra h2
      have h2b₁ : 2 ∣ b₁ := even_iff_two_dvd.mp hb₁
      have h2b₂ : 2 ∣ b₂ := by omega
      have h2g : 2 ∣ Nat.gcd b₁ b₂ := Nat.dvd_gcd h2b₁ h2b₂
      rw [hcop] at h2g; omega
    have hall : (Finset.Icc (1 : ℕ) M).filter (fun m => Odd (b₁ * m + b₂)) = Finset.Icc 1 M := by
      refine Finset.filter_true_of_mem fun m _ => ?_
      exact Even.add_odd (hb₁.mul_right m) hb₂
    rw [hall, Nat.card_Icc]
    omega
  · have hb₁_odd : Odd b₁ := Nat.not_even_iff_odd.mp hb₁
    by_cases hb₂ : Even b₂
    · have hle : (Finset.range (M / 2)).card ≤
          ((Finset.Icc (1 : ℕ) M).filter (fun m => Odd (b₁ * m + b₂))).card := by
        refine Finset.card_le_card_of_injOn (fun k => 2 * k + 1) ?_ ?_
        · intro k hk
          have hk' : k < M / 2 := Finset.mem_range.mp hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hodd_m : Odd (2 * k + 1) := ⟨k, rfl⟩
          exact Odd.add_even (hb₁_odd.mul hodd_m) hb₂
        · intro k₁ _ k₂ _ h; dsimp only at h; omega
      simpa using hle
    · have hb₂_odd : Odd b₂ := Nat.not_even_iff_odd.mp hb₂
      have hle : (Finset.range (M / 2)).card ≤
          ((Finset.Icc (1 : ℕ) M).filter (fun m => Odd (b₁ * m + b₂))).card := by
        refine Finset.card_le_card_of_injOn (fun k => 2 * k + 2) ?_ ?_
        · intro k hk
          have hk' : k < M / 2 := Finset.mem_range.mp hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hev_m : Even (2 * k + 2) := ⟨k + 1, by omega⟩
          exact Even.add_odd (hev_m.mul_left b₁) hb₂_odd
        · intro k₁ _ k₂ _ h; dsimp only at h; omega
      simpa using hle

/-! ### Auxiliary estimates for the bilinear sum -/

/-- Auxiliary lemma for `S₂`: reducing `(n / d₁) * (n / d₂)` to `(n / d*)` where
`d* = (d₁ / g) * (d₂ / g)` is odd squarefree and `1 < d*` when `d₁ ≠ d₂`. -/
lemma jacobiSym_mul_sf_reduce {b₁ b₂ d₁ d₂ : ℕ}
    (hd₁_sqf : Squarefree d₁) (hd₂_sqf : Squarefree d₂)
    (hd₁_odd : Odd d₁) (hd₂_odd : Odd d₂)
    (hd₁_dvd : d₁ ∣ b₁) (hd₂_dvd : d₂ ∣ b₂) :
    let g := Nat.gcd d₁ d₂
    let dStar := (d₁ / g) * (d₂ / g)
    Squarefree dStar ∧ Odd dStar ∧ dStar ∣ b₁ * b₂ ∧ (d₁ ≠ d₂ → 1 < dStar) ∧
      ∀ n : ℕ, Nat.Coprime n (b₁ * b₂) →
        (jacobiSym (n : ℤ) d₁ : ℝ) * (jacobiSym (n : ℤ) d₂ : ℝ) =
          (jacobiSym (n : ℤ) dStar : ℝ) := by
  intro g dStar
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_ne_zero hd₁_sqf.ne_zero)
  have hg1 : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
  have hg2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
  have hd₁_eq : d₁ = g * (d₁ / g) := (Nat.mul_div_cancel' hg1).symm
  have hd₂_eq : d₂ = g * (d₂ / g) := (Nat.mul_div_cancel' hg2).symm
  have hq1_sqf : Squarefree (d₁ / g) := hd₁_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hg1)
  have hq2_sqf : Squarefree (d₂ / g) := hd₂_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hg2)
  have hcop12 : Nat.Coprime (d₁ / g) (d₂ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdStar_sqf : Squarefree dStar := Nat.squarefree_mul_iff.mpr ⟨hcop12, hq1_sqf, hq2_sqf⟩
  have hq1_odd : Odd (d₁ / g) := by
    rcases (Nat.odd_mul.mp (hd₁_eq ▸ hd₁_odd)) with ⟨_, h⟩; exact h
  have hq2_odd : Odd (d₂ / g) := by
    rcases (Nat.odd_mul.mp (hd₂_eq ▸ hd₂_odd)) with ⟨_, h⟩; exact h
  have hdStar_odd : Odd dStar := hq1_odd.mul hq2_odd
  have hdStar_dvd : dStar ∣ b₁ * b₂ :=
    mul_dvd_mul ((Nat.div_dvd_of_dvd hg1).trans hd₁_dvd) ((Nat.div_dvd_of_dvd hg2).trans hd₂_dvd)
  have hgt1 : d₁ ≠ d₂ → 1 < dStar := by
    intro hne
    have hq1_pos : 0 < d₁ / g := Nat.pos_of_ne_zero hq1_sqf.ne_zero
    have hq2_pos : 0 < d₂ / g := Nat.pos_of_ne_zero hq2_sqf.ne_zero
    by_contra hle
    have h1 : dStar = 1 := by
      have : 0 < dStar := mul_pos hq1_pos hq2_pos
      omega
    have hq1_1 : d₁ / g = 1 := (mul_eq_one.mp h1).1
    have hq2_1 : d₂ / g = 1 := (mul_eq_one.mp h1).2
    apply hne
    rw [hd₁_eq, hd₂_eq, hq1_1, hq2_1]
  refine ⟨hdStar_sqf, hdStar_odd, hdStar_dvd, hgt1, fun n hcop_n => ?_⟩
  have hmul : d₁ * d₂ = dStar * (g * g) := by
    calc
      d₁ * d₂ = (g * (d₁ / g)) * (g * (d₂ / g)) := by rw [← hd₁_eq, ← hd₂_eq]
      _ = ((d₁ / g) * (d₂ / g)) * (g * g) := by ring
  have hcop_ng : Nat.Coprime n g := by
    have hg_dvd : g ∣ b₁ * b₂ := (hg1.trans hd₁_dvd).trans (dvd_mul_right b₁ b₂)
    exact hcop_n.coprime_dvd_right hg_dvd
  have : NeZero g := ⟨hg_pos.ne'⟩
  have : NeZero d₁ := ⟨hd₁_sqf.ne_zero⟩
  have : NeZero d₂ := ⟨hd₂_sqf.ne_zero⟩
  have : NeZero dStar := ⟨hdStar_sqf.ne_zero⟩
  have : NeZero (g * g) := ⟨mul_ne_zero hg_pos.ne' hg_pos.ne'⟩
  have hgg : jacobiSym (n : ℤ) (g * g) = 1 := by
    rw [jacobiSym.mul_right]
    have hne0 : jacobiSym (n : ℤ) g ≠ 0 := by
      intro h0
      have hne1 := (jacobiSym.eq_zero_iff.mp h0).2
      apply hne1
      simpa [Int.gcd] using hcop_ng
    rcases jacobiSym.trichotomy (n : ℤ) g with h | h | h
    · exact absurd h hne0
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hJ : jacobiSym (n : ℤ) d₁ * jacobiSym (n : ℤ) d₂ = jacobiSym (n : ℤ) dStar := by
    rw [← jacobiSym.mul_right, hmul, jacobiSym.mul_right, hgg, mul_one]
  exact_mod_cast hJ

/-- Pure real-algebra final step for Iwaniec's `S₂` bound. -/
lemma iwaniec_S2_final_step
    {S2_abs I_card Bset_card A D B C4 Ctau eta delta b2 mainTerm K_S2 : ℝ} {k : ℕ}
    (hk_pos : 1 ≤ k) (hBset_pos : 0 < Bset_card) (hA_pos : 0 < A)
    (hD_pos : 0 < D) (hB_pos : 0 < B) (hC4_pos : 0 < C4) (hCtau_pos : 0 < Ctau)
    (hb2_pos : 0 < b2) (_hdelta_pos : 0 < delta)
    (hCB_ge1 : 1 ≤ C4 * B ^ eta)
    (hI_le : I_card ≤ Bset_card * (C4 * B ^ eta))
    (hI_nonneg : 0 ≤ I_card)
    (hmain_eq : mainTerm = A * Bset_card / (C4 * B ^ eta))
    (hK_eq : K_S2 = (2 * C4) ^ (2 * k) * Ctau ^ k * C4 ^ (2 * k + 2) *
      (2 : ℝ) ^ ((4 * (k : ℝ) + 2) * eta) * (12 + 4 * (2 : ℝ) ^ k))
    (hN3 : 2 * K_S2 ≤ b2 ^ (delta / 8))
    (hbracket : 6 / D + B ^ 2 / A ^ k ≤ (12 + 4 * (2 : ℝ) ^ k) * b2 ^ (-(delta / 4)))
    (hextra : (B ^ eta) ^ (4 * k + 2) * (A ^ k) ^ eta ≤
      (2 : ℝ) ^ ((4 * (k : ℝ) + 2) * eta) * b2 ^ (delta / 8))
    (hsq : (S2_abs ^ k) ^ 2 ≤
      (I_card ^ (k - 1)) ^ 2 * (Ctau ^ k * (A ^ k) ^ eta * A ^ k) *
        (I_card * (6 * Bset_card / D) * A ^ k + I_card ^ 2 * (C4 * B ^ eta) ^ 2 * B ^ 2)) :
    S2_abs ^ (2 * k) < (mainTerm / 2) ^ (2 * k) := by
  have hpow2 : S2_abs ^ (2 * k) = (S2_abs ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow2]
  have hI_sq_pow : (I_card ^ (k - 1)) ^ 2 = I_card ^ (2 * k - 2) := by
    rw [← pow_mul]; congr 1; omega
  have hQ_simp : I_card * (6 * Bset_card / D) * A ^ k + I_card ^ 2 * (C4 * B ^ eta) ^ 2 * B ^ 2 ≤
      Bset_card ^ 2 * (C4 * B ^ eta) ^ 4 * A ^ k * (6 / D + B ^ 2 / A ^ k) := by
    have h1 : I_card * (6 * Bset_card / D) * A ^ k ≤
        Bset_card ^ 2 * (C4 * B ^ eta) ^ 4 * A ^ k * (6 / D) := by
      have hCB4 : C4 * B ^ eta ≤ (C4 * B ^ eta) ^ 4 := by
        calc
          C4 * B ^ eta = (C4 * B ^ eta) ^ 1 := (pow_one _).symm
          _ ≤ (C4 * B ^ eta) ^ 4 := pow_le_pow_right₀ hCB_ge1 (by norm_num)
      have hI1 : I_card ≤ Bset_card * (C4 * B ^ eta) ^ 4 :=
        hI_le.trans (mul_le_mul_of_nonneg_left hCB4 hBset_pos.le)
      have hmul := mul_le_mul_of_nonneg_right hI1
        (by positivity : 0 ≤ (6 * Bset_card / D) * A ^ k)
      calc
        I_card * (6 * Bset_card / D) * A ^ k
          = I_card * ((6 * Bset_card / D) * A ^ k) := by ring
        _ ≤ Bset_card * (C4 * B ^ eta) ^ 4 * ((6 * Bset_card / D) * A ^ k) := hmul
        _ = Bset_card ^ 2 * (C4 * B ^ eta) ^ 4 * A ^ k * (6 / D) := by ring
    have h2 : I_card ^ 2 * (C4 * B ^ eta) ^ 2 * B ^ 2 ≤
        Bset_card ^ 2 * (C4 * B ^ eta) ^ 4 * A ^ k * (B ^ 2 / A ^ k) := by
      have hI2 : I_card ^ 2 ≤ (Bset_card * (C4 * B ^ eta)) ^ 2 :=
        pow_le_pow_left₀ hI_nonneg hI_le 2
      have hAk_ne : (A ^ k) ≠ 0 := pow_ne_zero k hA_pos.ne'
      calc
        I_card ^ 2 * (C4 * B ^ eta) ^ 2 * B ^ 2
          ≤ (Bset_card * (C4 * B ^ eta)) ^ 2 * (C4 * B ^ eta) ^ 2 * B ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hI2 (by positivity))
            (by positivity)
        _ = Bset_card ^ 2 * (C4 * B ^ eta) ^ 4 * B ^ 2 := by ring
        _ = Bset_card ^ 2 * (C4 * B ^ eta) ^ 4 * A ^ k * (B ^ 2 / A ^ k) := by
          field_simp [hAk_ne]
    linarith
  have hI_pow_bound : (I_card ^ (k - 1)) ^ 2 ≤
      Bset_card ^ (2 * k - 2) * (C4 * B ^ eta) ^ (2 * k - 2) := by
    rw [hI_sq_pow, ← mul_pow]
    exact pow_le_pow_left₀ hI_nonneg hI_le _
  have hLHS_le : (S2_abs ^ k) ^ 2 ≤
      (A * Bset_card) ^ (2 * k) *
        (Ctau ^ k * C4 ^ (2 * k + 2) * (B ^ eta) ^ (2 * k + 2) * (A ^ k) ^ eta *
          (6 / D + B ^ 2 / A ^ k)) := by
    have hstep1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hI_pow_bound
        (by positivity : 0 ≤ Ctau ^ k * (A ^ k) ^ eta * A ^ k))
      hQ_simp (by positivity) (by positivity)
    have hpow_B : Bset_card ^ (2 * k - 2) * Bset_card ^ 2 = Bset_card ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    have hpow_CB : (C4 * B ^ eta) ^ (2 * k - 2) * (C4 * B ^ eta) ^ 4 =
        C4 ^ (2 * k + 2) * (B ^ eta) ^ (2 * k + 2) := by
      rw [← pow_add, mul_pow]
      have : 2 * k - 2 + 4 = 2 * k + 2 := by omega
      rw [this]
    have hpow_A : A ^ k * A ^ k = A ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    have heq_rhs :
        (Bset_card ^ (2 * k - 2) * (C4 * B ^ eta) ^ (2 * k - 2)) *
          (Ctau ^ k * (A ^ k) ^ eta * A ^ k) *
          (Bset_card ^ 2 * (C4 * B ^ eta) ^ 4 * A ^ k * (6 / D + B ^ 2 / A ^ k)) =
        (A * Bset_card) ^ (2 * k) *
          (Ctau ^ k * C4 ^ (2 * k + 2) * (B ^ eta) ^ (2 * k + 2) * (A ^ k) ^ eta *
            (6 / D + B ^ 2 / A ^ k)) := by
      calc
        _ = (A ^ k * A ^ k) * (Bset_card ^ (2 * k - 2) * Bset_card ^ 2) *
            (Ctau ^ k * ((C4 * B ^ eta) ^ (2 * k - 2) * (C4 * B ^ eta) ^ 4) * (A ^ k) ^ eta *
              (6 / D + B ^ 2 / A ^ k)) := by ring
        _ = A ^ (2 * k) * Bset_card ^ (2 * k) *
            (Ctau ^ k * (C4 ^ (2 * k + 2) * (B ^ eta) ^ (2 * k + 2)) * (A ^ k) ^ eta *
              (6 / D + B ^ 2 / A ^ k)) := by rw [hpow_A, hpow_B, hpow_CB]
        _ = _ := by rw [mul_pow]; ring
    exact hsq.trans (hstep1.trans heq_rhs.le)
  have hRHS_eq : (mainTerm / 2) ^ (2 * k) =
      (A * Bset_card) ^ (2 * k) / ((2 * C4) ^ (2 * k) * (B ^ eta) ^ (2 * k)) := by
    rw [hmain_eq, div_div, div_pow, mul_comm (C4 * B ^ eta) 2, ← mul_assoc, mul_pow, mul_pow]
  rw [hRHS_eq]
  have hden_pos : 0 < (2 * C4) ^ (2 * k) * (B ^ eta) ^ (2 * k) := by positivity
  have hK_pos : 0 < K_S2 := by rw [hK_eq]; positivity
  have hratio_lt :
      (2 * C4) ^ (2 * k) * (B ^ eta) ^ (2 * k) *
        (Ctau ^ k * C4 ^ (2 * k + 2) * (B ^ eta) ^ (2 * k + 2) * (A ^ k) ^ eta *
          (6 / D + B ^ 2 / A ^ k)) < 1 := by
    have hBmerge : (B ^ eta) ^ (2 * k) * (B ^ eta) ^ (2 * k + 2) = (B ^ eta) ^ (4 * k + 2) := by
      rw [← pow_add]; congr 1; omega
    calc
      (2 * C4) ^ (2 * k) * (B ^ eta) ^ (2 * k) *
          (Ctau ^ k * C4 ^ (2 * k + 2) * (B ^ eta) ^ (2 * k + 2) * (A ^ k) ^ eta *
            (6 / D + B ^ 2 / A ^ k))
        = (2 * C4) ^ (2 * k) * Ctau ^ k * C4 ^ (2 * k + 2) *
            (((B ^ eta) ^ (2 * k) * (B ^ eta) ^ (2 * k + 2)) * (A ^ k) ^ eta) *
            (6 / D + B ^ 2 / A ^ k) := by ring
      _ = (2 * C4) ^ (2 * k) * Ctau ^ k * C4 ^ (2 * k + 2) *
            ((B ^ eta) ^ (4 * k + 2) * (A ^ k) ^ eta) *
            (6 / D + B ^ 2 / A ^ k) := by rw [hBmerge]
      _ ≤ (2 * C4) ^ (2 * k) * Ctau ^ k * C4 ^ (2 * k + 2) *
            ((2 : ℝ) ^ ((4 * (k : ℝ) + 2) * eta) * b2 ^ (delta / 8)) *
            ((12 + 4 * (2 : ℝ) ^ k) * b2 ^ (-(delta / 4))) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hextra (by positivity))
          hbracket (by positivity) (by positivity)
      _ = K_S2 * (b2 ^ (delta / 8) * b2 ^ (-(delta / 4))) := by rw [hK_eq]; ring
      _ = K_S2 * b2 ^ (-(delta / 8)) := by
        rw [← Real.rpow_add hb2_pos]; congr 2; ring
      _ = K_S2 / b2 ^ (delta / 8) := by rw [Real.rpow_neg hb2_pos.le, ← div_eq_mul_inv]
      _ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
  have hAB_pos : 0 < (A * Bset_card) ^ (2 * k) := by positivity
  calc
    (S2_abs ^ k) ^ 2
      ≤ (A * Bset_card) ^ (2 * k) *
          (Ctau ^ k * C4 ^ (2 * k + 2) * (B ^ eta) ^ (2 * k + 2) * (A ^ k) ^ eta *
            (6 / D + B ^ 2 / A ^ k)) := hLHS_le
    _ < (A * Bset_card) ^ (2 * k) / ((2 * C4) ^ (2 * k) * (B ^ eta) ^ (2 * k)) := by
      rw [lt_div_iff₀ hden_pos]
      have h1 := mul_lt_mul_of_pos_left hratio_lt hAB_pos
      linarith

end Zaharescu

end
