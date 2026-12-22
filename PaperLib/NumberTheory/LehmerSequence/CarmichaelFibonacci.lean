module

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.LehmerSequence.Cyclotomic
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge

import PaperLib.NumberTheory.LehmerSequence.Archimedean
import PaperLib.NumberTheory.LehmerSequence.PrimitiveDivisor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Carmichael's Primitive Divisor Theorem for Fibonacci and Companion Lucas Numbers

This module establishes Carmichael's unconditional primitive prime divisor theorem (Carmichael 1913)
under standard Lean axioms for the Fibonacci sequence $(F_n)_{n \ge 0}$ (`Nat.fib`) and the
companion Lucas sequence $(L_n)_{n \ge 0}$ (`Nat.lucas`), combining Stewart's extrinsic-factor
bound (`PaperLib.NumberTheory.LehmerSequence.PrimitiveDivisor`) with the open-disk archimedean
Möbius decomposition (`PaperLib.NumberTheory.LehmerSequence.Archimedean`):

1. **Bridges to `Nat.fib` and `Nat.lucas`**: using `instIsLucasPairFib` from
   `PaperLib.NumberTheory.LehmerSequence.LucasBridge`, we prove
   `Nat.lucasSeqInt_one_neg_one`, `Nat.lehmerSeqInt_one_neg_one`,
   `Nat.lehmerCompanionInt_one_neg_one`, and `Nat.lucasRank_one_neg_one`.
2. **Square-root totient bound and open-disk geometric tail bound**: for every $n \ge 1$,
   $n \le 2\,\varphi(n)^2$ and $\sqrt{n / 2} \le \varphi(n)$; for the Fibonacci roots
   $\phi = (1 + \sqrt{5}) / 2$ and $\psi = (1 - \sqrt{5}) / 2$ and every $k \ge 1$,
   $\sum_{d \mid k} \bigl|\log \|1 - (\psi / \phi)^d\|\bigr| < 1$ and
   $\varphi(k) \log \|\phi\| - 1 < \log \|\phi_k(\phi, \psi)\|$.
3. **Carmichael's theorem for `Nat.fib` and `Nat.lucas`**:
   - for every $n \ge 13$, $F_n$ admits a Lucas primitive prime divisor $p > 5$ with
     $\varrho(p) = n$;
   - across $n \ge 1$, $F_n$ admits a Lucas primitive prime divisor ($p \ne 5$) if and only if
     $n \notin \{1, 2, 5, 6, 12\}$, and admits a primitive prime divisor without excluding $5$ if
     and only if $n \notin \{1, 2, 6, 12\}$;
   - for every $n \ge 7$, $L_n$ (`Nat.lucas n`) admits an odd prime divisor $p > 5$ with
     $\varrho(p) = 2 n$ not dividing $L_k$ for $0 \le k < n$, and across $n \ge 1$, $L_n$ admits
     an odd primitive prime divisor if and only if $n \notin \{1, 3, 6\}$.

## Main declarations

* `Nat.lucasSeqInt_one_neg_one`, `Nat.lehmerSeqInt_one_neg_one`,
  `Nat.lehmerCompanionInt_one_neg_one`, `Nat.lucasRank_one_neg_one`: exact bridges identifying
  `lucasSeqInt 1 (-1)`, `lehmerSeqInt 1 (-1)`, and `lehmerCompanionInt 1 (-1)` with `Nat.fib` and
  `Nat.lucas`, and `lucasRank` with `lehmerRank` at $(1, -1)$.
* `Nat.le_two_mul_sq_totient`, `Real.sqrt_div_two_le_totient`: elementary totient lower bounds
  $n \le 2\,\varphi(n)^2$ and $\sqrt{n / 2} \le \varphi(n)$ for $n \ge 1$.
* `Real.sum_divisors_abs_log_norm_fibLehmer_lt_one`,
  `Real.lt_log_norm_lehmerCyclotomicComplex_fibLehmer`: strict open-disk divisor-sum error bound
  $< 1$ and cyclotomic growth bound $\varphi(k) \log \|\zeta\| - 1 < \log \|\phi_k(\zeta, \eta)\|$
  for the Fibonacci Lehmer pair.
* `Nat.exists_isLucasPrimitiveDivisor_fib_of_thirteen_le`,
  `Nat.exists_isLucasPrimitiveDivisor_fib_iff`, `Nat.exists_prime_dvd_fib_forall_lt_not_dvd_iff`:
  Carmichael's primitive divisor theorem and complete small-index classifications for `Nat.fib`.
* `Nat.exists_odd_prime_dvd_lucas_of_seven_le`,
  `Nat.exists_odd_prime_dvd_lucas_forall_lt_not_dvd_iff`: Carmichael's primitive divisor theorem
  and complete small-index classification for `Nat.lucas`.

## References

* Armengol Gasull, Florian Luca, Juan L. Varona, *Three essays on Machin's type formulas*,
  arXiv:2302.00154 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

section FibonacciBridges

/-- The integer Lucas sequence with parameters $(1, -1)$ coincides with the Fibonacci sequence
`Nat.fib`. -/
@[grind =]
theorem lucasSeqInt_one_neg_one (n : ℕ) : lucasSeqInt 1 (-1) n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [lucasSeqInt_add_two, ih0, ih1, Nat.fib_add_two]
    push_cast
    ring

/-- The integer Lehmer sequence with parameters $(1, -1)$ coincides with the Fibonacci sequence
`Nat.fib`. -/
@[simp, grind =]
theorem lehmerSeqInt_one_neg_one (n : ℕ) : lehmerSeqInt 1 (-1) n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [lehmerSeqInt_add_two, ih0, ih1, Nat.fib_add_two]
    simp only [ite_self]
    push_cast
    ring

/-- The integer companion Lehmer sequence with parameters $(1, -1)$ coincides with the companion
Lucas sequence `Nat.lucas`. -/
@[simp, grind =]
theorem lehmerCompanionInt_one_neg_one (n : ℕ) :
    lehmerCompanionInt 1 (-1) n = (Nat.lucas n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.lucas_zero]
  | one => simp [Nat.lucas_one]
  | more m ih0 ih1 =>
    rw [lehmerCompanionInt_add_two, ih0, ih1, Nat.lucas_add_two]
    simp only [ite_self]
    push_cast
    ring

/-- At parameters $(1, -1)$, the Lucas rank of apparition `lucasRank` coincides with the Lehmer
rank of appearance `lehmerRank`. -/
@[simp, grind =]
theorem lucasRank_one_neg_one (m : ℕ) : lucasRank 1 (-1) m = lehmerRank 1 (-1) m := by
  simp only [lucasRank_def, lehmerRank_def, lucasSeqInt_one_neg_one, lehmerSeqInt_one_neg_one]

end FibonacciBridges

section TotientBound

private lemma odd_le_sq_totient : ∀ m : ℕ, 1 ≤ m → Odd m → m ≤ m.totient ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hodd
    by_cases h1 : m = 1
    · subst h1; simp
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        have hne2 : p ≠ 2 := fun h2 ↦ hodd.not_two_dvd_nat (h2 ▸ hp_dvd)
        omega
      obtain ⟨e, q, hndvd_q, hm_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p
        hp.ne_one
      have he_pos : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | hpos
        · simp only [pow_zero, one_mul] at hm_eq
          exact absurd (hm_eq ▸ hp_dvd) hndvd_q
        · exact hpos
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' he_pos
      have hpa_gt1 : 1 < p ^ (a + 1) := by
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (a + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have hq_pos : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hqp
        · simp at hm_eq; omega
        · exact hqp
      have hq_lt : q < m := by nlinarith
      have hq_odd : Odd q := (Nat.odd_mul.mp (hm_eq ▸ hodd)).2
      have hcop : Nat.Coprime (p ^ (a + 1)) q :=
        (hp.coprime_iff_not_dvd.mpr hndvd_q).pow_left (a + 1)
      have hpow_le : p ^ (a + 1) ≤ (p ^ (a + 1)).totient ^ 2 := by
        rw [Nat.totient_prime_pow_succ hp a, mul_pow, ← pow_mul, pow_succ p a]
        have hp_sq : p ≤ (p - 1) ^ 2 := by nlinarith [Nat.sub_add_cancel hp.one_lt.le]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega)) hp_sq
      rw [hm_eq, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul hpow_le (ih q hq_lt hq_pos hq_odd)

/-- Quadratic lower bound on Euler's totient function: for every integer $n \ge 1$,
$n \le 2\,\varphi(n)^2$. -/
theorem le_two_mul_sq_totient {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 * n.totient ^ 2 := by
  obtain ⟨k, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hn)
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd.not_two_dvd_nat).pow_left k
  rw [Nat.totient_mul hcop, mul_pow, ← mul_assoc]
  refine Nat.mul_le_mul ?_ (odd_le_sq_totient m hm_odd.pos hm_odd)
  rcases k with _ | k
  · simp
  · rw [Nat.totient_prime_pow_succ Nat.prime_two k]
    simp only [Nat.reduceSub, mul_one, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right zero_lt_two (by omega)

end TotientBound

end Nat

namespace Real

section TailBounds

/-- Square-root lower bound on Euler's totient function: for every integer $n \ge 1$,
$\sqrt{n / 2} \le \varphi(n)$. -/
theorem sqrt_div_two_le_totient {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) / 2) ≤ (n.totient : ℝ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have h : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_two_mul_sq_totient hn
  linarith

private lemma norm_fibLehmerZeta_eq : ‖fibLehmerZeta‖ = (1 + Real.sqrt 5) / 2 := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [fibLehmerZeta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

private lemma norm_fibLehmerEta_eq : ‖fibLehmerEta‖ = (Real.sqrt 5 - 1) / 2 := by
  have hs5 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [fibLehmerEta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  ring

private lemma abs_log_norm_one_sub_fibLehmer_pow_le {d : ℕ} (hd : 1 ≤ d) :
  |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖| ≤
      ‖fibLehmerZeta‖ * ‖fibLehmerEta / fibLehmerZeta‖ ^ d := by
  set φ : ℝ := ‖fibLehmerZeta‖
  set z : ℂ := fibLehmerEta / fibLehmerZeta
  set r : ℝ := ‖z‖
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hφ_val : φ = (1 + Real.sqrt 5) / 2 := norm_fibLehmerZeta_eq
  have hφ_pos : 0 < φ := by linarith
  have hφ_mul_eta : φ * ‖fibLehmerEta‖ = 1 := by
    rw [hφ_val, norm_fibLehmerEta_eq]
    nlinarith [hs5_sq]
  have hr_eq : r = φ⁻¹ ^ 2 := by
    have hdiv : r = ‖fibLehmerEta‖ / φ := norm_div _ _
    rw [hdiv, inv_pow]
    field_simp [hφ_pos.ne']
    nlinarith [hφ_mul_eta]
  have hφ_sq : φ ^ 2 = φ + 1 := by
    rw [hφ_val]
    nlinarith [hs5_sq]
  have h1_sub_r : 1 - r = φ⁻¹ := by
    rw [hr_eq]
    field_simp [hφ_pos.ne']
    linarith [hφ_sq]
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_lt1 : r < 1 := by
    have hinv_pos : 0 < φ⁻¹ := inv_pos.mpr hφ_pos
    linarith [h1_sub_r]
  set t : ℝ := r ^ d
  have ht_pos : 0 < t := pow_pos hr_pos d
  have ht_le_r : t ≤ r := pow_le_of_le_one hr_pos.le hr_lt1.le (by omega)
  have ht_lt1 : t < 1 := ht_le_r.trans_lt hr_lt1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  have hnorm_zd : ‖z ^ d‖ = t := norm_pow z d
  have hlb : 1 - t ≤ ‖1 - z ^ d‖ := by
    have htri : (1 : ℝ) - ‖z ^ d‖ ≤ ‖(1 : ℂ) - z ^ d‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (z ^ d)
    linarith [hnorm_zd]
  have hub : ‖1 - z ^ d‖ ≤ (1 - t)⁻¹ := by
    have htri : ‖(1 : ℂ) - z ^ d‖ ≤ 1 + t := by
      rw [← hnorm_zd]
      simpa using norm_sub_le (1 : ℂ) (z ^ d)
    have h1t_inv : 1 + t ≤ (1 - t)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1t_pos]
      nlinarith [sq_nonneg t]
    exact htri.trans h1t_inv
  have hnorm_pos : 0 < ‖1 - z ^ d‖ := h1t_pos.trans_le hlb
  have hlog_abs : |Real.log ‖1 - z ^ d‖| ≤ -Real.log (1 - t) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · simpa using Real.log_le_log h1t_pos hlb
    · simpa [Real.log_inv] using Real.log_le_log hnorm_pos hub
  have hneg_log : -Real.log (1 - t) ≤ t / (1 - t) := by
    calc -Real.log (1 - t) = Real.log (1 - t)⁻¹ := (Real.log_inv _).symm
      _ ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
      _ = t / (1 - t) := by field_simp [h1t_pos.ne']; ring
  have hdiv_le : t / (1 - t) ≤ φ * t := by
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
    calc t / (1 - t) ≤ t / (1 - r) :=
          div_le_div_of_nonneg_left ht_pos.le h1r_pos (by linarith)
      _ = φ * t := by rw [h1_sub_r, div_inv_eq_mul, mul_comm]
  exact (hlog_abs.trans hneg_log).trans hdiv_le

/-- For the Fibonacci Lehmer pair $(\zeta, \eta) = ((1 + \sqrt{5}) / 2, (1 - \sqrt{5}) / 2)$ and
every integer $k \ge 1$, the open-disk archimedean divisor sum satisfies
$\sum_{d \mid k} \bigl|\log \|1 - (\eta / \zeta)^d\|\bigr| < 1$. -/
theorem sum_divisors_abs_log_norm_fibLehmer_lt_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖| < 1 := by
  set φ : ℝ := ‖fibLehmerZeta‖
  set r : ℝ := ‖fibLehmerEta / fibLehmerZeta‖
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hφ_val : φ = (1 + Real.sqrt 5) / 2 := norm_fibLehmerZeta_eq
  have hφ_pos : 0 < φ := by linarith
  have hr_val : r = (Real.sqrt 5 - 1) / (1 + Real.sqrt 5) := by
    dsimp [r]
    rw [norm_div, norm_fibLehmerEta_eq, norm_fibLehmerZeta_eq]
    field_simp [show (1 + Real.sqrt 5 : ℝ) ≠ 0 by linarith]
  have hr_pos : 0 < r := by
    rw [hr_val]
    exact div_pos (by linarith) (by linarith)
  have hφr : φ * r = 1 - r := by
    rw [hφ_val, hr_val]
    have hden : (1 + Real.sqrt 5 : ℝ) ≠ 0 := by linarith
    field_simp [hden]
    nlinarith [hs5_sq]
  have hsub_div : k.divisors ⊆ Finset.Icc 1 k := fun d hd ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)⟩
  have hle_icc : ∑ d ∈ k.divisors, |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖| ≤
      ∑ d ∈ Finset.Icc 1 k, φ * r ^ d := by
    calc ∑ d ∈ k.divisors, |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖|
        ≤ ∑ d ∈ Finset.Icc 1 k, |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ ↦ abs_nonneg _
      _ ≤ ∑ d ∈ Finset.Icc 1 k, φ * r ^ d :=
          Finset.sum_le_sum fun d hd ↦
            abs_log_norm_one_sub_fibLehmer_pow_le (Finset.mem_Icc.mp hd).1
  have hbij : ∑ d ∈ Finset.Icc 1 k, φ * r ^ d =
      ∑ j ∈ Finset.range k, (r ^ j - r ^ (j + 1)) := by
    refine Finset.sum_bij (fun d _ ↦ d - 1) ?_ ?_ ?_ ?_
    · intro d hd
      have := Finset.mem_Icc.mp hd
      rw [Finset.mem_range]
      omega
    · intro d₁ hd₁ d₂ hd₂ heq
      have := Finset.mem_Icc.mp hd₁
      have := Finset.mem_Icc.mp hd₂
      omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hidx : d - 1 + 1 = d := by omega
      nth_rw 1 [← hidx]
      rw [pow_succ' r (d - 1), ← mul_assoc, hφr]
      ring
  have htel : ∑ j ∈ Finset.range k, (r ^ j - r ^ (j + 1)) = 1 - r ^ k := by
    simpa using Finset.sum_range_sub' (fun j ↦ r ^ j) k
  have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
  linarith

/-- Lower bound on the complex cyclotomic Fibonacci number $\phi_k(\zeta, \eta)$ for every integer
$k \ge 1$: $\varphi(k) \log \|\zeta\| - 1 < \log \|\phi_k(\zeta, \eta)\|$. -/
theorem lt_log_norm_lehmerCyclotomicComplex_fibLehmer {k : ℕ} (hk : 1 ≤ k) :
    (k.totient : ℝ) * Real.log ‖fibLehmerZeta‖ - 1 <
      Real.log ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta k‖ := by
  have habs := IsLehmerPair.abs_log_norm_lehmerCyclotomicComplex_sub_le
    (ζ := fibLehmerZeta) (η := fibLehmerEta) 1 (-1) hk
  have hsum := sum_divisors_abs_log_norm_fibLehmer_lt_one hk
  have hneg := neg_le_abs
    (Real.log ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta k‖ -
      (k.totient : ℝ) * Real.log ‖fibLehmerZeta‖)
  linarith

end TailBounds

end Real

namespace Nat

section CarmichaelFibonacciAndLucas

private lemma lehmerRank_fib_two_three_five :
    lehmerRank 1 (-1) 2 = 3 ∧ lehmerRank 1 (-1) 3 = 4 ∧ lehmerRank 1 (-1) 5 = 5 := by
  have hr2 : lehmerRank 1 (-1) 2 = 3 :=
    (IsLehmerPair.lehmerRank_two_and_four_of_not_two_dvd_c1
      (c₁ := 1) (c₂ := -1) fibLehmerZeta fibLehmerEta (by decide) (by decide)).1
  have hr3_ge : 3 ≤ lehmerRank 1 (-1) 3 :=
    three_le_lehmerRank_of_prime 1 (by decide) (by decide)
  have hr3_ne3 : lehmerRank 1 (-1) 3 ≠ 3 := by
    intro h3
    have hdvd := dvd_lehmerSeqInt_lehmerRank 1 (m := 3) (c₂ := -1) (by decide) (by decide)
    rw [h3, lehmerSeqInt_one_neg_one] at hdvd
    exact absurd hdvd (by decide)
  have hr3_le4 : lehmerRank 1 (-1) 3 ≤ 4 :=
    lehmerRank_le_of_dvd (by decide) (by decide) (by decide)
      (by rw [lehmerSeqInt_one_neg_one]; decide)
  have hr5 : lehmerRank 1 (-1) 5 = 5 :=
    IsLehmerPair.lehmerRank_eq_self_of_dvd_disc fibLehmerZeta fibLehmerEta
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨hr2, by omega, hr5⟩

private lemma prime_dvd_fib_iff_lehmerRank_dvd {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ∣ Nat.fib k ↔ lehmerRank 1 (-1) p ∣ k := by
  rw [← Int.natCast_dvd_natCast, ← lehmerSeqInt_one_neg_one,
    IsLehmerPair.dvd_lehmerSeqInt_iff fibLehmerZeta fibLehmerEta hp.one_lt.le hk]
  exact and_iff_right (Nat.coprime_one_right p)

private lemma lehmerRank_fib_eq_iff {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    lehmerRank 1 (-1) p = n ↔
      (p ∣ Nat.fib n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ Nat.fib k) := by
  constructor
  · intro hr
    refine ⟨(prime_dvd_fib_iff_lehmerRank_dvd hp hn).mpr (hr ▸ dvd_rfl), fun k hk1 hkn hdvd ↦ ?_⟩
    have hrd := (prime_dvd_fib_iff_lehmerRank_dvd hp hk1).mp hdvd
    rw [hr] at hrd
    exact absurd (Nat.le_of_dvd hk1 hrd) (by omega)
  · rintro ⟨hdvd, hmin⟩
    have hcop : Nat.Coprime p (-1 : ℤ).natAbs := Nat.coprime_one_right p
    have hr_pos : 1 ≤ lehmerRank 1 (-1) p := lehmerRank_pos 1 hp.one_lt.le hcop
    have hr_dvd_n : lehmerRank 1 (-1) p ∣ n := (prime_dvd_fib_iff_lehmerRank_dvd hp hn).mp hdvd
    have hr_le : lehmerRank 1 (-1) p ≤ n := Nat.le_of_dvd hn hr_dvd_n
    by_contra hne
    have hr_fib : p ∣ Nat.fib (lehmerRank 1 (-1) p) := by
      rw [← Int.natCast_dvd_natCast, ← lehmerSeqInt_one_neg_one]
      exact dvd_lehmerSeqInt_lehmerRank 1 hp.one_lt.le hcop
    exact hmin (lehmerRank 1 (-1) p) hr_pos (by omega) hr_fib

private lemma isLucasPrimitiveDivisor_fib_iff_prime {n p : ℕ} (hn : 1 ≤ n) :
    IsLucasPrimitiveDivisor 1 (-1) n p ↔
      p.Prime ∧ p ≠ 5 ∧ lehmerRank 1 (-1) p = n := by
  rw [isLucasPrimitiveDivisor_iff]
  constructor
  · rintro ⟨hp, hdvd, hndisc, hmin⟩
    have hne5 : p ≠ 5 := fun h5 ↦ hndisc (by subst h5; decide)
    have hfib_n : p ∣ Nat.fib n :=
      Int.natCast_dvd_natCast.mp (by rwa [lucasSeqInt_one_neg_one] at hdvd)
    have hfib_min : ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ Nat.fib k := fun k hk1 hkn hfk ↦
      hmin k hk1 hkn (by rw [lucasSeqInt_one_neg_one]; exact Int.natCast_dvd_natCast.mpr hfk)
    exact ⟨hp, hne5, (lehmerRank_fib_eq_iff hn hp).mpr ⟨hfib_n, hfib_min⟩⟩
  · rintro ⟨hp, hne5, hr⟩
    obtain ⟨hfib_n, hfib_min⟩ := (lehmerRank_fib_eq_iff hn hp).mp hr
    have hndisc : ¬ (p : ℤ) ∣ (1 ^ 2 - 4 * (-1) : ℤ) := by
      intro hd5
      have hp5 : p ∣ 5 := Int.natCast_dvd_natCast.mp (by simpa using hd5)
      exact hne5 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp5).resolve_left hp.ne_one)
    refine ⟨hp, ?_, hndisc, fun k hk1 hkn hlk ↦ ?_⟩
    · rw [lucasSeqInt_one_neg_one]
      exact Int.natCast_dvd_natCast.mpr hfib_n
    · rw [lucasSeqInt_one_neg_one] at hlk
      exact hfib_min k hk1 hkn (Int.natCast_dvd_natCast.mp hlk)

private lemma five_lt_of_lehmerRank_fib_ge_six {p : ℕ} (hp : p.Prime)
    (hr : 6 ≤ lehmerRank 1 (-1) p) : 5 < p := by
  obtain ⟨hr2, hr3, hr5⟩ := lehmerRank_fib_two_three_five
  by_contra! hle5
  have hp2 := hp.two_le
  interval_cases p
  · omega
  · omega
  · exact absurd hp (by decide)
  · omega

private lemma prime_dvd_fib_forall_lt_of_Icc {n p : ℕ}
    (h : p.Prime ∧ p ∣ Nat.fib n ∧ ∀ k ∈ Finset.Icc 1 (n - 1), ¬ p ∣ Nat.fib k) :
    p.Prime ∧ p ∣ Nat.fib n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ Nat.fib k :=
  ⟨h.1, h.2.1, fun k hk1 hkn ↦ h.2.2 k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)⟩

private lemma norm_fibLehmerZeta_eq' : ‖fibLehmerZeta‖ = (1 + Real.sqrt 5) / 2 := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [fibLehmerZeta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

private lemma forty_eight_div_hundred_lt_log_norm_fibLehmerZeta :
    (48 / 100 : ℝ) < Real.log ‖fibLehmerZeta‖ := by
  have hs5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hφ_gt : (1618 / 1000 : ℝ) < ‖fibLehmerZeta‖ := by
    rw [norm_fibLehmerZeta_eq']
    linarith
  have hexp12 : Real.exp 12 < ‖fibLehmerZeta‖ ^ 25 := by
    have he1 := Real.exp_one_lt_d9
    have he_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hpow_e : Real.exp 12 = Real.exp 1 ^ 12 := by
      simpa using Real.exp_natCast_mul 12 1
    calc Real.exp 12 = Real.exp 1 ^ 12 := hpow_e
      _ < (2.7182818286 : ℝ) ^ 12 := pow_lt_pow_left₀ he1 he_pos (by decide)
      _ < (1618 / 1000 : ℝ) ^ 25 := by norm_num
      _ < ‖fibLehmerZeta‖ ^ 25 := pow_lt_pow_left₀ hφ_gt (by norm_num) (by decide)
  have hlog := Real.log_lt_log (Real.exp_pos 12) hexp12
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog
  linarith

private lemma totient_ge_twelve_13_35 :
    ∀ n ∈ Finset.Icc 13 35,
      n ∈ ({14, 15, 16, 18, 20, 22, 24, 30} : Finset ℕ) ∨ 12 ≤ n.totient := by
  decide

private lemma totient_ge_twelve_36_58 :
    ∀ n ∈ Finset.Icc 36 58, 12 ≤ n.totient := by
  decide

private lemma eight_hundred_mul_le_totient {n : ℕ} (hn1 : 1 ≤ n) (hn449 : n ≤ 449) :
    800 * n ≤ 4235 * n.totient := by
  set A := n.primeFactors.filter (· < 11)
  set B := n.primeFactors.filter (fun p ↦ ¬ p < 11)
  have hprod_p : (∏ p ∈ A, p) * (∏ p ∈ B, p) = ∏ p ∈ n.primeFactors, p :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hprod_pm1 : (∏ p ∈ A, (p - 1)) * (∏ p ∈ B, (p - 1)) =
      ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hA_sub : A ⊆ {2, 3, 5, 7} := by
    intro p hp
    obtain ⟨hp_pf, hplt⟩ := Finset.mem_filter.mp hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp2 := hp_pr.two_le
    interval_cases p
    · simp
    · simp
    · exact absurd hp_pr (by decide)
    · simp
    · exact absurd hp_pr (by decide)
    · simp
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
  have hA_pow : ∀ S ∈ ({2, 3, 5, 7} : Finset ℕ).powerset,
      8 * ∏ p ∈ S, p ≤ 35 * ∏ p ∈ S, (p - 1) := by decide
  have hA_bound : 8 * ∏ p ∈ A, p ≤ 35 * ∏ p ∈ A, (p - 1) :=
    hA_pow A (Finset.mem_powerset.mpr hA_sub)
  have hB_ge11 : ∀ p ∈ B, 11 ≤ p := fun p hp ↦ by
    have := (Finset.mem_filter.mp hp).2; omega
  have hB_dvd : (∏ p ∈ B, p) ∣ n :=
    dvd_trans ⟨∏ p ∈ A, p, by rw [← hprod_p, mul_comm]⟩ (Nat.prod_primeFactors_dvd n)
  have hB_card_le2 : B.card ≤ 2 := by
    have hpow_le : 11 ^ B.card ≤ ∏ p ∈ B, p := by
      simpa using Finset.prod_le_prod fun p hp ↦ hB_ge11 p hp
    have hprod_le : ∏ p ∈ B, p ≤ n := Nat.le_of_dvd hn1 hB_dvd
    by_contra! hgt2
    have h1331 : 11 ^ 3 ≤ 11 ^ B.card := Nat.pow_le_pow_right (by decide) hgt2
    omega
  have hB_step : 10 ^ B.card * ∏ p ∈ B, p ≤ 11 ^ B.card * ∏ p ∈ B, (p - 1) := by
    have h1 : ∏ p ∈ B, (10 * p) ≤ ∏ p ∈ B, (11 * (p - 1)) :=
      Finset.prod_le_prod fun p hp ↦ by have := hB_ge11 p hp; omega
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
      at h1
    exact h1
  have hB_bound : 100 * ∏ p ∈ B, p ≤ 121 * ∏ p ∈ B, (p - 1) := by
    interval_cases B.card
    · simp only [pow_zero, one_mul] at hB_step; omega
    · simp only [pow_one] at hB_step; omega
    · simpa using hB_step
  have hcomb : 800 * ∏ p ∈ n.primeFactors, p ≤ 4235 * ∏ p ∈ n.primeFactors, (p - 1) := by
    have hm := Nat.mul_le_mul hA_bound hB_bound
    have hl : 8 * (∏ p ∈ A, p) * (100 * ∏ p ∈ B, p) = 800 * ∏ p ∈ n.primeFactors, p := by
      rw [← hprod_p]; ring
    have hr : 35 * (∏ p ∈ A, (p - 1)) * (121 * ∏ p ∈ B, (p - 1)) =
        4235 * ∏ p ∈ n.primeFactors, (p - 1) := by
      rw [← hprod_pm1]; ring
    omega
  have htot_eq : n.totient * ∏ p ∈ n.primeFactors, p =
      n * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul n, mul_right_comm,
      Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)]
  have hpm1_pos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp ↦ by
      have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hkey : 800 * n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      4235 * n.totient * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc 800 * n * ∏ p ∈ n.primeFactors, (p - 1)
        = 800 * (n * ∏ p ∈ n.primeFactors, (p - 1)) := by ring
      _ = 800 * (n.totient * ∏ p ∈ n.primeFactors, p) := by rw [← htot_eq]
      _ = n.totient * (800 * ∏ p ∈ n.primeFactors, p) := by ring
      _ ≤ n.totient * (4235 * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hcomb
      _ = 4235 * n.totient * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hkey hpm1_pos

private lemma log_lt_totient_bound_of_thirteen_le {n : ℕ} (hn : 13 ≤ n)
    (hne : n ∉ ({14, 15, 16, 18, 20, 24, 30} : Finset ℕ)) :
    Real.log (n : ℝ) < (48 / 100 : ℝ) * (n.totient : ℝ) - 1 := by
  by_cases hn22 : n = 22
  · subst hn22
    have htot22 : ((22 : ℕ).totient : ℝ) = 10 := by
      exact_mod_cast (show (22 : ℕ).totient = 10 by decide)
    have hlog22 : Real.log 22 ≤ 3 * Real.log 3 := by
      calc Real.log 22 ≤ Real.log (3 ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 3 * Real.log 3 := by rw [Real.log_pow]; norm_num
    rw [htot22]
    linarith [Real.log_three_lt_d9]
  · have hne22 : n ∉ ({14, 15, 16, 18, 20, 22, 24, 30} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hne ⊢
      tauto
    have hlog450 : Real.log 450 < 6.15 := by
      have hfac : (450 : ℝ) = 2 * 3 ^ 2 * 5 ^ 2 := by norm_num
      rw [hfac, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
    by_cases hn84 : n ≤ 84
    · have htot12 : 12 ≤ n.totient := by
        by_cases hn35 : n ≤ 35
        · exact (totient_ge_twelve_13_35 n (Finset.mem_Icc.mpr ⟨hn, hn35⟩)).resolve_left hne22
        · by_cases hn58 : n ≤ 58
          · exact totient_ge_twelve_36_58 n (Finset.mem_Icc.mpr ⟨by omega, hn58⟩)
          · have := eight_hundred_mul_le_totient (by omega) (by omega : n ≤ 449)
            omega
      have htot12_r : (12 : ℝ) ≤ (n.totient : ℝ) := by exact_mod_cast htot12
      have hlog90 : Real.log 90 < 4.51 := by
        have hfac90 : (90 : ℝ) = 2 * 3 ^ 2 * 5 := by norm_num
        rw [hfac90, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
      have hlog_le : Real.log (n : ℝ) ≤ Real.log 90 :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ 90 by omega))
      linarith
    · by_cases hn449 : n ≤ 449
      · have h800 := eight_hundred_mul_le_totient (by omega) hn449
        have htot16 : (16 : ℝ) ≤ (n.totient : ℝ) := by
          exact_mod_cast (show 16 ≤ n.totient by omega)
        have hlog_le : Real.log (n : ℝ) ≤ Real.log 450 :=
          Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ 450 by omega))
        linarith
      · have hn450 : 450 ≤ n := by omega
        set u : ℝ := Real.sqrt ((n : ℝ) / 2)
        have hu_le_tot : u ≤ (n.totient : ℝ) := Real.sqrt_div_two_le_totient (by omega)
        have hu15 : 15 ≤ u := by
          have h225 : (225 : ℝ) ≤ (n : ℝ) / 2 := by
            have : (450 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn450
            linarith
          calc (15 : ℝ) = Real.sqrt (15 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ = Real.sqrt 225 := by norm_num
            _ ≤ u := Real.sqrt_le_sqrt h225
        have hu_pos : 0 < u := by linarith
        have hn_eq : (n : ℝ) = 450 * (u / 15) ^ 2 := by
          have hsq : u ^ 2 = (n : ℝ) / 2 := Real.sq_sqrt (by positivity)
          linarith
        have hlog_n : Real.log (n : ℝ) = Real.log 450 + 2 * Real.log (u / 15) := by
          rw [hn_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          ring
        have hlog_u : Real.log (u / 15) ≤ u / 15 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        linarith

/-- Carmichael's primitive divisor theorem for Fibonacci numbers (part 1): for every integer
$n \ge 13$, there exists a prime $p$ that is a Lucas primitive prime divisor of $F_n$, satisfies
$p > 5$, and has Lehmer rank of appearance $\varrho(1, -1; p) = n$. -/
theorem exists_isLucasPrimitiveDivisor_fib_of_thirteen_le {n : ℕ} (hn : 13 ≤ n) :
    ∃ p : ℕ, IsLucasPrimitiveDivisor 1 (-1) n p ∧ 5 < p ∧ lehmerRank 1 (-1) p = n := by
  suffices hex : ∃ p : ℕ, p.Prime ∧ lehmerRank 1 (-1) p = n by
    obtain ⟨p, hp, hr⟩ := hex
    have hp5 : 5 < p := five_lt_of_lehmerRank_fib_ge_six hp (by omega)
    exact ⟨p, (isLucasPrimitiveDivisor_fib_iff_prime (by omega)).mpr ⟨hp, by omega, hr⟩, hp5, hr⟩
  by_cases hmem : n ∈ ({14, 15, 16, 18, 20, 24, 30} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨hp, h1, h2⟩ := prime_dvd_fib_forall_lt_of_Icc (n := 14) (p := 29) (by decide)
      exact ⟨29, hp, (lehmerRank_fib_eq_iff (by decide) hp).mpr ⟨h1, h2⟩⟩
    · obtain ⟨hp, h1, h2⟩ := prime_dvd_fib_forall_lt_of_Icc (n := 15) (p := 61) (by decide)
      exact ⟨61, hp, (lehmerRank_fib_eq_iff (by decide) hp).mpr ⟨h1, h2⟩⟩
    · obtain ⟨hp, h1, h2⟩ := prime_dvd_fib_forall_lt_of_Icc (n := 16) (p := 47) (by decide)
      exact ⟨47, hp, (lehmerRank_fib_eq_iff (by decide) hp).mpr ⟨h1, h2⟩⟩
    · obtain ⟨hp, h1, h2⟩ := prime_dvd_fib_forall_lt_of_Icc (n := 18) (p := 19) (by decide)
      exact ⟨19, hp, (lehmerRank_fib_eq_iff (by decide) hp).mpr ⟨h1, h2⟩⟩
    · obtain ⟨hp, h1, h2⟩ := prime_dvd_fib_forall_lt_of_Icc (n := 20) (p := 41) (by decide)
      exact ⟨41, hp, (lehmerRank_fib_eq_iff (by decide) hp).mpr ⟨h1, h2⟩⟩
    · obtain ⟨hp, h1, h2⟩ := prime_dvd_fib_forall_lt_of_Icc (n := 24) (p := 23) (by decide)
      exact ⟨23, hp, (lehmerRank_fib_eq_iff (by decide) hp).mpr ⟨h1, h2⟩⟩
    · obtain ⟨hp, h1, h2⟩ := prime_dvd_fib_forall_lt_of_Icc (n := 30) (p := 31) (by decide)
      exact ⟨31, hp, (lehmerRank_fib_eq_iff (by decide) hp).mpr ⟨h1, h2⟩⟩
  · have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hlog_lt : Real.log (n : ℝ) <
        Real.log ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta n‖ := by
      calc Real.log (n : ℝ)
          < (48 / 100 : ℝ) * (n.totient : ℝ) - 1 :=
            log_lt_totient_bound_of_thirteen_le hn hmem
        _ < (n.totient : ℝ) * Real.log ‖fibLehmerZeta‖ - 1 := by
            have := mul_lt_mul_of_pos_left forty_eight_div_hundred_lt_log_norm_fibLehmerZeta
              htot_pos
            linarith
        _ < Real.log ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta n‖ :=
            Real.lt_log_norm_lehmerCyclotomicComplex_fibLehmer (by omega)
    have hnorm_eq : ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta n‖ =
        ((lehmerCyclotomicInt 1 (-1) n).natAbs : ℝ) := by
      rw [← IsLehmerPair.cast_lehmerCyclotomicInt fibLehmerZeta fibLehmerEta 1 (-1) (by omega),
        Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    rw [hnorm_eq] at hlog_lt
    have hphi_pos : 0 < (lehmerCyclotomicInt 1 (-1) n).natAbs :=
      Int.natAbs_pos.mpr (IsLehmerPair.lehmerCyclotomicInt_ne_zero fibLehmerZeta fibLehmerEta n)
    have hn_lt_phi : n < (lehmerCyclotomicInt 1 (-1) n).natAbs := by
      by_contra! hle
      have hle_real : ((lehmerCyclotomicInt 1 (-1) n).natAbs : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hle
      exact absurd (Real.log_le_log (by positivity) hle_real) (not_le_of_gt hlog_lt)
    have hmul :=
      IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart
        fibLehmerZeta fibLehmerEta (c₁ := 1) (c₂ := -1) n
    have hlam_le : lehmerExtrinsicFactor 1 (-1) n ≤ n :=
      IsLehmerPair.lehmerExtrinsicFactor_le fibLehmerZeta fibLehmerEta hn
    have hpi_ne1 : lehmerIntrinsicPart 1 (-1) n ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hmul
      omega
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hpi_ne1
    have hpi_ne0 : lehmerIntrinsicPart 1 (-1) n ≠ 0 :=
      Nat.ne_of_gt (lehmerIntrinsicPart_pos 1 (-1) n)
    have hfac_pos : 1 ≤ (lehmerIntrinsicPart 1 (-1) n).factorization p :=
      (hp.dvd_iff_one_le_factorization hpi_ne0).mp hp_dvd
    rw [IsLehmerPair.factorization_lehmerIntrinsicPart fibLehmerZeta fibLehmerEta (by omega) hp]
      at hfac_pos
    refine ⟨p, hp, ?_⟩
    by_contra hr_ne
    simp [hr_ne] at hfac_pos

private lemma not_exists_prime_dvd_fib_small {n : ℕ} (hn : n ∈ ({1, 2, 6, 12} : Set ℕ)) :
    ¬ ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ Nat.fib k := by
  rintro ⟨p, hp, hdvd, hmin⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact hp.not_dvd_one hdvd
  · exact hp.not_dvd_one hdvd
  · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hdvd)
    have rfl_p : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
    exact hmin 3 (by decide) (by decide) (by subst rfl_p; decide)
  · rcases hp.dvd_mul.mp (show p ∣ 2 ^ 4 * 3 ^ 2 from hdvd) with hp2_pow | hp3_pow
    · have hp2 : p = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2_pow)).resolve_left hp.ne_one
      exact hmin 3 (by decide) (by decide) (by subst hp2; decide)
    · have hp3 : p = 3 :=
        ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow hp3_pow)).resolve_left hp.ne_one
      exact hmin 4 (by decide) (by decide) (by subst hp3; decide)

/-- Carmichael's primitive divisor theorem for Fibonacci numbers (part 2a): for every integer
$n \ge 1$, $F_n$ admits a Lucas primitive prime divisor ($p \ne 5$) if and only if
$n \notin \{1, 2, 5, 6, 12\}$. -/
theorem exists_isLucasPrimitiveDivisor_fib_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ p : ℕ, IsLucasPrimitiveDivisor 1 (-1) n p) ↔ n ∉ ({1, 2, 5, 6, 12} : Set ℕ) := by
  constructor
  · rintro ⟨p, hprim⟩ hmem
    obtain ⟨hp, hne5, hr⟩ := (isLucasPrimitiveDivisor_fib_iff_prime hn).mp hprim
    obtain ⟨hdvd, hmin⟩ := (lehmerRank_fib_eq_iff hn hp).mp hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact not_exists_prime_dvd_fib_small (by simp) ⟨p, hp, hdvd, hmin⟩
    · exact not_exists_prime_dvd_fib_small (by simp) ⟨p, hp, hdvd, hmin⟩
    · exact hne5 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd).resolve_left hp.ne_one)
    · exact not_exists_prime_dvd_fib_small (by simp) ⟨p, hp, hdvd, hmin⟩
    · exact not_exists_prime_dvd_fib_small (by simp) ⟨p, hp, hdvd, hmin⟩
  · intro hnotmem
    by_cases hn13 : 13 ≤ n
    · obtain ⟨p, hprim, _, _⟩ := exists_isLucasPrimitiveDivisor_fib_of_thirteen_le hn13
      exact ⟨p, hprim⟩
    · have hex : ∃ p : ℕ, p ≠ 5 ∧ p.Prime ∧ p ∣ Nat.fib n ∧
          ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ Nat.fib k := by
        interval_cases n
        · exfalso; exact hnotmem (by simp)
        · exfalso; exact hnotmem (by simp)
        · exact ⟨2, by decide, prime_dvd_fib_forall_lt_of_Icc (by decide)⟩
        · exact ⟨3, by decide, prime_dvd_fib_forall_lt_of_Icc (by decide)⟩
        · exfalso; exact hnotmem (by simp)
        · exfalso; exact hnotmem (by simp)
        · exact ⟨13, by decide, prime_dvd_fib_forall_lt_of_Icc (by decide)⟩
        · exact ⟨7, by decide, prime_dvd_fib_forall_lt_of_Icc (by decide)⟩
        · exact ⟨17, by decide, prime_dvd_fib_forall_lt_of_Icc (by decide)⟩
        · exact ⟨11, by decide, prime_dvd_fib_forall_lt_of_Icc (by decide)⟩
        · exact ⟨89, by decide, prime_dvd_fib_forall_lt_of_Icc (by decide)⟩
        · exfalso; exact hnotmem (by simp)
      obtain ⟨p, hne5, hp, hdvd, hmin⟩ := hex
      exact ⟨p, (isLucasPrimitiveDivisor_fib_iff_prime hn).mpr
        ⟨hp, hne5, (lehmerRank_fib_eq_iff hn hp).mpr ⟨hdvd, hmin⟩⟩⟩

/-- Carmichael's primitive divisor theorem for Fibonacci numbers (part 2b): for every integer
$n \ge 1$, $F_n$ admits a prime divisor $p \mid F_n$ with $p \nmid F_k$ for all $1 \le k < n$ if
and only if $n \notin \{1, 2, 6, 12\}$. -/
theorem exists_prime_dvd_fib_forall_lt_not_dvd_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ Nat.fib k) ↔
      n ∉ ({1, 2, 6, 12} : Set ℕ) := by
  constructor
  · exact fun hex hmem ↦ not_exists_prime_dvd_fib_small hmem hex
  · intro hnotmem
    by_cases hn5 : n = 5
    · subst hn5
      exact ⟨5, prime_dvd_fib_forall_lt_of_Icc (by decide)⟩
    · have hnot5 : n ∉ ({1, 2, 5, 6, 12} : Set ℕ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnotmem ⊢
        tauto
      obtain ⟨p, hprim⟩ := (exists_isLucasPrimitiveDivisor_fib_iff hn).mpr hnot5
      obtain ⟨hp, _, hr⟩ := (isLucasPrimitiveDivisor_fib_iff_prime hn).mp hprim
      obtain ⟨hdvd, hmin⟩ := (lehmerRank_fib_eq_iff hn hp).mp hr
      exact ⟨p, hp, hdvd, hmin⟩

/-- Carmichael's primitive divisor theorem for companion Lucas numbers (part 3a): for every integer
$n \ge 7$, there exists an odd prime $p > 5$ with Lehmer rank $\varrho(1, -1; p) = 2 n$ such that
$p \mid L_n$ (`Nat.lucas n`) and $p \nmid L_k$ for all $0 \le k < n$. -/
theorem exists_odd_prime_dvd_lucas_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 5 < p ∧ lehmerRank 1 (-1) p = 2 * n ∧
      p ∣ Nat.lucas n ∧ ∀ k < n, ¬ p ∣ Nat.lucas k := by
  obtain ⟨p, hprim, hp5, hr⟩ :=
    exists_isLucasPrimitiveDivisor_fib_of_thirteen_le (n := 2 * n) (by omega)
  obtain ⟨hp, _, _⟩ := (isLucasPrimitiveDivisor_fib_iff_prime (by omega)).mp hprim
  obtain ⟨hdvd_2n, hmin_2n⟩ := (lehmerRank_fib_eq_iff (by omega) hp).mp hr
  have hdvd_prod : p ∣ Nat.fib n * Nat.lucas n := by
    rwa [← Nat.fib_two_mul_eq_fib_mul_lucas]
  have hndvd_un : ¬ p ∣ Nat.fib n := hmin_2n n (by omega) (by omega)
  have hdvd_vn : p ∣ Nat.lucas n := (hp.dvd_mul.mp hdvd_prod).resolve_left hndvd_un
  refine ⟨p, hp, hp5, hr, hdvd_vn, fun k hkn hdvd_vk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.lucas_zero] at hdvd_vk
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd zero_lt_two hdvd_vk
    omega
  · have hdvd_2k : p ∣ Nat.fib (2 * k) := by
      rw [Nat.fib_two_mul_eq_fib_mul_lucas]
      exact dvd_mul_of_dvd_right hdvd_vk _
    exact hmin_2n (2 * k) (by omega) (by omega) hdvd_2k

private lemma odd_prime_dvd_lucas_forall_lt_of_Icc {n p : ℕ}
    (h : p.Prime ∧ p ≠ 2 ∧ (p : ℤ) ∣ lehmerCompanionInt 1 (-1) n ∧
      ∀ k ∈ Finset.Icc 1 (n - 1), ¬ (p : ℤ) ∣ lehmerCompanionInt 1 (-1) k) :
    p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.lucas n ∧
      ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ Nat.lucas k := by
  refine ⟨h.1, h.2.1, ?_, fun k hk1 hkn hdk ↦ ?_⟩
  · exact Int.natCast_dvd_natCast.mp (by simpa [lehmerCompanionInt_one_neg_one] using h.2.2.1)
  · exact h.2.2.2 k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
      (by simpa [lehmerCompanionInt_one_neg_one] using Int.natCast_dvd_natCast.mpr hdk)

/-- Carmichael's primitive divisor theorem for companion Lucas numbers (part 3b): for every integer
$n \ge 1$, $L_n$ (`Nat.lucas n`) admits an odd prime divisor $p \mid L_n$ with $p \nmid L_k$ for
all $1 \le k < n$ if and only if $n \notin \{1, 3, 6\}$. -/
theorem exists_odd_prime_dvd_lucas_forall_lt_not_dvd_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.lucas n ∧
      ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ Nat.lucas k) ↔
      n ∉ ({1, 3, 6} : Set ℕ) := by
  constructor
  · rintro ⟨p, hp, hp_odd, hdvd, hmin⟩ hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [Nat.lucas_one] at hdvd
      exact hp.not_dvd_one hdvd
    · have h4 : Nat.lucas 3 = 4 := by
        norm_num [Nat.lucas_add_two, Nat.lucas_two, Nat.lucas_one]
      rw [h4] at hdvd
      have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hdvd)
      exact hp_odd (((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one)
    · have h18 : Nat.lucas 6 = 18 := by
        norm_num [Nat.lucas_add_two, Nat.lucas_two, Nat.lucas_one]
      rw [h18] at hdvd
      rcases hp.dvd_mul.mp (show p ∣ 2 * 3 ^ 2 from hdvd) with hp2 | hp3_pow
      · exact hp_odd (((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one)
      · have hp3 : p = 3 :=
          ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow hp3_pow)).resolve_left hp.ne_one
        exact hmin 2 (by decide) (by decide) (by subst hp3; rw [Nat.lucas_two])
  · intro hnotmem
    by_cases hn7 : 7 ≤ n
    · obtain ⟨p, hp, hp5, _, hdvd, hmin⟩ := exists_odd_prime_dvd_lucas_of_seven_le hn7
      exact ⟨p, hp, by omega, hdvd, fun k _ hkn ↦ hmin k hkn⟩
    · interval_cases n
      · exfalso; exact hnotmem (by simp)
      · exact ⟨3, odd_prime_dvd_lucas_forall_lt_of_Icc (by decide)⟩
      · exfalso; exact hnotmem (by simp)
      · exact ⟨7, odd_prime_dvd_lucas_forall_lt_of_Icc (by decide)⟩
      · exact ⟨11, odd_prime_dvd_lucas_forall_lt_of_Icc (by decide)⟩
      · exfalso; exact hnotmem (by simp)

end CarmichaelFibonacciAndLucas

end Nat
