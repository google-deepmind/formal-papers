module

public import PaperLib.NumberTheory.ArithmeticFunction.Quasiperfect.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasiperfect Numbers: Elementary Prime-Factor Lower Bounds

This module establishes the elementary prime-factor-count lower bounds for quasiperfect numbers
($\sigma_1(n) = 2 n + 1$), building on Cattaneo's odd-square theorem, proper-divisor deficiency,
the abundancy corridor $2 < I(n) < H(n)$, and the exclusion $105 \nmid n$ from
`PaperLib.NumberTheory.ArithmeticFunction.Quasiperfect.Basic`:
* monotonic Euler-product ceiling tools for ordered prime factors via `Finset.orderEmbOfFin`,
  `Nat.nth Nat.Prime`, and `Nat.nat_div_pred_le`;
* the unconditional lower bound $4 \le \omega(n)$ for every quasiperfect number $n$;
* the Abbott–Aull–Brown–Suryanarayana theorem (1973, Theorem 3): if $n$ is quasiperfect and
  $3 \nmid n$, then $8 \le \omega(n)$ (proved via the preliminary bound $7 \le \omega(n)$ and exact
  support pinpointing $P(n) = \{5, 7, 11, 13, 17, 19, q_7\}$ with $q_7 \in \{23, 29, 31, 37\}$);
* the Hagis–Cohen theorem (1982, Theorem 1): if $n$ is quasiperfect and $\gcd(15, n) = 1$
  (equivalently, $3 \nmid n$ and $5 \nmid n$), then $15 \le \omega(n)$, together with the structural
  divisibility dichotomy for $\omega(n) \le 7$ and $\omega(n) \le 14$.

## Main results

- Monotonic Euler-product ceiling tools: `PaperLib.Nat.nth_prime_sub_add_le_orderEmbOfFin`,
  `PaperLib.Nat.nth_prime_add_le_orderEmbOfFin`,
  `PaperLib.Nat.abundancyEulerProd_le_prod_of_le`,
  `PaperLib.Nat.abundancyEulerProd_le_prod_nth_prime`,
  `PaperLib.Nat.abundancyEulerProd_le_prod_nth_prime_of_card_le`.
- Unconditional $\omega(n) \ge 4$: `PaperLib.Nat.IsQuasiperfect.four_le_card_primeFactors`,
  `PaperLib.Nat.not_isQuasiperfect_of_card_primeFactors_le_three`,
  `PaperLib.Nat.IsQuasiperfect.four_le_cardDistinctFactors`.
- Case $3 \nmid n$ (Abbott–Aull–Brown–Suryanarayana 1973):
  `PaperLib.Nat.IsQuasiperfect.seven_le_card_primeFactors_of_not_three_dvd`,
  `PaperLib.Nat.IsQuasiperfect.primeFactors_eq_of_not_three_dvd_of_card_eq_seven`,
  `PaperLib.Nat.IsQuasiperfect.eight_le_card_primeFactors_of_not_three_dvd`.
- Case $\gcd(15, n) = 1$ (Hagis–Cohen 1982) and dichotomy:
  `PaperLib.Nat.IsQuasiperfect.fifteen_le_card_primeFactors_of_coprime_fifteen`,
  `PaperLib.Nat.IsQuasiperfect.fifteen_le_card_primeFactors_of_not_three_dvd_of_not_five_dvd`,
  `PaperLib.Nat.IsQuasiperfect.three_dvd_of_card_primeFactors_le_seven`,
  `PaperLib.Nat.IsQuasiperfect.three_dvd_or_five_dvd_of_card_primeFactors_le_fourteen`.

## References

- H. L. Abbott, C. E. Aull, E. Brown, and D. Suryanarayana, *Quasiperfect numbers*, Acta Arith.
  22 (1973), 439–447, `doi:10.4064/aa-22-4-439-447`.
- P. Hagis and G. L. Cohen, *Some results concerning quasiperfect numbers*, J. Austral. Math. Soc.
  Ser. A 33 (1982), 275–286, `doi:10.1017/s1446788700018401`.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004,
  `doi:10.1007/978-0-387-26677-0`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
* Akira Toyohara, Ye Tao, Siqiong Yao, *Every quasiperfect number has at least eight distinct
  prime factors*, arXiv:2608.02066 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat PaperLib Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.omega

section EulerProductCeilingTools

/-- If the `j`-th ordered prime factor of `n` is at least `Nat.nth Nat.Prime s`, then every
subsequent ordered prime factor at index `i ≥ j` is at least
`Nat.nth Nat.Prime (i.1 - j.1 + s)`. -/
theorem nth_prime_sub_add_le_orderEmbOfFin {n k s : ℕ} (hk : n.primeFactors.card = k)
    {j : Fin k} (hj : Nat.nth Nat.Prime s ≤ n.primeFactors.orderEmbOfFin hk j)
    {i : Fin k} (hji : j ≤ i) :
    Nat.nth Nat.Prime (i.val - j.val + s) ≤ n.primeFactors.orderEmbOfFin hk i := by
  set emb := n.primeFactors.orderEmbOfFin hk
  have hd : ∀ d : ℕ, (hd : j.val + d < k) → Nat.nth Nat.Prime (d + s) ≤ emb ⟨j.val + d, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hj
    | succ m ih =>
      intro hd
      have hm_lt : j.val + m < k := by omega
      have hprev := ih hm_lt
      have hlt : emb ⟨j.val + m, hm_lt⟩ < emb ⟨j.val + (m + 1), hd⟩ :=
        emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hp_emb : (emb ⟨j.val + (m + 1), hd⟩).Prime :=
        prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors hk ⟨j.val + (m + 1), hd⟩)
      have hnth_eq := Nat.nth_count hp_emb
      have hlt_nth : Nat.nth Nat.Prime (m + s) <
          Nat.nth Nat.Prime (Nat.count Nat.Prime (emb ⟨j.val + (m + 1), hd⟩)) :=
        hnth_eq.symm ▸ hprev.trans_lt hlt
      have hidx : (m + 1) + s ≤ Nat.count Nat.Prime (emb ⟨j.val + (m + 1), hd⟩) := by
        have := (Nat.nth_strictMono infinite_setOfPred_prime).lt_iff_lt.mp hlt_nth
        omega
      exact hnth_eq ▸ (Nat.nth_strictMono infinite_setOfPred_prime).monotone hidx
  have hk_lt : j.val + (i.val - j.val) < k := (Nat.add_sub_of_le hji).symm ▸ i.isLt
  have hi_eq : (⟨j.val + (i.val - j.val), hk_lt⟩ : Fin k) = i := Fin.ext (Nat.add_sub_of_le hji)
  simpa [hi_eq] using hd (i.val - j.val) hk_lt

/-- If every prime factor `p ∈ n.primeFactors` satisfies `Nat.nth Nat.Prime s ≤ p`, then for all
`i : Fin k` (where `n.primeFactors.card = k`),
`Nat.nth Nat.Prime (i.1 + s) ≤ n.primeFactors.orderEmbOfFin hk i`. -/
theorem nth_prime_add_le_orderEmbOfFin {n k s : ℕ} (hk : n.primeFactors.card = k)
    (hs : ∀ p ∈ n.primeFactors, Nat.nth Nat.Prime s ≤ p) (i : Fin k) :
    Nat.nth Nat.Prime (i.val + s) ≤ n.primeFactors.orderEmbOfFin hk i :=
  nth_prime_sub_add_le_orderEmbOfFin hk
    (hs _ (Finset.orderEmbOfFin_mem n.primeFactors hk ⟨0, Nat.lt_of_le_of_lt
        (Nat.zero_le _) i.isLt⟩))
    (Fin.le_def.mpr (Nat.zero_le i.val))

/-- Monotonic Euler-product ceiling along ordered prime factors: if `n.primeFactors.card = k` and
`g : Fin k → ℕ` satisfies `2 ≤ g i` and `g i ≤ n.primeFactors.orderEmbOfFin hk i` for all
`i : Fin k`, then `n.abundancyEulerProd ≤ ∏ i : Fin k, (g i : ℝ) / ((g i : ℝ) - 1)`. -/
theorem abundancyEulerProd_le_prod_of_le {n k : ℕ} (hk : n.primeFactors.card = k)
    {g : Fin k → ℕ} (hg : ∀ i : Fin k, 2 ≤ g i ∧ g i ≤ n.primeFactors.orderEmbOfFin hk i) :
    n.abundancyEulerProd ≤ ∏ i : Fin k, (g i : ℝ) / ((g i : ℝ) - 1) := by
  let emb := n.primeFactors.orderEmbOfFin hk
  have hmap : Finset.univ.map emb.toEmbedding = n.primeFactors := by
    ext x
    simp [emb]
  rw [abundancyEulerProd_def, ← hmap, Finset.prod_map]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have hi2 : (2 : ℝ) ≤ ((emb.toEmbedding i : ℕ) : ℝ) :=
      Nat.ofNat_le_cast.mpr ((hg i).1.trans (hg i).2)
    exact div_nonneg (by linarith) (by linarith)
  · exact nat_div_pred_le (hg i).1 (hg i).2

/-- Specialization of `PaperLib.Nat.abundancyEulerProd_le_prod_of_le` when every prime factor of
`n` is at least `Nat.nth Nat.Prime s`. -/
theorem abundancyEulerProd_le_prod_nth_prime {n k s : ℕ} (hk : n.primeFactors.card = k)
    (hs : ∀ p ∈ n.primeFactors, Nat.nth Nat.Prime s ≤ p) :
    n.abundancyEulerProd ≤
      ∏ i : Fin k,
        (Nat.nth Nat.Prime (i.val + s) : ℝ) / ((Nat.nth Nat.Prime (i.val + s) : ℝ) - 1) :=
  abundancyEulerProd_le_prod_of_le hk fun i ↦
    ⟨(Nat.nth_mem_of_infinite infinite_setOfPred_prime _).two_le,
      nth_prime_add_le_orderEmbOfFin hk hs i⟩

/-- Extended monotonic Euler-product ceiling over `Finset.range m` whenever
`n.primeFactors.card ≤ m` and every prime factor of `n` is at least `Nat.nth Nat.Prime s`. -/
theorem abundancyEulerProd_le_prod_nth_prime_of_card_le {n s m : ℕ}
    (hm : n.primeFactors.card ≤ m)
    (hs : ∀ p ∈ n.primeFactors, Nat.nth Nat.Prime s ≤ p) :
    n.abundancyEulerProd ≤
      ∏ j ∈ Finset.range m,
        (Nat.nth Nat.Prime (j + s) : ℝ) / ((Nat.nth Nat.Prime (j + s) : ℝ) - 1) := by
  refine (abundancyEulerProd_le_prod_nth_prime rfl hs).trans ?_
  rw [Fin.prod_univ_eq_prod_range
    (fun j ↦ (Nat.nth Nat.Prime (j + s) : ℝ) / ((Nat.nth Nat.Prime (j + s) : ℝ) - 1))
    n.primeFactors.card]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hm) (fun j _ ↦ ?_)
    (fun j _ _ ↦ ?_)
  · exact zero_le_one.trans
      (one_lt_prime_div_pred (Nat.nth_mem_of_infinite infinite_setOfPred_prime _)).le
  · exact (one_lt_prime_div_pred (Nat.nth_mem_of_infinite infinite_setOfPred_prime _)).le

end EulerProductCeilingTools

section PrivateHelpers

private lemma nth_prime_eq_of_count {k p : ℕ} (hp : p.Prime) (hc : p.count Nat.Prime = k) :
    Nat.nth Nat.Prime k = p :=
  hc ▸ Nat.nth_count hp

private lemma np5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np10 : Nat.nth Nat.Prime 10 = 31 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np11 : Nat.nth Nat.Prime 11 = 37 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np12 : Nat.nth Nat.Prime 12 = 41 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np13 : Nat.nth Nat.Prime 13 = 43 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np14 : Nat.nth Nat.Prime 14 = 47 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np15 : Nat.nth Nat.Prime 15 = 53 := nth_prime_eq_of_count (by decide) (by decide)

private lemma np16 : Nat.nth Nat.Prime 16 = 59 := nth_prime_eq_of_count (by decide) (by decide)

private lemma abundancyEulerProd_lt_two_of_prod_rat_lt {n k : ℕ}
    (hk : n.primeFactors.card = k) {g : Fin k → ℕ}
    (hg : ∀ i : Fin k, 2 ≤ g i ∧ g i ≤ n.primeFactors.orderEmbOfFin hk i)
    (hprod : (∏ i : Fin k, (g i : ℚ) / ((g i : ℚ) - 1)) < 2) :
    n.abundancyEulerProd < 2 := by
  have hreal : (∏ i : Fin k, (g i : ℝ) / ((g i : ℝ) - 1)) < 2 := by
    have hcast : ((∏ i : Fin k, (g i : ℚ) / ((g i : ℚ) - 1) : ℚ) : ℝ) < ((2 : ℚ) : ℝ) := by
      exact_mod_cast hprod
    simpa only [Rat.cast_prod, Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, Rat.cast_one,
      Rat.cast_ofNat] using hcast
  exact (abundancyEulerProd_le_prod_of_le hk hg).trans_lt hreal

private lemma false_of_nth_shift_prod_lt_two {n k : ℕ} (hq : IsQuasiperfect n)
    (hk : n.primeFactors.card = k) (j : Fin k) (s t : ℕ)
    (hprev : ∀ i : Fin k, i < j →
      n.primeFactors.orderEmbOfFin hk i = Nat.nth Nat.Prime (i.val + s))
    (hj_le : Nat.nth Nat.Prime t ≤ n.primeFactors.orderEmbOfFin hk j)
    (hprod : (∏ i : Fin k,
      ((if i.val < j.val then Nat.nth Nat.Prime (i.val + s)
        else Nat.nth Nat.Prime (t + (i.val - j.val)) : ℕ) : ℚ) /
      (((if i.val < j.val then Nat.nth Nat.Prime (i.val + s)
        else Nat.nth Nat.Prime (t + (i.val - j.val)) : ℕ) : ℚ) - 1)) < 2) :
    False := by
  let g : Fin k → ℕ := fun i ↦
    if i.val < j.val then Nat.nth Nat.Prime (i.val + s) else Nat.nth Nat.Prime (t + (i.val - j.val))
  have hg : ∀ i : Fin k, 2 ≤ g i ∧ g i ≤ n.primeFactors.orderEmbOfFin hk i := by
    intro i
    by_cases hij : i.val < j.val
    · simp only [g, hij, ↓reduceIte]
      exact ⟨(Nat.nth_mem_of_infinite infinite_setOfPred_prime _).two_le,
        (hprev i hij).ge⟩
    · have hji : j ≤ i := Fin.le_def.mpr (not_lt.mp hij)
      simp only [g, hij, ↓reduceIte]
      refine ⟨(Nat.nth_mem_of_infinite infinite_setOfPred_prime _).two_le, ?_⟩
      rw [add_comm t (i.val - j.val)]
      exact nth_prime_sub_add_le_orderEmbOfFin hk hj_le hji
  exact (abundancyEulerProd_lt_two_of_prod_rat_lt hk hg hprod).not_gt hq.two_lt_abundancyEulerProd

private lemma orderEmbOfFin_eq_nth_of_shift_prod_lt {n k : ℕ} (hq : IsQuasiperfect n)
    (hk : n.primeFactors.card = k) (j : Fin k) (s c : ℕ)
    (hprev : ∀ i : Fin k, i < j →
      n.primeFactors.orderEmbOfFin hk i = Nat.nth Nat.Prime (i.val + s))
    (hle : Nat.nth Nat.Prime c ≤ n.primeFactors.orderEmbOfFin hk j)
    (hprod : (∏ i : Fin k,
      ((if i.val < j.val then Nat.nth Nat.Prime (i.val + s)
        else Nat.nth Nat.Prime ((c + 1) + (i.val - j.val)) : ℕ) : ℚ) /
      (((if i.val < j.val then Nat.nth Nat.Prime (i.val + s)
        else Nat.nth Nat.Prime ((c + 1) + (i.val - j.val)) : ℕ) : ℚ) - 1)) < 2) :
    n.primeFactors.orderEmbOfFin hk j = Nat.nth Nat.Prime c := by
  have hlt : n.primeFactors.orderEmbOfFin hk j < Nat.nth Nat.Prime (c + 1) := by
    by_contra! hge
    exact false_of_nth_shift_prod_lt_two hq hk j s (c + 1) hprev hge hprod
  have hp : (n.primeFactors.orderEmbOfFin hk j).Prime :=
    prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors hk j)
  have hcnt_le : c ≤ (n.primeFactors.orderEmbOfFin hk j).count Nat.Prime := by
    rw [← Nat.nth_count hp] at hle
    exact (Nat.nth_strictMono infinite_setOfPred_prime).le_iff_le.mp hle
  have hcnt_lt : (n.primeFactors.orderEmbOfFin hk j).count Nat.Prime < c + 1 := by
    rw [← Nat.nth_count hp] at hlt
    exact (Nat.nth_strictMono infinite_setOfPred_prime).lt_iff_lt.mp hlt
  have hcnt : (n.primeFactors.orderEmbOfFin hk j).count Nat.Prime = c := by omega
  rw [← hcnt, Nat.nth_count hp]

private lemma nth_prime_succ_le_of_lt {p c : ℕ} (hp : p.Prime) (hlt : Nat.nth Nat.Prime c < p) :
    Nat.nth Nat.Prime (c + 1) ≤ p := by
  rw [← Nat.nth_count hp] at hlt
  have hlt_cnt := (Nat.nth_strictMono infinite_setOfPred_prime).lt_iff_lt.mp hlt
  exact Nat.nth_count hp ▸ (Nat.nth_strictMono infinite_setOfPred_prime).monotone (by omega)

private lemma two_le_factorization_of_mem_primeFactors {n p : ℕ} (hq : IsQuasiperfect n)
    (hp : p ∈ n.primeFactors) : 2 ≤ n.factorization p := by
  have hpos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hp))
  have heven := hq.even_factorization p
  omega

private lemma factorization_ne_of_dvd_sigma {n p q k : ℕ} (hq : IsQuasiperfect n)
    (hp : p ∈ n.primeFactors) (hm : q ∈ n.primeFactors) (hdvd : q ∣ σ 1 (p ^ k)) :
    n.factorization p ≠ k := by
  rintro rfl
  exact hq.prime_not_dvd_sigma_one_pow hp hm hdvd

private lemma prime_pow_abundancyIndex_lt_div_pred {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).abundancyIndex < (p : ℚ) / ((p : ℚ) - 1) := by
  rw [hp.abundancyIndex_pow_eq_sub_div a]
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := Nat.ofNat_le_cast.mpr hp.two_le
  have hpa_pos : (0 : ℚ) < (p : ℚ) ^ a := pow_pos (by linarith) a
  rw [div_lt_div_iff₀ (mul_pos hpa_pos (by linarith)) (by linarith),
    show (p : ℚ) ^ (a + 1) = (p : ℚ) * (p : ℚ) ^ a by ring]
  nlinarith

private lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma sigma_one_prime_pow_four {p : ℕ} (hp : p.Prime) :
    σ 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero]
  ring

private lemma false_of_dvd_abundancyIndex_ge {n d : ℕ} (hq : IsQuasiperfect n)
    (hd : d ∣ n) (hd_gt : 10000 < d) (hab : (20001 / 10000 : ℚ) ≤ d.abundancyIndex) :
    False := by
  have h2 : (2 : ℚ) ≤ d.abundancyIndex := by linarith
  have h_eq : d = n := hq.eq_of_dvd_of_two_le_abundancyIndex hd h2
  have hn_eq := hq.abundancyIndex_eq
  rw [← h_eq] at hn_eq
  have hd_q : (10000 : ℚ) < (d : ℚ) := by exact_mod_cast hd_gt
  have hlt : 1 / (d : ℚ) < 1 / 10000 := one_div_lt_one_div_of_lt (by norm_num) hd_q
  linarith

private lemma odd_prime_ge_five_of_not_three_dvd {n p : ℕ} (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hp : p ∈ n.primeFactors) : 5 ≤ p := by
  have h3le := (odd_and_three_le_of_odd_of_mem_primeFactors ho hp).2
  have hne3 : p ≠ 3 := fun heq ↦ h3 (heq ▸ dvd_of_mem_primeFactors hp)
  have hp_odd := (odd_and_three_le_of_odd_of_mem_primeFactors ho hp).1
  obtain ⟨k, rfl⟩ := hp_odd
  omega

private lemma orderEmbOfFin_prime {n k : ℕ} (hk : n.primeFactors.card = k) (i : Fin k) :
    (n.primeFactors.orderEmbOfFin hk i).Prime :=
  prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors hk i)

private lemma orderEmbOfFin_mem_primeFactors {n k : ℕ} (hk : n.primeFactors.card = k) (i : Fin k) :
    n.primeFactors.orderEmbOfFin hk i ∈ n.primeFactors :=
  Finset.orderEmbOfFin_mem n.primeFactors hk i

private lemma false_of_card_le_prod_range_lt_two {n s m : ℕ} (hq : IsQuasiperfect n)
    (hm : n.primeFactors.card ≤ m) (hs : ∀ p ∈ n.primeFactors, Nat.nth Nat.Prime s ≤ p)
    (hprod : (∏ j ∈ Finset.range m,
      (Nat.nth Nat.Prime (j + s) : ℚ) / ((Nat.nth Nat.Prime (j + s) : ℚ) - 1)) < 2) :
    False := by
  have hle := abundancyEulerProd_le_prod_nth_prime_of_card_le hm hs
  have hreal : (∏ j ∈ Finset.range m,
      (Nat.nth Nat.Prime (j + s) : ℝ) / ((Nat.nth Nat.Prime (j + s) : ℝ) - 1)) < 2 := by
    have hcast : ((∏ j ∈ Finset.range m,
        (Nat.nth Nat.Prime (j + s) : ℚ) / ((Nat.nth Nat.Prime (j + s) : ℚ) - 1) : ℚ) : ℝ) <
        ((2 : ℚ) : ℝ) := by
      exact_mod_cast hprod
    simpa only [Rat.cast_prod, Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, Rat.cast_one,
      Rat.cast_ofNat] using hcast
  exact (hle.trans_lt hreal).not_gt hq.two_lt_abundancyEulerProd

end PrivateHelpers

section FourPrimeFactors

private lemma three_pow_mul_five_sq_mul_prime_sq_false {n a q : ℕ} (hq : IsQuasiperfect n)
    (hq_pr : q.Prime) (hq_gt5 : 5 < q) (ha : a ≤ n.factorization 3)
    (h5 : 2 ≤ n.factorization 5) (hq2 : 2 ≤ n.factorization q)
    (hd_gt : 10000 < 3 ^ a * (5 ^ 2 * q ^ 2))
    (hab : (20001 / 10000 : ℚ) ≤
      (3 ^ a).abundancyIndex * ((5 ^ 2).abundancyIndex * (q ^ 2).abundancyIndex)) :
    False := by
  have hc5q : (5 ^ 2 : ℕ).Coprime (q ^ 2) :=
    ((prime_five.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := (prime_dvd_prime_iff_eq prime_five hq_pr).mp hd; omega).pow 2 2)
  have hc35 : (3 : ℕ).Coprime 5 := by decide
  have hc3q : (3 : ℕ).Coprime q := prime_three.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := (prime_dvd_prime_iff_eq prime_three hq_pr).mp hd; omega
  have hc3 : (3 ^ a).Coprime (5 ^ 2 * q ^ 2) :=
    ((hc35.pow_right 2).mul_right (hc3q.pow_right 2)).pow_left a
  have h3d : 3 ^ a ∣ n := (prime_three.pow_dvd_iff_le_factorization hq.ne_zero).mpr ha
  have h5d : 5 ^ 2 ∣ n := (prime_five.pow_dvd_iff_le_factorization hq.ne_zero).mpr h5
  have hqd : q ^ 2 ∣ n := (hq_pr.pow_dvd_iff_le_factorization hq.ne_zero).mpr hq2
  have hd_dvd := hc3.mul_dvd_of_dvd_of_dvd h3d (hc5q.mul_dvd_of_dvd_of_dvd h5d hqd)
  have hd_ab : (3 ^ a * (5 ^ 2 * q ^ 2)).abundancyIndex =
      (3 ^ a).abundancyIndex * ((5 ^ 2).abundancyIndex * (q ^ 2).abundancyIndex) := by
    rw [hc3.abundancyIndex_mul, hc5q.abundancyIndex_mul]
  exact false_of_dvd_abundancyIndex_ge hq hd_dvd hd_gt (hd_ab ▸ hab)

private lemma three_subcase_eleven {n : ℕ} (hq : IsQuasiperfect n)
    (hpf : n.primeFactors = ({3, 5, 11} : Finset ℕ)) : False := by
  have h3m : 3 ∈ n.primeFactors := by simp [hpf]
  have h5m : 5 ∈ n.primeFactors := by simp [hpf]
  have h11m : 11 ∈ n.primeFactors := by simp [hpf]
  have h2_5 := two_le_factorization_of_mem_primeFactors hq h5m
  have h2_11 := two_le_factorization_of_mem_primeFactors hq h11m
  have hne2 : n.factorization 3 ≠ 2 := by
    intro hf2
    have hI : n.abundancyIndex =
        (3 ^ 2).abundancyIndex *
          ((5 ^ n.factorization 5).abundancyIndex * (11 ^ n.factorization 11).abundancyIndex) := by
      rw [abundancyIndex_eq_prod_primeFactors hq.ne_zero, hpf,
        Finset.prod_insert (by decide : 3 ∉ ({5, 11} : Finset ℕ)),
        Finset.prod_pair (by decide), hf2]
    have h3_eq : (3 ^ 2).abundancyIndex = 13 / 9 := by
      rw [prime_three.abundancyIndex_pow_eq_sub_div 2]; norm_num
    have h5_lt : (5 ^ n.factorization 5).abundancyIndex < 5 / 4 :=
      (prime_pow_abundancyIndex_lt_div_pred prime_five (n.factorization 5)).trans_le (by norm_num)
    have h11_lt : (11 ^ n.factorization 11).abundancyIndex < 11 / 10 :=
      (prime_pow_abundancyIndex_lt_div_pred prime_eleven (n.factorization 11)).trans_le
        (by norm_num)
    have hmul : (5 ^ n.factorization 5).abundancyIndex *
        (11 ^ n.factorization 11).abundancyIndex < (5 / 4 : ℚ) * (11 / 10) :=
      (mul_lt_mul_of_pos_left h11_lt
        (abundancyIndex_pos (pow_pos prime_five.pos (n.factorization 5)))).trans
        (mul_lt_mul_of_pos_right h5_lt (by norm_num))
    have h2lt : (2 : ℚ) < n.abundancyIndex := hq.two_lt_abundancyIndex
    rw [hI, h3_eq] at h2lt
    linarith
  have hne4 : n.factorization 3 ≠ 4 := by
    refine factorization_ne_of_dvd_sigma hq h3m h11m ?_
    rw [sigma_one_prime_pow_four prime_three]
    decide
  have h2_3 := two_le_factorization_of_mem_primeFactors hq h3m
  have heven3 := hq.even_factorization 3
  have hab : (20001 / 10000 : ℚ) ≤
      (3 ^ 6).abundancyIndex * ((5 ^ 2).abundancyIndex * (11 ^ 2).abundancyIndex) := by
    rw [prime_three.abundancyIndex_pow_eq_sub_div 6, prime_five.abundancyIndex_pow_eq_sub_div 2,
      prime_eleven.abundancyIndex_pow_eq_sub_div 2]
    norm_num
  exact three_pow_mul_five_sq_mul_prime_sq_false hq prime_eleven (by decide) (by omega) h2_5 h2_11
    (by norm_num) hab

private lemma three_subcase_thirteen {n : ℕ} (hq : IsQuasiperfect n)
    (hpf : n.primeFactors = ({3, 5, 13} : Finset ℕ)) : False := by
  have h3m : 3 ∈ n.primeFactors := by simp [hpf]
  have h2_3 := two_le_factorization_of_mem_primeFactors hq h3m
  have h2_5 := two_le_factorization_of_mem_primeFactors hq (p := 5) (by simp [hpf])
  have h2_13 := two_le_factorization_of_mem_primeFactors hq (p := 13) (by simp [hpf])
  have hne2 : n.factorization 3 ≠ 2 := by
    refine factorization_ne_of_dvd_sigma hq h3m (p := 3) (q := 13) (by simp [hpf]) ?_
    rw [sigma_one_prime_sq prime_three]
    decide
  have heven3 := hq.even_factorization 3
  have h13_pr : Nat.Prime 13 := by decide
  have hab : (20001 / 10000 : ℚ) ≤
      (3 ^ 4).abundancyIndex * ((5 ^ 2).abundancyIndex * (13 ^ 2).abundancyIndex) := by
    rw [prime_three.abundancyIndex_pow_eq_sub_div 4, prime_five.abundancyIndex_pow_eq_sub_div 2,
      h13_pr.abundancyIndex_pow_eq_sub_div 2]
    norm_num
  exact three_pow_mul_five_sq_mul_prime_sq_false hq h13_pr (by decide) (by omega) h2_5 h2_13
    (by norm_num) hab

/-- Every quasiperfect number has at least four distinct prime factors. -/
theorem IsQuasiperfect.four_le_card_primeFactors {n : ℕ} (hq : IsQuasiperfect n) :
    4 ≤ n.primeFactors.card := by
  by_contra! hlt
  have h3 := hq.three_le_card_primeFactors
  have hk : n.primeFactors.card = 3 := by omega
  set emb := n.primeFactors.orderEmbOfFin hk
  have hp1 := orderEmbOfFin_prime hk 1
  have hp2 := orderEmbOfFin_prime hk 2
  have h3_0 : Nat.nth Nat.Prime 1 ≤ emb 0 := Nat.nth_prime_one_eq_three.symm ▸
    (odd_and_three_le_of_odd_of_mem_primeFactors hq.odd (orderEmbOfFin_mem_primeFactors hk 0)).2
  have h01 : emb 0 < emb 1 := emb.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : emb 1 < emb 2 := emb.strictMono (by decide : (1 : Fin 3) < 2)
  have h0 : emb 0 = Nat.nth Nat.Prime 1 := by
    refine orderEmbOfFin_eq_nth_of_shift_prod_lt hq hk 0 1 1
      (fun i hi ↦ absurd hi (by fin_cases i <;> decide)) h3_0 ?_
    rw [Fin.prod_univ_three]
    simp [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
    norm_num
  have h0_eq : emb 0 = 3 := h0.trans Nat.nth_prime_one_eq_three
  have h5_1 : Nat.nth Nat.Prime 2 ≤ emb 1 := nth_prime_succ_le_of_lt hp1 (h0 ▸ h01)
  have h1 : emb 1 = Nat.nth Nat.Prime 2 := by
    refine orderEmbOfFin_eq_nth_of_shift_prod_lt hq hk 1 1 2 (fun i hi ↦ by
      fin_cases i
      · exact h0
      all_goals exact absurd hi (by decide)) h5_1 ?_
    rw [Fin.prod_univ_three]
    simp [Nat.nth_prime_one_eq_three, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
    norm_num
  have h1_eq : emb 1 = 5 := h1.trans Nat.nth_prime_two_eq_five
  have h7_2 : 7 ≤ emb 2 := Nat.nth_prime_three_eq_seven ▸ nth_prime_succ_le_of_lt hp2 (h1 ▸ h12)
  have hne7 : emb 2 ≠ 7 := by
    intro h7
    have hd3 : 3 ∣ n := h0_eq ▸ dvd_of_mem_primeFactors (orderEmbOfFin_mem_primeFactors hk 0)
    have hd5 : 5 ∣ n := h1_eq ▸ dvd_of_mem_primeFactors (orderEmbOfFin_mem_primeFactors hk 1)
    have hd7 : 7 ∣ n := h7 ▸ dvd_of_mem_primeFactors (orderEmbOfFin_mem_primeFactors hk 2)
    have h105 : 105 ∣ n := by
      have hc1 : (3 : ℕ).Coprime (5 * 7) := by decide
      have hc2 : (5 : ℕ).Coprime 7 := by decide
      rw [show (105 : ℕ) = 3 * (5 * 7) by norm_num]
      exact hc1.mul_dvd_of_dvd_of_dvd hd3 (hc2.mul_dvd_of_dvd_of_dvd hd5 hd7)
    exact hq.not_one_hundred_five_dvd h105
  have h11_2 : 11 ≤ emb 2 := by
    rw [← Nat.nth_prime_four_eq_eleven]
    exact nth_prime_succ_le_of_lt hp2
      (Nat.nth_prime_three_eq_seven.symm ▸ lt_of_le_of_ne h7_2 hne7.symm)
  have hlt17 : emb 2 < 17 := by
    by_contra! hge17
    refine false_of_nth_shift_prod_lt_two hq hk 2 1 6 (fun i hi ↦ by
      fin_cases i
      · exact h0
      · exact h1
      · exact absurd hi (by decide)) (np6.symm ▸ hge17) ?_
    rw [Fin.prod_univ_three]
    simp [Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, np6]
    norm_num
  have hpf : n.primeFactors = ({3, 5, emb 2} : Finset ℕ) := by
    have hmap : Finset.univ.map emb.toEmbedding = n.primeFactors := by
      ext x; simp [emb]
    rw [← hmap]
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [h0_eq, h1_eq]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, h0_eq⟩
      · exact ⟨1, h1_eq⟩
      · exact ⟨2, rfl⟩
  have hq2_cases : emb 2 = 11 ∨ emb 2 = 13 := by
    set q := emb 2
    interval_cases q <;> first | exact absurd hp2 (by decide) | exact Or.inl rfl | exact Or.inr rfl
  rcases hq2_cases with h11 | h13
  · exact three_subcase_eleven hq (h11 ▸ hpf)
  · exact three_subcase_thirteen hq (h13 ▸ hpf)

/-- No natural number with at most three distinct prime factors is quasiperfect. -/
theorem not_isQuasiperfect_of_card_primeFactors_le_three {n : ℕ}
    (h : n.primeFactors.card ≤ 3) : ¬ IsQuasiperfect n :=
  fun hq ↦ by have := hq.four_le_card_primeFactors; omega

/-- Every quasiperfect number satisfies $4 \le \omega(n)$. -/
theorem IsQuasiperfect.four_le_cardDistinctFactors {n : ℕ} (hq : IsQuasiperfect n) :
    4 ≤ ω n := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact hq.four_le_card_primeFactors

end FourPrimeFactors

section NotThreeDvd

private lemma prod_six_primes_from_five_lt_two :
    (∏ j ∈ Finset.range 6,
      (Nat.nth Nat.Prime (j + 2) : ℚ) / ((Nat.nth Nat.Prime (j + 2) : ℚ) - 1)) < 2 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
    np5, np6, np7]
  norm_num

/-- Every quasiperfect number not divisible by $3$ has at least seven distinct prime factors. -/
theorem IsQuasiperfect.seven_le_card_primeFactors_of_not_three_dvd {n : ℕ}
    (hq : IsQuasiperfect n) (h3 : ¬ 3 ∣ n) : 7 ≤ n.primeFactors.card := by
  by_contra! hlt
  have hs : ∀ p ∈ n.primeFactors, Nat.nth Nat.Prime 2 ≤ p := fun p hp ↦
    Nat.nth_prime_two_eq_five.symm ▸ odd_prime_ge_five_of_not_three_dvd hq.odd h3 hp
  exact false_of_card_le_prod_range_lt_two hq (by omega) hs prod_six_primes_from_five_lt_two

private lemma abbott_seven_step {n : ℕ} (hq : IsQuasiperfect n)
    (h7 : n.primeFactors.card = 7) (j : Fin 7) (c : ℕ)
    (hprev : ∀ i : Fin 7, i < j →
      n.primeFactors.orderEmbOfFin h7 i = Nat.nth Nat.Prime (i.val + 2))
    (hle : Nat.nth Nat.Prime c ≤ n.primeFactors.orderEmbOfFin h7 j)
    (hprod : (∏ i ∈ Finset.range 7,
      ((if i < j.val then Nat.nth Nat.Prime (i + 2)
        else Nat.nth Nat.Prime ((c + 1) + (i - j.val)) : ℕ) : ℚ) /
      (((if i < j.val then Nat.nth Nat.Prime (i + 2)
        else Nat.nth Nat.Prime ((c + 1) + (i - j.val)) : ℕ) : ℚ) - 1)) < 2) :
    n.primeFactors.orderEmbOfFin h7 j = Nat.nth Nat.Prime c := by
  refine orderEmbOfFin_eq_nth_of_shift_prod_lt hq h7 j 2 c hprev hle ?_
  rwa [Fin.prod_univ_eq_prod_range
    (fun i ↦ ((if i < j.val then Nat.nth Nat.Prime (i + 2)
        else Nat.nth Nat.Prime ((c + 1) + (i - j.val)) : ℕ) : ℚ) /
      (((if i < j.val then Nat.nth Nat.Prime (i + 2)
        else Nat.nth Nat.Prime ((c + 1) + (i - j.val)) : ℕ) : ℚ) - 1)) 7]

/-- If a quasiperfect number `n` with `3 ∣ n` false has exactly seven distinct prime factors,
then `n.primeFactors = {5, 7, 11, 13, 17, 19, q₇}` for some `q₇ ∈ {23, 29, 31, 37}`. -/
theorem IsQuasiperfect.primeFactors_eq_of_not_three_dvd_of_card_eq_seven {n : ℕ}
    (hq : IsQuasiperfect n) (h3 : ¬ 3 ∣ n) (h7 : n.primeFactors.card = 7) :
    ∃ q₇ ∈ ({23, 29, 31, 37} : Finset ℕ), n.primeFactors = {5, 7, 11, 13, 17, 19, q₇} := by
  set emb := n.primeFactors.orderEmbOfFin h7
  have hge5 : Nat.nth Nat.Prime 2 ≤ emb 0 := Nat.nth_prime_two_eq_five.symm ▸
    odd_prime_ge_five_of_not_three_dvd hq.odd h3 (orderEmbOfFin_mem_primeFactors h7 0)
  have h0 : emb 0 = Nat.nth Nat.Prime 2 := by
    refine abbott_seven_step hq h7 0 2 (fun i hi ↦ absurd hi (by fin_cases i <;> decide)) hge5 ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, np5, np6, np7, np8, np9]
  have hge7 : Nat.nth Nat.Prime 3 ≤ emb 1 := nth_prime_succ_le_of_lt
    (orderEmbOfFin_prime h7 1) (h0 ▸ emb.strictMono (by decide : (0 : Fin 7) < 1))
  have h1 : emb 1 = Nat.nth Nat.Prime 3 := by
    refine abbott_seven_step hq h7 1 3 (fun i hi ↦ by
      fin_cases i <;> first | exact h0 | exact absurd hi (by decide)) hge7 ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [Nat.nth_prime_two_eq_five, Nat.nth_prime_four_eq_eleven, np5, np6, np7, np8, np9]
  have hge11 : Nat.nth Nat.Prime 4 ≤ emb 2 := nth_prime_succ_le_of_lt
    (orderEmbOfFin_prime h7 2) (h1 ▸ emb.strictMono (by decide : (1 : Fin 7) < 2))
  have h2 : emb 2 = Nat.nth Nat.Prime 4 := by
    refine abbott_seven_step hq h7 2 4 (fun i hi ↦ by
      fin_cases i <;> first | exact h0 | exact h1 | exact absurd hi (by decide)) hge11 ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, np5, np6, np7, np8, np9]
  have hge13 : Nat.nth Nat.Prime 5 ≤ emb 3 := nth_prime_succ_le_of_lt
    (orderEmbOfFin_prime h7 3) (h2 ▸ emb.strictMono (by decide : (2 : Fin 7) < 3))
  have h3_p : emb 3 = Nat.nth Nat.Prime 5 := by
    refine abbott_seven_step hq h7 3 5 (fun i hi ↦ by
      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact absurd hi (by decide)) hge13 ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven, np6, np7, np8, np9]
  have hge17 : Nat.nth Nat.Prime 6 ≤ emb 4 := nth_prime_succ_le_of_lt
    (orderEmbOfFin_prime h7 4) (h3_p ▸ emb.strictMono (by decide : (3 : Fin 7) < 4))
  have h4 : emb 4 = Nat.nth Nat.Prime 6 := by
    refine abbott_seven_step hq h7 4 6 (fun i hi ↦ by
      fin_cases i <;> first
        | exact h0 | exact h1 | exact h2 | exact h3_p | exact absurd hi (by decide)) hge17 ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven, np5, np7, np8, np9]
  have hge19 : Nat.nth Nat.Prime 7 ≤ emb 5 := nth_prime_succ_le_of_lt
    (orderEmbOfFin_prime h7 5) (h4 ▸ emb.strictMono (by decide : (4 : Fin 7) < 5))
  have h5 : emb 5 = Nat.nth Nat.Prime 7 := by
    refine abbott_seven_step hq h7 5 7 (fun i hi ↦ by
      fin_cases i <;> first
        | exact h0 | exact h1 | exact h2 | exact h3_p | exact h4 | exact absurd hi (by decide))
      hge19 ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven, np5, np6, np8, np9]
  have hge23 : 23 ≤ emb 6 := np8 ▸ nth_prime_succ_le_of_lt
    (orderEmbOfFin_prime h7 6) (h5 ▸ emb.strictMono (by decide : (5 : Fin 7) < 6))
  have hlt41 : emb 6 < 41 := by
    by_contra! hge41
    refine false_of_nth_shift_prod_lt_two hq h7 6 2 12 (fun i hi ↦ by
      fin_cases i <;> first
        | exact h0 | exact h1 | exact h2 | exact h3_p | exact h4 | exact h5
        | exact absurd hi (by decide)) (np12.symm ▸ hge41) ?_
    rw [Fin.prod_univ_eq_prod_range
      (fun i ↦ ((if i < (6 : Fin 7).val then Nat.nth Nat.Prime (i + 2)
          else Nat.nth Nat.Prime (12 + (i - (6 : Fin 7).val)) : ℕ) : ℚ) /
        (((if i < (6 : Fin 7).val then Nat.nth Nat.Prime (i + 2)
          else Nat.nth Nat.Prime (12 + (i - (6 : Fin 7).val)) : ℕ) : ℚ) - 1)) 7]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven, np5, np6, np7, np12]
  have hq6_mem : emb 6 ∈ ({23, 29, 31, 37} : Finset ℕ) := by
    have hp6 := orderEmbOfFin_prime h7 6
    set q := emb 6
    interval_cases q <;> first | exact absurd hp6 (by decide) | decide
  have h0_eq : emb 0 = 5 := h0.trans Nat.nth_prime_two_eq_five
  have h1_eq : emb 1 = 7 := h1.trans Nat.nth_prime_three_eq_seven
  have h2_eq : emb 2 = 11 := h2.trans Nat.nth_prime_four_eq_eleven
  have h3_eq : emb 3 = 13 := h3_p.trans np5
  have h4_eq : emb 4 = 17 := h4.trans np6
  have h5_eq : emb 5 = 19 := h5.trans np7
  refine ⟨emb 6, hq6_mem, ?_⟩
  have hmap : Finset.univ.map emb.toEmbedding = n.primeFactors := by
    ext x; simp [emb]
  rw [← hmap]
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [h0_eq, h1_eq, h2_eq, h3_eq, h4_eq, h5_eq]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, h0_eq⟩
    · exact ⟨1, h1_eq⟩
    · exact ⟨2, h2_eq⟩
    · exact ⟨3, h3_eq⟩
    · exact ⟨4, h4_eq⟩
    · exact ⟨5, h5_eq⟩
    · exact ⟨6, rfl⟩

private lemma tail_five_abundancyIndex_ge :
    (15574337 / 10000000 : ℚ) ≤
      (7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex * (13 ^ 2).abundancyIndex *
        (17 ^ 2).abundancyIndex * (19 ^ 2).abundancyIndex := by
  have h7 : (11665 / 10000 : ℚ) ≤ (7 ^ 4).abundancyIndex := by
    rw [prime_seven.abundancyIndex_pow_eq_sub_div 4]; norm_num
  have h11 : (10999 / 10000 : ℚ) ≤ (11 ^ 6).abundancyIndex := by
    rw [prime_eleven.abundancyIndex_pow_eq_sub_div 6]; norm_num
  have h13 : (10828 / 10000 : ℚ) ≤ (13 ^ 2).abundancyIndex := by
    rw [(by decide : Nat.Prime 13).abundancyIndex_pow_eq_sub_div 2]; norm_num
  have h17 : (10622 / 10000 : ℚ) ≤ (17 ^ 2).abundancyIndex := by
    rw [(by decide : Nat.Prime 17).abundancyIndex_pow_eq_sub_div 2]; norm_num
  have h19 : (10554 / 10000 : ℚ) ≤ (19 ^ 2).abundancyIndex := by
    rw [(by decide : Nat.Prime 19).abundancyIndex_pow_eq_sub_div 2]; norm_num
  have h1 : (11665 / 10000 : ℚ) * (10999 / 10000) ≤
      (7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex :=
    mul_le_mul h7 h11 (by norm_num) (abundancyIndex_nonneg _)
  have h2 : (10828 / 10000 : ℚ) * (10622 / 10000) ≤
      (13 ^ 2).abundancyIndex * (17 ^ 2).abundancyIndex :=
    mul_le_mul h13 h17 (by norm_num) (abundancyIndex_nonneg _)
  have h3 : (11665 / 10000 : ℚ) * (10999 / 10000) * ((10828 / 10000) * (10622 / 10000)) ≤
      ((7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex) *
        ((13 ^ 2).abundancyIndex * (17 ^ 2).abundancyIndex) :=
    mul_le_mul h1 h2 (by norm_num) (mul_nonneg (abundancyIndex_nonneg _) (abundancyIndex_nonneg _))
  have h4 := mul_le_mul h3 h19 (by norm_num)
    (mul_nonneg (mul_nonneg (abundancyIndex_nonneg _) (abundancyIndex_nonneg _))
      (mul_nonneg (abundancyIndex_nonneg _) (abundancyIndex_nonneg _)))
  have h_eq : ((7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex) *
        ((13 ^ 2).abundancyIndex * (17 ^ 2).abundancyIndex) * (19 ^ 2).abundancyIndex =
      (7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex * (13 ^ 2).abundancyIndex *
        (17 ^ 2).abundancyIndex * (19 ^ 2).abundancyIndex := by ring
  rw [h_eq] at h4
  linarith

private lemma abbott_base_false {n q₇ : ℕ} (hq : IsQuasiperfect n)
    (hpf : n.primeFactors = ({5, 7, 11, 13, 17, 19, q₇} : Finset ℕ))
    (hq₇ : q₇ ∈ ({23, 29, 31, 37} : Finset ℕ)) (a5 : ℕ) (ha5 : a5 ≤ n.factorization 5)
    (h7 : 4 ≤ n.factorization 7) (h11 : 6 ≤ n.factorization 11)
    (hbound : (20001 / 10000 : ℚ) ≤
      (5 ^ a5).abundancyIndex * (7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex *
        (13 ^ 2).abundancyIndex * (17 ^ 2).abundancyIndex * (19 ^ 2).abundancyIndex *
        (q₇ ^ 2).abundancyIndex) :
    False := by
  have h2_13 := two_le_factorization_of_mem_primeFactors hq (p := 13) (by simp [hpf])
  have h2_17 := two_le_factorization_of_mem_primeFactors hq (p := 17) (by simp [hpf])
  have h2_19 := two_le_factorization_of_mem_primeFactors hq (p := 19) (by simp [hpf])
  have h2_q7 := two_le_factorization_of_mem_primeFactors hq (p := q₇) (by simp [hpf])
  have hq₇_pr : q₇.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq₇
    rcases hq₇ with rfl | rfl | rfl | rfl <;> decide
  let M : ℕ := 7 ^ 4 * (11 ^ 6 * (13 ^ 2 * (17 ^ 2 * 19 ^ 2)))
  have hM_dvd : M ∣ n := by
    have d7 : 7 ^ 4 ∣ n := (prime_seven.pow_dvd_iff_le_factorization hq.ne_zero).mpr h7
    have d11 : 11 ^ 6 ∣ n := (prime_eleven.pow_dvd_iff_le_factorization hq.ne_zero).mpr h11
    have d13 : 13 ^ 2 ∣ n :=
      ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization hq.ne_zero).mpr h2_13
    have d17 : 17 ^ 2 ∣ n :=
      ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization hq.ne_zero).mpr h2_17
    have d19 : 19 ^ 2 ∣ n :=
      ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization hq.ne_zero).mpr h2_19
    refine (by decide : (7 ^ 4 : ℕ).Coprime _).mul_dvd_of_dvd_of_dvd d7
      ((by decide : (11 ^ 6 : ℕ).Coprime _).mul_dvd_of_dvd_of_dvd d11
        ((by decide : (13 ^ 2 : ℕ).Coprime _).mul_dvd_of_dvd_of_dvd d13
          ((by decide : (17 ^ 2 : ℕ).Coprime _).mul_dvd_of_dvd_of_dvd d17 d19)))
  have hc5M : (5 ^ a5).Coprime M := (by decide : (5 : ℕ).Coprime M).pow_left a5
  have hd5M : 5 ^ a5 * M ∣ n :=
    hc5M.mul_dvd_of_dvd_of_dvd ((prime_five.pow_dvd_iff_le_factorization hq.ne_zero).mpr ha5) hM_dvd
  have hq_cop : (5 : ℕ).Coprime q₇ ∧ M.Coprime q₇ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq₇
    rcases hq₇ with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hcop : (5 ^ a5 * M).Coprime (q₇ ^ 2) :=
    (hq_cop.1.pow a5 2).mul_left (hq_cop.2.pow_right 2)
  have hd_dvd : 5 ^ a5 * M * q₇ ^ 2 ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd hd5M ((hq₇_pr.pow_dvd_iff_le_factorization hq.ne_zero).mpr h2_q7)
  have hd_gt : 10000 < 5 ^ a5 * M * q₇ ^ 2 := by
    calc 10000 < M := by dsimp [M]; norm_num
      _ ≤ 5 ^ a5 * M := Nat.le_mul_of_pos_left M (pow_pos (by decide) a5)
      _ ≤ 5 ^ a5 * M * q₇ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hq₇_pr.pos 2)
  have hM_ab : (7 ^ 4 * (11 ^ 6 * (13 ^ 2 * (17 ^ 2 * 19 ^ 2)))).abundancyIndex =
      (7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex * (13 ^ 2).abundancyIndex *
        (17 ^ 2).abundancyIndex * (19 ^ 2).abundancyIndex := by
    rw [(by decide : (7 ^ 4 : ℕ).Coprime _).abundancyIndex_mul,
      (by decide : (11 ^ 6 : ℕ).Coprime _).abundancyIndex_mul,
      (by decide : (13 ^ 2 : ℕ).Coprime _).abundancyIndex_mul,
      (by decide : (17 ^ 2 : ℕ).Coprime (19 ^ 2)).abundancyIndex_mul]
    ring
  have hd_ab : (5 ^ a5 * M * q₇ ^ 2).abundancyIndex =
      (5 ^ a5).abundancyIndex * (7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex *
        (13 ^ 2).abundancyIndex * (17 ^ 2).abundancyIndex * (19 ^ 2).abundancyIndex *
        (q₇ ^ 2).abundancyIndex := by
    rw [hcop.abundancyIndex_mul, hc5M.abundancyIndex_mul, show M =
      7 ^ 4 * (11 ^ 6 * (13 ^ 2 * (17 ^ 2 * 19 ^ 2))) from rfl, hM_ab]
    ring
  exact false_of_dvd_abundancyIndex_ge hq hd_dvd hd_gt (hd_ab ▸ hbound)

private lemma abbott_case_37_a5_eq_two {n : ℕ} (hq : IsQuasiperfect n)
    (hpf : n.primeFactors = ({5, 7, 11, 13, 17, 19, 37} : Finset ℕ))
    (ha5 : n.factorization 5 = 2) : False := by
  have hI : n.abundancyIndex =
      (5 ^ 2).abundancyIndex *
        ∏ p ∈ ({7, 11, 13, 17, 19, 37} : Finset ℕ), (p ^ n.factorization p).abundancyIndex := by
    rw [abundancyIndex_eq_prod_primeFactors hq.ne_zero, hpf,
      Finset.prod_insert (by decide : 5 ∉ ({7, 11, 13, 17, 19, 37} : Finset ℕ)), ha5]
  have h5_eq : (5 ^ 2).abundancyIndex = 31 / 25 := by
    rw [prime_five.abundancyIndex_pow_eq_sub_div 2]; norm_num
  have hS_pr : ∀ p ∈ ({7, 11, 13, 17, 19, 37} : Finset ℕ), p.Prime := fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hprod_lt :
      (∏ p ∈ ({7, 11, 13, 17, 19, 37} : Finset ℕ), (p ^ n.factorization p).abundancyIndex) <
        ∏ p ∈ ({7, 11, 13, 17, 19, 37} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun p hp ↦ abundancyIndex_pos (pow_pos (hS_pr p hp).pos _))
      (fun p hp ↦ prime_pow_abundancyIndex_lt_div_pred (hS_pr p hp) _) ⟨7, by decide⟩
  have hprod_eval :
      (∏ p ∈ ({7, 11, 13, 17, 19, 37} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) =
        (7 / 6 : ℚ) * (11 / 10) * (13 / 12) * (17 / 16) * (19 / 18) * (37 / 36) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    norm_num
  have h2lt : (2 : ℚ) < n.abundancyIndex := hq.two_lt_abundancyIndex
  rw [hI, h5_eq] at h2lt
  have hbound : (31 / 25 : ℚ) *
      ∏ p ∈ ({7, 11, 13, 17, 19, 37} : Finset ℕ), (p ^ n.factorization p).abundancyIndex <
      (31 / 25 : ℚ) * ((7 / 6) * (11 / 10) * (13 / 12) * (17 / 16) * (19 / 18) * (37 / 36)) := by
    rw [← hprod_eval]
    exact mul_lt_mul_of_pos_left hprod_lt (by norm_num)
  linarith [hbound, show (31 / 25 : ℚ) *
    ((7 / 6) * (11 / 10) * (13 / 12) * (17 / 16) * (19 / 18) * (37 / 36)) < 2 by norm_num]

private lemma abbott_base_mul_q7_false {n q₇ a5 : ℕ} {c5 cq : ℚ} (hq : IsQuasiperfect n)
    (hpf : n.primeFactors = ({5, 7, 11, 13, 17, 19, q₇} : Finset ℕ))
    (hq₇ : q₇ ∈ ({23, 29, 31, 37} : Finset ℕ)) (ha5 : a5 ≤ n.factorization 5)
    (h7 : 4 ≤ n.factorization 7) (h11 : 6 ≤ n.factorization 11)
    (hc5 : c5 ≤ (5 ^ a5).abundancyIndex) (hcq : cq ≤ (q₇ ^ 2).abundancyIndex)
    (hc5_nn : 0 ≤ c5) (hcq_nn : 0 ≤ cq)
    (hprod : (20001 / 10000 : ℚ) ≤ c5 * (15574337 / 10000000) * cq) :
    False := by
  have h5tail : c5 * (15574337 / 10000000 : ℚ) ≤
      (5 ^ a5).abundancyIndex * ((7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex *
        (13 ^ 2).abundancyIndex * (17 ^ 2).abundancyIndex * (19 ^ 2).abundancyIndex) :=
    mul_le_mul hc5 tail_five_abundancyIndex_ge (by norm_num) (hc5_nn.trans hc5)
  have hfull : c5 * (15574337 / 10000000 : ℚ) * cq ≤
      (5 ^ a5).abundancyIndex * ((7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex *
        (13 ^ 2).abundancyIndex * (17 ^ 2).abundancyIndex * (19 ^ 2).abundancyIndex) *
        (q₇ ^ 2).abundancyIndex :=
    mul_le_mul h5tail hcq hcq_nn
      (mul_nonneg (hc5_nn.trans hc5)
        ((by norm_num : (0 : ℚ) ≤ 15574337 / 10000000).trans tail_five_abundancyIndex_ge))
  have h_eq : (5 ^ a5).abundancyIndex * ((7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex *
        (13 ^ 2).abundancyIndex * (17 ^ 2).abundancyIndex * (19 ^ 2).abundancyIndex) *
        (q₇ ^ 2).abundancyIndex =
      (5 ^ a5).abundancyIndex * (7 ^ 4).abundancyIndex * (11 ^ 6).abundancyIndex *
        (13 ^ 2).abundancyIndex * (17 ^ 2).abundancyIndex * (19 ^ 2).abundancyIndex *
        (q₇ ^ 2).abundancyIndex := by ring
  rw [h_eq] at hfull
  exact abbott_base_false hq hpf hq₇ a5 ha5 h7 h11 (hprod.trans hfull)

/-- **Abbott–Aull–Brown–Suryanarayana (1973), Theorem 3**: every quasiperfect number not divisible
by $3$ has at least eight distinct prime factors. -/
theorem IsQuasiperfect.eight_le_card_primeFactors_of_not_three_dvd {n : ℕ}
    (hq : IsQuasiperfect n) (h3 : ¬ 3 ∣ n) : 8 ≤ n.primeFactors.card := by
  by_contra! hlt
  have h7_ge := hq.seven_le_card_primeFactors_of_not_three_dvd h3
  have h7 : n.primeFactors.card = 7 := by omega
  obtain ⟨q₇, hq₇_mem, hpf⟩ := hq.primeFactors_eq_of_not_three_dvd_of_card_eq_seven h3 h7
  have h5m : 5 ∈ n.primeFactors := by simp [hpf]
  have h7m : 7 ∈ n.primeFactors := by simp [hpf]
  have h11m : 11 ∈ n.primeFactors := by simp [hpf]
  have h19m : 19 ∈ n.primeFactors := by simp [hpf]
  have h2_5 := two_le_factorization_of_mem_primeFactors hq h5m
  have hne_7_2 : n.factorization 7 ≠ 2 := by
    refine factorization_ne_of_dvd_sigma hq h7m h19m ?_
    rw [sigma_one_prime_sq prime_seven]; decide
  have h4_7 : 4 ≤ n.factorization 7 := by
    have h2_7 := two_le_factorization_of_mem_primeFactors hq h7m
    have he7 := hq.even_factorization 7; omega
  have hne_11_2 : n.factorization 11 ≠ 2 := by
    refine factorization_ne_of_dvd_sigma hq h11m h7m ?_
    rw [sigma_one_prime_sq prime_eleven]; decide
  have hne_11_4 : n.factorization 11 ≠ 4 := by
    refine factorization_ne_of_dvd_sigma hq h11m h5m ?_
    rw [sigma_one_prime_pow_four prime_eleven]; decide
  have h6_11 : 6 ≤ n.factorization 11 := by
    have h2_11 := two_le_factorization_of_mem_primeFactors hq h11m
    have he11 := hq.even_factorization 11; omega
  have hne_5_4 : n.factorization 5 ≠ 4 := by
    refine factorization_ne_of_dvd_sigma hq h5m h11m ?_
    rw [sigma_one_prime_pow_four prime_five]; decide
  have h5_sq_ge : (124 / 100 : ℚ) ≤ (5 ^ 2).abundancyIndex := by
    rw [prime_five.abundancyIndex_pow_eq_sub_div 2]; norm_num
  have h5_six_ge : (12499 / 10000 : ℚ) ≤ (5 ^ 6).abundancyIndex := by
    rw [prime_five.abundancyIndex_pow_eq_sub_div 6]; norm_num
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq₇_mem
  rcases hq₇_mem with rfl | rfl | rfl | rfl
  · have h23 : (553 / 529 : ℚ) ≤ (23 ^ 2).abundancyIndex := by
      rw [(by decide : Nat.Prime 23).abundancyIndex_pow_eq_sub_div 2]; norm_num
    exact abbott_base_mul_q7_false hq hpf (by decide) h2_5 h4_7 h6_11 h5_sq_ge h23
      (by norm_num) (by norm_num) (by norm_num)
  · have h29 : (871 / 841 : ℚ) ≤ (29 ^ 2).abundancyIndex := by
      rw [(by decide : Nat.Prime 29).abundancyIndex_pow_eq_sub_div 2]; norm_num
    exact abbott_base_mul_q7_false hq hpf (by decide) h2_5 h4_7 h6_11 h5_sq_ge h29
      (by norm_num) (by norm_num) (by norm_num)
  · have h31m : 31 ∈ n.primeFactors := by simp [hpf]
    have hne_5_2 : n.factorization 5 ≠ 2 := by
      refine factorization_ne_of_dvd_sigma hq h5m h31m ?_
      rw [sigma_one_prime_sq prime_five]; decide
    have h6_5 : 6 ≤ n.factorization 5 := by
      have he5 := hq.even_factorization 5; omega
    have h31 : (993 / 961 : ℚ) ≤ (31 ^ 2).abundancyIndex := by
      rw [(by decide : Nat.Prime 31).abundancyIndex_pow_eq_sub_div 2]; norm_num
    exact abbott_base_mul_q7_false hq hpf (by decide) h6_5 h4_7 h6_11 h5_six_ge h31
      (by norm_num) (by norm_num) (by norm_num)
  · have h6_5 : 6 ≤ n.factorization 5 := by
      by_contra! hlt5
      have he5 := hq.even_factorization 5
      have ha5 : n.factorization 5 = 2 := by omega
      exact abbott_case_37_a5_eq_two hq hpf ha5
    have h37 : (1407 / 1369 : ℚ) ≤ (37 ^ 2).abundancyIndex := by
      rw [(by decide : Nat.Prime 37).abundancyIndex_pow_eq_sub_div 2]; norm_num
    exact abbott_base_mul_q7_false hq hpf (by decide) h6_5 h4_7 h6_11 h5_six_ge h37
      (by norm_num) (by norm_num) (by norm_num)

end NotThreeDvd

section CoprimeFifteen

private lemma prod_range_nth_prime_pos (m s : ℕ) :
    0 < ∏ j ∈ Finset.range m,
      (Nat.nth Nat.Prime (j + s) : ℚ) / ((Nat.nth Nat.Prime (j + s) : ℚ) - 1) := by
  refine Finset.prod_pos fun j _ ↦ ?_
  have hp : (2 : ℚ) ≤ Nat.nth Nat.Prime (j + s) := by
    exact_mod_cast (Nat.nth_mem_of_infinite infinite_setOfPred_prime (j + s)).two_le
  refine _root_.div_pos ?_ ?_ <;> linarith

private lemma prod_fourteen_primes_from_seven_lt_two :
    (∏ j ∈ Finset.range 14,
      (Nat.nth Nat.Prime (j + 3) : ℚ) / ((Nat.nth Nat.Prime (j + 3) : ℚ) - 1)) < 2 := by
  have h1 : (∏ j ∈ Finset.range 5,
      (Nat.nth Nat.Prime (j + 3) : ℚ) / ((Nat.nth Nat.Prime (j + 3) : ℚ) - 1)) <
      (156 / 100 : ℚ) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd,
      Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, np5, np6, np7]
    norm_num
  have h2 : (∏ j ∈ Finset.range 5,
      (Nat.nth Nat.Prime (j + 8) : ℚ) / ((Nat.nth Nat.Prime (j + 8) : ℚ) - 1)) <
      (118 / 100 : ℚ) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd,
      np8, np9, np10, np11, np12]
    norm_num
  have h3 : (∏ j ∈ Finset.range 4,
      (Nat.nth Nat.Prime (j + 13) : ℚ) / ((Nat.nth Nat.Prime (j + 13) : ℚ) - 1)) <
      (1085 / 1000 : ℚ) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd,
      np13, np14, np15, np16]
    norm_num
  have hsplit : (∏ j ∈ Finset.range 14,
      (Nat.nth Nat.Prime (j + 3) : ℚ) / ((Nat.nth Nat.Prime (j + 3) : ℚ) - 1)) =
      (∏ j ∈ Finset.range 5,
        (Nat.nth Nat.Prime (j + 3) : ℚ) / ((Nat.nth Nat.Prime (j + 3) : ℚ) - 1)) *
      ((∏ j ∈ Finset.range 5,
        (Nat.nth Nat.Prime (j + 8) : ℚ) / ((Nat.nth Nat.Prime (j + 8) : ℚ) - 1)) *
       (∏ j ∈ Finset.range 4,
        (Nat.nth Nat.Prime (j + 13) : ℚ) / ((Nat.nth Nat.Prime (j + 13) : ℚ) - 1))) := by
    rw [show (14 : ℕ) = 5 + 9 by decide, Finset.prod_range_add,
      show (9 : ℕ) = 5 + 4 by decide, Finset.prod_range_add]
    refine congr_arg₂ (· * ·) rfl (congr_arg₂ (· * ·) ?_ ?_)
    · refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [show 5 + j + 3 = j + 8 by omega]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [show 5 + (5 + j) + 3 = j + 13 by omega]
  have h23 : (∏ j ∈ Finset.range 5,
      (Nat.nth Nat.Prime (j + 8) : ℚ) / ((Nat.nth Nat.Prime (j + 8) : ℚ) - 1)) *
      (∏ j ∈ Finset.range 4,
        (Nat.nth Nat.Prime (j + 13) : ℚ) / ((Nat.nth Nat.Prime (j + 13) : ℚ) - 1)) <
      (118 / 100 : ℚ) * (1085 / 1000) :=
    (mul_lt_mul_of_pos_left h3 (prod_range_nth_prime_pos 5 8)).trans
      (mul_lt_mul_of_pos_right h2 (by norm_num))
  have h123 := (mul_lt_mul_of_pos_left h23 (prod_range_nth_prime_pos 5 3)).trans
    (mul_lt_mul_of_pos_right h1 (by norm_num))
  rw [← hsplit] at h123
  linarith [show (156 / 100 : ℚ) * ((118 / 100) * (1085 / 1000)) < 2 by norm_num]

/-- **Hagis–Cohen (1982), Theorem 1**: every quasiperfect number coprime to $15$ has at least
fifteen distinct prime factors. -/
theorem IsQuasiperfect.fifteen_le_card_primeFactors_of_coprime_fifteen {n : ℕ}
    (hq : IsQuasiperfect n) (h15 : n.Coprime 15) : 15 ≤ n.primeFactors.card := by
  have h3 : ¬ 3 ∣ n := fun h ↦
    prime_three.coprime_iff_not_dvd.mp (h15.symm.coprime_dvd_left (by decide : 3 ∣ 15)) h
  have h5 : ¬ 5 ∣ n := fun h ↦
    prime_five.coprime_iff_not_dvd.mp (h15.symm.coprime_dvd_left (by decide : 5 ∣ 15)) h
  by_contra! hlt
  have hs : ∀ p ∈ n.primeFactors, Nat.nth Nat.Prime 3 ≤ p := fun p hp ↦ by
    have hge5 := odd_prime_ge_five_of_not_three_dvd hq.odd h3 hp
    have hne5 : p ≠ 5 := fun heq ↦ h5 (heq ▸ dvd_of_mem_primeFactors hp)
    rw [Nat.nth_prime_three_eq_seven]
    have hodd := (odd_and_three_le_of_odd_of_mem_primeFactors hq.odd hp).1
    obtain ⟨k, rfl⟩ := hodd
    omega
  exact false_of_card_le_prod_range_lt_two hq (by omega) hs prod_fourteen_primes_from_seven_lt_two

/-- Every quasiperfect number divisible by neither $3$ nor $5$ has at least fifteen distinct
prime factors. -/
theorem IsQuasiperfect.fifteen_le_card_primeFactors_of_not_three_dvd_of_not_five_dvd {n : ℕ}
    (hq : IsQuasiperfect n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) : 15 ≤ n.primeFactors.card :=
  hq.fifteen_le_card_primeFactors_of_coprime_fifteen
    ((prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right
      (prime_five.coprime_iff_not_dvd.mpr h5).symm)

/-- Any quasiperfect number with at most seven distinct prime factors is divisible by $3$. -/
theorem IsQuasiperfect.three_dvd_of_card_primeFactors_le_seven {n : ℕ}
    (hq : IsQuasiperfect n) (hle : n.primeFactors.card ≤ 7) : 3 ∣ n := by
  by_contra h3
  have := hq.eight_le_card_primeFactors_of_not_three_dvd h3
  omega

/-- Any quasiperfect number with at most fourteen distinct prime factors is divisible by $3$ or
by $5$. -/
theorem IsQuasiperfect.three_dvd_or_five_dvd_of_card_primeFactors_le_fourteen {n : ℕ}
    (hq : IsQuasiperfect n) (hle : n.primeFactors.card ≤ 14) : 3 ∣ n ∨ 5 ∣ n := by
  by_contra hnot
  push Not at hnot
  have := hq.fifteen_le_card_primeFactors_of_not_three_dvd_of_not_five_dvd hnot.1 hnot.2
  omega

end CoprimeFifteen

end PaperLib.Nat
