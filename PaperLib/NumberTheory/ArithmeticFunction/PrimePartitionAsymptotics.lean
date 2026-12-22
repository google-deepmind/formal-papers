module

public import PaperLib.NumberTheory.ArithmeticFunction.PrimeDivisorSum
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumberTheory.ArithmeticFunction.PrimeExpSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Powerset
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Asymptotics, Lower Bounds, and Sharpness for Prime-Part Integer Partitions

This module develops unconditional combinatorial and analytic results for the prime-part integer
partition counting function `ArithmeticFunction.primePartitionCount` ($\kappa(m)$), proved
entirely under standard Lean axioms:

1. **Base cases and positivity/growth bounds**: exact evaluations
   $\kappa(2) = \kappa(3) = \kappa(4) = 1$ and $\kappa(5) = 2$, together with the lower bounds
   $1 \le \kappa(m)$ for $m \ge 2$ and $2 \le \kappa(m)$ for $m \ge 5$.
2. **Flajolet–Sedgewick / Brigham asymptotic**: an unconditional proof of
   `ArithmeticFunction.flajolet_sedgewick_primePartitionCount_asymp`, asserting that
   $\log \kappa(m) \sim 2\pi \sqrt{m / (3 \log m)}$ as $m \to \infty$, via the Euler-product
   generating function $\sum_{m \ge 0} \kappa(m) e^{-mt} = \prod_p (1 - e^{-pt})^{-1}$, the
   log-Euler-sum asymptotic from `PrimeExpSum`, almost-monotonicity of $\kappa$, and a three-way
   Tauberian saddle-point argument, together with quotient convergence to $1$ and divergence
   $\log \kappa(m) \to \infty$ and $\kappa(m) \to \infty$.
3. **Sharpness against unrestricted partitions**: the exponential lower bound
   $2^k \le p(k(2k + 1))$ on `Nat.Partition`, refuting the prime-part asymptotic for the
   unrestricted partition function $p(m)$.

## Main declarations

* `ArithmeticFunction.flajolet_sedgewick_primePartitionCount_asymp`: unconditional theorem
  asserting $\log \kappa(m) \sim 2\pi \sqrt{m / (3 \log m)}$ as $m \to \infty$.
* `ArithmeticFunction.tendsto_log_primePartitionCount_div_sqrt`,
  `ArithmeticFunction.tendsto_log_primePartitionCount_atTop`,
  `ArithmeticFunction.tendsto_primePartitionCount_atTop`: growth consequences of
  `flajolet_sedgewick_primePartitionCount_asymp`.
* `ArithmeticFunction.primePartitionCount_two`, `ArithmeticFunction.primePartitionCount_three`,
  `ArithmeticFunction.primePartitionCount_four`, `ArithmeticFunction.primePartitionCount_five`,
  `ArithmeticFunction.primePartitionCount_pos_of_two_le`,
  `ArithmeticFunction.two_le_primePartitionCount_of_five_le`: base evaluations and lower bounds.
* `ArithmeticFunction.two_pow_le_card_partition`,
  `ArithmeticFunction.not_log_card_partition_isEquivalent_primePartition_asymp`: unrestricted
  partition lower bound and refutation of the prime-part asymptotic for `Nat.Partition`.

## References

* Snehal Shekatkar, Tian An Wong, *Shifts of the prime divisor function of Alladi and
  Erd\H{o}s*, arXiv:1710.10875 (2017) (source licensed under CC BY 4.0).
-/

public section

namespace ArithmeticFunction

open PaperLib.ArithmeticFunction
open scoped Asymptotics

/-! ### Base Cases and Unconditional Positivity and Growth Lower Bounds -/

section BaseAndLowerBounds

private lemma sumDistinctPrimeFactors_two : sumDistinctPrimeFactors 2 = 2 :=
  sumDistinctPrimeFactors_apply_prime Nat.prime_two

private lemma sumDistinctPrimeFactors_three : sumDistinctPrimeFactors 3 = 3 :=
  sumDistinctPrimeFactors_apply_prime Nat.prime_three

private lemma sumDistinctPrimeFactors_four : sumDistinctPrimeFactors 4 = 2 := by
  simpa using sumDistinctPrimeFactors_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)

private lemma sumDistinctPrimeFactors_five : sumDistinctPrimeFactors 5 = 5 :=
  sumDistinctPrimeFactors_apply_prime (by decide : Nat.Prime 5)

private lemma sumDistinctPrimeFactors_six : sumDistinctPrimeFactors 6 = 5 := by
  have h := sumDistinctPrimeFactors_mul_of_coprime (by decide : Nat.Coprime 2 3)
  simpa [sumDistinctPrimeFactors_two, sumDistinctPrimeFactors_three] using h

/-- There is a unique partition of $2$ into prime parts, namely $\{2\}$. -/
theorem primePartitionCount_two : primePartitionCount 2 = 1 := by
  have h := mul_primePartitionCount_eq_sum (by decide : 1 ≤ 2)
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton, sumDistinctPrimeFactors_two,
    sumDistinctPrimeFactors_one, mul_zero, add_zero] at h
  omega

/-- There is a unique partition of $3$ into prime parts, namely $\{3\}$. -/
theorem primePartitionCount_three : primePartitionCount 3 = 1 := by
  have h := mul_primePartitionCount_eq_sum (by decide : 1 ≤ 3)
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide : 1 ≠ 2), sumDistinctPrimeFactors_three,
    sumDistinctPrimeFactors_one, sumDistinctPrimeFactors_two, primePartitionCount_one,
    mul_zero, zero_mul, add_zero, add_zero] at h
  omega

/-- There is a unique partition of $4$ into prime parts, namely $\{2, 2\}$. -/
theorem primePartitionCount_four : primePartitionCount 4 = 1 := by
  have h := mul_primePartitionCount_eq_sum (by decide : 1 ≤ 4)
  have hIco : Finset.Ico 1 4 = {1, 2, 3} := by decide
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_pair (by decide : 2 ≠ 3),
    sumDistinctPrimeFactors_four, sumDistinctPrimeFactors_one, sumDistinctPrimeFactors_two,
    sumDistinctPrimeFactors_three, primePartitionCount_two, primePartitionCount_one] at h
  omega

/-- There are exactly two partitions of $5$ into prime parts, namely $\{5\}$ and $\{2, 3\}$. -/
theorem primePartitionCount_five : primePartitionCount 5 = 2 := by
  have h := mul_primePartitionCount_eq_sum (by decide : 1 ≤ 5)
  have hIco : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : 3 ≠ 4), sumDistinctPrimeFactors_five,
    sumDistinctPrimeFactors_one, sumDistinctPrimeFactors_two, sumDistinctPrimeFactors_three,
    sumDistinctPrimeFactors_four, primePartitionCount_three, primePartitionCount_two,
    primePartitionCount_one] at h
  omega

private lemma primePartitionCount_six : primePartitionCount 6 = 2 := by
  have h := mul_primePartitionCount_eq_sum (by decide : 1 ≤ 6)
  have hIco : Finset.Ico 1 6 = {1, 2, 3, 4, 5} := by decide
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : 4 ≠ 5),
    sumDistinctPrimeFactors_six, sumDistinctPrimeFactors_one, sumDistinctPrimeFactors_two,
    sumDistinctPrimeFactors_three, sumDistinctPrimeFactors_four, sumDistinctPrimeFactors_five,
    primePartitionCount_four, primePartitionCount_three, primePartitionCount_two,
    primePartitionCount_one] at h
  omega

private lemma primePartitionCount_le_add_two (m : ℕ) :
    primePartitionCount m ≤ primePartitionCount (m + 2) := by
  rw [primePartitionCount_def, primePartitionCount_def]
  refine Finset.card_le_card_of_injOn
    (fun P ↦
      { parts := 2 ::ₘ P.parts
        parts_pos := fun {q} hq ↦ by
          rcases Multiset.mem_cons.mp hq with rfl | hmem
          · exact by decide
          · exact P.parts_pos hmem
        parts_sum := by rw [Multiset.sum_cons, P.parts_sum, add_comm] })
    (fun P hP ↦ ?_) (fun P₁ _ P₂ _ heq ↦ ?_)
  · simp only [Finset.mem_coe, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and] at hP ⊢
    intro q hq
    rcases Multiset.mem_cons.mp hq with rfl | hmem
    · exact Nat.prime_two
    · exact hP q hmem
  · have hparts : 2 ::ₘ P₁.parts = 2 ::ₘ P₂.parts := congrArg Nat.Partition.parts heq
    exact Nat.Partition.ext ((Multiset.cons_inj_right 2).mp hparts)

/-- Every integer $m \ge 2$ admits at least one partition into prime parts. -/
theorem primePartitionCount_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ primePartitionCount m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m 4 with hm4 | hm4
    · interval_cases m
      · rw [primePartitionCount_two]
      · rw [primePartitionCount_three]
    · have hprev : 1 ≤ primePartitionCount (m - 2) := ih (m - 2) (by omega) (by omega)
      have hstep : primePartitionCount (m - 2) ≤ primePartitionCount m := by
        simpa [Nat.sub_add_cancel (by omega : 2 ≤ m)] using
          primePartitionCount_le_add_two (m - 2)
      exact hprev.trans hstep

/-- Every integer $m \ge 5$ admits at least two distinct partitions into prime parts. -/
theorem two_le_primePartitionCount_of_five_le {m : ℕ} (hm : 5 ≤ m) :
    2 ≤ primePartitionCount m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m 7 with hm7 | hm7
    · interval_cases m
      · rw [primePartitionCount_five]
      · rw [primePartitionCount_six]
    · have hprev : 2 ≤ primePartitionCount (m - 2) := ih (m - 2) (by omega) (by omega)
      have hstep : primePartitionCount (m - 2) ≤ primePartitionCount m := by
        simpa [Nat.sub_add_cancel (by omega : 2 ≤ m)] using
          primePartitionCount_le_add_two (m - 2)
      exact hprev.trans hstep

end BaseAndLowerBounds

/-! ### Flajolet–Sedgewick / Brigham Asymptotic and Corollaries -/

section Asymptotics

/-! #### Part A: Generating Function Identity via Euler Product -/

private noncomputable def expNegSumPrimeFactors (t : ℝ) : ℕ →*₀ ℝ where
  toFun n := if n = 0 then 0 else Real.exp (-t * (sumPrimeFactors n : ℝ))
  map_zero' := by simp
  map_one' := by simp [sumPrimeFactors_one]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    · by_cases hn : n = 0
      · simp [hn]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp [hm, hn, hmn, sumPrimeFactors_mul hm hn, mul_add, Real.exp_add]

private lemma expNegSumPrimeFactors_nonneg (t : ℝ) (n : ℕ) :
    0 ≤ expNegSumPrimeFactors t n := by
  change 0 ≤ if n = 0 then (0 : ℝ) else Real.exp (-t * (sumPrimeFactors n : ℝ))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma expNegSumPrimeFactors_apply_prime (t : ℝ) {p : ℕ} (hp : p.Prime) :
    expNegSumPrimeFactors t p = Real.exp (-t * (p : ℝ)) := by
  change (if p = 0 then (0 : ℝ) else Real.exp (-t * (sumPrimeFactors p : ℝ))) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ (hp.ne_zero h).elim), sumPrimeFactors_apply_prime hp]

private lemma prod_primesBelow_eq_exp_sum_range {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∏ p ∈ N.primesBelow, (1 - expNegSumPrimeFactors t p)⁻¹) =
      Real.exp (∑ p ∈ Finset.range N,
        if p.Prime then -Real.log (1 - Real.exp (-t * (p : ℝ))) else 0) := by
  have hprod :
      (∏ p ∈ N.primesBelow, (1 - expNegSumPrimeFactors t p)⁻¹) =
        ∏ p ∈ N.primesBelow, Real.exp (-Real.log (1 - Real.exp (-t * (p : ℝ)))) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    rw [expNegSumPrimeFactors_apply_prime t hp_prime]
    have hexp_lt : Real.exp (-t * (p : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      nlinarith
    have hpos : 0 < 1 - Real.exp (-t * (p : ℝ)) := sub_pos.mpr hexp_lt
    rw [Real.exp_neg, Real.exp_log hpos]
  rw [hprod, ← Real.exp_sum]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext p
  simp [Nat.mem_primesBelow]

private lemma norm_expNegSumPrimeFactors_prime_lt_one {t : ℝ} (ht : 0 < t) {p : ℕ}
    (hp : p.Prime) : ‖expNegSumPrimeFactors t p‖ < 1 := by
  rw [expNegSumPrimeFactors_apply_prime t hp, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_lt_one_iff]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  nlinarith

private lemma summable_expNegSumPrimeFactors {t : ℝ} (ht : 0 < t) :
    Summable (expNegSumPrimeFactors t) := by
  refine summable_of_sum_le (fun n ↦ expNegSumPrimeFactors_nonneg t n)
    (c := Real.exp (primeLogEulerSum t)) fun s ↦ ?_
  set N : ℕ := s.sup id + 1
  have hsmooth := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := (expNegSumPrimeFactors t).toMonoidHom)
    (fun {p} hp ↦ norm_expNegSumPrimeFactors_prime_lt_one ht hp) N
  let s' : Finset ℕ := s.erase 0
  have hsub : ∀ n ∈ s', n ∈ N.smoothNumbers := by
    intro n hn
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hns : n ∈ s := (Finset.mem_erase.mp hn).2
    rw [Nat.mem_smoothNumbers]
    refine ⟨hn0, fun p hp ↦ ?_⟩
    have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactorsList hp)
    have hn_le : n ≤ s.sup id := Finset.le_sup (f := id) hns
    omega
  have hsum_erase : ∑ n ∈ s, expNegSumPrimeFactors t n =
      ∑ n ∈ s', expNegSumPrimeFactors t n := by
    by_cases h0 : 0 ∈ s
    · have hzero : expNegSumPrimeFactors t 0 = 0 := (expNegSumPrimeFactors t).map_zero'
      rw [← Finset.add_sum_erase s _ h0, hzero, zero_add]
    · simp [s', Finset.erase_eq_of_notMem h0]
  have hsum_sub : ∑ n ∈ s', expNegSumPrimeFactors t n =
      ∑ m ∈ s'.subtype (· ∈ N.smoothNumbers), expNegSumPrimeFactors t m := by
    refine Finset.sum_bij (fun n hn ↦ ⟨n, hsub n hn⟩)
      (fun n hn ↦ Finset.mem_subtype.mpr hn)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun m hm ↦ ⟨m.val, Finset.mem_subtype.mp hm, rfl⟩)
      (fun _ _ ↦ rfl)
  have hle_prod :
      ∑ m ∈ s'.subtype (· ∈ N.smoothNumbers), expNegSumPrimeFactors t m ≤
        ∏ p ∈ N.primesBelow, (1 - expNegSumPrimeFactors t p)⁻¹ := by
    change ∑ m ∈ s'.subtype (· ∈ N.smoothNumbers), (expNegSumPrimeFactors t).toMonoidHom m ≤
      ∏ p ∈ N.primesBelow, (1 - (expNegSumPrimeFactors t).toMonoidHom p)⁻¹
    rw [← hsmooth.2.tsum_eq]
    exact hsmooth.2.summable.sum_le_tsum _ (fun m _ ↦ expNegSumPrimeFactors_nonneg t m)
  have hprod_le :
      (∏ p ∈ N.primesBelow, (1 - expNegSumPrimeFactors t p)⁻¹) ≤
        Real.exp (primeLogEulerSum t) := by
    rw [prod_primesBelow_eq_exp_sum_range ht N, primeLogEulerSum_def]
    refine Real.exp_le_exp.mpr ?_
    refine (summable_ite_prime_neg_log ht).sum_le_tsum (Finset.range N) fun p _ ↦ ?_
    split_ifs with hp
    · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hexp_lt : Real.exp (-t * (p : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hpos : 0 < 1 - Real.exp (-t * (p : ℝ)) := sub_pos.mpr hexp_lt
      have hle1 : 1 - Real.exp (-t * (p : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-t * (p : ℝ))]
      exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
    · exact le_rfl
  calc ∑ n ∈ s, expNegSumPrimeFactors t n
      = ∑ n ∈ s', expNegSumPrimeFactors t n := hsum_erase
    _ = ∑ m ∈ s'.subtype (· ∈ N.smoothNumbers), expNegSumPrimeFactors t m := hsum_sub
    _ ≤ ∏ p ∈ N.primesBelow, (1 - expNegSumPrimeFactors t p)⁻¹ := hle_prod
    _ ≤ Real.exp (primeLogEulerSum t) := hprod_le

private lemma tsum_expNegSumPrimeFactors_eq_exp {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, expNegSumPrimeFactors t n) = Real.exp (primeLogEulerSum t) := by
  have hnorm : Summable (fun n : ℕ ↦ ‖expNegSumPrimeFactors t n‖) := by
    have heq : (fun n : ℕ ↦ ‖expNegSumPrimeFactors t n‖) = expNegSumPrimeFactors t := by
      ext n
      exact Real.norm_of_nonneg (expNegSumPrimeFactors_nonneg t n)
    rw [heq]
    exact summable_expNegSumPrimeFactors ht
  have ht1 : Filter.Tendsto
      (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (1 - expNegSumPrimeFactors t p)⁻¹)
      Filter.atTop (nhds (∑' n : ℕ, expNegSumPrimeFactors t n)) :=
    EulerProduct.eulerProduct_completely_multiplicative hnorm
  have ht2 : Filter.Tendsto
      (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (1 - expNegSumPrimeFactors t p)⁻¹)
      Filter.atTop (nhds (Real.exp (primeLogEulerSum t))) := by
    have hfun : (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (1 - expNegSumPrimeFactors t p)⁻¹) =
        fun N : ℕ ↦ Real.exp (∑ p ∈ Finset.range N,
          if p.Prime then -Real.log (1 - Real.exp (-t * (p : ℝ))) else 0) := by
      ext N
      exact prod_primesBelow_eq_exp_sum_range ht N
    rw [hfun, primeLogEulerSum_def]
    exact (Real.continuous_exp.continuousAt.tendsto).comp
      (summable_ite_prime_neg_log ht).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ht1 ht2

private lemma hasSum_primePartitionCount_mul_exp {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (primePartitionCount m : ℝ) * Real.exp (-t * (m : ℝ)))
      (Real.exp (primeLogEulerSum t)) := by
  rw [← tsum_expNegSumPrimeFactors_eq_exp ht]
  have hsum := (summable_expNegSumPrimeFactors ht).hasSum
  have hsigma := (Equiv.sigmaFiberEquiv (fun n : ℕ ↦ sumPrimeFactors n)).hasSum_iff.mpr hsum
  refine hsigma.sigma fun m ↦ ?_
  let F : Finset ℕ := (Finset.Icc 1 (2 ^ m)).filter (fun n ↦ sumPrimeFactors n = m)
  have hsub : HasSum (fun b : { n : ℕ // sumPrimeFactors n = m } ↦
      expNegSumPrimeFactors t b.val)
      (∑ b ∈ F.subtype (fun n ↦ sumPrimeFactors n = m), expNegSumPrimeFactors t b.val) := by
    refine hasSum_sum_of_ne_finset_zero fun b hb ↦ ?_
    by_cases hb0 : b.val = 0
    · simp [hb0]
    · exfalso
      apply hb
      rw [Finset.mem_subtype]
      have hb1 : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr hb0
      have hbm : sumPrimeFactors b.val = m := b.property
      have hble : b.val ≤ 2 ^ m := by
        simpa [hbm] using sumPrimeFactors_le_two_pow_bound hb1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hble⟩, hbm⟩
  have hval : (∑ b ∈ F.subtype (fun n ↦ sumPrimeFactors n = m), expNegSumPrimeFactors t b.val) =
      (primePartitionCount m : ℝ) * Real.exp (-t * (m : ℝ)) := by
    have hbij : (∑ b ∈ F.subtype (fun n ↦ sumPrimeFactors n = m), expNegSumPrimeFactors t b.val) =
        ∑ n ∈ F, expNegSumPrimeFactors t n := by
      refine Finset.sum_bij (fun b _ ↦ b.val)
        (fun b hb ↦ Finset.mem_subtype.mp hb)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun n hn ↦ ⟨⟨n, (Finset.mem_filter.mp hn).2⟩, Finset.mem_subtype.mpr hn, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hconst : ∑ n ∈ F, expNegSumPrimeFactors t n =
        ∑ _n ∈ F, Real.exp (-t * (m : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hnm : sumPrimeFactors n = m := (Finset.mem_filter.mp hn).2
      change (if n = 0 then (0 : ℝ) else Real.exp (-t * (sumPrimeFactors n : ℝ))) = _
      rw [ite_eq_right_iff.mpr (by omega), hnm]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_sumPrimeFactors_eq_primePartitionCount]
  simpa [hval] using hsub

private lemma summable_primePartitionCount_mul_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ ↦ (primePartitionCount m : ℝ) * Real.exp (-t * (m : ℝ))) :=
  (hasSum_primePartitionCount_mul_exp ht).summable

private lemma tsum_primePartitionCount_mul_exp_eq_exp {t : ℝ} (ht : 0 < t) :
    (∑' m : ℕ, (primePartitionCount m : ℝ) * Real.exp (-t * (m : ℝ))) =
      Real.exp (primeLogEulerSum t) :=
  (hasSum_primePartitionCount_mul_exp ht).tsum_eq

/-! #### Part B: Almost-Monotonicity of `primePartitionCount` -/

private lemma primePartitionCount_le_of_add_two_le {n m : ℕ} (h : n + 2 ≤ m) :
    primePartitionCount n ≤ primePartitionCount m := by
  have hpos : 1 ≤ primePartitionCount (m - n) := primePartitionCount_pos_of_two_le (by omega)
  rw [primePartitionCount_def] at hpos
  have hcard_pos : 0 < (Nat.Partition.restricted (m - n) Nat.Prime).card := by omega
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hcard_pos
  have hQ_prime : ∀ p ∈ Q.parts, p.Prime := by
    simpa [Nat.Partition.restricted] using hQ
  rw [primePartitionCount_def, primePartitionCount_def]
  refine Finset.card_le_card_of_injOn
    (fun P ↦
      { parts := P.parts + Q.parts
        parts_pos := fun {q} hq ↦ by
          rcases Multiset.mem_add.mp hq with hmem | hmem
          · exact P.parts_pos hmem
          · exact Q.parts_pos hmem
        parts_sum := by
          rw [Multiset.sum_add, P.parts_sum, Q.parts_sum]
          omega })
    (fun P hP ↦ ?_) (fun P₁ _ P₂ _ heq ↦ ?_)
  · simp only [Finset.mem_coe, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and] at hP ⊢
    intro q hq
    rcases Multiset.mem_add.mp hq with hmem | hmem
    · exact hP q hmem
    · exact hQ_prime q hmem
  · have hparts : P₁.parts + Q.parts = P₂.parts + Q.parts := congrArg Nat.Partition.parts heq
    exact Nat.Partition.ext (add_right_cancel hparts)

private lemma sum_range_primePartitionCount_le {m : ℕ} (hm : 2 ≤ m) :
    ∑ n ∈ Finset.range (m - 1), (primePartitionCount n : ℝ) ≤
      (m : ℝ) * (primePartitionCount m : ℝ) := by
  calc ∑ n ∈ Finset.range (m - 1), (primePartitionCount n : ℝ)
      ≤ ∑ _n ∈ Finset.range (m - 1), (primePartitionCount m : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_lt : n < m - 1 := Finset.mem_range.mp hn
        exact_mod_cast primePartitionCount_le_of_add_two_le (by omega)
    _ = ((m - 1 : ℕ) : ℝ) * (primePartitionCount m : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (primePartitionCount m : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Nat.sub_le m 1

/-! #### Part C: Saddle-Point Scaling Lemma -/

private noncomputable def saddleT (c : ℝ) (M : ℕ) : ℝ :=
  c * Real.pi / Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ))

private noncomputable def asympHalf (M : ℕ) : ℝ :=
  Real.pi * Real.sqrt ((M : ℝ) / (3 * Real.log (M : ℝ)))

private lemma asympHalf_pos {M : ℕ} (hM : 2 ≤ M) : 0 < asympHalf M := by
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hrad : 0 < (M : ℝ) / (3 * Real.log (M : ℝ)) := by positivity
  exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr hrad)

private lemma asymp_denom_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < 2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ))) := by
  have h := asympHalf_pos hm
  dsimp [asympHalf] at h
  linarith

private lemma saddleT_pos {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 2 ≤ M) : 0 < saddleT c M := by
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hrad : 0 < 3 * (M : ℝ) * Real.log (M : ℝ) := by positivity
  exact div_pos (mul_pos hc Real.pi_pos) (Real.sqrt_pos.mpr hrad)

private lemma mul_saddleT_div_asympHalf (c : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    (M : ℝ) * saddleT c M / asympHalf M = c := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq1 : Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2 : Real.sqrt ((M : ℝ) / (3 * Real.log (M : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hprod :
      Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ)) *
        Real.sqrt ((M : ℝ) / (3 * Real.log (M : ℝ))) = (M : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : 3 * (M : ℝ) * Real.log (M : ℝ) * ((M : ℝ) / (3 * Real.log (M : ℝ))) =
        (M : ℝ) ^ 2 := by
      field_simp
    rw [hmul, Real.sqrt_sq hM_pos.le]
  dsimp [saddleT, asympHalf]
  rw [div_eq_iff (mul_ne_zero hpi hsq2)]
  calc (M : ℝ) * (c * Real.pi / Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ)))
      = c * Real.pi * ((M : ℝ) / Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ))) := by ring
    _ = c * Real.pi * Real.sqrt ((M : ℝ) / (3 * Real.log (M : ℝ))) := by
        congr 1
        rw [div_eq_iff hsq1]
        linarith [hprod]
    _ = c * (Real.pi * Real.sqrt ((M : ℝ) / (3 * Real.log (M : ℝ)))) := by ring

private lemma saddleT_mul_half_log_mul_asympHalf (c : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    saddleT c M * ((1 / 2 : ℝ) * Real.log (M : ℝ)) * asympHalf M = c * Real.pi ^ 2 / 6 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hsq1 : Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hratio :
      Real.sqrt ((M : ℝ) / (3 * Real.log (M : ℝ))) /
        Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ)) = 1 / (3 * Real.log (M : ℝ)) := by
    rw [← Real.sqrt_div (by positivity)]
    have hdiv : ((M : ℝ) / (3 * Real.log (M : ℝ))) / (3 * (M : ℝ) * Real.log (M : ℝ)) =
        (1 / (3 * Real.log (M : ℝ))) ^ 2 := by
      field_simp
    rw [hdiv, Real.sqrt_sq (by positivity)]
  dsimp [saddleT, asympHalf]
  calc c * Real.pi / Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ)) *
          ((1 / 2 : ℝ) * Real.log (M : ℝ)) *
          (Real.pi * Real.sqrt ((M : ℝ) / (3 * Real.log (M : ℝ))))
      = c * Real.pi ^ 2 * ((1 / 2 : ℝ) * Real.log (M : ℝ)) *
          (Real.sqrt ((M : ℝ) / (3 * Real.log (M : ℝ))) /
            Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ))) := by ring
    _ = c * Real.pi ^ 2 * ((1 / 2 : ℝ) * Real.log (M : ℝ)) * (1 / (3 * Real.log (M : ℝ))) := by
        rw [hratio]
    _ = c * Real.pi ^ 2 / 6 := by
        field_simp
        ring

private lemma tendsto_saddleT_nhdsWithin {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (saddleT c) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hmul : Filter.Tendsto (fun M : ℕ ↦ 3 * (M : ℝ) * Real.log (M : ℝ))
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun M : ℕ ↦ 3 * (M : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
      have h2 : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      exact h1.atTop_mul_atTop₀ h2
    have hsqrt : Filter.Tendsto (fun M : ℕ ↦ Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ)))
        Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop.comp hmul
    exact (tendsto_const_nhds (x := c * Real.pi)).div_atTop hsqrt
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact saddleT_pos hc hM

private lemma tendsto_log_inv_saddleT_div_half_log {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun M : ℕ ↦ Real.log (saddleT c M)⁻¹ / ((1 / 2 : ℝ) * Real.log (M : ℝ)))
      Filter.atTop (nhds 1) := by
  have hlogM : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst_div : Filter.Tendsto
      (fun M : ℕ ↦ (Real.log 3 - 2 * Real.log (c * Real.pi)) / Real.log (M : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogM
  have hlog_div : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hloglog : Filter.Tendsto
      (fun M : ℕ ↦ Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ))
      Filter.atTop (nhds 0) := hlog_div.comp hlogM
  have hsum : Filter.Tendsto
      (fun M : ℕ ↦ 1 + (Real.log 3 - 2 * Real.log (c * Real.pi)) / Real.log (M : ℝ) +
        Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.add hconst_div).add hloglog
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hcpi : 0 < c * Real.pi := mul_pos hc Real.pi_pos
  have hinv : (saddleT c M)⁻¹ = Real.sqrt (3 * (M : ℝ) * Real.log (M : ℝ)) / (c * Real.pi) := by
    dsimp [saddleT]
    rw [inv_div]
  have hlog_inv :
      Real.log (saddleT c M)⁻¹ =
        (1 / 2 : ℝ) * (Real.log 3 + Real.log (M : ℝ) + Real.log (Real.log (M : ℝ))) -
          Real.log (c * Real.pi) := by
    rw [hinv, Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' hcpi.ne',
      Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) hlog_pos.ne',
      Real.log_mul (by norm_num) hM_pos.ne']
    ring
  rw [hlog_inv]
  field_simp [hlog_pos.ne']
  ring

private lemma tendsto_primeLogEulerSum_saddleT_div_asympHalf {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun M : ℕ ↦ primeLogEulerSum (saddleT c M) / asympHalf M)
      Filter.atTop (nhds c⁻¹) := by
  have hnum : Filter.Tendsto
      (fun M : ℕ ↦ saddleT c M * Real.log (saddleT c M)⁻¹ * primeLogEulerSum (saddleT c M))
      Filter.atTop (nhds (Real.pi ^ 2 / 6)) :=
    tendsto_mul_log_inv_mul_primeLogEulerSum.comp (tendsto_saddleT_nhdsWithin hc)
  have hden : Filter.Tendsto
      (fun M : ℕ ↦ (Real.log (saddleT c M)⁻¹ / ((1 / 2 : ℝ) * Real.log (M : ℝ))) *
        (c * Real.pi ^ 2 / 6))
      Filter.atTop (nhds (c * Real.pi ^ 2 / 6)) := by
    simpa using (tendsto_log_inv_saddleT_div_half_log hc).mul_const (c * Real.pi ^ 2 / 6)
  have hden_ne : c * Real.pi ^ 2 / 6 ≠ 0 := by positivity
  have hquot : Filter.Tendsto
      (fun M : ℕ ↦
        (saddleT c M * Real.log (saddleT c M)⁻¹ * primeLogEulerSum (saddleT c M)) /
          ((Real.log (saddleT c M)⁻¹ / ((1 / 2 : ℝ) * Real.log (M : ℝ))) *
            (c * Real.pi ^ 2 / 6)))
      Filter.atTop (nhds c⁻¹) := by
    have h := hnum.div hden hden_ne
    have hlim : (Real.pi ^ 2 / 6) / (c * Real.pi ^ 2 / 6) = c⁻¹ := by
      have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
      field_simp [hc.ne', hpi]
    rwa [hlim] at h
  have ht_lt_one : ∀ᶠ M : ℕ in Filter.atTop, saddleT c M < 1 :=
    ((tendsto_nhdsWithin_iff.mp (tendsto_saddleT_nhdsWithin hc)).1).eventually
      (gt_mem_nhds one_pos)
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2, ht_lt_one] with M hM ht1
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have ht_pos : 0 < saddleT c M := saddleT_pos hc hM
  have hinv_gt1 : 1 < (saddleT c M)⁻¹ := (one_lt_inv₀ ht_pos).mpr ht1
  have hlogt_pos : 0 < Real.log (saddleT c M)⁻¹ := Real.log_pos hinv_gt1
  have hlogt' : Real.log (1 / saddleT c M) ≠ 0 := by simpa [one_div] using hlogt_pos.ne'
  have hasymp_pos : 0 < asympHalf M := asympHalf_pos hM
  rw [← saddleT_mul_half_log_mul_asympHalf c hM]
  field_simp [hlogM_pos.ne', ht_pos.ne', hlogt_pos.ne', hlogt', hasymp_pos.ne']

private lemma tendsto_div_three_log_atTop :
    Filter.Tendsto (fun x : ℝ ↦ x / (3 * Real.log x)) Filter.atTop Filter.atTop := by
  have hbound : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num)
  have hmono : (fun x : ℝ ↦ (1 / 3 : ℝ) * Real.sqrt x) ≤ᶠ[Filter.atTop]
      (fun x : ℝ ↦ x / (3 * Real.log x)) := by
    filter_upwards [hbound, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    rw [Real.norm_of_nonneg hlog_pos.le, one_mul, ← Real.sqrt_eq_rpow x,
      Real.norm_of_nonneg hsqrt_nn] at hx
    have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
    calc (1 / 3 : ℝ) * Real.sqrt x
        = x / (3 * Real.sqrt x) := by
          field_simp
          linarith [hmul]
      _ ≤ x / (3 * Real.log x) := by
          exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have hsqrt_div : Filter.Tendsto (fun x : ℝ ↦ (1 / 3 : ℝ) * Real.sqrt x)
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  exact Filter.tendsto_atTop_mono' Filter.atTop hmono hsqrt_div

private lemma tendsto_asympHalf_atTop :
    Filter.Tendsto asympHalf Filter.atTop Filter.atTop := by
  have hreal : Filter.Tendsto (fun x : ℝ ↦ Real.pi * Real.sqrt (x / (3 * Real.log x)))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_div_three_log_atTop).const_mul_atTop Real.pi_pos
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma tendsto_asymp_rhs_atTop :
    Filter.Tendsto
      (fun m : ℕ ↦ 2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ))))
      Filter.atTop Filter.atTop := by
  have h : (fun m : ℕ ↦ 2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ)))) =
      fun m : ℕ ↦ 2 * asympHalf m := by
    ext m
    dsimp [asympHalf]
    ring
  rw [h]
  exact tendsto_asympHalf_atTop.const_mul_atTop two_pos

/-! #### Part D: Asymptotic Upper Bound -/

private lemma eventually_log_primePartitionCount_div_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.log (primePartitionCount m : ℝ) / (2 * asympHalf m) ≤ 1 + ε := by
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦ ((m : ℝ) * saddleT 1 m + primeLogEulerSum (saddleT 1 m)) / (2 * asympHalf m))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun m : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) + primeLogEulerSum (saddleT 1 m) / asympHalf m))
        Filter.atTop (nhds 1) := by
      have h := ((tendsto_primeLogEulerSum_saddleT_div_asympHalf one_pos).const_add 1).const_mul
        (1 / 2 : ℝ)
      norm_num at h
      exact h
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hasymp : 0 < asympHalf m := asympHalf_pos hm
    have hM' : (m : ℝ) * saddleT 1 m = asympHalf m :=
      (div_eq_one_iff_eq hasymp.ne').mp (mul_saddleT_div_asympHalf 1 hm)
    rw [hM']
    field_simp [hasymp.ne']
  filter_upwards [Filter.eventually_ge_atTop 2,
    hlim.eventually (gt_mem_nhds (by linarith : 1 < 1 + ε))] with m hm hlt
  have ht : 0 < saddleT 1 m := saddleT_pos one_pos hm
  have hκ_pos : (0 : ℝ) < (primePartitionCount m : ℝ) := by
    exact_mod_cast (by have := primePartitionCount_pos_of_two_le hm; omega :
      0 < primePartitionCount m)
  have hterm :
      (primePartitionCount m : ℝ) * Real.exp (-saddleT 1 m * (m : ℝ)) ≤
        Real.exp (primeLogEulerSum (saddleT 1 m)) := by
    rw [← tsum_primePartitionCount_mul_exp_eq_exp ht]
    exact (summable_primePartitionCount_mul_exp ht).le_tsum m fun n _ ↦ by positivity
  have hlog :
      Real.log (primePartitionCount m : ℝ) ≤
        (m : ℝ) * saddleT 1 m + primeLogEulerSum (saddleT 1 m) := by
    have hprod_pos : 0 < (primePartitionCount m : ℝ) * Real.exp (-saddleT 1 m * (m : ℝ)) :=
      mul_pos hκ_pos (Real.exp_pos _)
    have h := Real.log_le_log hprod_pos hterm
    rw [Real.log_mul hκ_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
    linarith
  have hden_pos : 0 < 2 * asympHalf m := mul_pos two_pos (asympHalf_pos hm)
  exact (div_le_div_of_nonneg_right hlog hden_pos.le).trans hlt.le

/-! #### Part E: Three-Way Tauberian Inequality and Asymptotic Lower Bound -/

private lemma exp_primeLogEulerSum_le_three_way {L M : ℕ} (hLM : L ≤ M)
    {s t r : ℝ} (hs : 0 < s) (hst : s < t) (htr : t < r) :
    Real.exp (primeLogEulerSum t) ≤
      Real.exp (primeLogEulerSum r + (L : ℝ) * (r - t)) +
        Real.exp (-(L : ℝ) * t) * (∑ n ∈ Finset.range (M + 1), (primePartitionCount n : ℝ)) +
        Real.exp (primeLogEulerSum s - (M : ℝ) * (t - s)) := by
  have ht : 0 < t := lt_trans hs hst
  have hr : 0 < r := lt_trans ht htr
  let f : ℝ → ℕ → ℝ := fun u n ↦ (primePartitionCount n : ℝ) * Real.exp (-u * (n : ℝ))
  have hf_nn : ∀ u n, 0 ≤ f u n := fun u n ↦ by dsimp [f]; positivity
  have hsplit1 :
      Real.exp (primeLogEulerSum t) =
        (∑ n ∈ Finset.range (M + 1), f t n) + (∑' k : ℕ, f t (k + (M + 1))) := by
    rw [← tsum_primePartitionCount_mul_exp_eq_exp ht]
    exact ((summable_primePartitionCount_mul_exp ht).sum_add_tsum_nat_add (M + 1)).symm
  have hsplit2 :
      (∑ n ∈ Finset.range (M + 1), f t n) =
        (∑ n ∈ Finset.range L, f t n) + (∑ n ∈ Finset.Ico L (M + 1), f t n) :=
    (Finset.sum_range_add_sum_Ico (f t) (by omega : L ≤ M + 1)).symm
  have hhead :
      (∑ n ∈ Finset.range L, f t n) ≤
        Real.exp (primeLogEulerSum r + (L : ℝ) * (r - t)) := by
    calc (∑ n ∈ Finset.range L, f t n)
        ≤ ∑ n ∈ Finset.range L, Real.exp ((L : ℝ) * (r - t)) * f r n := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnL : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_range.mp hn).le
          dsimp [f]
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
          nlinarith
      _ = Real.exp ((L : ℝ) * (r - t)) * (∑ n ∈ Finset.range L, f r n) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp ((L : ℝ) * (r - t)) * Real.exp (primeLogEulerSum r) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← tsum_primePartitionCount_mul_exp_eq_exp hr]
          exact (summable_primePartitionCount_mul_exp hr).sum_le_tsum _ (fun n _ ↦ hf_nn r n)
      _ = Real.exp (primeLogEulerSum r + (L : ℝ) * (r - t)) := by
          rw [← Real.exp_add, add_comm]
  have hmid :
      (∑ n ∈ Finset.Ico L (M + 1), f t n) ≤
        Real.exp (-(L : ℝ) * t) * (∑ n ∈ Finset.range (M + 1), (primePartitionCount n : ℝ)) := by
    calc (∑ n ∈ Finset.Ico L (M + 1), f t n)
        ≤ ∑ n ∈ Finset.Ico L (M + 1), Real.exp (-(L : ℝ) * t) * (primePartitionCount n : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hLn : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
          dsimp [f]
          rw [mul_comm (Real.exp _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
          nlinarith
      _ = Real.exp (-(L : ℝ) * t) *
            (∑ n ∈ Finset.Ico L (M + 1), (primePartitionCount n : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-(L : ℝ) * t) *
            (∑ n ∈ Finset.range (M + 1), (primePartitionCount n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
          intro n hn
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
  have htail :
      (∑' k : ℕ, f t (k + (M + 1))) ≤
        Real.exp (primeLogEulerSum s - (M : ℝ) * (t - s)) := by
    have hsum_t_shift : Summable (fun k : ℕ ↦ f t (k + (M + 1))) :=
      (summable_primePartitionCount_mul_exp ht).comp_injective (add_left_injective (M + 1))
    have hsum_s_shift : Summable (fun k : ℕ ↦ f s (k + (M + 1))) :=
      (summable_primePartitionCount_mul_exp hs).comp_injective (add_left_injective (M + 1))
    calc (∑' k : ℕ, f t (k + (M + 1)))
        ≤ ∑' k : ℕ, Real.exp (-(M : ℝ) * (t - s)) * f s (k + (M + 1)) := by
          refine hsum_t_shift.tsum_le_tsum (fun k ↦ ?_) (hsum_s_shift.mul_left _)
          dsimp [f]
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
          have hMk : (M : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : M ≤ k + (M + 1))
          nlinarith
      _ = Real.exp (-(M : ℝ) * (t - s)) * (∑' k : ℕ, f s (k + (M + 1))) := tsum_mul_left
      _ ≤ Real.exp (-(M : ℝ) * (t - s)) * Real.exp (primeLogEulerSum s) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← tsum_primePartitionCount_mul_exp_eq_exp hs,
            ← (summable_primePartitionCount_mul_exp hs).sum_add_tsum_nat_add (M + 1)]
          have hnonneg : 0 ≤ ∑ n ∈ Finset.range (M + 1), f s n :=
            Finset.sum_nonneg fun n _ ↦ hf_nn s n
          linarith
      _ = Real.exp (primeLogEulerSum s - (M : ℝ) * (t - s)) := by
          rw [← Real.exp_add]
          ring_nf
  linarith [hsplit1, hsplit2, hhead, hmid, htail]

private lemma tendsto_asympHalf_sub_two_div :
    Filter.Tendsto (fun m : ℕ ↦ asympHalf (m - 2) / asympHalf m) Filter.atTop (nhds 1) := by
  have hcast : Filter.Tendsto (fun m : ℕ ↦ ((m - 2 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - 2 / (m : ℝ)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Nat.cast_sub hm, Nat.cast_ofNat]
    field_simp [hm_pos.ne']
  have hlog_ratio : Filter.Tendsto
      (fun m : ℕ ↦ Real.log ((m - 2 : ℕ) : ℝ) / Real.log (m : ℝ)) Filter.atTop (nhds 1) := by
    have hlog_sub : Filter.Tendsto (fun m : ℕ ↦ Real.log (((m - 2 : ℕ) : ℝ) / (m : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hcast
    have hdiv : Filter.Tendsto
        (fun m : ℕ ↦ (1 : ℝ) + Real.log (((m - 2 : ℕ) : ℝ) / (m : ℝ)) / Real.log (m : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        (hlog_sub.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    rw [Real.log_div hm2_pos.ne' hm_pos.ne']
    field_simp [hlogm_pos.ne']
    ring
  have hinner : Filter.Tendsto
      (fun m : ℕ ↦ (((m - 2 : ℕ) : ℝ) / (m : ℝ)) /
        (Real.log ((m - 2 : ℕ) : ℝ) / Real.log (m : ℝ)))
      Filter.atTop (nhds 1) := by
    have h := hcast.div hlog_ratio one_ne_zero
    rw [div_one] at h
    exact h
  have hsqrt : Filter.Tendsto
      (fun m : ℕ ↦ Real.sqrt ((((m - 2 : ℕ) : ℝ) / (m : ℝ)) /
        (Real.log ((m - 2 : ℕ) : ℝ) / Real.log (m : ℝ))))
      Filter.atTop (nhds 1) := by
    simpa [Real.sqrt_one] using hinner.sqrt
  refine hsqrt.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogm2_pos : 0 < Real.log ((m - 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m - 2))
  dsimp [asympHalf]
  rw [mul_div_mul_left _ _ Real.pi_pos.ne', ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp [hm_pos.ne', hm2_pos.ne', hlogm_pos.ne', hlogm2_pos.ne']

private lemma tendsto_log_div_asympHalf :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / asympHalf m) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ 3 / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have hnat : Filter.Tendsto
      (fun m : ℕ ↦ (1 / Real.pi) * Real.sqrt (3 * (Real.log (m : ℝ) ^ 3 / (m : ℝ))))
      Filter.atTop (nhds 0) := by
    have h1 := ((hpow.comp tendsto_natCast_atTop_atTop).const_mul 3).sqrt.const_mul (1 / Real.pi)
    simpa using h1
  refine hnat.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  dsimp [asympHalf]
  have hsq : Real.log (m : ℝ) / Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ))) =
      Real.sqrt (3 * (Real.log (m : ℝ) ^ 3 / (m : ℝ))) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq hlog_pos.le]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hm_pos.ne', hlog_pos.ne']
  rw [← hsq]
  ring

private lemma exists_eta_for_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 8 ∧
      1 - ε / 2 < (1 / 2 : ℝ) * Real.sqrt (1 - 2 * η) * (1 + (1 + 2 * η)⁻¹) := by
  let g : ℝ → ℝ := fun η ↦ (1 / 2 : ℝ) * Real.sqrt (1 - 2 * η) * (1 + (1 + 2 * η)⁻¹)
  have hcont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun η : ℝ ↦ Real.sqrt (1 - 2 * η)) 0 :=
      (Real.continuous_sqrt.continuousAt).comp
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    have h2 : ContinuousAt (fun η : ℝ ↦ 1 + (1 + 2 * η)⁻¹) 0 :=
      continuousAt_const.add
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).inv₀ (by norm_num))
    exact (continuousAt_const.mul h1).mul h2
  have hg0 : g 0 = 1 := by norm_num [g]
  have hmem : Set.Ioi (1 - ε / 2) ∈ nhds (g 0) := by
    rw [hg0]
    exact Ioi_mem_nhds (by linarith)
  have hpre : g ⁻¹' Set.Ioi (1 - ε / 2) ∈ nhds (0 : ℝ) := hcont.preimage_mem_nhds hmem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min (δ / 2) (1 / 16), by positivity, by linarith [min_le_right (δ / 2) (1 / 16)], ?_⟩
  have hdist : dist (min (δ / 2) (1 / 16)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith [min_le_left (δ / 2) (1 / 16)]
  exact hball hdist

private lemma eventually_le_of_div_tendsto_neg {f g : ℕ → ℝ} {L : ℝ} (hL : L < 0)
    (hf : Filter.Tendsto (fun m ↦ f m / g m) Filter.atTop (nhds L))
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) (B : ℝ) :
    ∀ᶠ m : ℕ in Filter.atTop, f m ≤ B := by
  filter_upwards [hf.eventually (gt_mem_nhds (by linarith : L < L / 2)),
    hg.eventually_ge_atTop (max 1 (2 * (-B) / (-L)))] with m hfm hgm
  have hg_pos : 0 < g m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hgm)
  have hgm2 : 2 * (-B) / (-L) ≤ g m := le_trans (le_max_right _ _) hgm
  have hfm2 : f m ≤ (L / 2) * g m := ((div_lt_iff₀ hg_pos).mp hfm).le
  have hneg : 0 < -L := neg_pos.mpr hL
  have hbound : 2 * (-B) ≤ (-L) * g m := by
    have := (div_le_iff₀ hneg).mp hgm2
    linarith
  linarith

private lemma tendsto_sub_two_atTop :
    Filter.Tendsto (fun m : ℕ ↦ m - 2) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun k ↦ ⟨k + 2, fun _ hm ↦ by omega⟩

private lemma tendsto_floor_mul_sub_two_div {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun m : ℕ ↦ (⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m - 2 : ℕ) : ℝ))
      Filter.atTop (nhds b) := by
  have hlow : Filter.Tendsto (fun m : ℕ ↦ b - 1 / ((m - 2 : ℕ) : ℝ)) Filter.atTop (nhds b) := by
    simpa using (tendsto_const_nhds (x := b)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp tendsto_sub_two_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    have hM_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
    have hfl := Nat.sub_one_lt_floor (b * ((m - 2 : ℕ) : ℝ))
    rw [le_div_iff₀ hM_pos]
    have : (b - 1 / ((m - 2 : ℕ) : ℝ)) * ((m - 2 : ℕ) : ℝ) = b * ((m - 2 : ℕ) : ℝ) - 1 := by
      field_simp [hM_pos.ne']
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    have hM_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
    exact (div_le_iff₀ hM_pos).mpr (Nat.floor_le (by positivity))

private lemma eventually_tail_exp_le {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / 8) :
    let a : ℝ := (Real.sqrt (1 - 2 * η))⁻¹
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp (primeLogEulerSum (saddleT ((1 - η) * a) (m - 2)) -
        ((m - 2 : ℕ) : ℝ) * (saddleT a (m - 2) - saddleT ((1 - η) * a) (m - 2))) ≤
        (1 / 4 : ℝ) * Real.exp (primeLogEulerSum (saddleT a (m - 2))) := by
  intro a
  have h12η : 0 < 1 - 2 * η := by linarith
  have h1mη : 0 < 1 - η := by linarith
  have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr h12η)
  have ha_sq : a ^ 2 = (1 - 2 * η)⁻¹ := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt h12η.le]
  have htail_lim :
      Filter.Tendsto
        (fun m : ℕ ↦
          (primeLogEulerSum (saddleT ((1 - η) * a) (m - 2)) -
            ((m - 2 : ℕ) : ℝ) * (saddleT a (m - 2) - saddleT ((1 - η) * a) (m - 2)) -
            primeLogEulerSum (saddleT a (m - 2))) / asympHalf (m - 2))
        Filter.atTop (nhds (((1 - η) * a)⁻¹ - a⁻¹ - η * a)) := by
    have h1 := (tendsto_primeLogEulerSum_saddleT_div_asympHalf
      (mul_pos h1mη ha_pos)).comp tendsto_sub_two_atTop
    have h2 := (tendsto_primeLogEulerSum_saddleT_div_asympHalf ha_pos).comp tendsto_sub_two_atTop
    refine ((h1.sub h2).sub_const (η * a)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    have hM2 : 2 ≤ m - 2 := by omega
    have hst_eq : saddleT a (m - 2) - saddleT ((1 - η) * a) (m - 2) = η * saddleT a (m - 2) := by
      dsimp [saddleT]; ring
    have hMt := mul_saddleT_div_asympHalf a hM2
    dsimp only [Function.comp_def]
    rw [hst_eq, sub_div, sub_div]
    have hmid_eq : ((m - 2 : ℕ) : ℝ) * (η * saddleT a (m - 2)) / asympHalf (m - 2) = η * a := by
      calc ((m - 2 : ℕ) : ℝ) * (η * saddleT a (m - 2)) / asympHalf (m - 2)
          = η * (((m - 2 : ℕ) : ℝ) * saddleT a (m - 2) / asympHalf (m - 2)) := by ring
        _ = η * a := by rw [hMt]
    rw [hmid_eq]; ring
  have htail_neg : ((1 - η) * a)⁻¹ - a⁻¹ - η * a < 0 := by
    have hmul : a * (((1 - η) * a)⁻¹ - a⁻¹ - η * a) = η / (1 - η) - η / (1 - 2 * η) := by
      calc a * (((1 - η) * a)⁻¹ - a⁻¹ - η * a)
          = (1 - η)⁻¹ - 1 - η * a ^ 2 := by field_simp [ha_pos.ne', h1mη.ne']
        _ = η / (1 - η) - η / (1 - 2 * η) := by
            rw [ha_sq]; field_simp [h1mη.ne', h12η.ne']; ring
    have hlt : η / (1 - η) < η / (1 - 2 * η) :=
      div_lt_div_of_pos_left hη_pos h12η (by linarith)
    nlinarith
  have hle := eventually_le_of_div_tendsto_neg htail_neg htail_lim
    (tendsto_asympHalf_atTop.comp tendsto_sub_two_atTop) (Real.log (1 / 4 : ℝ))
  filter_upwards [hle] with m hm
  have hexp := Real.exp_le_exp.mpr hm
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4), Real.exp_sub] at hexp
  exact (div_le_iff₀ (Real.exp_pos _)).mp hexp

private lemma eventually_head_exp_le {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / 8) :
    let a : ℝ := (Real.sqrt (1 - 2 * η))⁻¹
    let b : ℝ := (1 - 2 * η) / (1 + 2 * η)
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp (primeLogEulerSum (saddleT ((1 + η) * a) (m - 2)) +
        (⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) * (saddleT ((1 + η) * a) (m - 2) - saddleT a (m - 2))) ≤
        (1 / 4 : ℝ) * Real.exp (primeLogEulerSum (saddleT a (m - 2))) := by
  intro a b
  have h12η : 0 < 1 - 2 * η := by linarith
  have h1p2η : 0 < 1 + 2 * η := by linarith
  have h1pη : 0 < 1 + η := by linarith
  have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr h12η)
  have hb_pos : 0 < b := div_pos h12η h1p2η
  have ha_sq : a ^ 2 = (1 - 2 * η)⁻¹ := by
    dsimp [a]; rw [inv_pow, Real.sq_sqrt h12η.le]
  have hhead_lim :
      Filter.Tendsto
        (fun m : ℕ ↦
          (primeLogEulerSum (saddleT ((1 + η) * a) (m - 2)) +
            (⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) *
              (saddleT ((1 + η) * a) (m - 2) - saddleT a (m - 2)) -
            primeLogEulerSum (saddleT a (m - 2))) / asympHalf (m - 2))
        Filter.atTop (nhds (((1 + η) * a)⁻¹ - a⁻¹ + η * b * a)) := by
    have h1 := (tendsto_primeLogEulerSum_saddleT_div_asympHalf
      (mul_pos h1pη ha_pos)).comp tendsto_sub_two_atTop
    have h2 := (tendsto_primeLogEulerSum_saddleT_div_asympHalf ha_pos).comp tendsto_sub_two_atTop
    have h3 := ((tendsto_floor_mul_sub_two_div hb_pos).const_mul η).mul_const a
    refine ((h1.sub h2).add h3).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    have hM2 : 2 ≤ m - 2 := by omega
    have hM_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
    have hrt_eq : saddleT ((1 + η) * a) (m - 2) - saddleT a (m - 2) = η * saddleT a (m - 2) := by
      dsimp [saddleT]; ring
    have hMt := mul_saddleT_div_asympHalf a hM2
    dsimp only [Function.comp_def]
    rw [hrt_eq, sub_div, add_div]
    have hmid_eq : (⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) * (η * saddleT a (m - 2)) / asympHalf (m - 2) =
        η * ((⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m - 2 : ℕ) : ℝ)) * a := by
      calc (⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) * (η * saddleT a (m - 2)) / asympHalf (m - 2)
          = η * ((⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m - 2 : ℕ) : ℝ)) *
              (((m - 2 : ℕ) : ℝ) * saddleT a (m - 2) / asympHalf (m - 2)) := by
            field_simp [hM_pos.ne']
        _ = η * ((⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m - 2 : ℕ) : ℝ)) * a := by rw [hMt]
    rw [hmid_eq]; ring
  have hhead_neg : ((1 + η) * a)⁻¹ - a⁻¹ + η * b * a < 0 := by
    have hba2 : b * a ^ 2 = (1 + 2 * η)⁻¹ := by
      rw [ha_sq]; dsimp [b]; field_simp [h12η.ne', h1p2η.ne']
    have hmul : a * (((1 + η) * a)⁻¹ - a⁻¹ + η * b * a) = -(η / (1 + η)) + η / (1 + 2 * η) := by
      calc a * (((1 + η) * a)⁻¹ - a⁻¹ + η * b * a)
          = (1 + η)⁻¹ - 1 + η * (b * a ^ 2) := by field_simp [ha_pos.ne', h1pη.ne']
        _ = -(η / (1 + η)) + η / (1 + 2 * η) := by
            rw [hba2]; field_simp [h1pη.ne', h1p2η.ne']; ring
    have hlt : η / (1 + 2 * η) < η / (1 + η) :=
      div_lt_div_of_pos_left hη_pos h1pη (by linarith)
    nlinarith
  have hle := eventually_le_of_div_tendsto_neg hhead_neg hhead_lim
    (tendsto_asympHalf_atTop.comp tendsto_sub_two_atTop) (Real.log (1 / 4 : ℝ))
  filter_upwards [hle] with m hm
  have hexp := Real.exp_le_exp.mpr hm
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4), Real.exp_sub] at hexp
  exact (div_le_iff₀ (Real.exp_pos _)).mp hexp

private lemma tendsto_lower_main_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (primeLogEulerSum (saddleT a (m - 2)) +
          (⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) * saddleT a (m - 2) -
          Real.log 2 - Real.log (m : ℝ)) / (2 * asympHalf m))
      Filter.atTop (nhds ((1 / 2 : ℝ) * (a⁻¹ + b * a))) := by
  have hpart1 : Filter.Tendsto
      (fun m : ℕ ↦
        (1 / 2 : ℝ) *
          (primeLogEulerSum (saddleT a (m - 2)) / asympHalf (m - 2) +
            ((⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m - 2 : ℕ) : ℝ)) * a) *
          (asympHalf (m - 2) / asympHalf m))
      Filter.atTop (nhds ((1 / 2 : ℝ) * (a⁻¹ + b * a))) := by
    have h1 := (tendsto_primeLogEulerSum_saddleT_div_asympHalf ha).comp tendsto_sub_two_atTop
    have h2 := (tendsto_floor_mul_sub_two_div hb).mul_const a
    simpa using (((h1.add h2).const_mul (1 / 2 : ℝ)).mul tendsto_asympHalf_sub_two_div)
  have hpart2 : Filter.Tendsto
      (fun m : ℕ ↦ Real.log 2 / (2 * asympHalf m)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_asympHalf_atTop.const_mul_atTop two_pos)
  have hpart3 : Filter.Tendsto
      (fun m : ℕ ↦ Real.log (m : ℝ) / (2 * asympHalf m)) Filter.atTop (nhds 0) := by
    simpa [div_div, mul_comm] using tendsto_log_div_asympHalf.div_const 2
  have hcomb := (hpart1.sub hpart2).sub hpart3
  rw [sub_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with m hm
  have hM2 : 2 ≤ m - 2 := by omega
  have hM_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
  have hasympM : 0 < asympHalf (m - 2) := asympHalf_pos hM2
  have hasympm : 0 < asympHalf m := asympHalf_pos (by omega)
  have hMt := mul_saddleT_div_asympHalf a hM2
  have hLt : (⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) * saddleT a (m - 2) / asympHalf (m - 2) =
      ((⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m - 2 : ℕ) : ℝ)) * a := by
    calc (⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) * saddleT a (m - 2) / asympHalf (m - 2)
        = ((⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m - 2 : ℕ) : ℝ)) *
            (((m - 2 : ℕ) : ℝ) * saddleT a (m - 2) / asympHalf (m - 2)) := by
          field_simp [hM_pos.ne']
      _ = ((⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m - 2 : ℕ) : ℝ)) * a := by rw [hMt]
  have hsub_eq :
      (primeLogEulerSum (saddleT a (m - 2)) +
        (⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) * saddleT a (m - 2)) / (2 * asympHalf m) =
        (1 / 2 : ℝ) *
          (primeLogEulerSum (saddleT a (m - 2)) / asympHalf (m - 2) +
            ((⌊b * ((m - 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m - 2 : ℕ) : ℝ)) * a) *
          (asympHalf (m - 2) / asympHalf m) := by
    rw [← hLt]
    field_simp [hasympM.ne', hasympm.ne']
  rw [sub_div, sub_div, hsub_eq]

private lemma eventually_log_primePartitionCount_div_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      1 - ε ≤ Real.log (primePartitionCount m : ℝ) / (2 * asympHalf m) := by
  obtain ⟨η, hη_pos, hη_lt, hη_bound⟩ := exists_eta_for_lower_bound hε
  let a : ℝ := (Real.sqrt (1 - 2 * η))⁻¹
  let b : ℝ := (1 - 2 * η) / (1 + 2 * η)
  have h12η : 0 < 1 - 2 * η := by linarith
  have h1p2η : 0 < 1 + 2 * η := by linarith
  have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr h12η)
  have hb_pos : 0 < b := div_pos h12η h1p2η
  have hb_lt1 : b < 1 := (div_lt_one h1p2η).mpr (by linarith)
  have h1mη : 0 < 1 - η := by linarith
  have hlim_gt : 1 - ε < (1 / 2 : ℝ) * (a⁻¹ + b * a) := by
    have heq : (1 / 2 : ℝ) * (a⁻¹ + b * a) =
        (1 / 2 : ℝ) * Real.sqrt (1 - 2 * η) * (1 + (1 + 2 * η)⁻¹) := by
      have hsq : Real.sqrt (1 - 2 * η) ≠ 0 := (Real.sqrt_pos.mpr h12η).ne'
      have hba : b * a = Real.sqrt (1 - 2 * η) * (1 + 2 * η)⁻¹ := by
        dsimp [a, b]
        rw [div_eq_mul_inv, mul_assoc, mul_comm (1 + 2 * η)⁻¹, ← mul_assoc]
        congr 1
        conv_lhs => arg 1; rw [← Real.mul_self_sqrt h12η.le]
        rw [mul_assoc, mul_inv_cancel₀ hsq, mul_one]
      have hainv : a⁻¹ = Real.sqrt (1 - 2 * η) := inv_inv _
      rw [hainv, hba]
      ring
    linarith
  filter_upwards [Filter.eventually_ge_atTop 10, eventually_tail_exp_le hη_pos hη_lt,
    eventually_head_exp_le hη_pos hη_lt,
    (tendsto_lower_main_ratio ha_pos hb_pos).eventually (lt_mem_nhds hlim_gt)]
    with m hm htail hhead hmain
  have hM2 : 2 ≤ m - 2 := by omega
  let L : ℕ := ⌊b * ((m - 2 : ℕ) : ℝ)⌋₊
  have hLM : L ≤ m - 2 := by
    have hfl : (L : ℝ) ≤ b * ((m - 2 : ℕ) : ℝ) := Nat.floor_le (by positivity)
    have hM_nn : (0 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : (L : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := hfl.trans (by nlinarith)
    exact_mod_cast hle
  have ht_pos : 0 < saddleT a (m - 2) := saddleT_pos ha_pos hM2
  have hs_pos : 0 < saddleT ((1 - η) * a) (m - 2) := saddleT_pos (mul_pos h1mη ha_pos) hM2
  have hst : saddleT ((1 - η) * a) (m - 2) < saddleT a (m - 2) := by
    have heq : saddleT ((1 - η) * a) (m - 2) = (1 - η) * saddleT a (m - 2) := by
      dsimp [saddleT]; ring
    rw [heq]; nlinarith
  have htr : saddleT a (m - 2) < saddleT ((1 + η) * a) (m - 2) := by
    have heq : saddleT ((1 + η) * a) (m - 2) = (1 + η) * saddleT a (m - 2) := by
      dsimp [saddleT]; ring
    rw [heq]; nlinarith
  have h3 := exp_primeLogEulerSum_le_three_way hLM hs_pos hst htr
  have hsum_le : ∑ n ∈ Finset.range (m - 2 + 1), (primePartitionCount n : ℝ) ≤
      (m : ℝ) * (primePartitionCount m : ℝ) := by
    rw [show m - 2 + 1 = m - 1 by omega]
    exact sum_range_primePartitionCount_le (by omega)
  have hhalf :
      (1 / 2 : ℝ) * Real.exp (primeLogEulerSum (saddleT a (m - 2))) ≤
        Real.exp (-(L : ℝ) * saddleT a (m - 2)) * ((m : ℝ) * (primePartitionCount m : ℝ)) := by
    have hmid_le := mul_le_mul_of_nonneg_left hsum_le
      (Real.exp_pos (-(L : ℝ) * saddleT a (m - 2))).le
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hκ_pos : (0 : ℝ) < (primePartitionCount m : ℝ) := by
    exact_mod_cast (by have := primePartitionCount_pos_of_two_le (by omega : 2 ≤ m); omega :
      0 < primePartitionCount m)
  have hlog_ineq :
      primeLogEulerSum (saddleT a (m - 2)) + (L : ℝ) * saddleT a (m - 2) -
        Real.log 2 - Real.log (m : ℝ) ≤ Real.log (primePartitionCount m : ℝ) := by
    have h := Real.log_le_log (by positivity) hhalf
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub,
      Real.log_mul (Real.exp_pos _).ne' (mul_pos hm_pos hκ_pos).ne', Real.log_exp,
      Real.log_mul hm_pos.ne' hκ_pos.ne'] at h
    linarith
  have hden_pos : 0 < 2 * asympHalf m := mul_pos two_pos (asympHalf_pos (by omega))
  exact hmain.le.trans (div_le_div_of_nonneg_right hlog_ineq hden_pos.le)

/-! #### Part F: Main Asymptotic Theorem and Corollaries -/

/-- **Flajolet–Sedgewick / Brigham asymptotic for prime-part partitions** (Flajolet and
Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, Note VIII.26, p. 577;
Brigham, *Proc. Amer. Math. Soc.* 1 (1950), 182–191): the prime-part partition function
$\kappa(m)$ satisfies
$$\log \kappa(m) \sim 2\pi \sqrt{\frac{m}{3 \log m}} \qquad (m \to \infty).$$ -/
theorem flajolet_sedgewick_primePartitionCount_asymp :
    (fun m : ℕ ↦ Real.log (primePartitionCount m : ℝ)) ~[Filter.atTop]
      (fun m : ℕ ↦ 2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ)))) := by
  have hne : ∀ᶠ m : ℕ in Filter.atTop,
      2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ))) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    exact (asymp_denom_pos hm).ne'
  refine (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_log_primePartitionCount_div_le (half_pos hε),
    eventually_log_primePartitionCount_div_ge (half_pos hε)] with m hle hge
  have hden : 2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ))) = 2 * asympHalf m := by
    dsimp [asympHalf]
    ring
  dsimp only [Pi.div_apply]
  rw [hden, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The ratio $\log \kappa(m) / \bigl(2\pi \sqrt{m / (3 \log m)}\bigr)$ converges to $1$ as
$m \to \infty$. -/
theorem tendsto_log_primePartitionCount_div_sqrt :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.log (primePartitionCount m : ℝ) /
        (2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ)))))
      Filter.atTop (nhds 1) := by
  have hne : ∀ᶠ m : ℕ in Filter.atTop,
      2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ))) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    exact (asymp_denom_pos hm).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp
    flajolet_sedgewick_primePartitionCount_asymp

/-- The logarithm $\log \kappa(m)$ diverges to $+\infty$ as $m \to \infty$. -/
theorem tendsto_log_primePartitionCount_atTop :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (primePartitionCount m : ℝ))
      Filter.atTop Filter.atTop :=
  flajolet_sedgewick_primePartitionCount_asymp.tendsto_atTop_iff.mpr tendsto_asymp_rhs_atTop

/-- The prime-part partition count $\kappa(m)$ diverges to $+\infty$ as $m \to \infty$. -/
theorem tendsto_primePartitionCount_atTop :
    Filter.Tendsto primePartitionCount Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  have hlog : ∀ᶠ m : ℕ in Filter.atTop,
      Real.log ((b + 2 : ℕ) : ℝ) < Real.log (primePartitionCount m : ℝ) :=
    tendsto_log_primePartitionCount_atTop.eventually_gt_atTop _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlog
  refine ⟨N, fun m hm ↦ ?_⟩
  have hlt := hN m hm
  have hb2 : (1 : ℝ) < ((b + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < b + 2)
  have hlog_pos : 0 < Real.log (primePartitionCount m : ℝ) :=
    lt_trans (Real.log_pos hb2) hlt
  have hne : primePartitionCount m ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero, Real.log_zero] at hlog_pos
    exact lt_irrefl 0 hlog_pos
  have hpos : (0 : ℝ) < (primePartitionCount m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hcast : ((b + 2 : ℕ) : ℝ) < (primePartitionCount m : ℝ) :=
    (Real.log_lt_log_iff (by positivity) hpos).mp hlt
  have hnat : b + 2 < primePartitionCount m := by exact_mod_cast hcast
  omega

end Asymptotics

/-! ### Sharpness Against Unrestricted Partitions -/

section UnrestrictedSharpness

private def partsOfSubset (k : ℕ) (S : Finset (Fin k)) : Multiset ℕ :=
  (S.val.map fun i ↦ i.val + 1) + (S.val.map fun i ↦ 2 * k - i.val) +
    ((Finset.univ \ S).val.map fun _ ↦ 2 * k + 1)

private def partitionOfSubset (k : ℕ) (S : Finset (Fin k)) :
    Nat.Partition (k * (2 * k + 1)) where
  parts := partsOfSubset k S
  parts_pos := fun {p} hp ↦ by
    simp only [partsOfSubset, Multiset.mem_add, Multiset.mem_map, Finset.mem_val] at hp
    rcases hp with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · exact Nat.succ_pos _
    · have hi : i.val < k := i.isLt
      omega
    · exact Nat.succ_pos _
  parts_sum := by
    simp only [partsOfSubset, Multiset.sum_add]
    change (∑ i ∈ S, (i.val + 1)) + (∑ i ∈ S, (2 * k - i.val)) +
      (∑ _i ∈ Finset.univ \ S, (2 * k + 1)) = k * (2 * k + 1)
    rw [← Finset.sum_add_distrib]
    have hpair : ∑ i ∈ S, ((i.val + 1) + (2 * k - i.val)) = ∑ _i ∈ S, (2 * k + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.val < k := i.isLt
      omega
    rw [hpair, add_comm, Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_const,
      Finset.card_fin, smul_eq_mul]

private lemma mem_partsOfSubset_iff {k : ℕ} (S : Finset (Fin k)) (j : Fin k) :
    j.val + 1 ∈ partsOfSubset k S ↔ j ∈ S := by
  simp only [partsOfSubset, Multiset.mem_add, Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ((⟨i, hi, hij⟩ | ⟨i, _, hij⟩) | ⟨_, _, hij⟩)
    · have : i = j := Fin.ext (by omega)
      rwa [← this]
    · have hi_lt : i.val < k := i.isLt
      have hj_lt : j.val < k := j.isLt
      omega
    · have hj_lt : j.val < k := j.isLt
      omega
  · intro hj
    left; left
    exact ⟨j, hj, rfl⟩

/-- Explicit exponential lower bound on unrestricted partitions:
$2^k \le p(k(2k + 1))$ for every $k \in \mathbb{N}$. -/
theorem two_pow_le_card_partition (k : ℕ) :
    2 ^ k ≤ Fintype.card (Nat.Partition (k * (2 * k + 1))) := by
  have hinj : Function.Injective (partitionOfSubset k) := by
    intro S₁ S₂ heq
    ext j
    have hparts : partsOfSubset k S₁ = partsOfSubset k S₂ :=
      congrArg Nat.Partition.parts heq
    rw [← mem_partsOfSubset_iff S₁ j, ← mem_partsOfSubset_iff S₂ j, hparts]
  have hcard := Fintype.card_le_of_injective (partitionOfSubset k) hinj
  simpa [Fintype.card_finset, Fintype.card_fin] using hcard

private lemma tendsto_unrestricted_asymp_div_atZero :
    Filter.Tendsto
      (fun k : ℕ ↦ 2 * Real.pi *
        Real.sqrt (((k * (2 * k + 1) : ℕ) : ℝ) /
          (3 * Real.log ((k * (2 * k + 1) : ℕ) : ℝ))) / (k : ℝ))
      Filter.atTop (nhds 0) := by
  let m : ℕ → ℕ := fun k ↦ k * (2 * k + 1)
  have hm_atTop : Filter.Tendsto m Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k (by omega)) Filter.tendsto_id
  have hlog_atTop : Filter.Tendsto (fun k : ℕ ↦ Real.log (m k : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_atTop)
  have hupper : Filter.Tendsto
      (fun k : ℕ ↦ 2 * Real.pi * Real.sqrt (1 / Real.log (m k : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / Real.log (m k : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlog_atTop
    have hsqrt : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (1 / Real.log (m k : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [Real.sqrt_zero] using hinv.sqrt
    simpa [mul_zero] using hsqrt.const_mul (2 * Real.pi)
  have hle_zero : ∀ᶠ k : ℕ in Filter.atTop,
      0 ≤ 2 * Real.pi * Real.sqrt ((m k : ℝ) / (3 * Real.log (m k : ℝ))) / (k : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    exact div_nonneg (mul_nonneg hpi (Real.sqrt_nonneg _)) hk_pos.le
  have hle_upper : ∀ᶠ k : ℕ in Filter.atTop,
      2 * Real.pi * Real.sqrt ((m k : ℝ) / (3 * Real.log (m k : ℝ))) / (k : ℝ) ≤
        2 * Real.pi * Real.sqrt (1 / Real.log (m k : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hm2 : (1 : ℝ) < (m k : ℝ) := by
      have : 1 < m k := by
        dsimp [m]
        nlinarith
      exact_mod_cast this
    have hlog_pos : 0 < Real.log (m k : ℝ) := Real.log_pos hm2
    have hrad_nn : 0 ≤ (m k : ℝ) / (3 * Real.log (m k : ℝ)) := by positivity
    have hsq : Real.sqrt ((m k : ℝ) / (3 * Real.log (m k : ℝ))) / (k : ℝ) =
        Real.sqrt (((m k : ℝ) / (3 * Real.log (m k : ℝ))) / ((k : ℝ) ^ 2)) := by
      conv_lhs => rw [← Real.sqrt_sq hk_pos.le]
      exact (Real.sqrt_div hrad_nn ((k : ℝ) ^ 2)).symm
    have hrad_le : ((m k : ℝ) / (3 * Real.log (m k : ℝ))) / ((k : ℝ) ^ 2) ≤
        1 / Real.log (m k : ℝ) := by
      have hm_le : m k ≤ 3 * k ^ 2 := by
        dsimp [m]
        nlinarith
      have hm_cast : (m k : ℝ) ≤ 3 * (k : ℝ) ^ 2 := by exact_mod_cast hm_le
      rw [div_div, div_le_div_iff₀ (by positivity) hlog_pos]
      nlinarith
    rw [mul_div_assoc, hsq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_le) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hle_zero hle_upper

/-- The unrestricted partition function $p(m)$ does not satisfy the prime-part partition
asymptotic $\log p(m) \sim 2\pi \sqrt{m / (3 \log m)}$ as $m \to \infty$. -/
theorem not_log_card_partition_isEquivalent_primePartition_asymp :
    ¬ ((fun m : ℕ ↦ Real.log (Fintype.card (Nat.Partition m) : ℝ)) ~[Filter.atTop]
      (fun m : ℕ ↦ 2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ))))) := by
  intro hequiv
  let m : ℕ → ℕ := fun k ↦ k * (2 * k + 1)
  have hm_atTop : Filter.Tendsto m Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k (by omega)) Filter.tendsto_id
  obtain ⟨φ, hφ, heq⟩ := (hequiv.comp_tendsto hm_atTop).exists_eq_mul
  have hprod : Filter.Tendsto
      (fun k : ℕ ↦ φ k * (2 * Real.pi *
        Real.sqrt ((m k : ℝ) / (3 * Real.log (m k : ℝ))) / (k : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, m] using hφ.mul tendsto_unrestricted_asymp_div_atZero
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : ∀ᶠ k : ℕ in Filter.atTop,
      φ k * (2 * Real.pi * Real.sqrt ((m k : ℝ) / (3 * Real.log (m k : ℝ))) / (k : ℝ)) <
        Real.log 2 :=
    hprod.eventually_lt_const hlog2_pos
  have hle : ∀ᶠ k : ℕ in Filter.atTop,
      Real.log 2 ≤
        φ k * (2 * Real.pi * Real.sqrt ((m k : ℝ) / (3 * Real.log (m k : ℝ))) / (k : ℝ)) := by
    filter_upwards [heq, Filter.eventually_ge_atTop 1] with k hk heq_k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast heq_k
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hcard_ge : (2 : ℝ) ^ k ≤ (Fintype.card (Nat.Partition (m k)) : ℝ) := by
      exact_mod_cast two_pow_le_card_partition k
    have hlog_ge : (k : ℝ) * Real.log 2 ≤
        Real.log (Fintype.card (Nat.Partition (m k)) : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hpow_pos hcard_ge
    have hdiv : Real.log 2 ≤
        Real.log (Fintype.card (Nat.Partition (m k)) : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      linarith
    have hk_eq : Real.log (Fintype.card (Nat.Partition (m k)) : ℝ) =
        φ k * (2 * Real.pi * Real.sqrt ((m k : ℝ) / (3 * Real.log (m k : ℝ)))) := hk
    rw [hk_eq] at hdiv
    simpa [mul_div_assoc] using hdiv
  obtain ⟨k, hle_k, hlt_k⟩ := (hle.and hlt).exists
  exact not_lt_of_ge hle_k hlt_k

end UnrestrictedSharpness

end ArithmeticFunction
