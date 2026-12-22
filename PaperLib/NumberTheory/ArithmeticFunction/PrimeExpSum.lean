module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.ZetaValues

/-!
# Prime Exponential Sum and Logarithmic Euler-Product Asymptotics

This module defines the prime exponential sum $S(s) = \sum_{p \text{ prime}} e^{-ps}$ and the
logarithmic prime-partition Euler product sum $L(t) = \sum_{p \text{ prime}} -\log(1 - e^{-pt})$,
and proves their elementary small-parameter asymptotics as $s, t \to 0^+$ under standard Lean
axioms:

* `PaperLib.ArithmeticFunction.primeExpSum_eq_one_sub_exp_mul_tsum_primeCounting`:
  Abel summation identity $S(s) = (1 - e^{-s}) \sum_{m=0}^\infty \pi(m) e^{-ms}$.
* `PaperLib.ArithmeticFunction.tendsto_mul_log_inv_mul_primeExpSum`:
  $s \log(s^{-1}) S(s) \to 1$ as $s \to 0^+$.
* `PaperLib.ArithmeticFunction.primeLogEulerSum_eq_tsum_primeExpSum`:
  series expansion $L(t) = \sum_{j=0}^\infty (j + 1)^{-1} S((j + 1) t)$.
* `PaperLib.ArithmeticFunction.tendsto_mul_log_inv_mul_primeLogEulerSum`:
  $t \log(t^{-1}) L(t) \to \pi^2 / 6$ as $t \to 0^+$.

## References

* Snehal Shekatkar, Tian An Wong, *Shifts of the prime divisor function of Alladi and
  Erd\H{o}s*, arXiv:1710.10875 (2017) (source licensed under CC BY 4.0).
-/

open Filter Topology

namespace PaperLib.ArithmeticFunction

public section

/-- The prime exponential sum $S(s) = \sum_{p \text{ prime}} e^{-ps}$. -/
noncomputable def primeExpSum (s : ℝ) : ℝ :=
  ∑' n : ℕ, if n.Prime then Real.exp (-s * (n : ℝ)) else 0

/-- Unfolding lemma for `primeExpSum`. -/
theorem primeExpSum_def (s : ℝ) :
    primeExpSum s = ∑' n : ℕ, if n.Prime then Real.exp (-s * (n : ℝ)) else 0 := by
  rfl

/-- The logarithmic Euler-product sum $\sum_{p \text{ prime}} -\log(1 - e^{-pt})$. -/
noncomputable def primeLogEulerSum (t : ℝ) : ℝ :=
  ∑' n : ℕ, if n.Prime then -Real.log (1 - Real.exp (-t * (n : ℝ))) else 0

/-- Unfolding lemma for `primeLogEulerSum`. -/
theorem primeLogEulerSum_def (t : ℝ) :
    primeLogEulerSum t =
      ∑' n : ℕ, if n.Prime then -Real.log (1 - Real.exp (-t * (n : ℝ))) else 0 := by
  rfl

private lemma exp_neg_mul_nat (s : ℝ) (n : ℕ) :
    Real.exp (-s * (n : ℝ)) = Real.exp (-s) ^ n := by
  rw [← Real.exp_natCast_mul, mul_comm]

private lemma primeCounting_le_self (m : ℕ) : Nat.primeCounting m ≤ m := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, ← Nat.primesBelow_card_eq_primeCounting']
  have hsub : (m + 1).primesBelow ⊆ Finset.Icc 1 m := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.one_le, Nat.lt_succ_iff.mp hp.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma sum_range_succ_ite_prime (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), if n.Prime then (1 : ℝ) else 0) = (Nat.primeCounting m : ℝ) := by
  rw [Finset.sum_boole, Nat.primeCounting_eq_primeCounting'_succ,
    ← Nat.primesBelow_card_eq_primeCounting']
  congr 1

/-- For $s > 0$, the prime exponential series $\sum_{p \text{ prime}} e^{-ps}$ is summable. -/
theorem summable_ite_prime_exp {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ ↦ if n.Prime then Real.exp (-s * (n : ℝ)) else 0) := by
  have hgeom : Summable (fun n : ℕ ↦ Real.exp (-s) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
  · split_ifs
    · exact Real.exp_nonneg _
    · exact le_rfl
  · split_ifs
    · rw [exp_neg_mul_nat]
    · exact pow_nonneg (Real.exp_nonneg _) n

/-- The prime exponential sum is everywhere nonnegative. -/
theorem primeExpSum_nonneg (s : ℝ) : 0 ≤ primeExpSum s := by
  rw [primeExpSum_def]
  refine tsum_nonneg fun n ↦ ?_
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

/-- Elementary upper bound $S(s) \le s^{-1}$ for all $s > 0$. -/
theorem primeExpSum_le_inv {s : ℝ} (hs : 0 < s) : primeExpSum s ≤ s⁻¹ := by
  rw [primeExpSum_def]
  have hs_sum := summable_ite_prime_exp hs
  rw [hs_sum.tsum_eq_zero_add]
  simp only [Nat.not_prime_zero, ↓reduceIte, zero_add]
  have hr_nn : 0 ≤ Real.exp (-s) := Real.exp_nonneg _
  have hr_lt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hgeom : Summable (fun n : ℕ ↦ Real.exp (-s) * Real.exp (-s) ^ n) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hle : (∑' n : ℕ, if (n + 1).Prime then Real.exp (-s * ((n + 1 : ℕ) : ℝ)) else 0) ≤
      ∑' n : ℕ, Real.exp (-s) * Real.exp (-s) ^ n := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr hs_sum) hgeom
    split_ifs
    · rw [exp_neg_mul_nat, pow_succ']
    · exact mul_nonneg hr_nn (pow_nonneg hr_nn n)
  calc
    (∑' n : ℕ, if (n + 1).Prime then Real.exp (-s * ((n + 1 : ℕ) : ℝ)) else 0)
        ≤ ∑' n : ℕ, Real.exp (-s) * Real.exp (-s) ^ n := hle
    _ = Real.exp (-s) * (1 - Real.exp (-s))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
    _ = (Real.exp s - 1)⁻¹ := by
          have hexp_pos : 0 < Real.exp s := Real.exp_pos s
          have h1 : 1 - Real.exp (-s) ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
          have h2 : Real.exp s - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hs).ne'
          field_simp [h1, h2]
          rw [Real.exp_neg]
          field_simp [hexp_pos.ne']
    _ ≤ s⁻¹ := by
          have hsub : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
          exact inv_anti₀ hs hsub

/-- Abel summation identity expressing `primeExpSum` in terms of `Nat.primeCounting`. -/
theorem primeExpSum_eq_one_sub_exp_mul_tsum_primeCounting {s : ℝ} (hs : 0 < s) :
    primeExpSum s =
      (1 - Real.exp (-s)) * ∑' m : ℕ, (Nat.primeCounting m : ℝ) * Real.exp (-s * (m : ℝ)) := by
  set r : ℝ := Real.exp (-s)
  have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
  have hf_norm : Summable fun n : ℕ ↦ ‖if n.Prime then r ^ n else 0‖ := by
    have h := summable_ite_prime_exp hs
    refine h.congr fun n ↦ ?_
    rw [Real.norm_of_nonneg]
    · split_ifs
      · rw [exp_neg_mul_nat]
      · rfl
    · split_ifs
      · exact pow_nonneg hr_nn n
      · exact le_rfl
  have hg_norm : Summable fun k : ℕ ↦ ‖r ^ k‖ := by
    refine (summable_geometric_of_lt_one hr_nn hr_lt).congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg hr_nn k)]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  have hanti : ∀ m : ℕ,
      (∑ kl ∈ Finset.antidiagonal m, (if kl.1.Prime then r ^ kl.1 else 0) * r ^ kl.2) =
        (Nat.primeCounting m : ℝ) * r ^ m := by
    intro m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (if a.Prime then r ^ a else 0) * r ^ b)]
    have hterm : ∀ n ∈ Finset.range (m + 1),
        (if n.Prime then r ^ n else 0) * r ^ (m - n) =
          (if n.Prime then (1 : ℝ) else 0) * r ^ m := by
      intro n hn
      have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      split_ifs
      · rw [one_mul, ← pow_add, Nat.add_sub_cancel' hnm]
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_range_succ_ite_prime]
  have htsum_eq :
      (∑' n : ℕ, if n.Prime then r ^ n else 0) * (1 - r)⁻¹ =
        ∑' m : ℕ, (Nat.primeCounting m : ℝ) * r ^ m := by
    rw [← tsum_geometric_of_lt_one hr_nn hr_lt, hprod]
    exact tsum_congr hanti
  have hpes : primeExpSum s = ∑' n : ℕ, if n.Prime then r ^ n else 0 := by
    rw [primeExpSum_def]
    refine tsum_congr fun n ↦ ?_
    split_ifs
    · rw [exp_neg_mul_nat]
    · rfl
  have hpi :
      (∑' m : ℕ, (Nat.primeCounting m : ℝ) * Real.exp (-s * (m : ℝ))) =
        ∑' m : ℕ, (Nat.primeCounting m : ℝ) * r ^ m := by
    refine tsum_congr fun m ↦ ?_
    rw [exp_neg_mul_nat]
  rw [hpes, hpi, ← htsum_eq]
  field_simp [h1r]

/-! ### Asymptotic of `primeExpSum` as $s \to 0^+$ -/

private lemma summable_nat_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℕ ↦ (m : ℝ) * Real.exp (-s) ^ m) := by
  have hr : ‖Real.exp (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable

private lemma summable_primeCounting_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℕ ↦ (Nat.primeCounting m : ℝ) * Real.exp (-s) ^ m) := by
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) (summable_nat_mul_exp_neg hs)
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_nonneg _) m)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (primeCounting_le_self m))
      (pow_nonneg (Real.exp_nonneg _) m)

private lemma tendsto_div_exp_sub_one :
    Tendsto (fun s : ℝ ↦ s / (Real.exp s - 1)) (𝓝[>] 0) (𝓝 1) := by
  have hderiv := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at hderiv
  have hinv := hderiv.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt hs
  field_simp [hs0]

private lemma tendsto_log_inv_mul_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ Real.log s⁻¹ * s ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have h2 := h1.comp tendsto_inv_nhdsGT_zero
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hs.le, div_inv_eq_mul]

private lemma tendsto_rpow_neg_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ s ^ (-a)) (𝓝[>] 0) atTop := by
  have h := (tendsto_rpow_atTop ha).comp tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hs.le, Real.rpow_neg hs.le]

private lemma tendsto_log_inv_mul_exp_neg_half_rpow {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℝ ↦ Real.log s⁻¹ * Real.exp (-(1 / 2 : ℝ) * s ^ (-δ))) (𝓝[>] 0) (𝓝 0) := by
  have htop : Tendsto (fun s : ℝ ↦ s ^ (-δ)) (𝓝[>] 0) atTop := tendsto_rpow_neg_nhdsGT_zero hδ
  have hupper : Tendsto (fun s : ℝ ↦ δ⁻¹ * (s ^ (-δ) ^ (1 : ℝ) *
      Real.exp (-(1 / 2 : ℝ) * s ^ (-δ)))) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 2) (by norm_num)).comp htop
    simpa [mul_zero] using h0.const_mul δ⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hlog : 0 ≤ Real.log s⁻¹ := Real.log_nonneg (one_le_inv₀ hs.1 |>.mpr hs.2.le)
    exact mul_nonneg hlog (Real.exp_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hu_pos : 0 < s ^ (-δ) := Real.rpow_pos_of_pos hs.1 (-δ)
    have hlog_eq : Real.log (s ^ (-δ)) = δ * Real.log s⁻¹ := by
      rw [Real.log_rpow hs.1, Real.log_inv]
      ring
    have hlog_le : Real.log s⁻¹ ≤ δ⁻¹ * s ^ (-δ) := by
      have h1 : Real.log (s ^ (-δ)) ≤ s ^ (-δ) := by
        linarith [Real.log_le_sub_one_of_pos hu_pos]
      rw [hlog_eq] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at h2
    calc
      Real.log s⁻¹ * Real.exp (-(1 / 2 : ℝ) * s ^ (-δ))
          ≤ (δ⁻¹ * s ^ (-δ)) * Real.exp (-(1 / 2 : ℝ) * s ^ (-δ)) :=
            mul_le_mul_of_nonneg_right hlog_le (Real.exp_nonneg _)
      _ = δ⁻¹ * (s ^ (-δ) ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * s ^ (-δ))) := by
            rw [Real.rpow_one, mul_assoc]

private lemma eventually_primeCounting_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℝ, 2 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ (m : ℝ) →
      (1 - δ) * ((m : ℝ) / Real.log m) ≤ (Nat.primeCounting m : ℝ) ∧
        (Nat.primeCounting m : ℝ) ≤ (1 + δ) * ((m : ℝ) / Real.log m) := by
  have hlit := Nat.isEquivalent_primeCounting.isLittleO.bound hδ
  rw [Filter.eventually_atTop] at hlit
  obtain ⟨M, hM⟩ := hlit
  refine ⟨max M 2, le_max_right M 2, fun m hm ↦ ?_⟩
  have hmM : M ≤ (m : ℝ) := (le_max_left M 2).trans hm
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := (le_max_right M 2).trans hm
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hdiv_pos : 0 < (m : ℝ) / Real.log (m : ℝ) := div_pos (by linarith) hlog_pos
  have hbd := hM (m : ℝ) hmM
  dsimp only [Pi.sub_apply] at hbd
  rw [Nat.floor_natCast, Real.norm_eq_abs, Real.norm_of_nonneg hdiv_pos.le, abs_le] at hbd
  constructor <;> linarith

private lemma lower_tail_bound {s δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hδ1 : δ < 1) :
    s * Real.log s⁻¹ * (1 - Real.exp (-s)) *
      (∑ m ∈ Finset.range (⌊s ^ (-(1 - δ))⌋₊ + 1), (m : ℝ) * Real.exp (-s) ^ m) ≤
        4 * (Real.log s⁻¹ * s ^ (2 * δ)) := by
  set A : ℕ := ⌊s ^ (-(1 - δ))⌋₊
  have hr_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ Real.exp (-s) := Real.exp_nonneg _
  have h1r_le : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
  have hlog_nn : 0 ≤ Real.log s⁻¹ := Real.log_nonneg ((one_le_inv₀ hs0).mpr hs1.le)
  have hsum_le : (∑ m ∈ Finset.range (A + 1), (m : ℝ) * Real.exp (-s) ^ m) ≤ ((A : ℝ) + 1) ^ 2 := by
    have h1 : (∑ m ∈ Finset.range (A + 1), (m : ℝ) * Real.exp (-s) ^ m) ≤
        ∑ _m ∈ Finset.range (A + 1), ((A : ℝ) + 1) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hmA : (m : ℝ) ≤ (A : ℝ) + 1 := by
        exact_mod_cast (Finset.mem_range.mp hm).le
      calc
        (m : ℝ) * Real.exp (-s) ^ m ≤ (m : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr_nn hr_le) (Nat.cast_nonneg m)
        _ = (m : ℝ) := mul_one _
        _ ≤ (A : ℝ) + 1 := hmA
    have h2 : (∑ _m ∈ Finset.range (A + 1), ((A : ℝ) + 1)) = ((A : ℝ) + 1) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sq]
    exact h1.trans h2.le
  have hge1 : 1 ≤ s ^ (-(1 - δ)) := by
    rw [Real.rpow_neg hs0.le, ← Real.inv_rpow hs0.le]
    exact Real.one_le_rpow ((one_le_inv₀ hs0).mpr hs1.le) (by linarith)
  have hA1 : (A : ℝ) + 1 ≤ 2 * s ^ (-(1 - δ)) := by
    have hfl : (A : ℝ) ≤ s ^ (-(1 - δ)) := Nat.floor_le (Real.rpow_nonneg hs0.le _)
    linarith
  have hsq : ((A : ℝ) + 1) ^ 2 ≤ 4 * s ^ (-2 * (1 - δ)) := by
    calc
      ((A : ℝ) + 1) ^ 2 ≤ (2 * s ^ (-(1 - δ))) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) A]
      _ = 4 * (s ^ (-(1 - δ))) ^ (2 : ℕ) := by ring
      _ = 4 * s ^ (-2 * (1 - δ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
        ring_nf
  have hpow_mul : s * s * s ^ (-2 * (1 - δ)) = s ^ (2 * δ) := by
    have h1 : s * s = s ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
    rw [h1, ← Real.rpow_add hs0]
    congr 1
    ring
  calc
    s * Real.log s⁻¹ * (1 - Real.exp (-s)) *
        (∑ m ∈ Finset.range (A + 1), (m : ℝ) * Real.exp (-s) ^ m)
        ≤ s * Real.log s⁻¹ * s * (4 * s ^ (-2 * (1 - δ))) := by
          have hmul1 : s * Real.log s⁻¹ * (1 - Real.exp (-s)) ≤ s * Real.log s⁻¹ * s :=
            mul_le_mul_of_nonneg_left h1r_le (mul_nonneg hs0.le hlog_nn)
          have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (A + 1), (m : ℝ) * Real.exp (-s) ^ m :=
            Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hr_nn m)
          have hmul2 := mul_le_mul_of_nonneg_right hmul1 hsum_nn
          exact hmul2.trans (mul_le_mul_of_nonneg_left (hsum_le.trans hsq)
            (mul_nonneg (mul_nonneg hs0.le hlog_nn) hs0.le))
    _ = 4 * (Real.log s⁻¹ * (s * s * s ^ (-2 * (1 - δ)))) := by ring
    _ = 4 * (Real.log s⁻¹ * s ^ (2 * δ)) := by rw [hpow_mul]

private lemma upper_tail_bound {s δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    s * Real.log s⁻¹ * (1 - Real.exp (-s)) *
      (∑' k : ℕ, ((k + (⌊s ^ (-(1 + δ))⌋₊ + 1) : ℕ) : ℝ) *
        Real.exp (-s) ^ (k + (⌊s ^ (-(1 + δ))⌋₊ + 1))) ≤
        16 * (Real.log s⁻¹ * Real.exp (-(1 / 2 : ℝ) * s ^ (-δ))) := by
  set B : ℕ := ⌊s ^ (-(1 + δ))⌋₊
  set q : ℝ := Real.exp (-(s / 2))
  have hq_nn : 0 ≤ q := Real.exp_nonneg _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_le : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
  have hlog_nn : 0 ≤ Real.log s⁻¹ := Real.log_nonneg ((one_le_inv₀ hs0).mpr hs1.le)
  have hsum_orig := (summable_nat_add_iff (B + 1)).mpr (summable_nat_mul_exp_neg hs0)
  have hsum_q : Summable (fun m : ℕ ↦ (m : ℝ) * q ^ m) := summable_nat_mul_exp_neg (half_pos hs0)
  have hsum_q_shift := (summable_nat_add_iff (B + 1)).mpr hsum_q
  have hstep : ∀ k : ℕ,
      ((k + (B + 1) : ℕ) : ℝ) * Real.exp (-s) ^ (k + (B + 1)) ≤
        Real.exp (-(1 / 2 : ℝ) * s ^ (-δ)) *
          (((k + (B + 1) : ℕ) : ℝ) * q ^ (k + (B + 1))) := by
    intro k
    set m : ℕ := k + (B + 1)
    have hm_gt : s ^ (-(1 + δ)) < (m : ℝ) := by
      have h1 : s ^ (-(1 + δ)) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (B : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_left (B + 1) k
      linarith
    have hpow : Real.exp (-s) ^ m = Real.exp (-(s / 2) * (m : ℝ)) * q ^ m := by
      rw [← exp_neg_mul_nat, ← exp_neg_mul_nat, ← Real.exp_add]
      congr 1
      ring
    have hexp_le : Real.exp (-(s / 2) * (m : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * s ^ (-δ)) := by
      apply Real.exp_le_exp.mpr
      have hsm : s * s ^ (-(1 + δ)) = s ^ (-δ) := by
        calc
          s * s ^ (-(1 + δ)) = s ^ (1 : ℝ) * s ^ (-(1 + δ)) := by rw [Real.rpow_one]
          _ = s ^ ((1 : ℝ) + -(1 + δ)) := (Real.rpow_add hs0 _ _).symm
          _ = s ^ (-δ) := by congr 1; ring
      have h1 : (s / 2) * s ^ (-(1 + δ)) ≤ (s / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_gt.le (half_pos hs0).le
      have h2 : (s / 2) * s ^ (-(1 + δ)) = (1 / 2 : ℝ) * s ^ (-δ) := by
        rw [← hsm]; ring
      linarith
    rw [hpow]
    calc
      (m : ℝ) * (Real.exp (-(s / 2) * (m : ℝ)) * q ^ m)
          = Real.exp (-(s / 2) * (m : ℝ)) * ((m : ℝ) * q ^ m) := by ring
      _ ≤ Real.exp (-(1 / 2 : ℝ) * s ^ (-δ)) * ((m : ℝ) * q ^ m) :=
          mul_le_mul_of_nonneg_right hexp_le
            (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hq_nn m))
  have htail_le :
      (∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) * Real.exp (-s) ^ (k + (B + 1))) ≤
        Real.exp (-(1 / 2 : ℝ) * s ^ (-δ)) * (q / (1 - q) ^ 2) := by
    have h1 := Summable.tsum_le_tsum hstep hsum_orig (hsum_q_shift.mul_left _)
    rw [tsum_mul_left] at h1
    have h2 : (∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) * q ^ (k + (B + 1))) ≤
        ∑' m : ℕ, (m : ℝ) * q ^ m := by
      have hsplit := hsum_q.sum_add_tsum_nat_add (B + 1)
      have hfin_nn : 0 ≤ ∑ m ∈ Finset.range (B + 1), (m : ℝ) * q ^ m :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hq_nn m)
      linarith
    have hq_sum : (∑' m : ℕ, (m : ℝ) * q ^ m) = q / (1 - q) ^ 2 :=
      tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq_nn])
    rw [hq_sum] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
  have h1q_ge : s / 4 ≤ 1 - q := by
    have hexp_ge : 1 + s / 2 ≤ Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
    have hq_le' : q ≤ (1 + s / 2)⁻¹ := by
      change Real.exp (-(s / 2)) ≤ (1 + s / 2)⁻¹
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) hexp_ge
    have hpos : 0 < 1 + s / 2 := by linarith
    have hinv_le : (1 + s / 2)⁻¹ ≤ 1 - s / 4 :=
      (inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith)
    linarith
  have hfrac_le : q / (1 - q) ^ 2 ≤ 16 / s ^ 2 := by
    have hsq_ge : (s / 4) ^ 2 ≤ (1 - q) ^ 2 := by nlinarith
    have h1 : q / (1 - q) ^ 2 ≤ 1 / (1 - q) ^ 2 :=
      div_le_div_of_nonneg_right hq_lt.le (sq_nonneg _)
    have h2 : 1 / (1 - q) ^ 2 ≤ 1 / (s / 4) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hsq_ge
    have h3 : (1 : ℝ) / (s / 4) ^ 2 = 16 / s ^ 2 := by field_simp; ring
    linarith
  have htail_nn :
      0 ≤ ∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) * Real.exp (-s) ^ (k + (B + 1)) :=
    tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_nonneg _) _)
  calc
    s * Real.log s⁻¹ * (1 - Real.exp (-s)) *
        (∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) * Real.exp (-s) ^ (k + (B + 1)))
        ≤ s * Real.log s⁻¹ * s *
            (Real.exp (-(1 / 2 : ℝ) * s ^ (-δ)) * (16 / s ^ 2)) := by
          have hmul1 : s * Real.log s⁻¹ * (1 - Real.exp (-s)) ≤ s * Real.log s⁻¹ * s :=
            mul_le_mul_of_nonneg_left h1r_le (mul_nonneg hs0.le hlog_nn)
          have hbd := htail_le.trans (mul_le_mul_of_nonneg_left hfrac_le (Real.exp_nonneg _))
          exact (mul_le_mul_of_nonneg_right hmul1 htail_nn).trans
            (mul_le_mul_of_nonneg_left hbd (mul_nonneg (mul_nonneg hs0.le hlog_nn) hs0.le))
    _ = 16 * (Real.log s⁻¹ * Real.exp (-(1 / 2 : ℝ) * s ^ (-δ))) := by
          field_simp [hs0.ne']

private lemma split_tsum_range_Ioc_tail {f : ℕ → ℝ} (hf : Summable f) {A B : ℕ} (hAB : A ≤ B) :
    ∑' m : ℕ, f m =
      (∑ m ∈ Finset.range (A + 1), f m) + (∑ m ∈ Finset.Ioc A B, f m) +
        ∑' k : ℕ, f (k + (B + 1)) := by
  rw [← hf.sum_add_tsum_nat_add (B + 1)]
  congr 1
  have hdisj : Disjoint (Finset.range (A + 1)) (Finset.Ioc A B) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_range] at hm1
    rw [Finset.mem_Ioc] at hm2
    omega
  have hunion : Finset.range (A + 1) ∪ Finset.Ioc A B = Finset.range (B + 1) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma middle_range_primeCounting_bounds {s δ M₀ : ℝ}
    (hs0 : 0 < s) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlog_pos : 0 < Real.log s⁻¹)
    (hM₀2 : 2 ≤ M₀) (hM : M₀ ≤ s ^ (-(1 - δ)))
    (hM₀ : ∀ m : ℕ, M₀ ≤ (m : ℝ) →
      (1 - δ) * ((m : ℝ) / Real.log m) ≤ (Nat.primeCounting m : ℝ) ∧
        (Nat.primeCounting m : ℝ) ≤ (1 + δ) * ((m : ℝ) / Real.log m)) :
    ((1 - δ) / (1 + δ)) / Real.log s⁻¹ *
      (∑ m ∈ Finset.Ioc ⌊s ^ (-(1 - δ))⌋₊ ⌊s ^ (-(1 + δ))⌋₊, (m : ℝ) * Real.exp (-s) ^ m) ≤
      (∑ m ∈ Finset.Ioc ⌊s ^ (-(1 - δ))⌋₊ ⌊s ^ (-(1 + δ))⌋₊,
        (Nat.primeCounting m : ℝ) * Real.exp (-s) ^ m) ∧
    (∑ m ∈ Finset.Ioc ⌊s ^ (-(1 - δ))⌋₊ ⌊s ^ (-(1 + δ))⌋₊,
      (Nat.primeCounting m : ℝ) * Real.exp (-s) ^ m) ≤
      ((1 + δ) / (1 - δ)) / Real.log s⁻¹ *
        (∑ m ∈ Finset.Ioc ⌊s ^ (-(1 - δ))⌋₊ ⌊s ^ (-(1 + δ))⌋₊, (m : ℝ) * Real.exp (-s) ^ m) := by
  have hterm : ∀ m ∈ Finset.Ioc ⌊s ^ (-(1 - δ))⌋₊ ⌊s ^ (-(1 + δ))⌋₊,
      ((1 - δ) / (1 + δ)) / Real.log s⁻¹ * ((m : ℝ) * Real.exp (-s) ^ m) ≤
        (Nat.primeCounting m : ℝ) * Real.exp (-s) ^ m ∧
      (Nat.primeCounting m : ℝ) * Real.exp (-s) ^ m ≤
        ((1 + δ) / (1 - δ)) / Real.log s⁻¹ * ((m : ℝ) * Real.exp (-s) ^ m) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hm_gt : s ^ (-(1 - δ)) < (m : ℝ) := Nat.lt_of_floor_lt hm.1
    have hm_le : (m : ℝ) ≤ s ^ (-(1 + δ)) :=
      (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (Real.rpow_nonneg hs0.le _))
    have hm_M : M₀ ≤ (m : ℝ) := hM.trans hm_gt.le
    have hm_pos : 0 < (m : ℝ) := by linarith
    have hlog_lo : (1 - δ) * Real.log s⁻¹ ≤ Real.log (m : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hs0 _) hm_gt.le
      rw [Real.log_rpow hs0] at h1
      rw [Real.log_inv]
      linarith
    have hlog_hi : Real.log (m : ℝ) ≤ (1 + δ) * Real.log s⁻¹ := by
      have h1 := Real.log_le_log hm_pos hm_le
      rw [Real.log_rpow hs0] at h1
      rw [Real.log_inv]
      linarith
    have hlog_m_pos : 0 < Real.log (m : ℝ) := by nlinarith
    obtain ⟨hpi_lo, hpi_hi⟩ := hM₀ m hm_M
    have hlo_m : ((1 - δ) / (1 + δ)) / Real.log s⁻¹ * (m : ℝ) ≤ (Nat.primeCounting m : ℝ) := by
      have h1 : (m : ℝ) / ((1 + δ) * Real.log s⁻¹) ≤ (m : ℝ) / Real.log (m : ℝ) :=
        div_le_div_of_nonneg_left hm_pos.le hlog_m_pos hlog_hi
      have h2 : (1 - δ) * ((m : ℝ) / ((1 + δ) * Real.log s⁻¹)) =
          ((1 - δ) / (1 + δ)) / Real.log s⁻¹ * (m : ℝ) := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring
      have h3 : (1 - δ) * ((m : ℝ) / ((1 + δ) * Real.log s⁻¹)) ≤
          (1 - δ) * ((m : ℝ) / Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have hhi_m : (Nat.primeCounting m : ℝ) ≤ ((1 + δ) / (1 - δ)) / Real.log s⁻¹ * (m : ℝ) := by
      have h1 : (m : ℝ) / Real.log (m : ℝ) ≤ (m : ℝ) / ((1 - δ) * Real.log s⁻¹) :=
        div_le_div_of_nonneg_left hm_pos.le (by nlinarith) hlog_lo
      have h2 : (1 + δ) * ((m : ℝ) / ((1 - δ) * Real.log s⁻¹)) =
          ((1 + δ) / (1 - δ)) / Real.log s⁻¹ * (m : ℝ) := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring
      have h3 : (1 + δ) * ((m : ℝ) / Real.log (m : ℝ)) ≤
          (1 + δ) * ((m : ℝ) / ((1 - δ) * Real.log s⁻¹)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have hr_pow_nn : 0 ≤ Real.exp (-s) ^ m := pow_nonneg (Real.exp_nonneg _) m
    refine ⟨?_, ?_⟩
    · calc
        ((1 - δ) / (1 + δ)) / Real.log s⁻¹ * ((m : ℝ) * Real.exp (-s) ^ m)
            = (((1 - δ) / (1 + δ)) / Real.log s⁻¹ * (m : ℝ)) * Real.exp (-s) ^ m := by ring
        _ ≤ (Nat.primeCounting m : ℝ) * Real.exp (-s) ^ m :=
            mul_le_mul_of_nonneg_right hlo_m hr_pow_nn
    · calc
        (Nat.primeCounting m : ℝ) * Real.exp (-s) ^ m
            ≤ (((1 + δ) / (1 - δ)) / Real.log s⁻¹ * (m : ℝ)) * Real.exp (-s) ^ m :=
              mul_le_mul_of_nonneg_right hhi_m hr_pow_nn
        _ = ((1 + δ) / (1 - δ)) / Real.log s⁻¹ * ((m : ℝ) * Real.exp (-s) ^ m) := by ring
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ (hterm m hm).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ (hterm m hm).2

private lemma primeExpSum_eventually_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      (1 - δ) / (1 + δ) - δ ≤ s * Real.log s⁻¹ * primeExpSum s ∧
        s * Real.log s⁻¹ * primeExpSum s ≤ (1 + δ) / (1 - δ) + δ := by
  obtain ⟨M₀, hM₀2, hM₀⟩ := eventually_primeCounting_bounds hδ0
  have hmain_ev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      1 - δ / 4 ≤ s / (Real.exp s - 1) ∧ s / (Real.exp s - 1) ≤ 1 + δ / 4 := by
    have h := Metric.tendsto_nhds.mp tendsto_div_exp_sub_one (δ / 4) (by linarith)
    filter_upwards [h] with s hs
    rw [Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith, by linarith⟩
  have hlo_ev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      4 * (Real.log s⁻¹ * s ^ (2 * δ)) ≤ δ / 4 := by
    have h := (tendsto_log_inv_mul_rpow_nhdsGT_zero (by linarith : 0 < 2 * δ)).const_mul 4
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by linarith))
  have hhi_ev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      16 * (Real.log s⁻¹ * Real.exp (-(1 / 2 : ℝ) * s ^ (-δ))) ≤ δ / 4 := by
    have h := (tendsto_log_inv_mul_exp_neg_half_rpow hδ0).const_mul 16
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by linarith))
  have hM_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, M₀ ≤ s ^ (-(1 - δ)) :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : 0 < 1 - δ)).eventually (eventually_ge_atTop M₀)
  have he_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) :=
    Ioo_mem_nhdsGT (Real.exp_pos (-1))
  filter_upwards [hmain_ev, hlo_ev, hhi_ev, hM_ev, he_ev] with s hmain hlo hhi hM he
  have hs0 : 0 < s := he.1
  have hs_exp : s < Real.exp (-1) := he.2
  have hs1 : s < 1 := hs_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog_ge1 : 1 ≤ Real.log s⁻¹ := by
    have h1 : Real.exp 1 ≤ s⁻¹ := by
      rw [← inv_inv (Real.exp 1), ← Real.exp_neg]
      exact inv_anti₀ hs0 hs_exp.le
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log s⁻¹ := Real.log_le_log (Real.exp_pos 1) h1
  have hlog_pos : 0 < Real.log s⁻¹ := by linarith
  set r : ℝ := Real.exp (-s)
  have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs0)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  set A : ℕ := ⌊s ^ (-(1 - δ))⌋₊
  set B : ℕ := ⌊s ^ (-(1 + δ))⌋₊
  have hAB : A ≤ B := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le (by linarith))
  have hT_sum : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := summable_nat_mul_exp_neg hs0
  have hP_sum : Summable (fun m : ℕ ↦ (Nat.primeCounting m : ℝ) * r ^ m) :=
    summable_primeCounting_mul_exp_neg hs0
  have hT_eq : (∑' m : ℕ, (m : ℝ) * r ^ m) = r / (1 - r) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr_nn])
  have hT_main : s * (1 - r) * (∑' m : ℕ, (m : ℝ) * r ^ m) = s / (Real.exp s - 1) := by
    rw [hT_eq]
    have hexp_pos : 0 < Real.exp s := Real.exp_pos s
    have h2 : Real.exp s - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hs0).ne'
    change s * (1 - Real.exp (-s)) * (Real.exp (-s) / (1 - Real.exp (-s)) ^ 2) =
      s / (Real.exp s - 1)
    field_simp [h1r_pos.ne', h2]
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne']
  have hpes : primeExpSum s = (1 - r) * ∑' m : ℕ, (Nat.primeCounting m : ℝ) * r ^ m := by
    rw [primeExpSum_eq_one_sub_exp_mul_tsum_primeCounting hs0]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [exp_neg_mul_nat]
  set S_lo := ∑ m ∈ Finset.range (A + 1), (m : ℝ) * r ^ m
  set S_mid := ∑ m ∈ Finset.Ioc A B, (m : ℝ) * r ^ m
  set S_hi := ∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) * r ^ (k + (B + 1))
  set P_lo := ∑ m ∈ Finset.range (A + 1), (Nat.primeCounting m : ℝ) * r ^ m
  set P_mid := ∑ m ∈ Finset.Ioc A B, (Nat.primeCounting m : ℝ) * r ^ m
  set P_hi := ∑' k : ℕ, (Nat.primeCounting (k + (B + 1)) : ℝ) * r ^ (k + (B + 1))
  have hT_split : (∑' m : ℕ, (m : ℝ) * r ^ m) = S_lo + S_mid + S_hi :=
    split_tsum_range_Ioc_tail hT_sum hAB
  have hP_split : (∑' m : ℕ, (Nat.primeCounting m : ℝ) * r ^ m) = P_lo + P_mid + P_hi :=
    split_tsum_range_Ioc_tail hP_sum hAB
  have hS_lo_nn : 0 ≤ S_lo := Finset.sum_nonneg fun m _ ↦
    mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hr_nn m)
  have hS_hi_nn : 0 ≤ S_hi := tsum_nonneg fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nn _)
  have hP_lo_nn : 0 ≤ P_lo := Finset.sum_nonneg fun m _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nn m)
  have hP_hi_nn : 0 ≤ P_hi := tsum_nonneg fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nn _)
  have hP_lo_le : P_lo ≤ S_lo := Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (primeCounting_le_self m)) (pow_nonneg hr_nn m)
  have hP_hi_le : P_hi ≤ S_hi := Summable.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (primeCounting_le_self _))
      (pow_nonneg hr_nn _))
    ((summable_nat_add_iff (B + 1)).mpr hP_sum)
    ((summable_nat_add_iff (B + 1)).mpr hT_sum)
  have hP_mid_bounds :=
    middle_range_primeCounting_bounds hs0 hδ0 (by linarith) hlog_pos hM₀2 hM hM₀
  have hlo_bd : s * Real.log s⁻¹ * (1 - r) * S_lo ≤ δ / 4 :=
    (lower_tail_bound hs0 hs1 (by linarith only [hδ4])).trans hlo
  have hhi_bd : s * Real.log s⁻¹ * (1 - r) * S_hi ≤ δ / 4 :=
    (upper_tail_bound hs0 hs1).trans hhi
  have hlo_bd' : s * (1 - r) * S_lo ≤ δ / 4 := by
    have hnn : 0 ≤ s * (1 - r) * S_lo := mul_nonneg (mul_nonneg hs0.le h1r_pos.le) hS_lo_nn
    have h1 : s * (1 - r) * S_lo ≤ s * Real.log s⁻¹ * (1 - r) * S_lo := by
      calc
        s * (1 - r) * S_lo = 1 * (s * (1 - r) * S_lo) := (one_mul _).symm
        _ ≤ Real.log s⁻¹ * (s * (1 - r) * S_lo) := mul_le_mul_of_nonneg_right hlog_ge1 hnn
        _ = s * Real.log s⁻¹ * (1 - r) * S_lo := by ring
    exact h1.trans hlo_bd
  have hhi_bd' : s * (1 - r) * S_hi ≤ δ / 4 := by
    have hnn : 0 ≤ s * (1 - r) * S_hi := mul_nonneg (mul_nonneg hs0.le h1r_pos.le) hS_hi_nn
    have h1 : s * (1 - r) * S_hi ≤ s * Real.log s⁻¹ * (1 - r) * S_hi := by
      calc
        s * (1 - r) * S_hi = 1 * (s * (1 - r) * S_hi) := (one_mul _).symm
        _ ≤ Real.log s⁻¹ * (s * (1 - r) * S_hi) := mul_le_mul_of_nonneg_right hlog_ge1 hnn
        _ = s * Real.log s⁻¹ * (1 - r) * S_hi := by ring
    exact h1.trans hhi_bd
  have hc_pos : 0 ≤ s * Real.log s⁻¹ * (1 - r) :=
    mul_nonneg (mul_nonneg hs0.le hlog_pos.le) h1r_pos.le
  set L : ℝ := Real.log s⁻¹
  constructor
  · have hP_ge : ((1 - δ) / (1 + δ)) / L * S_mid ≤
        ∑' m : ℕ, (Nat.primeCounting m : ℝ) * r ^ m := by
      linarith only [hP_split, hP_mid_bounds.1, hP_lo_nn, hP_hi_nn]
    have hS_mid_eq : S_mid = (∑' m : ℕ, (m : ℝ) * r ^ m) - S_lo - S_hi := by
      linarith only [hT_split]
    have hcoef_le1 : (1 - δ) / (1 + δ) ≤ 1 := by
      rw [div_le_one (by linarith only [hδ0])]
      linarith only [hδ0]
    have hcoef_nn : 0 ≤ (1 - δ) / (1 + δ) :=
      div_nonneg (by linarith only [hδ4]) (by linarith only [hδ0])
    calc
      (1 - δ) / (1 + δ) - δ
          ≤ (1 - δ) / (1 + δ) * (1 - δ / 4 - δ / 4 - δ / 4) := by
            nlinarith only [hcoef_le1, hδ0]
      _ ≤ (1 - δ) / (1 + δ) *
            (s / (Real.exp s - 1) - s * (1 - r) * S_lo - s * (1 - r) * S_hi) := by
          apply mul_le_mul_of_nonneg_left _ hcoef_nn
          linarith only [hmain.1, hlo_bd', hhi_bd']
      _ = s * L * (1 - r) * (((1 - δ) / (1 + δ)) / L * S_mid) := by
          rw [hS_mid_eq, ← hT_main]
          field_simp [hlog_pos.ne']
      _ ≤ s * L * (1 - r) * (∑' m : ℕ, (Nat.primeCounting m : ℝ) * r ^ m) :=
          mul_le_mul_of_nonneg_left hP_ge hc_pos
      _ = s * L * primeExpSum s := by rw [hpes]; ring
  · have hS_mid_le : S_mid ≤ ∑' m : ℕ, (m : ℝ) * r ^ m := by
      linarith only [hT_split, hS_lo_nn, hS_hi_nn]
    have hcoef_nn : 0 ≤ (1 + δ) / (1 - δ) :=
      div_nonneg (by linarith only [hδ0]) (by linarith only [hδ4])
    have hcoef_le2 : (1 + δ) / (1 - δ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith only [hδ4])]
      linarith only [hδ4]
    have hP_le : (∑' m : ℕ, (Nat.primeCounting m : ℝ) * r ^ m) ≤
        S_lo + ((1 + δ) / (1 - δ)) / L * (∑' m : ℕ, (m : ℝ) * r ^ m) + S_hi := by
      have h1 : ((1 + δ) / (1 - δ)) / L * S_mid ≤
          ((1 + δ) / (1 - δ)) / L * (∑' m : ℕ, (m : ℝ) * r ^ m) :=
        mul_le_mul_of_nonneg_left hS_mid_le (div_nonneg hcoef_nn hlog_pos.le)
      linarith only [hP_split, hP_mid_bounds.2, hP_lo_le, hP_hi_le, h1]
    calc
      s * L * primeExpSum s
          = s * L * (1 - r) * (∑' m : ℕ, (Nat.primeCounting m : ℝ) * r ^ m) := by
            rw [hpes]; ring
      _ ≤ s * L * (1 - r) *
            (S_lo + ((1 + δ) / (1 - δ)) / L * (∑' m : ℕ, (m : ℝ) * r ^ m) + S_hi) :=
            mul_le_mul_of_nonneg_left hP_le hc_pos
      _ = s * L * (1 - r) * S_lo +
            (1 + δ) / (1 - δ) * (s / (Real.exp s - 1)) +
            s * L * (1 - r) * S_hi := by
            rw [← hT_main]
            field_simp [hlog_pos.ne']
      _ ≤ δ / 4 + (1 + δ) / (1 - δ) * (1 + δ / 4) + δ / 4 := by
            have hmid_mul : (1 + δ) / (1 - δ) * (s / (Real.exp s - 1)) ≤
                (1 + δ) / (1 - δ) * (1 + δ / 4) :=
              mul_le_mul_of_nonneg_left hmain.2 hcoef_nn
            linarith only [hlo_bd, hhi_bd, hmid_mul]
      _ ≤ (1 + δ) / (1 - δ) + δ := by
            nlinarith only [hcoef_le2, hδ0]

/-- Small-parameter asymptotic $s \log(s^{-1}) \sum_{p \text{ prime}} e^{-ps} \to 1$ as
$s \to 0^+$. -/
theorem tendsto_mul_log_inv_mul_primeExpSum :
    Filter.Tendsto (fun s : ℝ ↦ s * Real.log s⁻¹ * primeExpSum s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min (1 / 8 : ℝ) (ε / 6)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ4 : δ < 1 / 4 := lt_of_le_of_lt hδ8 (by norm_num)
  have hδε : δ ≤ ε / 6 := min_le_right _ _
  filter_upwards [primeExpSum_eventually_bounds hδ0 hδ4] with s hs
  rw [Real.dist_eq, abs_lt]
  have hupper : (1 + δ) / (1 - δ) + δ < 1 + ε := by
    have h1 : (1 + δ) / (1 - δ) ≤ 1 + 3 * δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hlower : 1 - ε < (1 - δ) / (1 + δ) - δ := by
    have h1 : 1 - 2 * δ ≤ (1 - δ) / (1 + δ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-! ### Logarithmic Euler-product sum and its asymptotic as $t \to 0^+$ -/

/-- For $t > 0$, the logarithmic Euler-product series $\sum_{p \text{ prime}} -\log(1 - e^{-pt})$
is summable. -/
theorem summable_ite_prime_neg_log {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ if n.Prime then -Real.log (1 - Real.exp (-t * (n : ℝ))) else 0) := by
  set r : ℝ := Real.exp (-t)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hdom : Summable (fun n : ℕ ↦ (1 - r)⁻¹ *
      (if n.Prime then Real.exp (-t * (n : ℝ)) else 0)) :=
    (summable_ite_prime_exp ht).mul_left (1 - r)⁻¹
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
  · split_ifs with hp
    · have hx_pos : 0 < Real.exp (-t * (n : ℝ)) := Real.exp_pos _
      have hx_lt1 : Real.exp (-t * (n : ℝ)) < 1 := by
        rw [Real.exp_lt_one_iff]
        have hn : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hp.one_le
        nlinarith
      have hlog : Real.log (1 - Real.exp (-t * (n : ℝ))) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith)
      linarith
    · exact le_rfl
  · split_ifs with hp
    · set x : ℝ := Real.exp (-t * (n : ℝ))
      have hx_pos : 0 < x := Real.exp_pos _
      have hx_le_r : x ≤ r := by
        apply Real.exp_le_exp.mpr
        have hn : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hp.one_le
        nlinarith
      have h1x_pos : 0 < 1 - x := by linarith
      have hlog_le : -Real.log (1 - x) ≤ x / (1 - x) := by
        have h1 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
        rw [Real.log_inv] at h1
        have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x_pos.ne']; ring
        linarith
      have hdiv_le : x / (1 - x) ≤ (1 - r)⁻¹ * x := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ h1r_pos (by linarith)) hx_pos.le
      exact hlog_le.trans hdiv_le
    · simp

/-- For $t > 0$, the logarithmic Euler-product sum is nonnegative. -/
theorem primeLogEulerSum_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ primeLogEulerSum t := by
  rw [primeLogEulerSum_def]
  refine tsum_nonneg fun n ↦ ?_
  split_ifs with hp
  · have hx_pos : 0 < Real.exp (-t * (n : ℝ)) := Real.exp_pos _
    have hx_lt1 : Real.exp (-t * (n : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hn : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hp.one_le
      nlinarith
    have hlog : Real.log (1 - Real.exp (-t * (n : ℝ))) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    linarith
  · exact le_rfl

private lemma summable_prime_exp_double {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ ↦
      if p.1.Prime then Real.exp (-t * (p.1 : ℝ)) ^ (p.2 + 1) / ((p.2 : ℝ) + 1) else 0) := by
  set r : ℝ := Real.exp (-t)
  have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hgeom : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr_nn hr_lt
  have hprod : Summable (fun p : ℕ × ℕ ↦ r ^ p.1 * r ^ p.2) :=
    hgeom.mul_of_nonneg hgeom (fun k ↦ pow_nonneg hr_nn k) (fun k ↦ pow_nonneg hr_nn k)
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hprod
  · split_ifs
    · exact div_nonneg (pow_nonneg (Real.exp_nonneg _) _) (by positivity)
    · exact le_rfl
  · split_ifs with hp
    · have h1 : Real.exp (-t * (p.1 : ℝ)) ^ (p.2 + 1) / ((p.2 : ℝ) + 1) ≤
          Real.exp (-t * (p.1 : ℝ)) ^ (p.2 + 1) :=
        div_le_self (pow_nonneg (Real.exp_nonneg _) _) (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
      have h2 : Real.exp (-t * (p.1 : ℝ)) ^ (p.2 + 1) ≤ r ^ p.1 * r ^ p.2 := by
        rw [exp_neg_mul_nat, ← pow_mul, ← pow_add]
        have hexp : p.1 + p.2 ≤ p.1 * (p.2 + 1) := by
          have hn : 1 ≤ p.1 := hp.one_le
          nlinarith
        exact pow_le_pow_of_le_one hr_nn hr_lt.le hexp
      exact h1.trans h2
    · exact mul_nonneg (pow_nonneg hr_nn p.1) (pow_nonneg hr_nn p.2)

/-- Series expansion expressing `primeLogEulerSum` as a weighted sum of `primeExpSum`. -/
theorem primeLogEulerSum_eq_tsum_primeExpSum {t : ℝ} (ht : 0 < t) :
    primeLogEulerSum t = ∑' j : ℕ, ((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t) := by
  let a : ℕ → ℕ → ℝ := fun n j ↦
    if n.Prime then Real.exp (-t * (n : ℝ)) ^ (j + 1) / ((j : ℝ) + 1) else 0
  have hdouble : Summable (Function.uncurry a) := summable_prime_exp_double ht
  have hrow : ∀ n : ℕ, (∑' j : ℕ, a n j) =
      if n.Prime then -Real.log (1 - Real.exp (-t * (n : ℝ))) else 0 := by
    intro n
    dsimp only [a]
    split_ifs with hp
    · have hx_abs : |Real.exp (-t * (n : ℝ))| < 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        have hn : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hp.one_le
        nlinarith
      exact (Real.hasSum_pow_div_log_of_abs_lt_one hx_abs).tsum_eq
    · simp
  have hcol : ∀ j : ℕ, (∑' n : ℕ, a n j) = ((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t) := by
    intro j
    rw [primeExpSum_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [a]
    split_ifs
    · rw [← Real.exp_natCast_mul, div_eq_mul_inv, mul_comm]
      congr 2
      push_cast
      ring
    · simp
  rw [primeLogEulerSum_def]
  calc
    (∑' n : ℕ, if n.Prime then -Real.log (1 - Real.exp (-t * (n : ℝ))) else 0)
        = ∑' n : ℕ, ∑' j : ℕ, a n j := tsum_congr (fun n ↦ (hrow n).symm)
    _ = ∑' j : ℕ, ∑' n : ℕ, a n j := hdouble.tsum_comm.symm
    _ = ∑' j : ℕ, ((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t) := tsum_congr hcol

private lemma hasSum_zeta_two_shift :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
  have h := hasSum_zeta_two
  have h0 : ((1 : ℝ) / (0 : ℕ) ^ 2) = 0 := by simp
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, h0, sub_zero] at h
  refine h.congr_fun fun j ↦ ?_
  push_cast
  rw [one_div]

private lemma summable_inv_mul_primeExpSum {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t)) := by
  have hdom : Summable (fun j : ℕ ↦ t⁻¹ * ((j + 1 : ℝ) ^ 2)⁻¹) :=
    hasSum_zeta_two_shift.summable.mul_left t⁻¹
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hdom
  · exact mul_nonneg (by positivity) (primeExpSum_nonneg _)
  · have hj_pos : 0 < (j + 1 : ℝ) := by positivity
    have hle := primeExpSum_le_inv (mul_pos hj_pos ht)
    calc
      ((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t)
          ≤ ((j + 1 : ℝ)⁻¹) * ((j + 1 : ℝ) * t)⁻¹ :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = t⁻¹ * ((j + 1 : ℝ) ^ 2)⁻¹ := by
            field_simp [hj_pos.ne', ht.ne']

private lemma tsum_tail_inv_sq_le (K : ℕ) (hK : 1 ≤ K) :
    (∑' k : ℕ, ((((k + K : ℕ) : ℝ) + 1) ^ 2)⁻¹) ≤ (K : ℝ)⁻¹ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have htel :
      HasSum (fun k : ℕ ↦ (((k + K : ℕ) : ℝ))⁻¹ - ((((k + K : ℕ) : ℝ) + 1))⁻¹) (K : ℝ)⁻¹ := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ N : ℕ,
          (∑ k ∈ Finset.range N, ((((k + K : ℕ) : ℝ))⁻¹ - ((((k + K : ℕ) : ℝ) + 1))⁻¹)) =
            (K : ℝ)⁻¹ - (((N + K : ℕ) : ℝ))⁻¹ := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hsum]
      have h0 : Tendsto (fun N : ℕ ↦ (((N + K : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + (K : ℝ))) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact (tendsto_inv_atTop_zero.comp h1).congr fun N ↦ by simp [Nat.cast_add]
      simpa using (tendsto_const_nhds (x := (K : ℝ)⁻¹)).sub h0
    · intro k
      have hk_pos : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by positivity
      exact sub_nonneg.mpr (inv_anti₀ hk_pos (by linarith))
  have hsum_lhs : Summable (fun k : ℕ ↦ ((((k + K : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff K).mpr hasSum_zeta_two_shift.summable
    simpa [Nat.cast_add, add_assoc] using h
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_lhs htel.summable
  have hk_pos : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by positivity
  have h1 : (((k + K : ℕ) : ℝ))⁻¹ - ((((k + K : ℕ) : ℝ) + 1))⁻¹ =
      ((((k + K : ℕ) : ℝ)) * ((((k + K : ℕ) : ℝ) + 1)))⁻¹ := by
    field_simp [hk_pos.ne']
    ring
  rw [h1]
  refine inv_anti₀ (by positivity) ?_
  nlinarith

private lemma tendsto_term_primeLogEulerSum (j : ℕ) :
    Tendsto
      (fun t : ℝ ↦ t * Real.log t⁻¹ * (((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t)))
      (𝓝[>] 0) (𝓝 (((j + 1 : ℝ) ^ 2)⁻¹)) := by
  set c : ℝ := (j + 1 : ℝ)
  have hc : 0 < c := by positivity
  have hct : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ c * t) := continuous_const.mul continuous_id
      have h0 : Tendsto (fun t : ℝ ↦ c * t) (𝓝 0) (𝓝 0) := by
        simpa [mul_zero] using hcont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hc ht
  have hpes : Tendsto (fun t : ℝ ↦ (c * t) * Real.log (c * t)⁻¹ * primeExpSum (c * t))
      (𝓝[>] 0) (𝓝 1) :=
    tendsto_mul_log_inv_mul_primeExpSum.comp hct
  have hlog_top : Tendsto (fun t : ℝ ↦ Real.log t⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hratio : Tendsto (fun t : ℝ ↦ Real.log t⁻¹ / Real.log (c * t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hdiv0 : Tendsto (fun t : ℝ ↦ Real.log c / Real.log t⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.log c / Real.log t⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
    have h1 : Tendsto (fun t : ℝ ↦ (1 - Real.log c / Real.log t⁻¹)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using hsub.inv₀ one_ne_zero
    refine h1.congr' ?_
    filter_upwards [hlog_top.eventually (eventually_gt_atTop (max 0 (Real.log c))),
      self_mem_nhdsWithin] with t ht ht0
    have hlt_pos : 0 < Real.log t⁻¹ := lt_of_le_of_lt (le_max_left _ _) ht
    have hlc_lt : Real.log c < Real.log t⁻¹ := lt_of_le_of_lt (le_max_right _ _) ht
    have hlog_eq : Real.log (c * t)⁻¹ = Real.log t⁻¹ - Real.log c := by
      rw [mul_inv, Real.log_mul (inv_ne_zero hc.ne') (inv_ne_zero ht0.ne'), Real.log_inv]
      ring
    rw [hlog_eq]
    set L : ℝ := Real.log t⁻¹
    have hsub_ne : L - Real.log c ≠ 0 := by linarith
    field_simp [hlt_pos.ne', hsub_ne]
  have hprod : Tendsto (fun t : ℝ ↦ (c ^ 2)⁻¹ *
      ((c * t) * Real.log (c * t)⁻¹ * primeExpSum (c * t)) *
      (Real.log t⁻¹ / Real.log (c * t)⁻¹)) (𝓝[>] 0) (𝓝 ((c ^ 2)⁻¹)) := by
    simpa [mul_one] using ((hpes.const_mul (c ^ 2)⁻¹).mul hratio)
  refine hprod.congr' ?_
  filter_upwards [hlog_top.eventually (eventually_gt_atTop (Real.log c)),
    self_mem_nhdsWithin] with t ht ht0
  have hlog_eq : Real.log (c * t)⁻¹ = Real.log t⁻¹ - Real.log c := by
    rw [mul_inv, Real.log_mul (inv_ne_zero hc.ne') (inv_ne_zero ht0.ne'), Real.log_inv]
    ring
  have hlog_ct_ne : Real.log (c * t)⁻¹ ≠ 0 := by linarith
  set Lc : ℝ := Real.log (c * t)⁻¹
  set L : ℝ := Real.log t⁻¹
  field_simp [hc.ne', hlog_ct_ne]

private lemma tendsto_sum_range_primeLogEulerSum (J : ℕ) :
    Tendsto
      (fun t : ℝ ↦ ∑ j ∈ Finset.range J,
        t * Real.log t⁻¹ * (((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t)))
      (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.range J, ((j + 1 : ℝ) ^ 2)⁻¹)) := by
  induction J with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (tendsto_term_primeLogEulerSum n)

private lemma primeLogEulerSum_mid_bound {t s₀ : ℝ} {J K : ℕ}
    (ht0 : 0 < t) (hlog_pos : 0 < Real.log t⁻¹) (hJK : J ≤ K)
    (hK_le : (K : ℝ) ≤ t ^ (-(1 / 2 : ℝ))) (hsqrt : t ^ (1 / 2 : ℝ) < s₀)
    (hs₀_bound : ∀ s : ℝ, 0 < s → s < s₀ → s * Real.log s⁻¹ * primeExpSum s ≤ 2) :
    (∑ j ∈ Finset.Ico J K,
        t * Real.log t⁻¹ * (((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t))) ≤
      4 * ∑' k : ℕ, (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹ := by
  have hterm : ∀ j ∈ Finset.Ico J K,
      t * Real.log t⁻¹ * (((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t)) ≤
        4 * ((j + 1 : ℝ) ^ 2)⁻¹ := by
    intro j hj
    have hjK : (j + 1 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp hj).2
    have hs_pos : 0 < (j + 1 : ℝ) * t := mul_pos (by positivity) ht0
    have hs_le_sqrt : (j + 1 : ℝ) * t ≤ t ^ (1 / 2 : ℝ) := by
      calc
        (j + 1 : ℝ) * t ≤ t ^ (-(1 / 2 : ℝ)) * t :=
          mul_le_mul_of_nonneg_right (hjK.trans hK_le) ht0.le
        _ = t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (1 / 2 : ℝ) := by norm_num
    have hs_lt : (j + 1 : ℝ) * t < s₀ := lt_of_le_of_lt hs_le_sqrt hsqrt
    have hbd := hs₀_bound ((j + 1 : ℝ) * t) hs_pos hs_lt
    have hlog_ge : (1 / 2 : ℝ) * Real.log t⁻¹ ≤ Real.log (((j + 1 : ℝ) * t)⁻¹) := by
      have hinv : t ^ (-(1 / 2 : ℝ)) ≤ ((j + 1 : ℝ) * t)⁻¹ := by
        rw [Real.rpow_neg ht0.le]
        exact inv_anti₀ hs_pos hs_le_sqrt
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos ht0 _) hinv
      rw [Real.log_rpow ht0] at h1
      rw [Real.log_inv]
      linarith
    have hlog_s_pos : 0 < Real.log (((j + 1 : ℝ) * t)⁻¹) := by linarith
    have hj_pos : 0 < (j + 1 : ℝ) := by positivity
    have hpes_le : primeExpSum ((j + 1 : ℝ) * t) ≤
        2 / (((j + 1 : ℝ) * t) * ((1 / 2 : ℝ) * Real.log t⁻¹)) := by
      calc
        primeExpSum ((j + 1 : ℝ) * t)
            ≤ 2 / (((j + 1 : ℝ) * t) * Real.log (((j + 1 : ℝ) * t)⁻¹)) := by
              rw [le_div_iff₀ (mul_pos hs_pos hlog_s_pos)]
              linarith
        _ ≤ 2 / (((j + 1 : ℝ) * t) * ((1 / 2 : ℝ) * Real.log t⁻¹)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hlog_ge hs_pos.le)
    set L : ℝ := Real.log t⁻¹
    calc
      t * L * (((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t))
          = t * L * ((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t) := by ring
      _ ≤ t * L * ((j + 1 : ℝ)⁻¹) *
            (2 / (((j + 1 : ℝ) * t) * ((1 / 2 : ℝ) * L))) :=
            mul_le_mul_of_nonneg_left hpes_le (by positivity)
      _ = 4 * ((j + 1 : ℝ) ^ 2)⁻¹ := by
            field_simp [ht0.ne', hlog_pos.ne', hj_pos.ne']
            ring
  have hsum1 :
      (∑ j ∈ Finset.Ico J K,
        t * Real.log t⁻¹ * (((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t))) ≤
      4 * ∑ j ∈ Finset.Ico J K, ((j + 1 : ℝ) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsum2 : (∑ j ∈ Finset.Ico J K, ((j + 1 : ℝ) ^ 2)⁻¹) ≤
      ∑' k : ℕ, (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹ := by
    have hshift : (∑ j ∈ Finset.Ico J K, ((j + 1 : ℝ) ^ 2)⁻¹) =
        ∑ k ∈ Finset.range (K - J), (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun j _ ↦ j - J) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨k + J, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Nat.sub_add_cancel hj.1]
    rw [hshift]
    have hsumm : Summable (fun k : ℕ ↦ (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹) := by
      have h := (summable_nat_add_iff J).mpr hasSum_zeta_two_shift.summable
      refine h.congr fun k ↦ ?_
      push_cast
      rfl
    exact hsumm.sum_le_tsum (Finset.range (K - J)) (fun k _ ↦ by positivity)
  linarith

/-- Small-parameter asymptotic $t \log(t^{-1}) \sum_{p \text{ prime}} -\log(1 - e^{-pt}) \to
\pi^2 / 6$ as $t \to 0^+$. -/
theorem tendsto_mul_log_inv_mul_primeLogEulerSum :
    Filter.Tendsto (fun t : ℝ ↦ t * Real.log t⁻¹ * primeLogEulerSum t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hzeta := hasSum_zeta_two_shift
  have htail_lim : Tendsto (fun J : ℕ ↦ ∑' k : ℕ, (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 := hzeta.tendsto_sum_nat
    have h2 : Tendsto (fun J : ℕ ↦ Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range J, ((j + 1 : ℝ) ^ 2)⁻¹)
        atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := Real.pi ^ 2 / 6)).sub h1
      rwa [sub_self] at hsub
    refine h2.congr fun J ↦ ?_
    have hsplit := hzeta.summable.sum_add_tsum_nat_add J
    rw [hzeta.tsum_eq] at hsplit
    have hcongr2 : (∑' k : ℕ, (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹) =
        ∑' k : ℕ, ((((k + J) : ℝ) + 1) ^ 2)⁻¹ := by
      refine tsum_congr fun k ↦ ?_
      push_cast
      rfl
    linarith [hsplit, hcongr2]
  obtain ⟨J, hJ⟩ := (htail_lim.eventually (gt_mem_nhds (by linarith : 0 < ε / 12))).exists
  have hpes_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, s * Real.log s⁻¹ * primeExpSum s ≤ 2 :=
    tendsto_mul_log_inv_mul_primeExpSum.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpes_ev
  obtain ⟨s₀, hs₀_pos, hs₀⟩ := hpes_ev
  have hs₀_bound : ∀ s : ℝ, 0 < s → s < s₀ → s * Real.log s⁻¹ * primeExpSum s ≤ 2 := by
    intro s hs1 hs2
    exact hs₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs1]; exact hs2) hs1
  have hhead_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |(∑ j ∈ Finset.range J,
          t * Real.log t⁻¹ * (((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t))) -
        (∑ j ∈ Finset.range J, ((j + 1 : ℝ) ^ 2)⁻¹)| < ε / 4 := by
    have h := Metric.tendsto_nhds.mp (tendsto_sum_range_primeLogEulerSum J) (ε / 4) (by linarith)
    filter_upwards [h] with t ht
    simpa [Real.dist_eq] using ht
  have hfar_lim : Tendsto (fun t : ℝ ↦ 2 * (Real.log t⁻¹ * t ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_log_inv_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  have hfar_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * (Real.log t⁻¹ * t ^ (1 / 2 : ℝ)) < ε / 3 :=
    hfar_lim.eventually (gt_mem_nhds (by linarith))
  have hsqrt_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ (1 / 2 : ℝ) < s₀ := by
    have h : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousWithinAt
        (s := Set.Ioi 0) (x := 0)
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hc.tendsto
    exact h.eventually (gt_mem_nhds hs₀_pos)
  have hK_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, max (J : ℝ) 2 ≤ t ^ (-(1 / 2 : ℝ)) :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (eventually_ge_atTop (max (J : ℝ) 2))
  have ht1_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hhead_ev, hfar_ev, hsqrt_ev, hK_ev, ht1_ev] with t hhead hfar hsqrt hK ht1
  have ht0 : 0 < t := ht1.1
  have ht_lt1 : t < 1 := ht1.2
  have hlog_pos : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ ht0).mpr ht_lt1)
  set K : ℕ := ⌊t ^ (-(1 / 2 : ℝ))⌋₊
  have hJK : J ≤ K := Nat.le_floor ((le_max_left _ _).trans hK)
  have hK2 : 2 ≤ K := Nat.le_floor ((le_max_right _ _).trans hK)
  have hK1 : 1 ≤ K := by omega
  let f : ℕ → ℝ := fun j ↦ t * Real.log t⁻¹ * (((j + 1 : ℝ)⁻¹) * primeExpSum ((j + 1 : ℝ) * t))
  have hf_sum : Summable f := (summable_inv_mul_primeExpSum ht0).mul_left (t * Real.log t⁻¹)
  have htsum_eq : t * Real.log t⁻¹ * primeLogEulerSum t = ∑' j : ℕ, f j := by
    rw [primeLogEulerSum_eq_tsum_primeExpSum ht0, ← tsum_mul_left]
  have hf_split : ∑' j : ℕ, f j =
      (∑ j ∈ Finset.range J, f j) + (∑ j ∈ Finset.Ico J K, f j) + ∑' k : ℕ, f (k + K) := by
    rw [← hf_sum.sum_add_tsum_nat_add K]
    congr 1
    have hdisj : Disjoint (Finset.range J) (Finset.Ico J K) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_range] at hj1
      rw [Finset.mem_Ico] at hj2
      omega
    have hunion : Finset.range J ∪ Finset.Ico J K = Finset.range K := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  have hmid_nn : 0 ≤ ∑ j ∈ Finset.Ico J K, f j :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg ht0.le hlog_pos.le) (mul_nonneg (by positivity) (primeExpSum_nonneg _))
  have hmid_le : (∑ j ∈ Finset.Ico J K, f j) < ε / 3 := by
    have hK_le : (K : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) := Nat.floor_le (Real.rpow_nonneg ht0.le _)
    have h1 := primeLogEulerSum_mid_bound ht0 hlog_pos hJK hK_le hsqrt hs₀_bound
    linarith
  have hfar_nn : 0 ≤ ∑' k : ℕ, f (k + K) :=
    tsum_nonneg fun k ↦
      mul_nonneg (mul_nonneg ht0.le hlog_pos.le) (mul_nonneg (by positivity) (primeExpSum_nonneg _))
  have hfar_lt : (∑' k : ℕ, f (k + K)) < ε / 3 := by
    have hsum_tail : Summable (fun k : ℕ ↦ Real.log t⁻¹ * ((((k + K : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
      have h := (summable_nat_add_iff K).mpr hzeta.summable
      refine (h.mul_left (Real.log t⁻¹)).congr fun k ↦ ?_
      push_cast
      rfl
    have hle1 : (∑' k : ℕ, f (k + K)) ≤
        Real.log t⁻¹ * ∑' k : ℕ, ((((k + K : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff K).mpr hf_sum) hsum_tail
      dsimp only [f]
      have hk_pos : 0 < (((k + K : ℕ) : ℝ) + 1) := by positivity
      have hpes := primeExpSum_le_inv (mul_pos hk_pos ht0)
      calc
        t * Real.log t⁻¹ * ((((k + K : ℕ) : ℝ) + 1)⁻¹ * primeExpSum ((((k + K : ℕ) : ℝ) + 1) * t))
            ≤ t * Real.log t⁻¹ *
                ((((k + K : ℕ) : ℝ) + 1)⁻¹ * ((((k + K : ℕ) : ℝ) + 1) * t)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpes (by positivity))
                (mul_nonneg ht0.le hlog_pos.le)
        _ = Real.log t⁻¹ * ((((k + K : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
              field_simp [ht0.ne', hk_pos.ne']
    have hle2 : Real.log t⁻¹ * (∑' k : ℕ, ((((k + K : ℕ) : ℝ) + 1) ^ 2)⁻¹) ≤
        Real.log t⁻¹ * (K : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (tsum_tail_inv_sq_le K hK1) hlog_pos.le
    have hK_ge : (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) ≤ (K : ℝ) := by
      have h1 : t ^ (-(1 / 2 : ℝ)) - 1 < (K : ℝ) := by
        linarith [Nat.lt_floor_add_one (t ^ (-(1 / 2 : ℝ)))]
      have h2 : (2 : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) := (le_max_right _ _).trans hK
      linarith
    have hinv_le : (K : ℝ)⁻¹ ≤ 2 * t ^ (1 / 2 : ℝ) := by
      have h1 : (K : ℝ)⁻¹ ≤ ((1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))⁻¹ :=
        inv_anti₀ (by positivity) hK_ge
      have h2 : ((1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))⁻¹ = 2 * t ^ (1 / 2 : ℝ) := by
        rw [mul_inv, Real.rpow_neg ht0.le, inv_inv]
        norm_num
      linarith
    have hle3 : Real.log t⁻¹ * (K : ℝ)⁻¹ ≤ 2 * (Real.log t⁻¹ * t ^ (1 / 2 : ℝ)) := by
      calc
        Real.log t⁻¹ * (K : ℝ)⁻¹ ≤ Real.log t⁻¹ * (2 * t ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le hlog_pos.le
        _ = 2 * (Real.log t⁻¹ * t ^ (1 / 2 : ℝ)) := by ring
    linarith
  have hzeta_split : Real.pi ^ 2 / 6 =
      (∑ j ∈ Finset.range J, ((j + 1 : ℝ) ^ 2)⁻¹) +
        ∑' k : ℕ, (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹ := by
    have h := hzeta.summable.sum_add_tsum_nat_add J
    rw [hzeta.tsum_eq] at h
    have hcongr : (∑' k : ℕ, (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹) =
        ∑' k : ℕ, ((((k + J) : ℝ) + 1) ^ 2)⁻¹ := by
      refine tsum_congr fun k ↦ ?_
      push_cast
      rfl
    linarith
  have hztail_nn : 0 ≤ ∑' k : ℕ, (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹ :=
    tsum_nonneg fun k ↦ by positivity
  rw [Real.dist_eq, htsum_eq, hf_split, hzeta_split]
  have habs :
      |(∑ j ∈ Finset.range J, f j) + (∑ j ∈ Finset.Ico J K, f j) + (∑' k : ℕ, f (k + K)) -
        ((∑ j ∈ Finset.range J, ((j + 1 : ℝ) ^ 2)⁻¹) +
          ∑' k : ℕ, (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹)| ≤
      |(∑ j ∈ Finset.range J, f j) - (∑ j ∈ Finset.range J, ((j + 1 : ℝ) ^ 2)⁻¹)| +
        (∑ j ∈ Finset.Ico J K, f j) + (∑' k : ℕ, f (k + K)) +
        (∑' k : ℕ, (((k + J : ℕ) + 1 : ℝ) ^ 2)⁻¹) := by
    rw [abs_le]
    have h1 := neg_abs_le ((∑ j ∈ Finset.range J, f j) -
      (∑ j ∈ Finset.range J, ((j + 1 : ℝ) ^ 2)⁻¹))
    have h2 := le_abs_self ((∑ j ∈ Finset.range J, f j) -
      (∑ j ∈ Finset.range J, ((j + 1 : ℝ) ^ 2)⁻¹))
    constructor <;> linarith
  linarith

end

end PaperLib.ArithmeticFunction
