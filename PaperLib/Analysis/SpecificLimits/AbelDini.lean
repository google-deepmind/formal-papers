module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Abel–Dini Convergence and Divergence Theorem

Given a sequence `x` of nonnegative real numbers whose series diverges (`¬ Summable x`), write
`s n` for its inclusive partial sums (`∑ i ∈ Finset.range (n + 1), x i` in the 0-indexed
convention, `∑ i ∈ Finset.Icc 1 n, x i` for 1-indexed sequences on `ℕ`, or
`∑ i ∈ Finset.Iic n, x i` on `ℕ+`). The **Abel–Dini theorem** (1828 / 1867) gives the exact
convergence/divergence dichotomy for the normalized power-weighted series `∑' n, x n / s n ^ α`:

* For `α ≤ 1`, the series `∑' n, x n / s n ^ α` **diverges** (`¬ Summable`). In particular,
  `∑' n, x n / s n` always diverges (`α = 1`).
* For `1 < α`, the series `∑' n, x n / s n ^ α` **converges** (`Summable`).

Thus the critical exponent threshold `1 < α` is universal across *all* divergent nonnegative real
series, regardless of how slowly or erratically their partial sums grow.

For `α ≤ 1`, divergence follows by grouping blocks `(k, m]` on which `s m > 2 * s k` (after passing
to a tail where `1 ≤ s k`), giving `∑ i ∈ Finset.Ioc k m, x i / s i ^ α > 1 / 2` and contradicting
Cauchy convergence of partial sums. For `1 < α`, choosing a positive integer `r` with
`1 / r < α - 1` and passing to a tail `N` with `1 ≤ s N`, the elementary polynomial inequality
`1 - y ^ r ≤ r * (1 - y)` for `y = (s m / s (m + 1)) ^ (1 / r) ∈ [0, 1]` yields the telescoping
majorant `x (m + 1) / s (m + 1) ^ α ≤ r * (s m ^ (-(1 / r)) - s (m + 1) ^ (-(1 / r)))` for all
`m ≥ N`. Passing to a tail `1 ≤ s N` is genuinely necessary: if initial partial sums lie below `1`,
the exponent inequality `s n ^ (α - 1) ≥ s n ^ (1 / r)` reverses and the initial `n = 0` term can
far exceed `(r + 1) / (x 0) ^ (1 / r)`, as shown by `x n = 1 / 100` at `α = 2, r = 2`.

## Main declarations

* `Real.not_summable_div_sum_range_succ_rpow_of_le_one`, `Real.not_summable_div_sum_range_succ`:
  divergence of `∑' n, x n / (∑ i ∈ Finset.range (n + 1), x i) ^ α` for `α ≤ 1` and at `α = 1`.
* `Real.summable_div_sum_range_succ_rpow_of_one_lt`: convergence for `1 < α`.
* `Real.summable_div_sum_range_succ_rpow_iff`: full Abel–Dini equivalence (`↔ 1 < α`) in the
  0-indexed `Finset.range (n + 1)` formulation.
* `Real.not_summable_div_sum_Icc_rpow_of_le_one`, `Real.not_summable_div_sum_Icc`,
  `Real.summable_div_sum_Icc_rpow_of_one_lt`, `Real.summable_div_sum_Icc_rpow_iff`:
  1-indexed `Finset.Icc 1 n` variants on `ℕ`.
* `Real.not_summable_div_sum_pnat_rpow_of_le_one`, `Real.not_summable_div_sum_pnat`,
  `Real.summable_div_sum_pnat_rpow_of_one_lt`, `Real.summable_div_sum_pnat_rpow_iff`:
  `ℕ+` variants with partial sums `∑ i ∈ Finset.Iic n, x i`.
* `Real.summable_one_div_sum_range_succ_iff`, `Real.not_summable_one_div_sum_range_succ`,
  `Real.summable_one_div_sum_range_succ_sq`, `Real.summable_harmonic_div_sum_rpow_iff`:
  corollaries for `x n = 1` (recovering the `p`-series threshold) and `x n = 1 / (n + 1)` (the
  harmonic partial sums).

## References

* Melvyn B. Nathanson, *Landau's converse to H\" older's inequality*, arXiv:2404.00843 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace Real

/-! ### Elementary partial-sum and polynomial helpers -/

section Helpers

private lemma sum_range_succ_nonneg {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (n : ℕ) :
    0 ≤ ∑ i ∈ range (n + 1), x i :=
  Finset.sum_nonneg fun i _ ↦ hx i

private lemma sum_range_succ_mono {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    Monotone (fun n ↦ ∑ i ∈ range (n + 1), x i) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
    fun i _ _ ↦ hx i

private lemma tendsto_sum_range_succ_atTop {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (hdiv : ¬ Summable x) :
    Tendsto (fun n ↦ ∑ i ∈ range (n + 1), x i) atTop atTop :=
  ((not_summable_iff_tendsto_nat_atTop_of_nonneg hx).mp hdiv).comp (tendsto_add_atTop_nat 1)

private lemma one_sub_pow_le_nat_mul_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (r : ℕ) :
    1 - y ^ r ≤ (r : ℝ) * (1 - y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hyr : y ^ r ≤ 1 := pow_le_one₀ hy0 hy1
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
    have hyr_mul : y ^ r * (1 - y) ≤ 1 * (1 - y) := mul_le_mul_of_nonneg_right hyr h1y
    have hid : 1 - y ^ (r + 1) = (1 - y ^ r) + y ^ r * (1 - y) := by
      rw [pow_succ]
      ring
    calc
      1 - y ^ (r + 1) = (1 - y ^ r) + y ^ r * (1 - y) := hid
      _ ≤ (r : ℝ) * (1 - y) + 1 * (1 - y) := add_le_add ih hyr_mul
      _ = ((r + 1 : ℕ) : ℝ) * (1 - y) := by push_cast; ring

private lemma sum_Ioc_eq_sum_range_sub {g : ℕ → ℝ} {k m : ℕ} (hkm : k ≤ m) :
    ∑ i ∈ Ioc k m, g i = ∑ i ∈ range (m + 1), g i - ∑ i ∈ range (k + 1), g i := by
  have hIoc : Ioc k m = Ico (k + 1) (m + 1) := by
    ext i
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hIoc, ← Finset.sum_range_add_sum_Ico g (Nat.add_le_add_right hkm 1)]
  ring

private lemma sum_range_succ_shift {x : ℕ → ℝ} (n : ℕ) :
    ∑ i ∈ range (n + 1), x (i + 1) = ∑ i ∈ Icc 1 (n + 1), x i := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' x 0 (n + 1) 1]
  simp only [zero_add, Finset.Ico_add_one_right_eq_Icc]

private lemma sum_Iic_pnat_eq_sum_range_succ (x : ℕ+ → ℝ) (m : ℕ) :
    ∑ i ∈ Iic (Nat.succPNat m), x i = ∑ k ∈ range (m + 1), x (Nat.succPNat k) := by
  refine Finset.sum_bij (fun i _ ↦ PNat.natPred i) (fun i hi ↦ ?_) (fun i _ j _ hij ↦ ?_)
    (fun k hk ↦ ?_) (fun i _ ↦ ?_)
  · simp only [mem_Iic] at hi
    rw [mem_range, Nat.lt_succ_iff]
    exact (PNat.natPred_le_natPred.mpr hi).trans_eq (Nat.natPred_succPNat m)
  · exact PNat.natPred_injective hij
  · rw [mem_range, Nat.lt_succ_iff] at hk
    refine ⟨Nat.succPNat k, ?_, Nat.natPred_succPNat k⟩
    simp only [mem_Iic]
    exact Nat.succPNat_le_succPNat.mpr hk
  · rw [PNat.succPNat_natPred]

end Helpers

/-! ### Core 0-indexed Abel–Dini theorem (`Finset.range (n + 1)`) -/

section RangeSucc

/-- **Abel–Dini divergence theorem**: if `x : ℕ → ℝ` is nonnegative and `¬ Summable x`, then for
every real exponent `α ≤ 1`, the normalized series
`∑' n, x n / (∑ i ∈ Finset.range (n + 1), x i) ^ α` diverges. -/
theorem not_summable_div_sum_range_succ_rpow_of_le_one {x : ℕ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hdiv : ¬ Summable x) {α : ℝ} (hα : α ≤ 1) :
    ¬ Summable (fun n ↦ x n / (∑ i ∈ Finset.range (n + 1), x i) ^ α) := by
  let s : ℕ → ℝ := fun n ↦ ∑ i ∈ range (n + 1), x i
  let f : ℕ → ℝ := fun n ↦ x n / (s n) ^ α
  intro hf
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦
    div_nonneg (hx n) (Real.rpow_nonneg (sum_range_succ_nonneg hx n) α)
  have hs_mono : Monotone s := sum_range_succ_mono hx
  have hs_top : Tendsto s atTop atTop := tendsto_sum_range_succ_atTop hx hdiv
  let S : ℝ := ∑' n, f n
  have hS_lim : Tendsto (fun N ↦ ∑ i ∈ range N, f i) atTop (𝓝 S) := hf.hasSum.tendsto_sum_nat
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_order.1 hS_lim).1 (S - 1 / 2) (by linarith))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hs_top.eventually_ge_atTop 1)
  let k : ℕ := max N₁ N₂
  have hk_sum : S - 1 / 2 < ∑ i ∈ range (k + 1), f i := hN₁ (k + 1) (by omega)
  have hk_one : 1 ≤ s k := hN₂ k (le_max_right N₁ N₂)
  obtain ⟨m, hm_gt, hkm⟩ := ((hs_top.eventually_gt_atTop (2 * s k)).and
    (eventually_ge_atTop k)).exists
  have h_upper : ∑ i ∈ Ioc k m, f i < 1 / 2 := by
    rw [sum_Ioc_eq_sum_range_sub hkm]
    have h_le_tsum : ∑ i ∈ range (m + 1), f i ≤ S :=
      hf.sum_le_tsum (range (m + 1)) fun i _ ↦ hf_nonneg i
    linarith
  have h_sm_pos : 0 < s m := by linarith
  have h_lower : 1 / 2 < ∑ i ∈ Ioc k m, f i := by
    have hterm : ∀ i ∈ Ioc k m, x i / s m ≤ f i := by
      intro i hi
      rw [mem_Ioc] at hi
      have hsi_ge1 : 1 ≤ s i := hk_one.trans (hs_mono hi.1.le)
      have hsi_pos : 0 < s i := by linarith
      have hsi_le_sm : s i ≤ s m := hs_mono hi.2
      have hrpow_le : (s i) ^ α ≤ s m := by
        calc
          (s i) ^ α ≤ (s i) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hsi_ge1 hα
          _ = s i := Real.rpow_one (s i)
          _ ≤ s m := hsi_le_sm
      exact div_le_div_of_nonneg_left (hx i) (Real.rpow_pos_of_pos hsi_pos α) hrpow_le
    have hsum_ge : (∑ i ∈ Ioc k m, x i) / s m ≤ ∑ i ∈ Ioc k m, f i := by
      simpa only [div_eq_mul_inv, Finset.sum_mul] using Finset.sum_le_sum hterm
    have hx_block : ∑ i ∈ Ioc k m, x i = s m - s k := sum_Ioc_eq_sum_range_sub hkm
    have hhalf : 1 / 2 < (s m - s k) / s m := by
      rw [lt_div_iff₀ h_sm_pos]
      linarith
    exact hhalf.trans_le (hx_block ▸ hsum_ge)
  linarith

/-- **Abel–Dini divergence theorem at exponent `1`**: if `x : ℕ → ℝ` is nonnegative and
`¬ Summable x`, then `∑' n, x n / ∑ i ∈ Finset.range (n + 1), x i` diverges. -/
theorem not_summable_div_sum_range_succ {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (hdiv : ¬ Summable x) :
    ¬ Summable (fun n ↦ x n / ∑ i ∈ Finset.range (n + 1), x i) := by
  simpa only [Real.rpow_one] using not_summable_div_sum_range_succ_rpow_of_le_one hx hdiv le_rfl

/-- **Abel–Dini convergence theorem**: if `x : ℕ → ℝ` is nonnegative and `¬ Summable x`, then for
every real exponent `1 < α`, the normalized series
`∑' n, x n / (∑ i ∈ Finset.range (n + 1), x i) ^ α` converges. -/
theorem summable_div_sum_range_succ_rpow_of_one_lt {x : ℕ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hdiv : ¬ Summable x) {α : ℝ} (hα : 1 < α) :
    Summable (fun n ↦ x n / (∑ i ∈ Finset.range (n + 1), x i) ^ α) := by
  let s : ℕ → ℝ := fun n ↦ ∑ i ∈ range (n + 1), x i
  let f : ℕ → ℝ := fun n ↦ x n / (s n) ^ α
  have hs_mono : Monotone s := sum_range_succ_mono hx
  have hs_top : Tendsto s atTop atTop := tendsto_sum_range_succ_atTop hx hdiv
  obtain ⟨r₀, hr₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hα)
  let r : ℕ := r₀ + 1
  let p : ℝ := 1 / (r : ℝ)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_lt : p < α - 1 := by
    dsimp only [p, r]
    push_cast
    exact hr₀
  have hpr : p * (r : ℝ) = 1 := by dsimp only [p]; field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_top.eventually_ge_atTop 1)
  have hN1 : 1 ≤ s N := hN N le_rfl
  rw [← _root_.summable_nat_add_iff (N + 1)]
  refine summable_of_sum_range_le (c := (r : ℝ) * (s N) ^ (-p))
    (fun k ↦ div_nonneg (hx _) (Real.rpow_nonneg (sum_range_succ_nonneg hx _) α)) fun M ↦ ?_
  have hterm : ∀ k : ℕ, f (k + (N + 1)) ≤
      (r : ℝ) * ((s (k + N)) ^ (-p) - (s (k + 1 + N)) ^ (-p)) := by
    intro k
    let m : ℕ := k + N
    have hsm_ge1 : 1 ≤ s m := hN1.trans (hs_mono (Nat.le_add_left N k))
    have hsm_pos : 0 < s m := by linarith
    have hs1_le : s m ≤ s (m + 1) := hs_mono (Nat.le_succ m)
    have hs1_ge1 : 1 ≤ s (m + 1) := hsm_ge1.trans hs1_le
    have hs1_pos : 0 < s (m + 1) := by linarith
    have hsucc : s (m + 1) = s m + x (m + 1) := Finset.sum_range_succ x (m + 1)
    have hx_eq : x (m + 1) = s (m + 1) - s m := by linarith
    have hrpow_split : (s (m + 1)) ^ α = s (m + 1) * (s (m + 1)) ^ (α - 1) := by
      calc
        (s (m + 1)) ^ α = (s (m + 1)) ^ (1 + (α - 1)) := by ring_nf
        _ = (s (m + 1)) ^ (1 : ℝ) * (s (m + 1)) ^ (α - 1) := Real.rpow_add hs1_pos 1 (α - 1)
        _ = s (m + 1) * (s (m + 1)) ^ (α - 1) := by rw [Real.rpow_one]
    have hden_ge : (s m) ^ p ≤ (s (m + 1)) ^ (α - 1) := by
      calc
        (s m) ^ p ≤ (s (m + 1)) ^ p := Real.rpow_le_rpow hsm_pos.le hs1_le hp_pos.le
        _ ≤ (s (m + 1)) ^ (α - 1) := Real.rpow_le_rpow_of_exponent_le hs1_ge1 hp_lt.le
    have hsmp_pos : 0 < (s m) ^ p := Real.rpow_pos_of_pos hsm_pos p
    have h_step1 : f (k + (N + 1)) ≤ (x (m + 1) / s (m + 1)) / (s m) ^ p := by
      have hm1 : k + (N + 1) = m + 1 := by dsimp only [m]; omega
      change x (k + (N + 1)) / (s (k + (N + 1))) ^ α ≤ _
      rw [hm1, hrpow_split, ← div_div]
      exact div_le_div_of_nonneg_left (div_nonneg (hx (m + 1)) hs1_pos.le) hsmp_pos hden_ge
    let y : ℝ := (s m / s (m + 1)) ^ p
    have hy0 : 0 ≤ y := Real.rpow_nonneg (div_nonneg hsm_pos.le hs1_pos.le) p
    have hy1 : y ≤ 1 :=
      Real.rpow_le_one (div_nonneg hsm_pos.le hs1_pos.le)
        ((div_le_one hs1_pos).mpr hs1_le) hp_pos.le
    have hyr : y ^ r = s m / s (m + 1) := by
      dsimp only [y]
      rw [← Real.rpow_natCast ((s m / s (m + 1)) ^ p) r,
        ← Real.rpow_mul (div_nonneg hsm_pos.le hs1_pos.le), hpr, Real.rpow_one]
    have h_poly : x (m + 1) / s (m + 1) ≤ (r : ℝ) * (1 - y) := by
      have hdiv_eq : x (m + 1) / s (m + 1) = 1 - s m / s (m + 1) := by
        rw [hx_eq]
        field_simp [hs1_pos.ne']
      rw [hdiv_eq, ← hyr]
      exact one_sub_pow_le_nat_mul_one_sub hy0 hy1 r
    have h_step2 : (x (m + 1) / s (m + 1)) / (s m) ^ p ≤ ((r : ℝ) * (1 - y)) / (s m) ^ p :=
      div_le_div_of_nonneg_right h_poly hsmp_pos.le
    have hs1p_pos : 0 < (s (m + 1)) ^ p := Real.rpow_pos_of_pos hs1_pos p
    have h_ident : ((r : ℝ) * (1 - y)) / (s m) ^ p =
        (r : ℝ) * ((s m) ^ (-p) - (s (m + 1)) ^ (-p)) := by
      have hy_div : y = (s m) ^ p / (s (m + 1)) ^ p :=
        Real.div_rpow hsm_pos.le hs1_pos.le p
      rw [hy_div, Real.rpow_neg hsm_pos.le, Real.rpow_neg hs1_pos.le]
      field_simp [hsmp_pos.ne', hs1p_pos.ne']
    have hm_succ : k + 1 + N = m + 1 := by dsimp only [m]; omega
    rw [hm_succ]
    exact h_step1.trans (h_step2.trans_eq h_ident)
  calc
    ∑ k ∈ range M, f (k + (N + 1))
      ≤ ∑ k ∈ range M, (r : ℝ) * ((s (k + N)) ^ (-p) - (s (k + 1 + N)) ^ (-p)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (r : ℝ) * ∑ k ∈ range M, ((s (k + N)) ^ (-p) - (s ((k + 1) + N)) ^ (-p)) := by
        rw [Finset.mul_sum]
    _ = (r : ℝ) * ((s (0 + N)) ^ (-p) - (s (M + N)) ^ (-p)) := by
        rw [Finset.sum_range_sub' (fun k ↦ (s (k + N)) ^ (-p)) M]
    _ ≤ (r : ℝ) * (s N) ^ (-p) := by
        rw [zero_add]
        refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
        exact sub_le_self _ (Real.rpow_nonneg (sum_range_succ_nonneg hx (M + N)) (-p))

/-- **Abel–Dini convergence/divergence equivalence**: if `x : ℕ → ℝ` is nonnegative and
`¬ Summable x`, then `∑' n, x n / (∑ i ∈ Finset.range (n + 1), x i) ^ α` converges if and only if
`1 < α`. -/
theorem summable_div_sum_range_succ_rpow_iff {x : ℕ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hdiv : ¬ Summable x) {α : ℝ} :
    Summable (fun n ↦ x n / (∑ i ∈ Finset.range (n + 1), x i) ^ α) ↔ 1 < α :=
  ⟨fun hs ↦ not_le.mp fun hα ↦ not_summable_div_sum_range_succ_rpow_of_le_one hx hdiv hα hs,
    fun hα ↦ summable_div_sum_range_succ_rpow_of_one_lt hx hdiv hα⟩

end RangeSucc

/-! ### 1-indexed variants (`Finset.Icc 1 n` and `ℕ+`) -/

section OneIndexed

/-- **1-indexed `Finset.Icc 1 n` Abel–Dini divergence theorem**: if `x : ℕ → ℝ` is nonnegative for
`n ≥ 1` and `¬ Summable (fun n ↦ x (n + 1))`, then `∑' n, x n / (∑ i ∈ Finset.Icc 1 n, x i) ^ α`
diverges for every `α ≤ 1`. -/
theorem not_summable_div_sum_Icc_rpow_of_le_one {x : ℕ → ℝ}
    (hx : ∀ n, 1 ≤ n → 0 ≤ x n) (hdiv : ¬ Summable (fun n ↦ x (n + 1)))
    {α : ℝ} (hα : α ≤ 1) :
    ¬ Summable (fun n ↦ x n / (∑ i ∈ Finset.Icc 1 n, x i) ^ α) := by
  rw [← _root_.summable_nat_add_iff 1]
  have heq : (fun n : ℕ ↦ x (n + 1) / (∑ i ∈ Icc 1 (n + 1), x i) ^ α) =
      fun n : ℕ ↦ x (n + 1) / (∑ i ∈ range (n + 1), x (i + 1)) ^ α := by
    ext n
    rw [sum_range_succ_shift]
  rw [heq]
  exact not_summable_div_sum_range_succ_rpow_of_le_one
    (fun n ↦ hx (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) hdiv hα

/-- **1-indexed `Finset.Icc 1 n` Abel–Dini divergence theorem at exponent `1`**: if `x : ℕ → ℝ` is
nonnegative for `n ≥ 1` and `¬ Summable (fun n ↦ x (n + 1))`, then
`∑' n, x n / ∑ i ∈ Finset.Icc 1 n, x i` diverges. -/
theorem not_summable_div_sum_Icc {x : ℕ → ℝ}
    (hx : ∀ n, 1 ≤ n → 0 ≤ x n) (hdiv : ¬ Summable (fun n ↦ x (n + 1))) :
    ¬ Summable (fun n ↦ x n / ∑ i ∈ Finset.Icc 1 n, x i) := by
  simpa only [Real.rpow_one] using not_summable_div_sum_Icc_rpow_of_le_one hx hdiv le_rfl

/-- **1-indexed `Finset.Icc 1 n` Abel–Dini convergence theorem**: if `x : ℕ → ℝ` is nonnegative for
`n ≥ 1` and `¬ Summable (fun n ↦ x (n + 1))`, then `∑' n, x n / (∑ i ∈ Finset.Icc 1 n, x i) ^ α`
converges for every `1 < α`. -/
theorem summable_div_sum_Icc_rpow_of_one_lt {x : ℕ → ℝ}
    (hx : ∀ n, 1 ≤ n → 0 ≤ x n) (hdiv : ¬ Summable (fun n ↦ x (n + 1)))
    {α : ℝ} (hα : 1 < α) :
    Summable (fun n ↦ x n / (∑ i ∈ Finset.Icc 1 n, x i) ^ α) := by
  rw [← _root_.summable_nat_add_iff 1]
  have heq : (fun n : ℕ ↦ x (n + 1) / (∑ i ∈ Icc 1 (n + 1), x i) ^ α) =
      fun n : ℕ ↦ x (n + 1) / (∑ i ∈ range (n + 1), x (i + 1)) ^ α := by
    ext n
    rw [sum_range_succ_shift]
  rw [heq]
  exact summable_div_sum_range_succ_rpow_of_one_lt
    (fun n ↦ hx (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) hdiv hα

/-- **1-indexed `Finset.Icc 1 n` Abel–Dini equivalence**: if `x : ℕ → ℝ` is nonnegative for `n ≥ 1`
and `¬ Summable (fun n ↦ x (n + 1))`, then `∑' n, x n / (∑ i ∈ Finset.Icc 1 n, x i) ^ α`
converges if and only if `1 < α`. -/
theorem summable_div_sum_Icc_rpow_iff {x : ℕ → ℝ}
    (hx : ∀ n, 1 ≤ n → 0 ≤ x n) (hdiv : ¬ Summable (fun n ↦ x (n + 1))) {α : ℝ} :
    Summable (fun n ↦ x n / (∑ i ∈ Finset.Icc 1 n, x i) ^ α) ↔ 1 < α :=
  ⟨fun hs ↦ not_le.mp fun hα ↦ not_summable_div_sum_Icc_rpow_of_le_one hx hdiv hα hs,
    fun hα ↦ summable_div_sum_Icc_rpow_of_one_lt hx hdiv hα⟩

/-- **`ℕ+` Abel–Dini divergence theorem**: if `x : ℕ+ → ℝ` is nonnegative and `¬ Summable x`, then
`∑' n : ℕ+, x n / (∑ i ∈ Finset.Iic n, x i) ^ α` diverges for every `α ≤ 1`. -/
theorem not_summable_div_sum_pnat_rpow_of_le_one {x : ℕ+ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hdiv : ¬ Summable x) {α : ℝ} (hα : α ≤ 1) :
    ¬ Summable (fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α) := by
  rw [← Equiv.pnatEquivNat.symm.summable_iff]
  have hdiv' : ¬ Summable (fun m : ℕ ↦ x (Nat.succPNat m)) := fun h ↦
    hdiv (Equiv.pnatEquivNat.symm.summable_iff.mp h)
  have heq : (fun m : ℕ ↦ x (Nat.succPNat m) / (∑ i ∈ Iic (Nat.succPNat m), x i) ^ α) =
      fun m : ℕ ↦ x (Nat.succPNat m) / (∑ k ∈ range (m + 1), x (Nat.succPNat k)) ^ α := by
    ext m
    rw [sum_Iic_pnat_eq_sum_range_succ]
  change ¬ Summable (fun m : ℕ ↦ x (Nat.succPNat m) / (∑ i ∈ Iic (Nat.succPNat m), x i) ^ α)
  rw [heq]
  exact not_summable_div_sum_range_succ_rpow_of_le_one
    (fun m ↦ hx (Nat.succPNat m)) hdiv' hα

/-- **`ℕ+` Abel–Dini divergence theorem at exponent `1`**: if `x : ℕ+ → ℝ` is nonnegative and
`¬ Summable x`, then `∑' n : ℕ+, x n / ∑ i ∈ Finset.Iic n, x i` diverges. -/
theorem not_summable_div_sum_pnat {x : ℕ+ → ℝ} (hx : ∀ n, 0 ≤ x n) (hdiv : ¬ Summable x) :
    ¬ Summable (fun n : ℕ+ ↦ x n / ∑ i ∈ Finset.Iic n, x i) := by
  simpa only [Real.rpow_one] using not_summable_div_sum_pnat_rpow_of_le_one hx hdiv le_rfl

/-- **`ℕ+` Abel–Dini convergence theorem**: if `x : ℕ+ → ℝ` is nonnegative and `¬ Summable x`,
then `∑' n : ℕ+, x n / (∑ i ∈ Finset.Iic n, x i) ^ α` converges for every `1 < α`. -/
theorem summable_div_sum_pnat_rpow_of_one_lt {x : ℕ+ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hdiv : ¬ Summable x) {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α) := by
  rw [← Equiv.pnatEquivNat.symm.summable_iff]
  have hdiv' : ¬ Summable (fun m : ℕ ↦ x (Nat.succPNat m)) := fun h ↦
    hdiv (Equiv.pnatEquivNat.symm.summable_iff.mp h)
  have heq : (fun m : ℕ ↦ x (Nat.succPNat m) / (∑ i ∈ Iic (Nat.succPNat m), x i) ^ α) =
      fun m : ℕ ↦ x (Nat.succPNat m) / (∑ k ∈ range (m + 1), x (Nat.succPNat k)) ^ α := by
    ext m
    rw [sum_Iic_pnat_eq_sum_range_succ]
  change Summable (fun m : ℕ ↦ x (Nat.succPNat m) / (∑ i ∈ Iic (Nat.succPNat m), x i) ^ α)
  rw [heq]
  exact summable_div_sum_range_succ_rpow_of_one_lt (fun m ↦ hx (Nat.succPNat m)) hdiv' hα

/-- **`ℕ+` Abel–Dini equivalence**: if `x : ℕ+ → ℝ` is nonnegative and `¬ Summable x`, then
`∑' n : ℕ+, x n / (∑ i ∈ Finset.Iic n, x i) ^ α` converges if and only if `1 < α`. -/
theorem summable_div_sum_pnat_rpow_iff {x : ℕ+ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hdiv : ¬ Summable x) {α : ℝ} :
    Summable (fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α) ↔ 1 < α :=
  ⟨fun hs ↦ not_le.mp fun hα ↦ not_summable_div_sum_pnat_rpow_of_le_one hx hdiv hα hs,
    fun hα ↦ summable_div_sum_pnat_rpow_of_one_lt hx hdiv hα⟩

end OneIndexed

/-! ### Corollaries for constant and harmonic series -/

section Corollaries

private lemma not_summable_const_pos {c : ℝ} (hc : 0 < c) : ¬ Summable (fun _ : ℕ ↦ c) := by
  intro hs
  have ht : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 0) := hs.tendsto_atTop_zero
  exact hc.ne' (tendsto_nhds_unique (tendsto_const_nhds (x := c)) ht)

/-- **Constant-one Abel–Dini corollary**: for `x n = 1`, whose partial sums are `n + 1`, the
Abel–Dini series `∑' n : ℕ, 1 / (∑ _i ∈ Finset.range (n + 1), 1) ^ α` converges if and only if
`1 < α`, recovering the classical `p`-series threshold. -/
theorem summable_one_div_sum_range_succ_iff {α : ℝ} :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (∑ _i ∈ Finset.range (n + 1), (1 : ℝ)) ^ α) ↔ 1 < α :=
  summable_div_sum_range_succ_rpow_iff (fun _ ↦ zero_le_one)
    (not_summable_const_pos zero_lt_one)

/-- Concrete divergence at `α = 1` for the constant-one sequence `x n = 1`. -/
theorem not_summable_one_div_sum_range_succ :
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / ∑ _i ∈ Finset.range (n + 1), (1 : ℝ)) := by
  simpa only [Real.rpow_one] using
    (summable_one_div_sum_range_succ_iff (α := 1)).not.mpr (lt_irrefl (1 : ℝ))

/-- Concrete convergence at `α = 2` for the constant-one sequence `x n = 1`. -/
theorem summable_one_div_sum_range_succ_sq :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (∑ _i ∈ Finset.range (n + 1), (1 : ℝ)) ^ (2 : ℕ)) := by
  simpa only [Real.rpow_ofNat] using
    summable_one_div_sum_range_succ_iff.mpr (by norm_num : (1 : ℝ) < 2)

/-- **Harmonic partial-sum Abel–Dini corollary**: for `x n = 1 / (n + 1 : ℝ)`, whose partial sums
are the harmonic numbers `H_{n + 1} = ∑ i ∈ Finset.range (n + 1), 1 / (i + 1 : ℝ)`, the series
`∑' n, (1 / (n + 1)) / H_{n + 1} ^ α` converges if and only if `1 < α`. -/
theorem summable_harmonic_div_sum_rpow_iff {α : ℝ} :
    Summable (fun n : ℕ ↦
      (1 / (n + 1 : ℝ)) / (∑ i ∈ Finset.range (n + 1), (1 / (i + 1 : ℝ))) ^ α) ↔ 1 < α := by
  refine summable_div_sum_range_succ_rpow_iff (fun n ↦ by positivity) ?_
  intro hs
  exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff 1).mp (by
    simpa only [Nat.cast_add, Nat.cast_one] using hs))

end Corollaries

end Real
