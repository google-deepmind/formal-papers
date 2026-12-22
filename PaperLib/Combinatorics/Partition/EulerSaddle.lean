module

public import PaperLib.Combinatorics.Partition.EulerLog

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Saddle-Point Asymptotics and Uniform Partition Ratio Bounds

Develops the elementary Hayman saddle-point analysis of Euler's integer-partition generating
function on the open unit disc, building on `PaperLib.Combinatorics.Partition.EulerLog` under
standard Lean axioms only (requiring no modular forms or Dedekind eta function).

## Main declarations

- `Nat.Partition.exists_abs_eulerMean_sub_le`, `Nat.Partition.tendsto_eulerVar_mul_pow`:
  quantitative asymptotics $a(e^{-d}) = \pi^2 / (6 d^2) + O(d^{-1})$ and
  $d^3 b(e^{-d}) \to \pi^2 / 3$ as $d \searrow 0$.
- `Nat.Partition.exists_integral_norm_eulerEval_le`: $L^1$ circle-integral bound
  $\int_{-\pi}^{\pi} \|P(r e^{i\theta})\|\, d\theta \le C\,\mathrm{Re}(P(r)) / \sqrt{b(r)}$ as
  $r \nearrow 1$.
- `Nat.Partition.card_partition_div_uniform_cutoff`: uniform ratio asymptotic
  $p(n - s) / p(n) = (1 + o(1)) e^{-s \pi / \sqrt{6 n}}$ uniformly for $0 \le s \le n^{2/3}$.
- `Nat.Partition.card_partition_div_le_two_mul_exp`,
  `Nat.Partition.exists_card_partition_div_le_exp`: global exponential upper bound
  $p(n - s) / p(n) \le C e^{-s \pi / \sqrt{6 n}}$ for all $s \le n$.

## References

* Ljuben Mutafchiev, *Large Parts of Random Plane Partitions: a Poisson Limit Theorem*,
  arXiv:2003.11577 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Nat.Partition

/-! ### Quantitative asymptotics for `eulerMean` and `eulerVar` -/

private lemma summable_inv_nat_add_one_sq' :
    Summable fun m : ℕ ↦ (((m + 1 : ℝ) ^ 2)⁻¹ : ℝ) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    Nat.succ_injective
  exact h.congr fun m ↦ by simp [one_div]

private lemma tsum_inv_nat_add_one_sq' :
    ∑' m : ℕ, (((m + 1 : ℝ) ^ 2)⁻¹ : ℝ) = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.tsum_eq
  rw [hasSum_zeta_two.summable.tsum_eq_zero_add] at h
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    zero_add] at h
  rw [← h]
  refine tsum_congr fun m ↦ ?_
  simp [one_div]

private lemma exp_neg_div_one_sub_pow_le' {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 0 < m) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ m ≤ (m : ℝ) ^ m / u ^ m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have h2 : u / (m : ℝ) ≤ Real.exp (u / (m : ℝ)) * (1 - Real.exp (-u)) := by
    have ha : u / (m : ℝ) + 1 ≤ Real.exp (u / (m : ℝ)) := Real.add_one_le_exp (u / (m : ℝ))
    have hb : Real.exp (u / (m : ℝ) + (-u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [_root_.div_le_self hu.le hm1]
    rw [mul_sub, mul_one, ← Real.exp_add]
    linarith
  have hpow : (u / (m : ℝ)) ^ m ≤ (Real.exp (u / (m : ℝ)) * (1 - Real.exp (-u))) ^ m :=
    pow_le_pow_left₀ (by positivity) h2 m
  rw [div_pow, mul_pow, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hmR.ne',
    div_le_iff₀ (pow_pos hmR m)] at hpow
  rw [div_le_div_iff₀ (pow_pos h1 m) (pow_pos hu m)]
  calc Real.exp (-u) * u ^ m
      ≤ Real.exp (-u) * (Real.exp u * (1 - Real.exp (-u)) ^ m * (m : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-u)).le
    _ = (m : ℝ) ^ m * (1 - Real.exp (-u)) ^ m := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        ring

private lemma exp_taylor3_remainder {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let a := u + u ^ 2 / 2 + u ^ 3 / 6
    0 ≤ Real.exp u - (1 + a) ∧ Real.exp u - (1 + a) ≤ u ^ 4 := by
  dsimp only
  have hlo := Real.sum_le_exp_of_nonneg hu0 4
  have hhi := Real.exp_bound' hu0 hu1 (by norm_num : 0 < 4)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hlo hhi
  exact ⟨by linarith, by linarith [pow_nonneg hu0 4]⟩

private noncomputable def eulerMeanKernel (u : ℝ) : ℝ :=
  Real.exp (-u) / (1 - Real.exp (-u)) ^ 2

private noncomputable def eulerVarKernel (u : ℝ) : ℝ :=
  u * (Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3)

private lemma abs_eulerMeanKernel_sub_le {u : ℝ} (hu : 0 < u) :
    |eulerMeanKernel u - 1 / u ^ 2| ≤ 14 / (1 + u ^ 2) := by
  by_cases hu1 : u ≤ 1
  · have he1 : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
    have h1e : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
    have hrew : eulerMeanKernel u = Real.exp u / (Real.exp u - 1) ^ 2 := by
      simp only [eulerMeanKernel, Real.exp_neg]
      field_simp [(Real.exp_pos u).ne', he1.ne', h1e.ne']
    set a := u + u ^ 2 / 2 + u ^ 3 / 6
    set r := Real.exp u - (1 + a)
    obtain ⟨hr0, hr4⟩ := exp_taylor3_remainder hu.le hu1
    have hre : Real.exp u = 1 + a + r := by simp [r]
    have har : a + r = Real.exp u - 1 := by linarith
    have hnum_eq : Real.exp u / (Real.exp u - 1) ^ 2 - 1 / u ^ 2 =
        (u ^ 2 * (1 + a + r) - (a + r) ^ 2) / (u ^ 2 * (Real.exp u - 1) ^ 2) := by
      rw [hre, show 1 + a + r - 1 = a + r by ring]
      field_simp [(har ▸ he1).ne', (pow_pos hu 2).ne']
    have hle1 : ∀ k : ℕ, u ^ k ≤ 1 := fun k ↦ pow_le_one₀ hu.le hu1
    have ha0 : 0 ≤ a := by simp only [a]; positivity
    have ha_le : a ≤ 2 * u := by
      have h2 : u ^ 2 ≤ u := by nlinarith
      have h3 : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
      simp only [a]; linarith
    have hmain : |u ^ 2 * (1 + a) - a ^ 2| ≤ u ^ 4 := by
      have hpoly : u ^ 2 * (1 + a) - a ^ 2 = -u ^ 4 * (1 / 12 + u ^ 2 / 36) := by
        simp only [a]; ring
      rw [hpoly, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hu.le 4),
        abs_of_nonneg (by positivity)]
      nlinarith [hle1 2, pow_nonneg hu.le 4]
    have hrem : |u ^ 2 * (1 + a + r) - (a + r) ^ 2 - (u ^ 2 * (1 + a) - a ^ 2)| ≤ 6 * u ^ 4 := by
      have hfac : u ^ 2 * (1 + a + r) - (a + r) ^ 2 - (u ^ 2 * (1 + a) - a ^ 2) =
          r * (u ^ 2 - 2 * a - r) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hr0]
      have hinner : |u ^ 2 - 2 * a - r| ≤ 6 := by
        have hr4' : r ≤ u ^ 4 := hr4
        rw [abs_le]
        constructor <;> linarith [hle1 2, hle1 4, sq_nonneg u]
      calc r * |u ^ 2 - 2 * a - r| ≤ u ^ 4 * 6 :=
            mul_le_mul hr4 hinner (abs_nonneg _) (by positivity)
        _ = 6 * u ^ 4 := by ring
    have hnum : |u ^ 2 * (1 + a + r) - (a + r) ^ 2| ≤ 7 * u ^ 4 := by
      have htri := abs_add_le (u ^ 2 * (1 + a + r) - (a + r) ^ 2 - (u ^ 2 * (1 + a) - a ^ 2))
        (u ^ 2 * (1 + a) - a ^ 2)
      simpa using htri.trans (by linarith)
    have hden : u ^ 4 ≤ u ^ 2 * (Real.exp u - 1) ^ 2 := by
      have heu : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
      calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
        _ ≤ u ^ 2 * (Real.exp u - 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le heu 2) (by positivity)
    rw [hrew, hnum_eq, abs_div, abs_of_pos (mul_pos (pow_pos hu 2) (pow_pos he1 2))]
    calc |u ^ 2 * (1 + a + r) - (a + r) ^ 2| / (u ^ 2 * (Real.exp u - 1) ^ 2)
        ≤ (7 * u ^ 4) / u ^ 4 := div_le_div₀ (by positivity) hnum (pow_pos hu 4) hden
      _ = 7 := by field_simp [hu.ne']
      _ ≤ 14 / (1 + u ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [hle1 2]
  · push Not at hu1
    have hK_le : eulerMeanKernel u ≤ 4 / u ^ 2 :=
      (exp_neg_div_one_sub_pow_le' hu (m := 2) (by norm_num)).trans_eq (by norm_num)
    have hK0 : 0 ≤ eulerMeanKernel u := by
      have : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      simp only [eulerMeanKernel]; positivity
    have h1le4 : 1 / u ^ 2 ≤ 4 / u ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have habs : |eulerMeanKernel u - 1 / u ^ 2| ≤ 4 / u ^ 2 := by
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) < 1 / u ^ 2 by positivity]
    have h1u : 1 + u ^ 2 ≤ 2 * u ^ 2 := by linarith [one_le_pow₀ hu1.le (n := 2)]
    exact habs.trans (by rw [div_le_div_iff₀ (pow_pos hu 2) (by positivity)]; linarith)

private lemma abs_eulerVarKernel_sub_le {u : ℝ} (hu : 0 < u) :
    |eulerVarKernel u - 2 / u ^ 2| ≤ 108 / (1 + u ^ 2) := by
  by_cases hu1 : u ≤ 1
  · have he1 : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
    have h1e : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
    have hrew : eulerVarKernel u = u * Real.exp u * (Real.exp u + 1) / (Real.exp u - 1) ^ 3 := by
      simp only [eulerVarKernel, Real.exp_neg]
      field_simp [(Real.exp_pos u).ne', he1.ne', h1e.ne']
    set a := u + u ^ 2 / 2 + u ^ 3 / 6
    set r := Real.exp u - (1 + a)
    obtain ⟨hr0, hr4⟩ := exp_taylor3_remainder hu.le hu1
    have hre : Real.exp u = 1 + a + r := by simp [r]
    have har : a + r = Real.exp u - 1 := by linarith
    have hnum_eq : u * Real.exp u * (Real.exp u + 1) / (Real.exp u - 1) ^ 3 - 2 / u ^ 2 =
        (u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3) /
          (u ^ 2 * (Real.exp u - 1) ^ 3) := by
      rw [hre, show 1 + a + r - 1 = a + r by ring, show 1 + a + r + 1 = 2 + a + r by ring]
      field_simp [(har ▸ he1).ne', (pow_pos hu 2).ne']
    have hle1 : ∀ k : ℕ, u ^ k ≤ 1 := fun k ↦ pow_le_one₀ hu.le hu1
    have ha0 : 0 ≤ a := by simp only [a]; positivity
    have ha_le : a ≤ 2 * u := by
      have h2 : u ^ 2 ≤ u := by nlinarith
      have h3 : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
      simp only [a]; linarith
    have hr_le_u : r ≤ u := hr4.trans (by
      calc u ^ 4 = u * u ^ 3 := by ring
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left (hle1 3) hu.le
        _ = u := mul_one u)
    have hmain : |u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3| ≤ u ^ 6 := by
      have hpoly : u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3 =
          u ^ 6 * (1 / 4 + u / 6 + u ^ 2 / 12 + u ^ 3 / 54) := by
        simp only [a]; ring
      rw [hpoly, abs_mul, abs_of_nonneg (pow_nonneg hu.le 6), abs_of_nonneg (by positivity)]
      nlinarith [hle1 2, hle1 3, pow_nonneg hu.le 6]
    have hrem : |u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3 -
        (u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3)| ≤ 46 * u ^ 6 := by
      have hfac : u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3 -
          (u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3) =
          r * (u ^ 3 * (3 + 2 * a + r) - (6 * a ^ 2 + 6 * a * r + 2 * r ^ 2)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hr0]
      have hA : 0 ≤ u ^ 3 * (3 + 2 * a + r) := by positivity
      have hA' : u ^ 3 * (3 + 2 * a + r) ≤ 8 * u ^ 2 := by
        have hu32 : u ^ 3 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
        calc u ^ 3 * (3 + 2 * a + r) ≤ u ^ 2 * 8 :=
              mul_le_mul hu32 (by linarith) (by positivity) (sq_nonneg u)
          _ = 8 * u ^ 2 := by ring
      have hB : 0 ≤ 6 * a ^ 2 + 6 * a * r + 2 * r ^ 2 := by positivity
      have hB' : 6 * a ^ 2 + 6 * a * r + 2 * r ^ 2 ≤ 38 * u ^ 2 := by
        have ha2 : a ^ 2 ≤ 4 * u ^ 2 := by
          calc a ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ ha0 ha_le 2
            _ = 4 * u ^ 2 := by ring
        have har' : a * r ≤ 2 * u ^ 2 := by
          calc a * r ≤ (2 * u) * u := mul_le_mul ha_le hr_le_u hr0 (by positivity)
            _ = 2 * u ^ 2 := by ring
        have hr2 : r ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0 hr_le_u 2
        linarith
      have hinner : |u ^ 3 * (3 + 2 * a + r) - (6 * a ^ 2 + 6 * a * r + 2 * r ^ 2)| ≤
          46 * u ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      calc r * |u ^ 3 * (3 + 2 * a + r) - (6 * a ^ 2 + 6 * a * r + 2 * r ^ 2)|
          ≤ u ^ 4 * (46 * u ^ 2) := mul_le_mul hr4 hinner (abs_nonneg _) (by positivity)
        _ = 46 * u ^ 6 := by ring
    have hnum : |u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3| ≤ 47 * u ^ 6 := by
      have htri := abs_add_le
        (u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3 -
          (u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3))
        (u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3)
      simpa using htri.trans (by linarith)
    have hden : u ^ 5 ≤ u ^ 2 * (Real.exp u - 1) ^ 3 := by
      have heu : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
      calc u ^ 5 = u ^ 2 * u ^ 3 := by ring
        _ ≤ u ^ 2 * (Real.exp u - 1) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le heu 3) (by positivity)
    rw [hrew, hnum_eq, abs_div, abs_of_pos (mul_pos (pow_pos hu 2) (pow_pos he1 3))]
    calc |u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3| /
          (u ^ 2 * (Real.exp u - 1) ^ 3)
        ≤ (47 * u ^ 6) / u ^ 5 := div_le_div₀ (by positivity) hnum (pow_pos hu 5) hden
      _ = 47 * u := by field_simp [hu.ne']
      _ ≤ 47 := by nlinarith
      _ ≤ 108 / (1 + u ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [hle1 2]
  · push Not at hu1
    have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hK_le : eulerVarKernel u ≤ 54 / u ^ 2 := by
      have hbase := exp_neg_div_one_sub_pow_le' hu (m := 3) (by norm_num)
      calc eulerVarKernel u
          = u * (1 + Real.exp (-u)) * (Real.exp (-u) / (1 - Real.exp (-u)) ^ 3) := by
            simp only [eulerVarKernel]; ring
        _ ≤ (u * 2) * ((3 : ℝ) ^ 3 / u ^ 3) :=
            mul_le_mul (by nlinarith) hbase (by positivity) (by positivity)
        _ = 54 / u ^ 2 := by field_simp [hu.ne']; ring
    have hK0 : 0 ≤ eulerVarKernel u := by
      have : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      simp only [eulerVarKernel]; positivity
    have h2le : 2 / u ^ 2 ≤ 54 / u ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have habs : |eulerVarKernel u - 2 / u ^ 2| ≤ 54 / u ^ 2 := by
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) < 2 / u ^ 2 by positivity]
    have h1u : 1 + u ^ 2 ≤ 2 * u ^ 2 := by linarith [one_le_pow₀ hu1.le (n := 2)]
    exact habs.trans (by rw [div_le_div_iff₀ (pow_pos hu 2) (by positivity)]; linarith)

private lemma summable_inv_one_add_sq {d : ℝ} (hd : 0 < d) :
    Summable fun k : ℕ ↦ (1 + (((k + 1 : ℝ) * d) ^ 2))⁻¹ := by
  refine (summable_inv_nat_add_one_sq'.mul_left (d ^ 2)⁻¹).of_nonneg_of_le
    (fun _ ↦ by positivity) (fun k ↦ ?_)
  rw [← mul_inv, mul_comm (d ^ 2), ← mul_pow]
  exact inv_anti₀ (by positivity) (by linarith)

private lemma tsum_inv_one_add_sq_le {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∑' k : ℕ, (1 + (((k + 1 : ℝ) * d) ^ 2))⁻¹ ≤ 3 / d := by
  set N : ℕ := Nat.floor (1 / d)
  have h1d : (1 : ℝ) < 1 / d := by rw [lt_div_iff₀ hd0]; linarith
  have hN_pos : 0 < N := Nat.floor_pos.mpr h1d.le
  have hN_le : (N : ℝ) ≤ 1 / d := Nat.floor_le (by positivity)
  have hN_gt : 1 / d < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / d)
  have hsum := summable_inv_one_add_sq hd0
  rw [← hsum.sum_add_tsum_nat_add N]
  have hhead : ∑ k ∈ Finset.range N, (1 + (((k + 1 : ℝ) * d) ^ 2))⁻¹ ≤ 1 / d := by
    calc ∑ k ∈ Finset.range N, (1 + (((k + 1 : ℝ) * d) ^ 2))⁻¹
        ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
          inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((k + 1 : ℝ) * d)])
      _ = (N : ℝ) := by simp
      _ ≤ 1 / d := hN_le
  have htail_le : ∑' j : ℕ, (1 + ((((j + N : ℕ) + 1 : ℝ) * d) ^ 2))⁻¹ ≤ 2 / d := by
    have hs_tail : Summable fun j : ℕ ↦ (1 + ((((j + N : ℕ) + 1 : ℝ) * d) ^ 2))⁻¹ :=
      hsum.comp_injective (add_left_injective N)
    have htele : HasSum (fun j : ℕ ↦
        (d ^ 2)⁻¹ * ((((j + N : ℕ) : ℝ))⁻¹ - (((j + N + 1 : ℕ) : ℝ))⁻¹))
        ((d ^ 2)⁻¹ * ((N : ℝ)⁻¹)) := by
      have h0 : HasSum (fun j : ℕ ↦ (((j + N : ℕ) : ℝ))⁻¹ - (((j + N + 1 : ℕ) : ℝ))⁻¹)
          ((N : ℝ)⁻¹ - 0) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have hpart : ∀ M : ℕ,
              ∑ j ∈ Finset.range M, ((((j + N : ℕ) : ℝ))⁻¹ - (((j + N + 1 : ℕ) : ℝ))⁻¹) =
                (N : ℝ)⁻¹ - (((M + N : ℕ) : ℝ))⁻¹ := fun M ↦ by
            induction M with
            | zero => simp
            | succ M ih =>
              rw [Finset.sum_range_succ, ih, Nat.add_right_comm M 1 N]; ring
          simp_rw [hpart]
          exact tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)))
        · intro j
          refine sub_nonneg.mpr (inv_anti₀ ?_ (by exact_mod_cast Nat.le_succ (j + N)))
          have : 1 ≤ j + N := by omega
          exact_mod_cast (by omega : 0 < j + N)
      simpa only [sub_zero] using h0.mul_left (d ^ 2)⁻¹
    have hterm : ∀ j : ℕ, (1 + ((((j + N : ℕ) + 1 : ℝ) * d) ^ 2))⁻¹ ≤
        (d ^ 2)⁻¹ * ((((j + N : ℕ) : ℝ))⁻¹ - (((j + N + 1 : ℕ) : ℝ))⁻¹) := by
      intro j
      set m : ℝ := ((j + N : ℕ) : ℝ)
      have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 1 ≤ j + N)
      have hm0 : 0 < m := by linarith
      rw [show (((j + N + 1 : ℕ) : ℝ)) = m + 1 by simp [m]]
      have hstep1 : (1 + ((m + 1) * d) ^ 2)⁻¹ ≤ (d ^ 2)⁻¹ * ((m + 1) ^ 2)⁻¹ := by
        rw [← mul_inv, mul_comm (d ^ 2), ← mul_pow]
        exact inv_anti₀ (by positivity) (by linarith)
      have hstep2 : ((m + 1) ^ 2)⁻¹ ≤ m⁻¹ - (m + 1)⁻¹ := by
        rw [inv_sub_inv hm0.ne' (by linarith : (0 : ℝ) < m + 1).ne']
        have h1 : m + 1 - m = 1 := by ring
        rw [h1, one_div]
        exact inv_anti₀ (mul_pos hm0 (by linarith)) (by nlinarith)
      exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    have hsum_le := hs_tail.tsum_le_tsum hterm htele.summable
    rw [htele.tsum_eq] at hsum_le
    have h2N : 1 / d < 2 * (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      linarith
    have hNinv : (d ^ 2)⁻¹ * (N : ℝ)⁻¹ ≤ 2 / d := by
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hd2 : 1 / (2 * d) < (N : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hd0).mp h2N
        linarith
      have hinv : (N : ℝ)⁻¹ ≤ 2 * d := by
        have := inv_anti₀ (by positivity) hd2.le
        have hrew : (1 / (2 * d))⁻¹ = 2 * d := by field_simp [hd0.ne']
        linarith
      calc (d ^ 2)⁻¹ * (N : ℝ)⁻¹ ≤ (d ^ 2)⁻¹ * (2 * d) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 2 / d := by field_simp [hd0.ne']
    exact hsum_le.trans hNinv
  have h123 : 1 / d + 2 / d = 3 / d := by ring
  linarith

private lemma abs_tsum_le_of_le_inv_sq {f : ℕ → ℝ} {C d : ℝ} (hC : 0 ≤ C) (hd0 : 0 < d)
    (hd1 : d < 1) (hf : ∀ k : ℕ, |f k| ≤ C / (1 + (((k + 1 : ℝ) * d) ^ 2))) :
    |∑' k : ℕ, f k| ≤ 3 * C / d := by
  have hs_dom : Summable fun k : ℕ ↦ C * (1 + (((k + 1 : ℝ) * d) ^ 2))⁻¹ :=
    (summable_inv_one_add_sq hd0).mul_left C
  have hf' : ∀ k : ℕ, ‖f k‖ ≤ C * (1 + (((k + 1 : ℝ) * d) ^ 2))⁻¹ := fun k ↦ by
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]; exact hf k
  have hs_norm : Summable fun k : ℕ ↦ ‖f k‖ :=
    hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf'
  have hnorm : ‖∑' k : ℕ, f k‖ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hs_norm
  rw [Real.norm_eq_abs] at hnorm
  calc |∑' k : ℕ, f k|
      ≤ ∑' k : ℕ, ‖f k‖ := hnorm
    _ ≤ ∑' k : ℕ, C * (1 + (((k + 1 : ℝ) * d) ^ 2))⁻¹ := hs_norm.tsum_le_tsum hf' hs_dom
    _ = C * ∑' k : ℕ, (1 + (((k + 1 : ℝ) * d) ^ 2))⁻¹ := tsum_mul_left
    _ ≤ C * (3 / d) := mul_le_mul_of_nonneg_left (tsum_inv_one_add_sq_le hd0 hd1) hC
    _ = 3 * C / d := by ring

/-- **Quantitative tilted mean asymptotic**: uniformly for $d \in (0, 1)$,
$|a(e^{-d}) - \pi^2 / (6 d^2)| \le C / d$. -/
theorem exists_abs_eulerMean_sub_le :
    ∃ C > 0, ∀ d ∈ Set.Ioo (0 : ℝ) 1,
      |eulerMean (Real.exp (-d)) - Real.pi ^ 2 / (6 * d ^ 2)| ≤ C / d := by
  refine ⟨42, by norm_num, fun d ⟨hd0, hd1⟩ ↦ ?_⟩
  have ha_eq : eulerMean (Real.exp (-d)) = ∑' k : ℕ, eulerMeanKernel ((k + 1 : ℝ) * d) := by
    rw [eulerMean_def]
    refine tsum_congr fun k ↦ ?_
    have hpow : (Real.exp (-d)) ^ (k + 1) = Real.exp (-((k + 1 : ℝ) * d)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [eulerMeanKernel, hpow]
  have hz_eq : Real.pi ^ 2 / (6 * d ^ 2) = ∑' k : ℕ, 1 / (((k + 1 : ℝ) * d) ^ 2) := by
    rw [show Real.pi ^ 2 / (6 * d ^ 2) = (d ^ 2)⁻¹ * (Real.pi ^ 2 / 6) by ring,
      ← tsum_inv_nat_add_one_sq', ← tsum_mul_left]
    exact tsum_congr fun k ↦ by field_simp [hd0.ne']
  have hs_z : Summable fun k : ℕ ↦ 1 / (((k + 1 : ℝ) * d) ^ 2) :=
    (summable_inv_nat_add_one_sq'.mul_left (1 / d ^ 2)).congr fun k ↦ by field_simp [hd0.ne']
  have hs_diff : Summable fun k : ℕ ↦
      eulerMeanKernel ((k + 1 : ℝ) * d) - 1 / (((k + 1 : ℝ) * d) ^ 2) :=
    Summable.of_norm (((summable_inv_one_add_sq hd0).mul_left 14).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [Real.norm_eq_abs, ← div_eq_mul_inv]
        exact abs_eulerMeanKernel_sub_le (u := (k + 1 : ℝ) * d) (by positivity))
  have hs_a : Summable fun k : ℕ ↦ eulerMeanKernel ((k + 1 : ℝ) * d) :=
    (hs_diff.add hs_z).congr fun k ↦ by ring
  rw [ha_eq, hz_eq, ← hs_a.tsum_sub hs_z]
  have hle := abs_tsum_le_of_le_inv_sq (C := 14) (by norm_num) hd0 hd1 fun k ↦
    abs_eulerMeanKernel_sub_le (u := (k + 1 : ℝ) * d) (by positivity)
  linarith

private lemma abs_eulerVar_mul_pow_sub_le {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    |eulerVar (Real.exp (-d)) * d ^ 3 - Real.pi ^ 2 / 3| ≤ 324 * d := by
  have hmul_d : d * eulerVar (Real.exp (-d)) = ∑' k : ℕ, eulerVarKernel ((k + 1 : ℝ) * d) := by
    rw [eulerVar_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hpow : (Real.exp (-d)) ^ (k + 1) = Real.exp (-((k + 1 : ℝ) * d)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [eulerVarKernel, hpow]; ring
  have h2z : Real.pi ^ 2 / (3 * d ^ 2) = ∑' k : ℕ, 2 / (((k + 1 : ℝ) * d) ^ 2) := by
    rw [show Real.pi ^ 2 / (3 * d ^ 2) = (2 / d ^ 2) * (Real.pi ^ 2 / 6) by ring,
      ← tsum_inv_nat_add_one_sq', ← tsum_mul_left]
    exact tsum_congr fun k ↦ by field_simp [hd0.ne']
  have hs_z : Summable fun k : ℕ ↦ 2 / (((k + 1 : ℝ) * d) ^ 2) :=
    (summable_inv_nat_add_one_sq'.mul_left (2 / d ^ 2)).congr fun k ↦ by field_simp [hd0.ne']
  have hs_diff : Summable fun k : ℕ ↦
      eulerVarKernel ((k + 1 : ℝ) * d) - 2 / (((k + 1 : ℝ) * d) ^ 2) :=
    Summable.of_norm (((summable_inv_one_add_sq hd0).mul_left 108).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [Real.norm_eq_abs, ← div_eq_mul_inv]
        exact abs_eulerVarKernel_sub_le (u := (k + 1 : ℝ) * d) (by positivity))
  have hs_b : Summable fun k : ℕ ↦ eulerVarKernel ((k + 1 : ℝ) * d) :=
    (hs_diff.add hs_z).congr fun k ↦ by ring
  have hsub : |d * eulerVar (Real.exp (-d)) - Real.pi ^ 2 / (3 * d ^ 2)| ≤ 324 / d := by
    rw [hmul_d, h2z, ← hs_b.tsum_sub hs_z]
    have hle := abs_tsum_le_of_le_inv_sq (C := 108) (by norm_num) hd0 hd1 fun k ↦
      abs_eulerVarKernel_sub_le (u := (k + 1 : ℝ) * d) (by positivity)
    linarith
  have hmul2 : |eulerVar (Real.exp (-d)) * d ^ 3 - Real.pi ^ 2 / 3| =
      d ^ 2 * |d * eulerVar (Real.exp (-d)) - Real.pi ^ 2 / (3 * d ^ 2)| := by
    rw [show d ^ 2 * |d * eulerVar (Real.exp (-d)) - Real.pi ^ 2 / (3 * d ^ 2)| =
        |d ^ 2| * |d * eulerVar (Real.exp (-d)) - Real.pi ^ 2 / (3 * d ^ 2)| by
          rw [abs_of_pos (pow_pos hd0 2)], ← abs_mul]
    congr 1; field_simp [hd0.ne']
  rw [hmul2]
  calc d ^ 2 * |d * eulerVar (Real.exp (-d)) - Real.pi ^ 2 / (3 * d ^ 2)|
      ≤ d ^ 2 * (324 / d) := mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 324 * d := by field_simp [hd0.ne']

/-- **Tilted variance asymptotic**: $d^3 b(e^{-d}) \to \pi^2 / 3$ as $d \searrow 0$. -/
theorem tendsto_eulerVar_mul_pow :
    Tendsto (fun d : ℝ ↦ eulerVar (Real.exp (-d)) * d ^ 3) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 3)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (by positivity : 0 < ε / 324))]
    with d ⟨hd0, hd_lt⟩
  rw [Real.dist_eq]
  have hd1 : d < 1 := hd_lt.trans_le (min_le_left _ _)
  have hde : d < ε / 324 := hd_lt.trans_le (min_le_right _ _)
  exact (abs_eulerVar_mul_pow_sub_le hd0 hd1).trans_lt (by linarith)

/-! ### Saddle-point arc estimates and $L^1$ circle-integral bound -/

private lemma tendsto_neg_log_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun r : ℝ ↦ -Real.log r) 1 :=
      (Real.continuousAt_log one_ne_zero).neg
    have hval : -(Real.log 1) = 0 := by simp
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hval])
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    exact Set.mem_Ioi.mpr (neg_pos.mpr (Real.log_neg hr0 hr1))

private lemma tendsto_one_sub_rpow_nhdsLT_one {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ ↦ (1 - r) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcomp :=
    ((Real.continuous_rpow_const hp.le).continuousAt (x := 0)).tendsto.comp hsub
  simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using hcomp

private lemma tendsto_eulerVar_mul_one_sub_cube :
    Tendsto (fun r : ℝ ↦ eulerVar r * (1 - r) ^ 3) (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi ^ 2 / 3)) := by
  have h1 := tendsto_eulerVar_mul_pow.comp tendsto_neg_log_nhdsLT_one
  have hratio : Tendsto (fun r : ℝ ↦ (1 - r) / (-Real.log r)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hderiv : HasDerivAt Real.log 1 (1 : ℝ) := by simpa using Real.hasDerivAt_log one_ne_zero
    have hsub : Set.Iio (1 : ℝ) ⊆ ({1}ᶜ : Set ℝ) := by
      intro x hx; rw [Set.mem_Iio] at hx; exact Set.mem_compl_singleton_iff.mpr hx.ne
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono 1 hsub)
    have hinv := hlim.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    simp only [slope_def_field, Real.log_one, sub_zero, inv_div]
    have hne : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
    field_simp [hne]
    ring
  have hprod := h1.mul (hratio.pow 3)
  rw [one_pow, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
  simp only [Function.comp_apply, neg_neg, Real.exp_log hr0, div_pow]
  field_simp [hlog]

private lemma eventually_eulerVar_bounds :
    ∀ᶠ r in 𝓝[<] (1 : ℝ),
      Real.pi ^ 2 / 6 / (1 - r) ^ 3 ≤ eulerVar r ∧
      eulerVar r ≤ Real.pi ^ 2 / (1 - r) ^ 3 := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    tendsto_eulerVar_mul_one_sub_cube.eventually
      (Icc_mem_nhds (by linarith : Real.pi ^ 2 / 6 < Real.pi ^ 2 / 3)
        (by linarith : Real.pi ^ 2 / 3 < Real.pi ^ 2))] with r ⟨_, hr1⟩ ⟨hlo, hhi⟩
  have hpos : 0 < (1 - r) ^ 3 := pow_pos (sub_pos.mpr hr1) 3
  exact ⟨(div_le_iff₀ hpos).mpr hlo, (le_div_iff₀ hpos).mpr hhi⟩

private lemma abs_sin_half_ge_div_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
  have hle : |θ| / 2 ≤ Real.pi / 2 := by linarith
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) hle
  have hrew : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg h]))]
    · have hnn : 0 ≤ Real.sin (-θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos h])
      rw [abs_of_nonpos h, ← abs_neg, ← Real.sin_neg, ← neg_div, abs_of_nonneg hnn]
  rw [hrew]
  calc |θ| / Real.pi = 2 / Real.pi * (|θ| / 2) := by ring
    _ ≤ Real.sin (|θ| / 2) := hsin

private lemma inner_arc_approx {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ θ : ℝ, |θ| ≤ (1 - r) ^ (11 / 8 : ℝ) →
      ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ)) -
        ((eulerEval r).re : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (eulerMean r : ℂ) -
          (θ : ℂ) ^ 2 * (eulerVar r : ℂ) / 2)‖ ≤
        δ * (eulerEval r).re * Real.exp (-(eulerVar r) * θ ^ 2 / 2) := by
  have hs0 := tendsto_one_sub_rpow_nhdsLT_one (p := 1 / 8) (by norm_num)
  set C3 : ℝ := 1280 * Real.pi ^ 2
  have hC3 : 0 < C3 := by positivity [Real.pi_pos]
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    hs0.eventually (gt_mem_nhds (by positivity : 0 < min 1 (δ / 2) / C3))]
    with r ⟨hr0, hr1⟩ hsm θ hθ
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz : ‖z‖ < 1 := by
    simpa [z, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_I_mul_ofReal]
      using hr1
  have hre_r : (((eulerEval r).re : ℝ) : ℂ) = Complex.exp (eulerLog r) := by
    rw [re_eulerEval_ofReal_eq_exp hr0 hr1, Complex.ofReal_exp]
    congr 1
    exact Complex.ext rfl (by simp [im_eulerLog_ofReal (by rwa [abs_of_pos hr0])])
  set q : ℂ := Complex.I * (θ : ℂ) * (eulerMean r : ℂ) - (θ : ℂ) ^ 2 * (eulerVar r : ℂ) / 2
  set w : ℂ := eulerLog z - (eulerLog r + q)
  have hfac : eulerEval z - ((eulerEval r).re : ℂ) * Complex.exp q =
      ((eulerEval r).re : ℂ) * Complex.exp q * (Complex.exp w - 1) := by
    rw [eulerEval_eq_exp hz, hre_r, mul_sub, mul_one, ← Complex.exp_add (eulerLog r) q,
      ← Complex.exp_add (eulerLog r + q) w]
    congr 2; simp only [w]; ring
  have hnorm_q : ‖Complex.exp q‖ = Real.exp (-(eulerVar r) * θ ^ 2 / 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [q, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_sub, mul_zero, sub_zero, sq, Complex.div_ofNat_re]
    ring
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hpow3 : |θ| ^ 3 ≤ (1 - r) ^ (33 / 8 : ℝ) := by
    calc |θ| ^ 3 ≤ ((1 - r) ^ (11 / 8 : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hθ 3
      _ = (1 - r) ^ (33 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1r.le]; norm_num
  have hw_le : ‖w‖ ≤ min 1 (δ / 2) := by
    calc ‖w‖ ≤ (C3 / (1 - r) ^ 4) * |θ| ^ 3 := by
          simpa only [w, q, add_sub_assoc] using norm_eulerLog_circle_sub_quad_le hr0 hr1 θ
      _ ≤ (C3 / (1 - r) ^ 4) * (1 - r) ^ (33 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow3 (by positivity)
      _ = C3 * (1 - r) ^ (1 / 8 : ℝ) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_natCast (1 - r) 4, mul_div_assoc,
            ← Real.rpow_sub h1r]
          norm_num
      _ ≤ min 1 (δ / 2) := by have := (lt_div_iff₀ hC3).mp hsm; linarith
  have hexp : ‖Complex.exp w - 1‖ ≤ δ := by
    have h1 := Complex.norm_exp_sub_one_le (hw_le.trans (min_le_left _ _))
    linarith [hw_le.trans (min_le_right _ _)]
  rw [hfac, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (re_eulerEval_pos hr0 hr1).le, hnorm_q]
  have hnn : 0 ≤ (eulerEval r).re * Real.exp (-(eulerVar r) * θ ^ 2 / 2) := by
    positivity [re_eulerEval_pos hr0 hr1]
  calc (eulerEval r).re * Real.exp (-(eulerVar r) * θ ^ 2 / 2) * ‖Complex.exp w - 1‖
      ≤ (eulerEval r).re * Real.exp (-(eulerVar r) * θ ^ 2 / 2) * δ :=
        mul_le_mul_of_nonneg_left hexp hnn
    _ = δ * (eulerEval r).re * Real.exp (-(eulerVar r) * θ ^ 2 / 2) := by ring

private lemma outer_arc_decay {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ θ : ℝ, (1 - r) ^ (11 / 8 : ℝ) ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt (eulerVar r) * ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        δ * (eulerEval r).re := by
  have hs0 := tendsto_one_sub_rpow_nhdsLT_one (p := 1 / 2) (by norm_num)
  set C0 : ℝ := Real.pi * (40320 * (2 * Real.pi ^ 2) ^ 8)
  have hC0 : 0 < C0 := by positivity [Real.pi_pos]
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1), eventually_eulerVar_bounds,
    hs0.eventually (gt_mem_nhds (by positivity : 0 < δ / C0))]
    with r ⟨hr_half, hr1⟩ ⟨_, hvar_hi⟩ hsm θ hθlo hθhi
  have hr0 : 0 < r := by linarith
  set s : ℝ := 1 - r
  have hs_pos : 0 < s := sub_pos.mpr hr1
  have hs_lt1 : s < 1 := by linarith
  have hsin : s ^ (11 / 8 : ℝ) / Real.pi ≤ |Real.sin (θ / 2)| :=
    (div_le_div_of_nonneg_right hθlo Real.pi_pos.le).trans (abs_sin_half_ge_div_pi hθhi)
  have hsin_sq : s ^ (11 / 4 : ℝ) / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsin 2
    rw [sq_abs, div_pow, ← Real.rpow_natCast (s ^ (11 / 8 : ℝ)) 2, ← Real.rpow_mul hs_pos.le] at hsq
    norm_num at hsq; exact hsq
  set t0 : ℝ := 2 / Real.pi ^ 2 * s ^ (11 / 4 : ℝ)
  have ht0_pos : 0 < t0 := by positivity [Real.pi_pos]
  have ht0_le_t : t0 ≤ 4 * r * Real.sin (θ / 2) ^ 2 := by
    calc t0 = 2 * (s ^ (11 / 4 : ℝ) / Real.pi ^ 2) := by simp only [t0]; ring
      _ ≤ (4 * r) * Real.sin (θ / 2) ^ 2 :=
          mul_le_mul (by linarith) hsin_sq (by positivity) (by positivity)
  have ht0_le_s2 : t0 ≤ s ^ 2 := by
    have h11 : s ^ (11 / 4 : ℝ) ≤ s ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hs_pos hs_lt1.le (by norm_num)
    rw [Real.rpow_two] at h11
    have hpi : 2 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
      nlinarith [Real.two_le_pi]
    calc t0 = (2 / Real.pi ^ 2) * s ^ (11 / 4 : ℝ) := rfl
      _ ≤ 1 * s ^ 2 := mul_le_mul hpi h11 (by positivity) zero_le_one
      _ = s ^ 2 := one_mul _
  have hmono : t0 / (s ^ 2 + t0) ≤
      (4 * r * Real.sin (θ / 2) ^ 2) / (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hs_pos]
  set y : ℝ := 1 / (2 * Real.pi ^ 2) * s ^ (-1 / 4 : ℝ)
  have hy0 : 0 < y := by positivity [Real.pi_pos]
  have hexp_ge : y ≤
      2 * r * (1 + r) * Real.sin (θ / 2) ^ 2 / (s * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
    have h1 : t0 / (2 * s ^ 2) ≤ t0 / (s ^ 2 + t0) :=
      div_le_div_of_nonneg_left ht0_pos.le (by positivity) (by linarith)
    have h2 : (1 / (2 * s)) * (t0 / (2 * s ^ 2)) = y := by
      simp only [t0, y]
      have hs3 : s * s ^ 2 = s ^ (3 : ℝ) := by
        rw [show s * s ^ 2 = s ^ (3 : ℕ) by ring, ← Real.rpow_natCast s 3]; norm_num
      calc (1 / (2 * s)) * (2 / Real.pi ^ 2 * s ^ (11 / 4 : ℝ) / (2 * s ^ 2))
          = 1 / (2 * Real.pi ^ 2) * (s ^ (11 / 4 : ℝ) / (s * s ^ 2)) := by
            field_simp [hs_pos.ne', Real.pi_pos.ne']
        _ = 1 / (2 * Real.pi ^ 2) * (s ^ (11 / 4 : ℝ) / s ^ (3 : ℝ)) := by rw [hs3]
        _ = 1 / (2 * Real.pi ^ 2) * s ^ (-1 / 4 : ℝ) := by
            rw [← Real.rpow_sub hs_pos]; norm_num
    have h3 : ((1 + r) / (2 * s)) *
        ((4 * r * Real.sin (θ / 2) ^ 2) / (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) =
        2 * r * (1 + r) * Real.sin (θ / 2) ^ 2 /
          (s * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
      field_simp [hs_pos.ne',
        (by positivity : (0 : ℝ) < s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2).ne']
      ring
    rw [← h2, ← h3]
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (h1.trans hmono) (by positivity) (by positivity)
  have hexp_tail : Real.exp (-y) ≤ 40320 * (2 * Real.pi ^ 2) ^ 8 * s ^ (2 : ℝ) := by
    have hfac := Real.pow_div_factorial_le_exp y hy0.le 8
    rw [show (Nat.factorial 8 : ℝ) = 40320 by norm_num] at hfac
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by positivity) hfac
    rw [inv_div] at hinv
    refine hinv.trans_eq ?_
    simp only [y, mul_pow, one_div, inv_pow, ← Real.rpow_natCast (s ^ (-1 / 4 : ℝ)) 8,
      ← Real.rpow_mul hs_pos.le]
    norm_num
    field_simp [(pow_pos Real.pi_pos 2).ne', hs_pos.ne']
  have hsqrt_var : Real.sqrt (eulerVar r) ≤ Real.pi / s ^ (3 / 2 : ℝ) := by
    calc Real.sqrt (eulerVar r)
        ≤ Real.sqrt (Real.pi ^ 2 / s ^ 3) := Real.sqrt_le_sqrt hvar_hi
      _ = Real.sqrt (Real.pi ^ 2) / Real.sqrt (s ^ 3) := Real.sqrt_div (sq_nonneg Real.pi) _
      _ = Real.pi / s ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_sq Real.pi_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast s 3,
            ← Real.rpow_mul hs_pos.le]
          norm_num
  have hprod_le : Real.sqrt (eulerVar r) * Real.exp (-y) ≤ δ := by
    calc Real.sqrt (eulerVar r) * Real.exp (-y)
        ≤ (Real.pi / s ^ (3 / 2 : ℝ)) * (40320 * (2 * Real.pi ^ 2) ^ 8 * s ^ (2 : ℝ)) :=
          mul_le_mul hsqrt_var hexp_tail (Real.exp_pos _).le (by positivity)
      _ = C0 * s ^ (1 / 2 : ℝ) := by
          simp only [C0]
          calc Real.pi / s ^ (3 / 2 : ℝ) * (40320 * (2 * Real.pi ^ 2) ^ 8 * s ^ (2 : ℝ))
              = Real.pi * (40320 * (2 * Real.pi ^ 2) ^ 8) * (s ^ (2 : ℝ) / s ^ (3 / 2 : ℝ)) := by
                ring
            _ = Real.pi * (40320 * (2 * Real.pi ^ 2) ^ 8) * s ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_sub hs_pos]; norm_num
      _ ≤ δ := by have := (lt_div_iff₀ hC0).mp hsm; linarith
  have hexp_mono : Real.exp (-(2 * r * (1 + r) * Real.sin (θ / 2) ^ 2) /
      (s * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2))) ≤ Real.exp (-y) := by
    rw [neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
  have hfpos := re_eulerEval_pos hr0 hr1
  calc Real.sqrt (eulerVar r) * ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖
      ≤ Real.sqrt (eulerVar r) * ((eulerEval r).re * Real.exp (-y)) :=
        mul_le_mul_of_nonneg_left ((norm_eulerEval_le hr0 hr1 θ).trans
          (mul_le_mul_of_nonneg_left hexp_mono hfpos.le)) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (eulerVar r) * Real.exp (-y)) * (eulerEval r).re := by ring
    _ ≤ δ * (eulerEval r).re := mul_le_mul_of_nonneg_right hprod_le hfpos.le

private lemma integral_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) :
    ∫ θ in (-Real.pi)..Real.pi, Real.exp (-c * θ ^ 2) ≤ Real.sqrt (Real.pi / c) := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hset : ∫ θ in Set.Ioc (-Real.pi) Real.pi, Real.exp (-c * θ ^ 2) ≤
      ∫ θ : ℝ, Real.exp (-c * θ ^ 2) :=
    MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hc)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rwa [integral_gaussian] at hset

private lemma gaussian_tail_sub_le {b : ℝ} (hb : 0 < b) :
    Real.sqrt (2 * Real.pi / b) - ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(b / 2) * θ ^ 2) ≤
      Real.exp (-b * Real.pi ^ 2 / 4) * Real.sqrt (4 * Real.pi / b) := by
  have hint2 : Integrable (fun θ : ℝ ↦ Real.exp (-(b / 2) * θ ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hfull : ∫ θ : ℝ, Real.exp (-(b / 2) * θ ^ 2) = Real.sqrt (2 * Real.pi / b) := by
    rw [integral_gaussian]; congr 1; field_simp [hb.ne']
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← hfull]
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioc (-Real.pi) Real.pi)
    measurableSet_Ioc hint2
  have hsub : (∫ θ : ℝ, Real.exp (-(b / 2) * θ ^ 2)) -
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, Real.exp (-(b / 2) * θ ^ 2) =
      ∫ θ in (Set.Ioc (-Real.pi) Real.pi)ᶜ, Real.exp (-(b / 2) * θ ^ 2) := by
    linarith
  rw [hsub]
  have hpt : ∀ θ ∈ (Set.Ioc (-Real.pi) Real.pi)ᶜ,
      Real.exp (-(b / 2) * θ ^ 2) ≤
        Real.exp (-b * Real.pi ^ 2 / 4) * Real.exp (-(b / 4) * θ ^ 2) := by
    intro θ hθ
    rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hθ
    have hθsq : Real.pi ^ 2 ≤ θ ^ 2 := by
      rcases hθ with h | h
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hdom : Integrable (fun θ : ℝ ↦
      Real.exp (-b * Real.pi ^ 2 / 4) * Real.exp (-(b / 4) * θ ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  calc ∫ θ in (Set.Ioc (-Real.pi) Real.pi)ᶜ, Real.exp (-(b / 2) * θ ^ 2)
      ≤ ∫ θ in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
          Real.exp (-b * Real.pi ^ 2 / 4) * Real.exp (-(b / 4) * θ ^ 2) :=
        MeasureTheory.setIntegral_mono_on hint2.integrableOn hdom.integrableOn
          measurableSet_Ioc.compl hpt
    _ ≤ ∫ θ : ℝ, Real.exp (-b * Real.pi ^ 2 / 4) * Real.exp (-(b / 4) * θ ^ 2) :=
        MeasureTheory.setIntegral_le_integral hdom (Eventually.of_forall fun _ ↦ by positivity)
    _ = Real.exp (-b * Real.pi ^ 2 / 4) * Real.sqrt (4 * Real.pi / b) := by
        rw [integral_const_mul, integral_gaussian]; congr 2; field_simp [hb.ne']

private lemma continuous_eulerEval_circle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun θ : ℝ ↦ eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ)) :=
  continuous_iff_continuousAt.mpr fun θ ↦ by
    have hz : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal] using hr1
    exact ((analyticOnNhd_eulerEval _ (by simpa [Metric.mem_ball] using hz)).continuousAt).comp
      (Continuous.continuousAt (by fun_prop))

private lemma integral_norm_eulerEval_le_of_delta {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
      ∫ θ in (-Real.pi)..Real.pi, ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ((1 + δ) * Real.sqrt (2 * Real.pi) + 2 * Real.pi * δ) *
          (eulerEval r).re / Real.sqrt (eulerVar r) := by
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, eventually_eulerVar_bounds,
    inner_arc_approx hδ, outer_arc_decay hδ]
    with r ⟨hr0, hr1⟩ ⟨hvar_lo, _⟩ hinner houter
  have hfpos : 0 < (eulerEval r).re := re_eulerEval_pos hr0 hr1
  have hbpos : 0 < eulerVar r :=
    lt_of_lt_of_le (by positivity [Real.pi_pos, sub_pos.mpr hr1]) hvar_lo
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        (1 + δ) * (eulerEval r).re * Real.exp (-(eulerVar r / 2) * θ ^ 2) +
          δ * (eulerEval r).re / Real.sqrt (eulerVar r) := by
    intro θ hθ
    by_cases hθ0 : |θ| ≤ (1 - r) ^ (11 / 8 : ℝ)
    · have hin := hinner θ hθ0
      have hq : ‖((eulerEval r).re : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ) * (eulerMean r : ℂ) -
            (θ : ℂ) ^ 2 * (eulerVar r : ℂ) / 2)‖ =
          (eulerEval r).re * Real.exp (-(eulerVar r) * θ ^ 2 / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfpos.le, Complex.norm_exp]
        congr 2
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, zero_sub, mul_zero, sub_zero, sq, Complex.div_ofNat_re]
        ring
      have htri := norm_le_norm_sub_add (eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ)))
        (((eulerEval r).re : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (eulerMean r : ℂ) -
          (θ : ℂ) ^ 2 * (eulerVar r : ℂ) / 2))
      rw [hq] at htri
      have hexp_eq : -(eulerVar r) * θ ^ 2 / 2 = -(eulerVar r / 2) * θ ^ 2 := by ring
      rw [hexp_eq] at hin htri
      have hnn : 0 ≤ δ * (eulerEval r).re / Real.sqrt (eulerVar r) := by positivity
      linarith
    · push Not at hθ0
      have hout := houter θ hθ0.le (abs_le.mpr hθ)
      have hle : ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
          δ * (eulerEval r).re / Real.sqrt (eulerVar r) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hbpos), mul_comm]
        exact hout
      have hnn : 0 ≤ (1 + δ) * (eulerEval r).re * Real.exp (-(eulerVar r / 2) * θ ^ 2) := by
        positivity
      linarith
  have hcont_lhs : Continuous fun θ : ℝ ↦
      ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ :=
    (continuous_eulerEval_circle hr0.le hr1).norm
  have hcont_g : Continuous fun θ : ℝ ↦ Real.exp (-(eulerVar r / 2) * θ ^ 2) := by fun_prop
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
    (hcont_lhs.intervalIntegrable _ _)
    (((hcont_g.const_mul _).add continuous_const).intervalIntegrable _ _) hpt
  dsimp only [Pi.add_apply] at hint_mono
  rw [intervalIntegral.integral_add ((hcont_g.const_mul _).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hint_mono
  have hg := integral_exp_neg_mul_sq_le (c := eulerVar r / 2) (by positivity)
  have hsq : Real.sqrt (Real.pi / (eulerVar r / 2)) =
      Real.sqrt (2 * Real.pi) / Real.sqrt (eulerVar r) := by
    rw [show Real.pi / (eulerVar r / 2) = (2 * Real.pi) / eulerVar r by ring,
      Real.sqrt_div (by positivity [Real.pi_pos])]
  rw [hsq] at hg
  calc ∫ θ in (-Real.pi)..Real.pi, ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖
      ≤ (1 + δ) * (eulerEval r).re * (Real.sqrt (2 * Real.pi) / Real.sqrt (eulerVar r)) +
          (Real.pi - -Real.pi) * (δ * (eulerEval r).re / Real.sqrt (eulerVar r)) := by
        have h1 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (1 + δ) * (eulerEval r).re)
        linarith
    _ = ((1 + δ) * Real.sqrt (2 * Real.pi) + 2 * Real.pi * δ) *
          (eulerEval r).re / Real.sqrt (eulerVar r) := by ring

/-- **$L^1$ circle-integral bound for Euler's partition generating function**: there exists
$C > 0$ such that eventually as $r \nearrow 1$,
$\int_{-\pi}^{\pi} \|P(r e^{i\theta})\|\, d\theta \le C\,\mathrm{Re}(P(r)) / \sqrt{b(r)}$. -/
theorem exists_integral_norm_eulerEval_le :
    ∃ C > 0, ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
      ∫ θ in (-Real.pi)..Real.pi, ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        C * (eulerEval r).re / Real.sqrt (eulerVar r) := by
  refine ⟨(1 + 1 / 2) * Real.sqrt (2 * Real.pi) + 2 * Real.pi * (1 / 2),
    by positivity [Real.pi_pos], integral_norm_eulerEval_le_of_delta (by norm_num)⟩

/-! ### Master saddle-point bounds and uniform partition ratios -/

private lemma norm_cexp_I_mul_sub_one_le (Δ θ : ℝ) :
    ‖Complex.exp (Complex.I * (Δ : ℂ) * (θ : ℂ)) - 1‖ ≤ |Δ| * |θ| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))
  have hg : ∀ t : ℝ, HasDerivAt g (Complex.I * (Δ : ℂ) * g t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (Δ : ℂ) * (s : ℂ)) (Complex.I * (Δ : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (Δ : ℂ))
    simpa [g, mul_comm] using h1.cexp
  have hmvt := (convex_Icc (min 0 θ) (max 0 θ)).norm_image_sub_le_of_norm_deriv_le (C := |Δ|)
    (fun t _ ↦ (hg t).differentiableAt) (fun t _ ↦ by
      rw [(hg t).deriv, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      dsimp only [g]
      rw [show Complex.I * (Δ : ℂ) * (t : ℂ) = ((Δ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
    ⟨min_le_left 0 θ, le_max_left 0 θ⟩ ⟨min_le_right 0 θ, le_max_right 0 θ⟩
  simpa [g, Real.norm_eq_abs] using hmvt

private lemma eulerSaddleMain_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hvar_lo : Real.pi ^ 2 / 6 / (1 - r) ^ 3 ≤ eulerVar r) :
    0 < (eulerEval r).re ∧ 0 < eulerVar r ∧
      0 < (eulerEval r).re / Real.sqrt (2 * Real.pi * eulerVar r) := by
  have hfpos : 0 < (eulerEval r).re := re_eulerEval_pos hr0 hr1
  have hbpos : 0 < eulerVar r :=
    lt_of_lt_of_le (by positivity [Real.pi_pos, sub_pos.mpr hr1]) hvar_lo
  exact ⟨hfpos, hbpos, by positivity [Real.pi_pos]⟩

private lemma saddle_master_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), ∀ m : ℕ,
      (Fintype.card (Nat.Partition m) : ℝ) * r ^ m ≤
        (1 + ε) * ((eulerEval r).re / Real.sqrt (2 * Real.pi * eulerVar r)) ∧
      |(Fintype.card (Nat.Partition m) : ℝ) * r ^ m /
          ((eulerEval r).re / Real.sqrt (2 * Real.pi * eulerVar r)) - 1| ≤
        ε + Real.sqrt 2 * (|eulerMean r - (m : ℝ)| / Real.sqrt (eulerVar r)) := by
  set δ : ℝ := ε / (4 * (1 + Real.sqrt (2 * Real.pi)))
  have hδ : 0 < δ := by positivity [Real.pi_pos]
  have hδ_le : δ * (1 + Real.sqrt (2 * Real.pi)) = ε / 4 := by
    simp only [δ]; field_simp [(by positivity : 0 < 1 + Real.sqrt (2 * Real.pi)).ne']
  have hb_th : Tendsto (fun r : ℝ ↦ eulerVar r * ((1 - r) ^ (11 / 8 : ℝ)) ^ 2)
      (𝓝[<] (1 : ℝ)) atTop := by
    have hneg : Tendsto (fun r : ℝ ↦ (Real.pi ^ 2 / 6) * (1 - r) ^ (-1 / 4 : ℝ))
        (𝓝[<] (1 : ℝ)) atTop := by
      have h0 : Tendsto (fun r : ℝ ↦ (1 - r) ^ (1 / 4 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_one_sub_rpow_nhdsLT_one (by norm_num), ?_⟩
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
        exact Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hr1) _)
      have hinv := (tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop
        (r := Real.pi ^ 2 / 6) (by positivity [Real.pi_pos])
      refine hinv.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
      simp only [Function.comp_apply, ← Real.rpow_neg (sub_pos.mpr hr1).le]; ring_nf
    refine tendsto_atTop_mono' _ ?_ hneg
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, eventually_eulerVar_bounds] with r ⟨_, hr1⟩ ⟨hlo, _⟩
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hpow : ((1 - r) ^ (11 / 8 : ℝ)) ^ 2 / (1 - r) ^ 3 = (1 - r) ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ((1 - r) ^ (11 / 8 : ℝ)) 2, ← Real.rpow_mul h1r.le,
        ← Real.rpow_natCast (1 - r) 3, ← Real.rpow_sub h1r]
      norm_num
    calc Real.pi ^ 2 / 6 * (1 - r) ^ (-1 / 4 : ℝ)
        = (Real.pi ^ 2 / 6 / (1 - r) ^ 3) * ((1 - r) ^ (11 / 8 : ℝ)) ^ 2 := by
          rw [← hpow]; ring
      _ ≤ eulerVar r * ((1 - r) ^ (11 / 8 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
  have hb_atTop : Tendsto eulerVar (𝓝[<] (1 : ℝ)) atTop := by
    refine tendsto_atTop_mono' _ ?_ hb_th
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, eventually_eulerVar_bounds] with r ⟨hr0, hr1⟩ ⟨hlo,
      _⟩
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hle1 : ((1 - r) ^ (11 / 8 : ℝ)) ^ 2 ≤ 1 := by
      have : (1 - r) ^ (11 / 8 : ℝ) ≤ 1 := Real.rpow_le_one h1r.le (by linarith) (by norm_num)
      nlinarith [Real.rpow_nonneg h1r.le (11 / 8 : ℝ)]
    have hbpos : 0 < eulerVar r :=
      lt_of_lt_of_le (by positivity [Real.pi_pos, h1r]) hlo
    nlinarith
  have htail1 : Tendsto (fun r : ℝ ↦
      Real.sqrt 2 * Real.exp (-(eulerVar r * ((1 - r) ^ (11 / 8 : ℝ)) ^ 2) / 4))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp hb_th).atBot_div_const (by norm_num : (0 : ℝ) < 4))).const_mul
        (Real.sqrt 2)
    simpa [Function.comp_def] using h1
  have htail2 : Tendsto (fun r : ℝ ↦ Real.sqrt 2 * Real.exp (-(eulerVar r * Real.pi ^ 2) / 4))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp
        (hb_atTop.atTop_mul_const (sq_pos_of_pos Real.pi_pos))).atBot_div_const
          (by norm_num : (0 : ℝ) < 4))).const_mul (Real.sqrt 2)
    simpa [Function.comp_def] using h1
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, eventually_eulerVar_bounds,
    inner_arc_approx hδ, outer_arc_decay hδ, integral_norm_eulerEval_le_of_delta hδ,
    htail1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
    htail2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))]
    with r ⟨hr0, hr1⟩ ⟨hvar_lo, _⟩ hinner houter hint_norm ht1 ht2 m
  obtain ⟨hfpos, hbpos, hMpos⟩ := eulerSaddleMain_pos hr0 hr1 hvar_lo
  set M : ℝ := (eulerEval r).re / Real.sqrt (2 * Real.pi * eulerVar r)
  have hpi2 : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hM_eq : M = (eulerEval r).re / (2 * Real.pi) * Real.sqrt (2 * Real.pi / eulerVar r) := by
    simp only [M]
    rw [Real.sqrt_mul hpi2.le, Real.sqrt_div hpi2.le]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt hpi2.le
    have hsq0 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi2).ne'
    have hb0 : Real.sqrt (eulerVar r) ≠ 0 := (Real.sqrt_pos.mpr hbpos).ne'
    field_simp [hsq0, hb0]
    nlinarith
  have hfour := card_partition_mul_pow_eq_integral hr0 hr1 m
  constructor
  · have hnorm_lhs : ‖((Fintype.card (Nat.Partition m) : ℝ) * r ^ m : ℂ)‖ =
        (Fintype.card (Nat.Partition m) : ℝ) * r ^ m := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _))]
    rw [← hnorm_lhs, hfour, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi2.le]
    have hint_le : ‖∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
            eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])).trans ?_
      refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).le
      rw [norm_mul, show -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I)
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hdiv_eq : (2 * Real.pi)⁻¹ * (((1 + δ) * Real.sqrt (2 * Real.pi) + 2 * Real.pi * δ) *
        (eulerEval r).re / Real.sqrt (eulerVar r)) =
        (1 + δ * (1 + Real.sqrt (2 * Real.pi))) * M := by
      rw [hM_eq, Real.sqrt_div hpi2.le]
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt hpi2.le
      have hsq0 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi2).ne'
      have hb0 : Real.sqrt (eulerVar r) ≠ 0 := (Real.sqrt_pos.mpr hbpos).ne'
      field_simp [hpi2.ne', hb0]
      nlinarith
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
              eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖
        ≤ (2 * Real.pi)⁻¹ * (((1 + δ) * Real.sqrt (2 * Real.pi) + 2 * Real.pi * δ) *
            (eulerEval r).re / Real.sqrt (eulerVar r)) :=
          mul_le_mul_of_nonneg_left (hint_le.trans hint_norm) (inv_nonneg.mpr hpi2.le)
      _ = (1 + δ * (1 + Real.sqrt (2 * Real.pi))) * M := hdiv_eq
      _ ≤ (1 + ε) * M := by nlinarith
  · set Δ : ℝ := eulerMean r - (m : ℝ)
    set θ0 : ℝ := (1 - r) ^ (11 / 8 : ℝ)
    set f : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
      eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))
    set g : ℝ → ℂ := fun θ ↦ ((eulerEval r).re * Real.exp (-(eulerVar r / 2) * θ ^ 2) : ℝ)
    have hcont_f : Continuous f :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))).mul
        (continuous_eulerEval_circle hr0.le hr1)
    have hcont_g : Continuous g := by fun_prop
    have hpt_fg : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        ‖f θ - g θ‖ ≤ (eulerEval r).re *
          (δ * Real.exp (-(eulerVar r / 2) * θ ^ 2) +
            (|Δ| / Real.sqrt (eulerVar r) + Real.exp (-(eulerVar r * θ0 ^ 2) / 4)) *
              Real.exp (-(eulerVar r / 4) * θ ^ 2) +
            δ / Real.sqrt (eulerVar r)) := by
      intro θ hθ
      by_cases hθ0 : |θ| ≤ θ0
      · set q : ℂ := Complex.I * (θ : ℂ) * (eulerMean r : ℂ) -
          (θ : ℂ) ^ 2 * (eulerVar r : ℂ) / 2
        set eM : ℂ := Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
        have heM : ‖eM‖ = 1 := by
          simp only [eM]
          rw [show -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I)
            by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hsplit : f θ - g θ =
            eM * (eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ)) -
              ((eulerEval r).re : ℂ) * Complex.exp q) +
            (eM * (((eulerEval r).re : ℂ) * Complex.exp q) - g θ) := by simp [f, eM]; ring
        have hterm1 : ‖eM * (eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ)) -
              ((eulerEval r).re : ℂ) * Complex.exp q)‖ ≤
            (eulerEval r).re * (δ * Real.exp (-(eulerVar r / 2) * θ ^ 2)) := by
          rw [norm_mul, heM, one_mul]
          have hin := hinner θ hθ0
          have hexp_eq : -(eulerVar r) * θ ^ 2 / 2 = -(eulerVar r / 2) * θ ^ 2 := by ring
          rw [hexp_eq] at hin
          linarith
        have hterm2_eq : eM * (((eulerEval r).re : ℂ) * Complex.exp q) - g θ =
            ((eulerEval r).re : ℂ) * ((Real.exp (-(eulerVar r / 2) * θ ^ 2) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (Δ : ℂ) * (θ : ℂ)) - 1) := by
          have hexp_q : eM * Complex.exp q =
              Complex.exp (Complex.I * (Δ : ℂ) * (θ : ℂ)) *
                ((Real.exp (-(eulerVar r / 2) * θ ^ 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
            congr 1
            simp only [Δ, q]
            push_cast
            ring
          simp only [g, Complex.ofReal_mul]
          linear_combination ((eulerEval r).re : ℂ) * hexp_q
        have hterm2 : ‖eM * (((eulerEval r).re : ℂ) * Complex.exp q) - g θ‖ ≤
            (eulerEval r).re * ((|Δ| / Real.sqrt (eulerVar r)) *
              Real.exp (-(eulerVar r / 4) * θ ^ 2)) := by
          rw [hterm2_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hfpos.le, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 := norm_cexp_I_mul_sub_one_le Δ θ
          have h2 : Real.sqrt (eulerVar r) * |θ| * Real.exp (-(eulerVar r / 4) * θ ^ 2) ≤ 1 := by
            set x : ℝ := Real.sqrt (eulerVar r) * |θ|
            have hx_sq : x ^ 2 / 4 = (eulerVar r / 4) * θ ^ 2 := by
              simp only [x, mul_pow, Real.sq_sqrt hbpos.le, sq_abs]; ring
            have hx_le : x ≤ Real.exp (x ^ 2 / 4) := by
              have hquad : x ≤ 1 + x ^ 2 / 4 := by nlinarith [sq_nonneg (x / 2 - 1)]
              linarith [Real.add_one_le_exp (x ^ 2 / 4)]
            have hneg : Real.exp (-(eulerVar r / 4) * θ ^ 2) = (Real.exp (x ^ 2 / 4))⁻¹ := by
              rw [← Real.exp_neg, hx_sq]; congr 1; ring
            rw [hneg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
            exact hx_le
          have h3 : Real.exp (-(eulerVar r / 2) * θ ^ 2) =
              Real.exp (-(eulerVar r / 4) * θ ^ 2) * Real.exp (-(eulerVar r / 4) * θ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have h4 : |Δ| * |θ| * Real.exp (-(eulerVar r / 2) * θ ^ 2) ≤
              (|Δ| / Real.sqrt (eulerVar r)) * Real.exp (-(eulerVar r / 4) * θ ^ 2) := by
            rw [h3]
            have hb0 : Real.sqrt (eulerVar r) ≠ 0 := (Real.sqrt_pos.mpr hbpos).ne'
            have hrew : |Δ| * |θ| * (Real.exp (-(eulerVar r / 4) * θ ^ 2) *
                Real.exp (-(eulerVar r / 4) * θ ^ 2)) =
                (|Δ| / Real.sqrt (eulerVar r)) * Real.exp (-(eulerVar r / 4) * θ ^ 2) *
                  (Real.sqrt (eulerVar r) * |θ| * Real.exp (-(eulerVar r / 4) * θ ^ 2)) := by
              field_simp [hb0]
            rw [hrew]
            exact mul_le_of_le_one_right (by positivity) h2
          calc (eulerEval r).re * Real.exp (-(eulerVar r / 2) * θ ^ 2) *
                ‖Complex.exp (Complex.I * (Δ : ℂ) * (θ : ℂ)) - 1‖
              ≤ (eulerEval r).re * Real.exp (-(eulerVar r / 2) * θ ^ 2) * (|Δ| * |θ|) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (eulerEval r).re * (|Δ| * |θ| * Real.exp (-(eulerVar r / 2) * θ ^ 2)) := by ring
            _ ≤ (eulerEval r).re * ((|Δ| / Real.sqrt (eulerVar r)) *
                  Real.exp (-(eulerVar r / 4) * θ ^ 2)) :=
                mul_le_mul_of_nonneg_left h4 hfpos.le
        have htri := (hsplit ▸ norm_add_le _ _)
        have hnn1 : 0 ≤ (eulerEval r).re * (Real.exp (-(eulerVar r * θ0 ^ 2) / 4) *
            Real.exp (-(eulerVar r / 4) * θ ^ 2)) := by positivity
        have hnn2 : 0 ≤ (eulerEval r).re * (δ / Real.sqrt (eulerVar r)) := by positivity
        linarith
      · push Not at hθ0
        have hout := houter θ hθ0.le (abs_le.mpr hθ)
        have hf_le : ‖f θ‖ ≤ (eulerEval r).re * (δ / Real.sqrt (eulerVar r)) := by
          have he : ‖Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
            rw [show -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I)
              by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          rw [show ‖f θ‖ = ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ by
              dsimp only [f]; rw [norm_mul, he, one_mul],
            show (eulerEval r).re * (δ / Real.sqrt (eulerVar r)) =
              δ * (eulerEval r).re / Real.sqrt (eulerVar r) by ring,
            le_div_iff₀ (Real.sqrt_pos.mpr hbpos), mul_comm]
          exact hout
        have hg_le : ‖g θ‖ ≤ (eulerEval r).re * (Real.exp (-(eulerVar r * θ0 ^ 2) / 4) *
            Real.exp (-(eulerVar r / 4) * θ ^ 2)) := by
          simp only [g, Complex.norm_real]
          rw [Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ hfpos.le
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsq : θ0 ^ 2 ≤ θ ^ 2 := by
            rw [← sq_abs θ]
            exact pow_le_pow_left₀ (Real.rpow_nonneg (sub_pos.mpr hr1).le _) hθ0.le 2
          nlinarith
        have htri := norm_sub_le (f θ) (g θ)
        have hnn1 : 0 ≤ (eulerEval r).re * (δ * Real.exp (-(eulerVar r / 2) * θ ^ 2)) := by
          positivity
        have hnn2 : 0 ≤ (eulerEval r).re * ((|Δ| / Real.sqrt (eulerVar r)) *
            Real.exp (-(eulerVar r / 4) * θ ^ 2)) := by positivity
        linarith
    have hint_fg : ‖∫ θ in (-Real.pi)..Real.pi, (f θ - g θ)‖ ≤
        (eulerEval r).re * (δ * Real.sqrt (2 * Real.pi / eulerVar r) +
          (|Δ| / Real.sqrt (eulerVar r) + Real.exp (-(eulerVar r * θ0 ^ 2) / 4)) *
            Real.sqrt (4 * Real.pi / eulerVar r) +
          2 * Real.pi * δ / Real.sqrt (eulerVar r)) := by
      have hi1 : IntervalIntegrable (fun θ : ℝ ↦ δ * Real.exp (-(eulerVar r / 2) * θ ^ 2))
          volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ : ℝ ↦
          (|Δ| / Real.sqrt (eulerVar r) + Real.exp (-(eulerVar r * θ0 ^ 2) / 4)) *
            Real.exp (-(eulerVar r / 4) * θ ^ 2)) volume (-Real.pi) Real.pi :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have h1 := (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
        (f := fun θ ↦ f θ - g θ)).trans
        (intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
          ((hcont_f.sub hcont_g).norm.intervalIntegrable _ _)
          (((hi1.add hi2).add intervalIntegrable_const).const_mul (eulerEval r).re) hpt_fg)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hi1.add hi2) intervalIntegrable_const,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at h1
      have hg2 := integral_exp_neg_mul_sq_le (c := eulerVar r / 2) (by positivity)
      have hg4 := integral_exp_neg_mul_sq_le (c := eulerVar r / 4) (by positivity)
      rw [show Real.pi / (eulerVar r / 2) = 2 * Real.pi / eulerVar r by ring] at hg2
      rw [show Real.pi / (eulerVar r / 4) = 4 * Real.pi / eulerVar r by ring] at hg4
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hfpos.le)
      have ha1 := mul_le_mul_of_nonneg_left hg2 hδ.le
      have ha2 := mul_le_mul_of_nonneg_left hg4 (by positivity :
        0 ≤ |Δ| / Real.sqrt (eulerVar r) + Real.exp (-(eulerVar r * θ0 ^ 2) / 4))
      have ha3 : (Real.pi - -Real.pi) * (δ / Real.sqrt (eulerVar r)) =
          2 * Real.pi * δ / Real.sqrt (eulerVar r) := by ring
      linarith
    have hint_g_eq : ∫ θ in (-Real.pi)..Real.pi, g θ =
        (((eulerEval r).re * ∫ θ in (-Real.pi)..Real.pi,
          Real.exp (-(eulerVar r / 2) * θ ^ 2) : ℝ) : ℂ) := by
      have hrew : (fun θ : ℝ ↦ g θ) =
          fun θ ↦ (((eulerEval r).re * Real.exp (-(eulerVar r / 2) * θ ^ 2) : ℝ) : ℂ) := rfl
      rw [hrew, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    have hdiff_C : (((Fintype.card (Nat.Partition m) : ℝ) * r ^ m - M : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ θ in (-Real.pi)..Real.pi, (f θ - g θ)) +
        (((eulerEval r).re / (2 * Real.pi) *
          ((∫ θ in (-Real.pi)..Real.pi, Real.exp (-(eulerVar r / 2) * θ ^ 2)) -
            Real.sqrt (2 * Real.pi / eulerVar r)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, hfour,
        intervalIntegral.integral_sub (hcont_f.intervalIntegrable _ _)
          (hcont_g.intervalIntegrable _ _), hint_g_eq, hM_eq]
      push_cast
      ring
    have hdiff_R : |(Fintype.card (Nat.Partition m) : ℝ) * r ^ m - M| ≤
        (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, (f θ - g θ)‖ +
        (eulerEval r).re / (2 * Real.pi) *
          (Real.exp (-eulerVar r * Real.pi ^ 2 / 4) * Real.sqrt (4 * Real.pi / eulerVar r)) := by
      have hnorm := congrArg norm hdiff_C
      rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
      rw [hnorm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi2.le,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (_root_.div_pos hfpos hpi2)]
      have htail_le := gaussian_tail_sub_le hbpos
      have htail_nn : 0 ≤ Real.sqrt (2 * Real.pi / eulerVar r) -
          ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(eulerVar r / 2) * θ ^ 2) := by
        have hg2 := integral_exp_neg_mul_sq_le (c := eulerVar r / 2) (by positivity)
        rw [show Real.pi / (eulerVar r / 2) = 2 * Real.pi / eulerVar r by ring] at hg2
        linarith
      have habs_tail : |(∫ θ in (-Real.pi)..Real.pi, Real.exp (-(eulerVar r / 2) * θ ^ 2)) -
          Real.sqrt (2 * Real.pi / eulerVar r)| ≤
          Real.exp (-eulerVar r * Real.pi ^ 2 / 4) * Real.sqrt (4 * Real.pi / eulerVar r) := by
        rw [abs_sub_comm, abs_of_nonneg htail_nn]
        exact htail_le
      gcongr
    have hsqrt_rat : Real.sqrt (4 * Real.pi / eulerVar r) =
        Real.sqrt 2 * Real.sqrt (2 * Real.pi / eulerVar r) := by
      rw [← Real.sqrt_mul zero_le_two]; congr 1; ring
    have hcomb : |(Fintype.card (Nat.Partition m) : ℝ) * r ^ m - M| ≤
        (δ * (1 + Real.sqrt (2 * Real.pi)) +
          Real.sqrt 2 * Real.exp (-(eulerVar r * θ0 ^ 2) / 4) +
          Real.sqrt 2 * Real.exp (-(eulerVar r * Real.pi ^ 2) / 4) +
          Real.sqrt 2 * (|Δ| / Real.sqrt (eulerVar r))) * M := by
      have hstep : |(Fintype.card (Nat.Partition m) : ℝ) * r ^ m - M| ≤
          (2 * Real.pi)⁻¹ * ((eulerEval r).re * (δ * Real.sqrt (2 * Real.pi / eulerVar r) +
            (|Δ| / Real.sqrt (eulerVar r) + Real.exp (-(eulerVar r * θ0 ^ 2) / 4)) *
              Real.sqrt (4 * Real.pi / eulerVar r) +
            2 * Real.pi * δ / Real.sqrt (eulerVar r))) +
          (eulerEval r).re / (2 * Real.pi) *
            (Real.exp (-eulerVar r * Real.pi ^ 2 / 4) * Real.sqrt (4 * Real.pi / eulerVar r)) := by
        have h1 := mul_le_mul_of_nonneg_left hint_fg (inv_nonneg.mpr hpi2.le)
        linarith
      refine hstep.trans_eq ?_
      rw [hM_eq, hsqrt_rat, show -eulerVar r * Real.pi ^ 2 / 4 = -(eulerVar r * Real.pi ^ 2) / 4
        by ring]
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt hpi2.le
      rw [Real.sqrt_div hpi2.le]
      have hb0 : Real.sqrt (eulerVar r) ≠ 0 := (Real.sqrt_pos.mpr hbpos).ne'
      field_simp [hpi2.ne', hb0]
      linear_combination -δ * Real.sqrt (eulerVar r) * hsq
    rw [show (Fintype.card (Nat.Partition m) : ℝ) * r ^ m / M - 1 =
        ((Fintype.card (Nat.Partition m) : ℝ) * r ^ m - M) / M by field_simp [hMpos.ne'],
      abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    calc |(Fintype.card (Nat.Partition m) : ℝ) * r ^ m - M|
        ≤ (δ * (1 + Real.sqrt (2 * Real.pi)) +
            Real.sqrt 2 * Real.exp (-(eulerVar r * θ0 ^ 2) / 4) +
            Real.sqrt 2 * Real.exp (-(eulerVar r * Real.pi ^ 2) / 4) +
            Real.sqrt 2 * (|Δ| / Real.sqrt (eulerVar r))) * M := hcomb
      _ ≤ (ε + Real.sqrt 2 * (|Δ| / Real.sqrt (eulerVar r))) * M := by
          have : δ * (1 + Real.sqrt (2 * Real.pi)) +
              Real.sqrt 2 * Real.exp (-(eulerVar r * θ0 ^ 2) / 4) +
              Real.sqrt 2 * Real.exp (-(eulerVar r * Real.pi ^ 2) / 4) ≤ ε := by
            linarith [hδ_le, ht1, ht2]
          exact mul_le_mul_of_nonneg_right (by linarith) hMpos.le

private lemma tendsto_saddle_alpha :
    Tendsto (fun n : ℕ ↦ Real.pi / Real.sqrt (6 * (n : ℝ))) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h6 : Tendsto (fun n : ℕ ↦ 6 * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (6 * (n : ℝ))) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h6).congr fun n ↦
        (Real.sqrt_eq_rpow _).symm
    exact tendsto_const_nhds.div_atTop hsq
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Set.mem_Ioi.mpr (_root_.div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))

private lemma tendsto_saddle_radius :
    Tendsto (fun n : ℕ ↦ Real.exp (-(Real.pi / Real.sqrt (6 * (n : ℝ))))) atTop (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h0 := (tendsto_saddle_alpha.mono_right nhdsWithin_le_nhds).neg
    rw [neg_zero] at h0
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  · filter_upwards [tendsto_saddle_alpha.eventually self_mem_nhdsWithin] with n hn
    exact Set.mem_Iio.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hn)))

private lemma saddle_shift_div_sqrt_var_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
      s ≤ n ∧
      Real.sqrt 2 * (|eulerMean (Real.exp (-(Real.pi / Real.sqrt (6 * (n : ℝ))))) -
          ((n - s : ℕ) : ℝ)| /
        Real.sqrt (eulerVar (Real.exp (-(Real.pi / Real.sqrt (6 * (n : ℝ))))))) ≤ ε := by
  obtain ⟨C, hC, hmean⟩ := exists_abs_eulerMean_sub_le
  set α : ℕ → ℝ := fun n ↦ Real.pi / Real.sqrt (6 * (n : ℝ))
  have hcut : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    simp only [Function.comp_apply]
    rw [show (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_sub hnR]
    norm_num
  have hterm1 : Tendsto (fun n : ℕ ↦ C * Real.sqrt (6 / Real.pi ^ 2) * Real.sqrt (α n))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (α n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_saddle_alpha.mono_right nhdsWithin_le_nhds)
    simpa only [mul_zero] using hsq.const_mul (C * Real.sqrt (6 / Real.pi ^ 2))
  have hterm2 : Tendsto (fun n : ℕ ↦
      Real.sqrt (6 / Real.pi ^ 2) * (Real.pi / Real.sqrt 6) ^ (3 / 2 : ℝ) *
        (n : ℝ) ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using h0.const_mul
      (Real.sqrt (6 / Real.pi ^ 2) * (Real.pi / Real.sqrt 6) ^ (3 / 2 : ℝ))
  have hbound : Tendsto (fun n : ℕ ↦
      Real.sqrt 2 * (C * Real.sqrt (6 / Real.pi ^ 2) * Real.sqrt (α n) +
        Real.sqrt (6 / Real.pi ^ 2) * (Real.pi / Real.sqrt 6) ^ (3 / 2 : ℝ) *
          (n : ℝ) ^ (-(1 / 12 : ℝ)))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hterm1.add hterm2).const_mul (Real.sqrt 2)
  filter_upwards [eventually_ge_atTop 1,
    tendsto_saddle_alpha.eventually (Ioo_mem_nhdsGT one_pos),
    (tendsto_eulerVar_mul_pow.comp tendsto_saddle_alpha).eventually
      (Ici_mem_nhds (by linarith [sq_pos_of_pos Real.pi_pos] : Real.pi ^ 2 / 6 < Real.pi ^ 2 / 3)),
    hcut.eventually (Iic_mem_nhds one_pos),
    hbound.eventually (Iic_mem_nhds hε)]
    with n hn ⟨hα0, hα1⟩ hvar_lo hcut_le hbd s hs
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_le_n : s ≤ n := by
    have h1 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
      have := (div_le_iff₀ hnR).mp hcut_le; linarith
    have : (s : ℝ) ≤ (n : ℝ) := hs.trans h1
    exact_mod_cast this
  refine ⟨hs_le_n, ?_⟩
  have hpi_alpha : Real.pi ^ 2 / (6 * (α n) ^ 2) = (n : ℝ) := by
    simp only [α, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * (n : ℝ))]
    field_simp [Real.pi_pos.ne', hnR.ne']
  have hm := hmean (α n) ⟨hα0, hα1⟩
  rw [hpi_alpha] at hm
  have hdiff : |eulerMean (Real.exp (-(α n))) - ((n - s : ℕ) : ℝ)| ≤
      C / α n + (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Nat.cast_sub hs_le_n]
    have htri := abs_add_le (eulerMean (Real.exp (-(α n))) - (n : ℝ)) (s : ℝ)
    have hs_abs : |(s : ℝ)| = (s : ℝ) := abs_of_nonneg (Nat.cast_nonneg s)
    have heq : eulerMean (Real.exp (-(α n))) - ((n : ℝ) - (s : ℝ)) =
        (eulerMean (Real.exp (-(α n))) - (n : ℝ)) + (s : ℝ) := by ring
    rw [heq]; linarith
  have hvar_ge : Real.pi ^ 2 / 6 / (α n) ^ 3 ≤ eulerVar (Real.exp (-(α n))) :=
    (div_le_iff₀ (pow_pos hα0 3)).mpr hvar_lo
  have hsqrt_ge : Real.sqrt (Real.pi ^ 2 / 6) / (α n) ^ (3 / 2 : ℝ) ≤
      Real.sqrt (eulerVar (Real.exp (-(α n)))) := by
    have h1 := Real.sqrt_le_sqrt hvar_ge
    rw [Real.sqrt_div (by positivity [Real.pi_pos]), Real.sqrt_eq_rpow ((α n) ^ 3),
      ← Real.rpow_natCast (α n) 3, ← Real.rpow_mul hα0.le,
      show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (3 / 2 : ℝ) by norm_num] at h1
    exact h1
  have hinv_le : (Real.sqrt (eulerVar (Real.exp (-(α n)))))⁻¹ ≤
      Real.sqrt (6 / Real.pi ^ 2) * (α n) ^ (3 / 2 : ℝ) := by
    have hpos_l : 0 < Real.sqrt (Real.pi ^ 2 / 6) / (α n) ^ (3 / 2 : ℝ) :=
      _root_.div_pos (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])) (Real.rpow_pos_of_pos hα0 _)
    refine (inv_anti₀ hpos_l hsqrt_ge).trans_eq ?_
    rw [inv_div, div_eq_mul_inv, mul_comm, ← Real.sqrt_inv, inv_div]
  have hpart1 : (C / α n) * (Real.sqrt (6 / Real.pi ^ 2) * (α n) ^ (3 / 2 : ℝ)) =
      C * Real.sqrt (6 / Real.pi ^ 2) * Real.sqrt (α n) := by
    rw [Real.sqrt_eq_rpow (α n)]
    have hsub : (α n) ^ (3 / 2 : ℝ) / α n = (α n) ^ (1 / 2 : ℝ) := by
      rw [show (α n) ^ (3 / 2 : ℝ) / α n = (α n) ^ (3 / 2 : ℝ) / (α n) ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_sub hα0,
        show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    calc (C / α n) * (Real.sqrt (6 / Real.pi ^ 2) * (α n) ^ (3 / 2 : ℝ))
        = C * Real.sqrt (6 / Real.pi ^ 2) * ((α n) ^ (3 / 2 : ℝ) / α n) := by ring
      _ = C * Real.sqrt (6 / Real.pi ^ 2) * (α n) ^ (1 / 2 : ℝ) := by rw [hsub]
  have hpart2 : (n : ℝ) ^ (2 / 3 : ℝ) * (Real.sqrt (6 / Real.pi ^ 2) * (α n) ^ (3 / 2 : ℝ)) =
      Real.sqrt (6 / Real.pi ^ 2) * (Real.pi / Real.sqrt 6) ^ (3 / 2 : ℝ) *
        (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
    have hα_eq : α n = (Real.pi / Real.sqrt 6) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simp only [α]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_eq_rpow (n : ℝ),
        Real.rpow_neg hnR.le]
      ring
    rw [hα_eq, Real.mul_rpow (by positivity [Real.pi_pos]) (Real.rpow_nonneg hnR.le _),
      ← Real.rpow_mul hnR.le]
    have hmul_n : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (3 / 2 : ℝ)) =
        (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      rw [← Real.rpow_add hnR]; norm_num
    calc (n : ℝ) ^ (2 / 3 : ℝ) * (Real.sqrt (6 / Real.pi ^ 2) *
          ((Real.pi / Real.sqrt 6) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (3 / 2 : ℝ))))
        = Real.sqrt (6 / Real.pi ^ 2) * (Real.pi / Real.sqrt 6) ^ (3 / 2 : ℝ) *
            ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (3 / 2 : ℝ))) := by ring
      _ = Real.sqrt (6 / Real.pi ^ 2) * (Real.pi / Real.sqrt 6) ^ (3 / 2 : ℝ) *
            (n : ℝ) ^ (-(1 / 12 : ℝ)) := by rw [hmul_n]
  have hdiv_le : |eulerMean (Real.exp (-(α n))) - ((n - s : ℕ) : ℝ)| /
      Real.sqrt (eulerVar (Real.exp (-(α n)))) ≤
      C * Real.sqrt (6 / Real.pi ^ 2) * Real.sqrt (α n) +
        Real.sqrt (6 / Real.pi ^ 2) * (Real.pi / Real.sqrt 6) ^ (3 / 2 : ℝ) *
          (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
    rw [div_eq_mul_inv]
    calc |eulerMean (Real.exp (-(α n))) - ((n - s : ℕ) : ℝ)| *
            (Real.sqrt (eulerVar (Real.exp (-(α n)))))⁻¹
        ≤ (C / α n + (n : ℝ) ^ (2 / 3 : ℝ)) *
            (Real.sqrt (6 / Real.pi ^ 2) * (α n) ^ (3 / 2 : ℝ)) :=
          mul_le_mul hdiff hinv_le (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
      _ = (C / α n) * (Real.sqrt (6 / Real.pi ^ 2) * (α n) ^ (3 / 2 : ℝ)) +
            (n : ℝ) ^ (2 / 3 : ℝ) * (Real.sqrt (6 / Real.pi ^ 2) * (α n) ^ (3 / 2 : ℝ)) := by ring
      _ = C * Real.sqrt (6 / Real.pi ^ 2) * Real.sqrt (α n) +
            Real.sqrt (6 / Real.pi ^ 2) * (Real.pi / Real.sqrt 6) ^ (3 / 2 : ℝ) *
              (n : ℝ) ^ (-(1 / 12 : ℝ)) := by rw [hpart1, hpart2]
  exact (mul_le_mul_of_nonneg_left hdiv_le (Real.sqrt_nonneg 2)).trans hbd

/-- **Uniform Hardy–Ramanujan partition ratio asymptotic**: for every $\varepsilon > 0$,
eventually as $n \to \infty$ and uniformly for all $s \in \mathbb{N}$ with $s \le n^{2/3}$,
$(1 - \varepsilon) e^{-s \pi / \sqrt{6 n}} \le p(n - s) / p(n) \le
(1 + \varepsilon) e^{-s \pi / \sqrt{6 n}}$. -/
theorem card_partition_div_uniform_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
      (1 - ε) * Real.exp (-(s : ℝ) * (Real.pi / Real.sqrt (6 * (n : ℝ)))) ≤
        (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) ∧
      (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) ≤
        (1 + ε) * Real.exp (-(s : ℝ) * (Real.pi / Real.sqrt (6 * (n : ℝ)))) := by
  set δ : ℝ := min (1 / 4) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδe : δ ≤ ε / 4 := min_le_right _ _
  filter_upwards [eventually_ge_atTop 1,
    (saddle_master_bounds (by positivity : 0 < δ / 2)).comap
      (fun n : ℕ ↦ Real.exp (-(Real.pi / Real.sqrt (6 * (n : ℝ)))))
      |>.filter_mono tendsto_saddle_radius.le_comap,
    tendsto_saddle_radius.eventually (Ioo_mem_nhdsLT zero_lt_one),
    tendsto_saddle_radius.eventually eventually_eulerVar_bounds,
    saddle_shift_div_sqrt_var_uniform (by positivity : 0 < δ / 2)]
    with n hn hsaddle ⟨hr0, hr1⟩ ⟨hvar_lo, _⟩ hshift s hs
  set α : ℝ := Real.pi / Real.sqrt (6 * (n : ℝ))
  set r : ℝ := Real.exp (-α)
  obtain ⟨_, _, hMpos⟩ := eulerSaddleMain_pos hr0 hr1 hvar_lo
  set M : ℝ := (eulerEval r).re / Real.sqrt (2 * Real.pi * eulerVar r)
  obtain ⟨hs_le_n, hsh_s⟩ := hshift s hs
  obtain ⟨_, hsh_0⟩ := hshift 0 (by simp only [CharP.cast_eq_zero]; positivity)
  have h0_abs : |(Fintype.card n.Partition : ℝ) * r ^ n / M - 1| ≤ δ := by
    have h1 := (hsaddle n).2
    have h2 : ((n - 0 : ℕ) : ℝ) = (n : ℝ) := by simp
    rw [h2] at hsh_0
    linarith
  have hs_abs : |(Fintype.card (n - s).Partition : ℝ) * r ^ (n - s) / M - 1| ≤ δ := by
    have h1 := (hsaddle (n - s)).2
    linarith
  have h0_lo : (1 - δ) * M ≤ (Fintype.card n.Partition : ℝ) * r ^ n := by
    have := (abs_le.mp h0_abs).1
    exact (le_div_iff₀ hMpos).mp (by linarith)
  have h0_hi : (Fintype.card n.Partition : ℝ) * r ^ n ≤ (1 + δ) * M := by
    have := (abs_le.mp h0_abs).2
    exact (div_le_iff₀ hMpos).mp (by linarith)
  have hs_lo : (1 - δ) * M ≤ (Fintype.card (n - s).Partition : ℝ) * r ^ (n - s) := by
    have := (abs_le.mp hs_abs).1
    exact (le_div_iff₀ hMpos).mp (by linarith)
  have hs_hi : (Fintype.card (n - s).Partition : ℝ) * r ^ (n - s) ≤ (1 + δ) * M := by
    have := (abs_le.mp hs_abs).2
    exact (div_le_iff₀ hMpos).mp (by linarith)
  have hratio_eq : (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) =
      ((Fintype.card (n - s).Partition : ℝ) * r ^ (n - s)) /
        ((Fintype.card n.Partition : ℝ) * r ^ n) * Real.exp (-(s : ℝ) * α) := by
    have hrpow : r ^ n = r ^ (n - s) * r ^ s := by rw [← pow_add, Nat.sub_add_cancel hs_le_n]
    have hrs : r ^ s = Real.exp (-(s : ℝ) * α) := by
      simp only [r, ← Real.exp_natCast_mul]; congr 1; ring
    have hne : r ^ (n - s) ≠ 0 := pow_ne_zero _ hr0.ne'
    have hne2 : r ^ s ≠ 0 := pow_ne_zero _ hr0.ne'
    rw [hrpow, ← hrs]
    field_simp [hne, hne2]
  have hpn_pos : 0 < (Fintype.card n.Partition : ℝ) * r ^ n := by nlinarith
  have hlo_c : 1 - ε ≤ (1 - δ) / (1 + δ) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hhi_c : (1 + δ) / (1 - δ) ≤ 1 + ε := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [hratio_eq]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc 1 - ε ≤ (1 - δ) / (1 + δ) := hlo_c
      _ = ((1 - δ) * M) / ((1 + δ) * M) := by field_simp [hMpos.ne']
      _ ≤ ((Fintype.card (n - s).Partition : ℝ) * r ^ (n - s)) /
            ((Fintype.card n.Partition : ℝ) * r ^ n) :=
          div_le_div₀ (by positivity) hs_lo hpn_pos h0_hi
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc ((Fintype.card (n - s).Partition : ℝ) * r ^ (n - s)) /
            ((Fintype.card n.Partition : ℝ) * r ^ n)
        ≤ ((1 + δ) * M) / ((1 - δ) * M) :=
          div_le_div₀ (by positivity) hs_hi (mul_pos (by linarith) hMpos) h0_lo
      _ = (1 + δ) / (1 - δ) := by field_simp [hMpos.ne']
      _ ≤ 1 + ε := hhi_c

/-- **Global exponential upper bound on partition ratios**: eventually as $n \to \infty$, for all
$s \le n$, $p(n - s) / p(n) \le 2 e^{-s \pi / \sqrt{6 n}}$. -/
theorem card_partition_div_le_two_mul_exp :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ n,
      (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) ≤
        2 * Real.exp (-(s : ℝ) * (Real.pi / Real.sqrt (6 * (n : ℝ)))) := by
  filter_upwards [eventually_ge_atTop 1,
    (saddle_master_bounds (by norm_num : (0 : ℝ) < 1 / 8)).comap
      (fun n : ℕ ↦ Real.exp (-(Real.pi / Real.sqrt (6 * (n : ℝ)))))
      |>.filter_mono tendsto_saddle_radius.le_comap,
    tendsto_saddle_radius.eventually (Ioo_mem_nhdsLT zero_lt_one),
    tendsto_saddle_radius.eventually eventually_eulerVar_bounds,
    saddle_shift_div_sqrt_var_uniform (by norm_num : (0 : ℝ) < 1 / 8)]
    with n hn hsaddle ⟨hr0, hr1⟩ ⟨hvar_lo, _⟩ hshift s hs
  set α : ℝ := Real.pi / Real.sqrt (6 * (n : ℝ))
  set r : ℝ := Real.exp (-α)
  obtain ⟨_, _, hMpos⟩ := eulerSaddleMain_pos hr0 hr1 hvar_lo
  set M : ℝ := (eulerEval r).re / Real.sqrt (2 * Real.pi * eulerVar r)
  obtain ⟨_, hsh_0⟩ := hshift 0 (by simp only [CharP.cast_eq_zero]; positivity)
  have h0_abs : |(Fintype.card n.Partition : ℝ) * r ^ n / M - 1| ≤ 1 / 4 := by
    have h1 := (hsaddle n).2
    have h2 : ((n - 0 : ℕ) : ℝ) = (n : ℝ) := by simp
    rw [h2] at hsh_0
    linarith
  have h0_lo : (3 / 4 : ℝ) * M ≤ (Fintype.card n.Partition : ℝ) * r ^ n := by
    have := (abs_le.mp h0_abs).1
    exact (le_div_iff₀ hMpos).mp (by linarith)
  have hs_hi : (Fintype.card (n - s).Partition : ℝ) * r ^ (n - s) ≤ (9 / 8 : ℝ) * M := by
    have := (hsaddle (n - s)).1
    linarith
  have hratio_eq : (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) =
      ((Fintype.card (n - s).Partition : ℝ) * r ^ (n - s)) /
        ((Fintype.card n.Partition : ℝ) * r ^ n) * Real.exp (-(s : ℝ) * α) := by
    have hrpow : r ^ n = r ^ (n - s) * r ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
    have hrs : r ^ s = Real.exp (-(s : ℝ) * α) := by
      simp only [r, ← Real.exp_natCast_mul]; congr 1; ring
    have hne : r ^ (n - s) ≠ 0 := pow_ne_zero _ hr0.ne'
    have hne2 : r ^ s ≠ 0 := pow_ne_zero _ hr0.ne'
    rw [hrpow, ← hrs]
    field_simp [hne, hne2]
  rw [hratio_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc ((Fintype.card (n - s).Partition : ℝ) * r ^ (n - s)) /
          ((Fintype.card n.Partition : ℝ) * r ^ n)
      ≤ ((9 / 8 : ℝ) * M) / ((3 / 4 : ℝ) * M) :=
        div_le_div₀ (by positivity) hs_hi (by positivity) h0_lo
    _ = 3 / 2 := by field_simp [hMpos.ne']; ring
    _ ≤ 2 := by norm_num

/-- **Global exponential upper bound on partition ratios** (existential form): there exists
$C > 0$ such that eventually for all $n$ and all $s \le n$,
$p(n - s) / p(n) \le C e^{-s \pi / \sqrt{6 n}}$. -/
theorem exists_card_partition_div_le_exp :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s ≤ n,
      (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) ≤
        C * Real.exp (-(s : ℝ) * (Real.pi / Real.sqrt (6 * (n : ℝ)))) :=
  ⟨2, two_pos, card_partition_div_le_two_mul_exp⟩

end Nat.Partition
