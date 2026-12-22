module

public import PaperLib.Combinatorics.PlanePartition.MacMahonHayman
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Near-Saddle Asymptotics and Shifted Ratio Bounds for MacMahon's Generating Series

Proves the quantitative mean and variance asymptotics for `PlanePartition.macMahonMean` and
`PlanePartition.macMahonVar` at $r = e^{-d}$ as $d \searrow 0$, establishes the direct
saddle-point asymptotic equivalence for plane-partition counts
`Nat.card {π : PlanePartition // π.volume = n}` via Cauchy's polar integral and local cubic Taylor
approximation, and deduces the uniform shifted-coefficient ratio bound and $L^1$ circle-integral
bound.

All results are proved under standard Lean axioms only.

## Main declarations

- `PlanePartition.exists_abs_macMahonMean_sub_le`, `PlanePartition.tendsto_macMahonVar_mul_pow`:
  quantitative asymptotics for `macMahonMean` and `macMahonVar` as $r = e^{-d} \nearrow 1$.
- `PlanePartition.isEquivalent_natCard_volume_hayman`: near-saddle asymptotic equivalence for
  plane-partition counts `Nat.card {π : PlanePartition // π.volume = n}`.
- `PlanePartition.eventually_natCard_volume_sub_div_le`: uniform shifted-coefficient ratio bound
  for plane-partition counts.
- `PlanePartition.exists_integral_norm_evalAt_macMahonSeries_le`: $L^1$ circle-integral bound
  $\int_{-\pi}^{\pi} \|M(r e^{i\theta})\| \, d\theta \le C M(r) / \sqrt{b(r)}$ as $r \nearrow 1$.

## References

* Ljuben Mutafchiev, *Large Parts of Random Plane Partitions: a Poisson Limit Theorem*,
  arXiv:2003.11577 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal PowerSeries Topology
open Asymptotics Filter MeasureTheory

namespace PlanePartition

/-! ### Elementary zeta(3) and kernel bounds -/

private lemma summable_inv_nat_add_one_cube' :
    Summable fun m : ℕ ↦ (((m + 1 : ℝ) ^ 3)⁻¹ : ℝ) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
    Nat.succ_injective
  exact h.congr fun m ↦ by simp [one_div]

private lemma re_riemannZeta_three_eq_tsum' :
    (riemannZeta 3).re = ∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹ := by
  have h1 : (1 : ℝ) < (3 : ℂ).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
  have hterm : ∀ m : ℕ, 1 / ((m : ℂ) + 1) ^ (3 : ℂ) = ((((m + 1 : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
    intro m
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, one_div]
    push_cast; rfl
  simp_rw [hterm]
  rw [Complex.re_tsum (Complex.summable_ofReal.mpr summable_inv_nat_add_one_cube')]
  simp only [Complex.ofReal_re]

private lemma re_riemannZeta_three_pos' : 0 < (riemannZeta 3).re := by
  rw [re_riemannZeta_three_eq_tsum']
  have h0 : (0 : ℝ) < (((0 : ℕ) + 1 : ℝ) ^ 3)⁻¹ := by norm_num
  exact h0.trans_le (summable_inv_nat_add_one_cube'.le_tsum 0 fun _ _ ↦ by positivity)

private lemma exp_neg_div_one_sub_pow_le' {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 0 < m) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ m ≤ (m : ℝ) ^ m / u ^ m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have h2 : u / (m : ℝ) ≤ Real.exp (u / (m : ℝ)) * (1 - Real.exp (-u)) := by
    have ha : u / (m : ℝ) + 1 ≤ Real.exp (u / (m : ℝ)) := Real.add_one_le_exp (u / (m : ℝ))
    have hb : Real.exp (u / (m : ℝ) + (-u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [div_le_self hu.le hm1]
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

private lemma exp_taylor4_remainder {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let a := u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
    0 ≤ Real.exp u - (1 + a) ∧ Real.exp u - (1 + a) ≤ u ^ 5 := by
  dsimp only
  have hlo := Real.sum_le_exp_of_nonneg hu0 5
  have hhi := Real.exp_bound' hu0 hu1 (by norm_num : 0 < 5)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hlo hhi
  exact ⟨by linarith, by linarith [pow_nonneg hu0 5]⟩

private noncomputable def tiltedMeanKernel (u : ℝ) : ℝ :=
  Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3

private noncomputable def tiltedVarKernel (u : ℝ) : ℝ :=
  u * (Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) / (1 - Real.exp (-u)) ^ 4)

private lemma abs_tiltedMeanKernel_sub_le_of_le_one {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    |tiltedMeanKernel u - 2 / u ^ 3| ≤ 108 / (1 + u ^ 3) := by
  have he1 : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have h1e : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have hrew : tiltedMeanKernel u = Real.exp u * (Real.exp u + 1) / (Real.exp u - 1) ^ 3 := by
    simp only [tiltedMeanKernel, Real.exp_neg]; field_simp [(Real.exp_pos u).ne', he1.ne', h1e.ne']
  set a := u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
  set r := Real.exp u - (1 + a)
  obtain ⟨hr0, hr5⟩ := exp_taylor4_remainder hu.le hu1
  have hre : Real.exp u = 1 + a + r := by simp [r]
  have har : a + r = Real.exp u - 1 := by linarith
  have hnum_eq : Real.exp u * (Real.exp u + 1) / (Real.exp u - 1) ^ 3 - 2 / u ^ 3 =
      (u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3) /
        (u ^ 3 * (Real.exp u - 1) ^ 3) := by
    rw [hre, show 1 + a + r - 1 = a + r by ring, show 1 + a + r + 1 = 2 + a + r by ring]
    field_simp [(har ▸ he1).ne', (pow_pos hu 3).ne']
  have hle1 : ∀ k : ℕ, u ^ k ≤ 1 := fun k ↦ pow_le_one₀ hu.le hu1
  have ha0 : 0 ≤ a := by simp only [a]; positivity
  have ha_le : a ≤ 2 * u := by
    have h2 : u ^ 2 ≤ u := by nlinarith
    have h3 : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
    have h4 : u ^ 4 ≤ u := by nlinarith [pow_nonneg hu.le 3]
    simp only [a]; linarith
  have hr_le_u : r ≤ u := hr5.trans (by nlinarith [hle1 4])
  have hmain : |u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3| ≤ u ^ 7 := by
    rw [show u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3 =
        u ^ 7 * (1 / 24 + u / 48 + 7 * u ^ 2 / 864 + u ^ 3 / 576 - u ^ 5 / 6912) by
          simp only [a]; ring, abs_mul, abs_of_nonneg (pow_nonneg hu.le 7)]
    have hbr : |1 / 24 + u / 48 + 7 * u ^ 2 / 864 + u ^ 3 / 576 - u ^ 5 / 6912| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hle1 2, hle1 3, hle1 5, pow_nonneg hu.le 2,
        pow_nonneg hu.le 3, pow_nonneg hu.le 5]
    nlinarith [pow_nonneg hu.le 7]
  have hrem : |u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3 -
      (u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3)| ≤ 46 * u ^ 7 := by
    rw [show u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3 -
        (u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3) =
        r * (u ^ 3 * (3 + 2 * a + r) - (6 * a ^ 2 + 6 * a * r + 2 * r ^ 2)) by ring,
      abs_mul, abs_of_nonneg hr0]
    have hA : 0 ≤ u ^ 3 * (3 + 2 * a + r) := by positivity
    have hA' : u ^ 3 * (3 + 2 * a + r) ≤ 8 * u ^ 2 :=
      (mul_le_mul (by nlinarith [sq_nonneg u] : u ^ 3 ≤ u ^ 2) (by linarith : 3 + 2 * a + r ≤ 8)
        (by positivity) (sq_nonneg u)).trans_eq (by ring)
    have hB : 0 ≤ 6 * a ^ 2 + 6 * a * r + 2 * r ^ 2 := by positivity
    have ha2 : a ^ 2 ≤ 4 * u ^ 2 := (pow_le_pow_left₀ ha0 ha_le 2).trans_eq (by ring)
    have har' : a * r ≤ 2 * u ^ 2 :=
      (mul_le_mul ha_le hr_le_u hr0 (by positivity)).trans_eq (by ring)
    have hr2 : r ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0 hr_le_u 2
    have hinner : |u ^ 3 * (3 + 2 * a + r) - (6 * a ^ 2 + 6 * a * r + 2 * r ^ 2)| ≤ 46 * u ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul hr5 hinner (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hnum : |u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3| ≤ 47 * u ^ 7 := by
    have htri := abs_add_le (u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3 -
        (u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3)) (u ^ 3 * (1 + a) * (2 + a) - 2 * a ^ 3)
    simpa using htri.trans (by linarith)
  have hden : u ^ 6 ≤ u ^ 3 * (Real.exp u - 1) ^ 3 :=
    (show u ^ 6 = u ^ 3 * u ^ 3 by ring).trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu.le (by linarith [Real.add_one_le_exp u]) 3) (by positivity))
  rw [hrew, hnum_eq, abs_div, abs_of_pos (mul_pos (pow_pos hu 3) (pow_pos he1 3))]
  calc |u ^ 3 * (1 + a + r) * (2 + a + r) - 2 * (a + r) ^ 3| / (u ^ 3 * (Real.exp u - 1) ^ 3)
      ≤ (47 * u ^ 7) / u ^ 6 := div_le_div₀ (by positivity) hnum (pow_pos hu 6) hden
    _ = 47 * u := by field_simp [hu.ne']
    _ ≤ 47 := by nlinarith
    _ ≤ 108 / (1 + u ^ 3) := by rw [le_div_iff₀ (by positivity)]; linarith [hle1 3]

private lemma abs_tiltedMeanKernel_sub_le {u : ℝ} (hu : 0 < u) :
    |tiltedMeanKernel u - 2 / u ^ 3| ≤ 108 / (1 + u ^ 3) := by
  by_cases hu1 : u ≤ 1
  · exact abs_tiltedMeanKernel_sub_le_of_le_one hu hu1
  · push Not at hu1
    have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hK_le : tiltedMeanKernel u ≤ 54 / u ^ 3 := by
      rw [show tiltedMeanKernel u =
        (1 + Real.exp (-u)) * (Real.exp (-u) / (1 - Real.exp (-u)) ^ 3) by
        simp only [tiltedMeanKernel]; ring]
      exact (mul_le_mul (by linarith : 1 + Real.exp (-u) ≤ 2)
        (exp_neg_div_one_sub_pow_le' hu (m := 3) (by norm_num))
        (by positivity) (by norm_num)).trans_eq (by ring)
    have hK0 : 0 ≤ tiltedMeanKernel u := by
      have : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      simp only [tiltedMeanKernel]; positivity
    have habs : |tiltedMeanKernel u - 2 / u ^ 3| ≤ 54 / u ^ 3 := by
      have h2pos : 0 < 2 / u ^ 3 := by positivity
      have h2le54 : 2 / u ^ 3 ≤ 54 / u ^ 3 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      rw [abs_le]; constructor <;> linarith
    have h1u : 1 + u ^ 3 ≤ 2 * u ^ 3 := by linarith [one_le_pow₀ hu1.le (n := 3)]
    exact habs.trans (by rw [div_le_div_iff₀ (pow_pos hu 3) (by positivity)]; linarith)

private lemma abs_tiltedVar_poly_main_le {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    let a := u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
    |u ^ 4 * (1 + a) * ((1 + a) ^ 2 + 4 * (1 + a) + 1) - 6 * a ^ 4| ≤ 2 * u ^ 8 := by
  intro a
  rw [show u ^ 4 * (1 + a) * ((1 + a) ^ 2 + 4 * (1 + a) + 1) - 6 * a ^ 4 =
      u ^ 8 * (5 / 24 + u / 4 + 3 * u ^ 2 / 16 + 5 * u ^ 3 / 48 + 19 * u ^ 4 / 432 +
        u ^ 5 / 72 + u ^ 6 / 288 + u ^ 7 / 1728 + u ^ 8 / 18432) by simp only [a]; ring,
    abs_mul, abs_of_nonneg (pow_nonneg hu.le 8)]
  have hle1 : ∀ k : ℕ, u ^ k ≤ 1 := fun k ↦ pow_le_one₀ hu.le hu1
  have hbr : |5 / 24 + u / 4 + 3 * u ^ 2 / 16 + 5 * u ^ 3 / 48 + 19 * u ^ 4 / 432 +
      u ^ 5 / 72 + u ^ 6 / 288 + u ^ 7 / 1728 + u ^ 8 / 18432| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [hle1 2, hle1 3, hle1 4, hle1 5, hle1 6, hle1 7, hle1 8]
  exact (mul_le_mul_of_nonneg_left hbr (pow_nonneg hu.le 8)).trans_eq (by ring)

private lemma abs_tiltedVar_poly_rem_le {u a r : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (ha0 : 0 ≤ a)
    (ha_le : a ≤ 2 * u) (hr0 : 0 ≤ r) (hr5 : r ≤ u ^ 5) :
    |u ^ 4 * (1 + a + r) * ((1 + a + r) ^ 2 + 4 * (1 + a + r) + 1) - 6 * (a + r) ^ 4 -
      (u ^ 4 * (1 + a) * ((1 + a) ^ 2 + 4 * (1 + a) + 1) - 6 * a ^ 4)| ≤ 500 * u ^ 8 := by
  rw [show u ^ 4 * (1 + a + r) * ((1 + a + r) ^ 2 + 4 * (1 + a + r) + 1) - 6 * (a + r) ^ 4 -
      (u ^ 4 * (1 + a) * ((1 + a) ^ 2 + 4 * (1 + a) + 1) - 6 * a ^ 4) =
      r * (u ^ 4 * (3 * (1 + a) ^ 2 + 3 * (1 + a) * r + r ^ 2 + 8 * (1 + a) + 4 * r + 1) -
        (24 * a ^ 3 + 36 * a ^ 2 * r + 24 * a * r ^ 2 + 6 * r ^ 3)) by ring,
    abs_mul, abs_of_nonneg hr0]
  have h0 : ∀ k : ℕ, 0 ≤ u ^ k := fun k ↦ pow_nonneg hu.le k
  have hr_le_u : r ≤ u := hr5.trans (by nlinarith [pow_le_one₀ hu.le hu1 (n := 4)])
  have h1a : 1 + a ≤ 3 := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hA : 0 ≤ u ^ 4 * (3 * (1 + a) ^ 2 + 3 * (1 + a) * r + r ^ 2 +
      8 * (1 + a) + 4 * r + 1) := by positivity
  have hA' : u ^ 4 * (3 * (1 + a) ^ 2 + 3 * (1 + a) * r + r ^ 2 +
      8 * (1 + a) + 4 * r + 1) ≤ 70 * u ^ 3 := by
    have hu43 : u ^ 4 ≤ u ^ 3 := by nlinarith [h0 3]
    have h70 : 3 * (1 + a) ^ 2 + 3 * (1 + a) * r + r ^ 2 + 8 * (1 + a) + 4 * r + 1 ≤ 70 := by
      nlinarith
    exact (mul_le_mul hu43 h70 (by positivity) (h0 3)).trans_eq (by ring)
  have hB : 0 ≤ 24 * a ^ 3 + 36 * a ^ 2 * r + 24 * a * r ^ 2 + 6 * r ^ 3 := by positivity
  have ha2 : a ^ 2 ≤ 4 * u ^ 2 := (pow_le_pow_left₀ ha0 ha_le 2).trans_eq (by ring)
  have ha3 : a ^ 3 ≤ 8 * u ^ 3 := (pow_le_pow_left₀ ha0 ha_le 3).trans_eq (by ring)
  have hr2 : r ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0 hr_le_u 2
  have hr3 : r ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hr0 hr_le_u 3
  have ha2r : a ^ 2 * r ≤ 4 * u ^ 3 :=
    (mul_le_mul ha2 hr_le_u hr0 (by positivity)).trans_eq (by ring)
  have har2 : a * r ^ 2 ≤ 2 * u ^ 3 :=
    (mul_le_mul ha_le hr2 (sq_nonneg r) (by positivity)).trans_eq (by ring)
  have hinner : |u ^ 4 * (3 * (1 + a) ^ 2 + 3 * (1 + a) * r + r ^ 2 + 8 * (1 + a) + 4 * r + 1) -
      (24 * a ^ 3 + 36 * a ^ 2 * r + 24 * a * r ^ 2 + 6 * r ^ 3)| ≤ 500 * u ^ 3 := by
    rw [abs_le]; constructor <;> linarith
  exact (mul_le_mul hr5 hinner (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_tiltedVarKernel_sub_le_of_le_one {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    |tiltedVarKernel u - 6 / u ^ 3| ≤ 3072 / (1 + u ^ 3) := by
  have he1 : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have h1e : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have hrew : tiltedVarKernel u =
      u * Real.exp u * (Real.exp u ^ 2 + 4 * Real.exp u + 1) / (Real.exp u - 1) ^ 4 := by
    simp only [tiltedVarKernel]
    rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, Real.exp_neg,
      show 2 * u = (2 : ℕ) * u by push_cast; ring, Real.exp_natCast_mul]
    field_simp [(Real.exp_pos u).ne', he1.ne', h1e.ne']
  set a := u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
  set r := Real.exp u - (1 + a)
  obtain ⟨hr0, hr5⟩ := exp_taylor4_remainder hu.le hu1
  have hre : Real.exp u = 1 + a + r := by simp [r]
  have har : a + r = Real.exp u - 1 := by linarith
  have hnum_eq :
      u * Real.exp u * (Real.exp u ^ 2 + 4 * Real.exp u + 1) / (Real.exp u - 1) ^ 4 - 6 / u ^ 3 =
        (u ^ 4 * (1 + a + r) * ((1 + a + r) ^ 2 + 4 * (1 + a + r) + 1) - 6 * (a + r) ^ 4) /
          (u ^ 3 * (Real.exp u - 1) ^ 4) := by
    rw [hre, show 1 + a + r - 1 = a + r by ring]
    field_simp [(har ▸ he1).ne', (pow_pos hu 3).ne']
  have ha0 : 0 ≤ a := by simp only [a]; positivity
  have ha_le : a ≤ 2 * u := by
    have h2 : u ^ 2 ≤ u := by nlinarith
    have h3 : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
    have h4 : u ^ 4 ≤ u := by nlinarith [pow_nonneg hu.le 3]
    simp only [a]; linarith
  have hmain := abs_tiltedVar_poly_main_le hu hu1
  have hrem := abs_tiltedVar_poly_rem_le hu hu1 ha0 ha_le hr0 hr5
  have hnum : |u ^ 4 * (1 + a + r) * ((1 + a + r) ^ 2 + 4 * (1 + a + r) + 1) -
      6 * (a + r) ^ 4| ≤ 502 * u ^ 8 := by
    have htri := abs_add_le
      (u ^ 4 * (1 + a + r) * ((1 + a + r) ^ 2 + 4 * (1 + a + r) + 1) - 6 * (a + r) ^ 4 -
        (u ^ 4 * (1 + a) * ((1 + a) ^ 2 + 4 * (1 + a) + 1) - 6 * a ^ 4))
      (u ^ 4 * (1 + a) * ((1 + a) ^ 2 + 4 * (1 + a) + 1) - 6 * a ^ 4)
    simpa using htri.trans (by linarith)
  have hden : u ^ 7 ≤ u ^ 3 * (Real.exp u - 1) ^ 4 :=
    (show u ^ 7 = u ^ 3 * u ^ 4 by ring).trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu.le (by linarith [Real.add_one_le_exp u]) 4) (by positivity))
  rw [hrew, hnum_eq, abs_div, abs_of_pos (mul_pos (pow_pos hu 3) (pow_pos he1 4))]
  calc |u ^ 4 * (1 + a + r) * ((1 + a + r) ^ 2 + 4 * (1 + a + r) + 1) - 6 * (a + r) ^ 4| /
        (u ^ 3 * (Real.exp u - 1) ^ 4)
      ≤ (502 * u ^ 8) / u ^ 7 := div_le_div₀ (by positivity) hnum (pow_pos hu 7) hden
    _ = 502 * u := by field_simp [hu.ne']
    _ ≤ 502 := by nlinarith
    _ ≤ 3072 / (1 + u ^ 3) := by
        rw [le_div_iff₀ (by positivity)]; linarith [pow_le_one₀ hu.le hu1 (n := 3)]

private lemma abs_tiltedVarKernel_sub_le {u : ℝ} (hu : 0 < u) :
    |tiltedVarKernel u - 6 / u ^ 3| ≤ 3072 / (1 + u ^ 3) := by
  by_cases hu1 : u ≤ 1
  · exact abs_tiltedVarKernel_sub_le_of_le_one hu hu1
  · push Not at hu1
    have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hle2 : Real.exp (-2 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hK_le : tiltedVarKernel u ≤ 1536 / u ^ 3 := by
      rw [show tiltedVarKernel u = u * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) *
        (Real.exp (-u) / (1 - Real.exp (-u)) ^ 4) by simp only [tiltedVarKernel]; ring]
      exact (mul_le_mul (by nlinarith : u * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) ≤ 6 * u)
        (exp_neg_div_one_sub_pow_le' hu (m := 4) (by norm_num))
        (by positivity) (by positivity)).trans_eq (by field_simp [hu.ne']; ring)
    have hK0 : 0 ≤ tiltedVarKernel u := by
      have : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      simp only [tiltedVarKernel]; positivity
    have habs : |tiltedVarKernel u - 6 / u ^ 3| ≤ 1536 / u ^ 3 := by
      have h6pos : 0 < 6 / u ^ 3 := by positivity
      have h6le : 6 / u ^ 3 ≤ 1536 / u ^ 3 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      rw [abs_le]; constructor <;> linarith
    have h1u : 1 + u ^ 3 ≤ 2 * u ^ 3 := by linarith [one_le_pow₀ hu1.le (n := 3)]
    exact habs.trans (by rw [div_le_div_iff₀ (pow_pos hu 3) (by positivity)]; linarith)

private lemma summable_inv_one_add_cube {d : ℝ} (hd : 0 < d) :
    Summable fun k : ℕ ↦ (1 + (((k + 1 : ℝ) * d) ^ 3))⁻¹ := by
  refine (summable_inv_nat_add_one_cube'.mul_left (d ^ 3)⁻¹).of_nonneg_of_le
    (fun _ ↦ by positivity) (fun k ↦ ?_)
  rw [← mul_inv, mul_comm (d ^ 3), ← mul_pow]
  exact inv_anti₀ (by positivity) (by linarith)

private lemma tsum_inv_one_add_cube_le {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∑' k : ℕ, (1 + (((k + 1 : ℝ) * d) ^ 3))⁻¹ ≤ 3 / d := by
  set N : ℕ := Nat.floor (1 / d)
  have h1d : (1 : ℝ) < 1 / d := by rw [lt_div_iff₀ hd0]; linarith
  have hN_pos : 0 < N := Nat.floor_pos.mpr h1d.le
  have hN_le : (N : ℝ) ≤ 1 / d := Nat.floor_le (by positivity)
  have hN_gt : 1 / d < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / d)
  have hsum := summable_inv_one_add_cube hd0
  rw [← hsum.sum_add_tsum_nat_add N]
  have hhead : ∑ k ∈ Finset.range N, (1 + (((k + 1 : ℝ) * d) ^ 3))⁻¹ ≤ 1 / d :=
    (Finset.sum_le_sum fun k _ ↦ inv_le_one_of_one_le₀
      (by linarith [pow_nonneg (by positivity : 0 ≤ (k + 1 : ℝ) * d) 3])).trans
      (by simpa using hN_le)
  have htail_le : ∑' j : ℕ, (1 + ((((j + N : ℕ) + 1 : ℝ) * d) ^ 3))⁻¹ ≤ 2 / d := by
    have hs_tail : Summable fun j : ℕ ↦ (1 + ((((j + N : ℕ) + 1 : ℝ) * d) ^ 3))⁻¹ :=
      hsum.comp_injective (add_left_injective N)
    have htele : HasSum (fun j : ℕ ↦
        (2 * d ^ 3)⁻¹ * ((((j + N : ℕ) : ℝ) ^ 2)⁻¹ - (((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹))
        ((2 * d ^ 3)⁻¹ * (((N : ℝ) ^ 2)⁻¹)) := by
      have h0 : HasSum (fun j : ℕ ↦ (((j + N : ℕ) : ℝ) ^ 2)⁻¹ - (((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹)
          (((N : ℝ) ^ 2)⁻¹ - 0) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have hpart : ∀ M : ℕ, ∑ j ∈ Finset.range M, ((((j + N : ℕ) : ℝ) ^ 2)⁻¹ -
                (((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
                ((N : ℝ) ^ 2)⁻¹ - (((M + N : ℕ) : ℝ) ^ 2)⁻¹ := fun M ↦ by
            induction M with
            | zero => simp
            | succ M ih => rw [Finset.sum_range_succ, ih, Nat.add_right_comm M 1 N]; ring
          simp_rw [hpart]
          exact tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop
            (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp
              (tendsto_add_atTop_nat N))))
        · intro j; exact sub_nonneg.mpr (inv_anti₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ (j + N)) 2))
      simpa only [sub_zero] using h0.mul_left (2 * d ^ 3)⁻¹
    have hterm : ∀ j : ℕ, (1 + ((((j + N : ℕ) + 1 : ℝ) * d) ^ 3))⁻¹ ≤
        (2 * d ^ 3)⁻¹ * ((((j + N : ℕ) : ℝ) ^ 2)⁻¹ - (((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      intro j
      set m : ℝ := ((j + N : ℕ) : ℝ)
      have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 1 ≤ j + N)
      have hm0 : 0 < m := by linarith
      rw [show (((j + N + 1 : ℕ) : ℝ)) = m + 1 by simp [m]]
      have hstep1 : (1 + ((m + 1) * d) ^ 3)⁻¹ ≤ (d ^ 3)⁻¹ * ((m + 1) ^ 3)⁻¹ := by
        rw [← mul_inv, mul_comm (d ^ 3), ← mul_pow]; exact inv_anti₀ (by positivity) (by linarith)
      have hstep2 : 2 * ((m + 1) ^ 3)⁻¹ ≤ (m ^ 2)⁻¹ - ((m + 1) ^ 2)⁻¹ := by
        rw [inv_sub_inv (pow_pos hm0 2).ne' (pow_pos (by linarith : 0 < m + 1) 2).ne',
          ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (by linarith : 0 < m + 1) 3)
            (mul_pos (pow_pos hm0 2) (pow_pos (by linarith : 0 < m + 1) 2))]
        nlinarith [sq_nonneg m, sq_nonneg (m + 1)]
      exact hstep1.trans ((by field_simp [hd0.ne'] : (d ^ 3)⁻¹ * ((m + 1) ^ 3)⁻¹ =
        (2 * d ^ 3)⁻¹ * (2 * ((m + 1) ^ 3)⁻¹)).trans_le
        (mul_le_mul_of_nonneg_left hstep2 (by positivity)))
    have hsum_le := (hs_tail.tsum_le_tsum hterm htele.summable).trans_eq htele.tsum_eq
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have hd2 : 1 / (2 * d) < (N : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hd0).mp (by linarith : 1 / d < 2 * N)
      linarith
    have hinv : ((N : ℝ) ^ 2)⁻¹ ≤ 4 * d ^ 2 := by
      have := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hd2.le 2)
      have hrew : ((1 / (2 * d)) ^ 2)⁻¹ = 4 * d ^ 2 := by field_simp [hd0.ne']; ring
      linarith
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq
      (by field_simp [hd0.ne']; ring))
  have h123 : 1 / d + 2 / d = 3 / d := by ring
  linarith

/-! ### Quantitative tilted mean and variance asymptotics -/

private lemma abs_tsum_le_of_le_inv_cube {f : ℕ → ℝ} {C d : ℝ} (hC : 0 ≤ C) (hd0 : 0 < d)
    (hd1 : d < 1) (hf : ∀ k : ℕ, |f k| ≤ C / (1 + (((k + 1 : ℝ) * d) ^ 3))) :
    |∑' k : ℕ, f k| ≤ 3 * C / d := by
  have hs_dom : Summable fun k : ℕ ↦ C * (1 + (((k + 1 : ℝ) * d) ^ 3))⁻¹ :=
    (summable_inv_one_add_cube hd0).mul_left C
  have hf' : ∀ k : ℕ, ‖f k‖ ≤ C * (1 + (((k + 1 : ℝ) * d) ^ 3))⁻¹ := fun k ↦ by
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]; exact hf k
  have hs_norm : Summable fun k : ℕ ↦ ‖f k‖ :=
    hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf'
  have hnorm : ‖∑' k : ℕ, f k‖ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hs_norm
  rw [Real.norm_eq_abs] at hnorm
  calc |∑' k : ℕ, f k|
      ≤ ∑' k : ℕ, ‖f k‖ := hnorm
    _ ≤ ∑' k : ℕ, C * (1 + (((k + 1 : ℝ) * d) ^ 3))⁻¹ := hs_norm.tsum_le_tsum hf' hs_dom
    _ = C * ∑' k : ℕ, (1 + (((k + 1 : ℝ) * d) ^ 3))⁻¹ := tsum_mul_left
    _ ≤ C * (3 / d) := mul_le_mul_of_nonneg_left (tsum_inv_one_add_cube_le hd0 hd1) hC
    _ = 3 * C / d := by ring

/-- **Quantitative tilted mean asymptotic**: as $r = e^{-d} \nearrow 1$,
$a(e^{-d}) = 2 \zeta(3) d^{-3} + O(d^{-1})$ uniformly for $d \in (0, 1)$. -/
theorem exists_abs_macMahonMean_sub_le :
    ∃ C > 0, ∀ d ∈ Set.Ioo (0 : ℝ) 1,
      |macMahonMean (Real.exp (-d)) - 2 * (riemannZeta 3).re / d ^ 3| ≤ C / d := by
  refine ⟨324, by norm_num, fun d ⟨hd0, hd1⟩ ↦ ?_⟩
  have hr0 : 0 ≤ Real.exp (-d) := (Real.exp_pos _).le
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0)
  have ha_eq : macMahonMean (Real.exp (-d)) =
      ∑' k : ℕ, tiltedMeanKernel ((k + 1 : ℝ) * d) := by
    rw [macMahonMean_eq hr0 hr1]
    refine tsum_congr fun k ↦ ?_
    have hpow : (Real.exp (-d)) ^ (k + 1) = Real.exp (-((k + 1 : ℝ) * d)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [tiltedMeanKernel, hpow]
  have hz_eq : 2 * (riemannZeta 3).re / d ^ 3 = ∑' k : ℕ, 2 / (((k + 1 : ℝ) * d) ^ 3) := by
    rw [re_riemannZeta_three_eq_tsum', div_eq_mul_inv, mul_assoc, mul_comm _ (d ^ 3)⁻¹,
      ← mul_assoc, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by field_simp [hd0.ne']
  have hs_z : Summable fun k : ℕ ↦ 2 / (((k + 1 : ℝ) * d) ^ 3) :=
    (summable_inv_nat_add_one_cube'.mul_left (2 / d ^ 3)).congr fun k ↦ by field_simp [hd0.ne']
  have hs_diff : Summable fun k : ℕ ↦
      tiltedMeanKernel ((k + 1 : ℝ) * d) - 2 / (((k + 1 : ℝ) * d) ^ 3) :=
    Summable.of_norm (((summable_inv_one_add_cube hd0).mul_left 108).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [Real.norm_eq_abs, ← div_eq_mul_inv]
        exact abs_tiltedMeanKernel_sub_le (u := (k + 1 : ℝ) * d) (by positivity))
  have hs_a : Summable fun k : ℕ ↦ tiltedMeanKernel ((k + 1 : ℝ) * d) :=
    (hs_diff.add hs_z).congr fun k ↦ by ring
  rw [ha_eq, hz_eq, ← hs_a.tsum_sub hs_z]
  have hle := abs_tsum_le_of_le_inv_cube (C := 108) (by norm_num) hd0 hd1 fun k ↦
    abs_tiltedMeanKernel_sub_le (u := (k + 1 : ℝ) * d) (by positivity)
  linarith

private lemma abs_macMahonVar_mul_pow_sub_le {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    |macMahonVar (Real.exp (-d)) * d ^ 4 - 6 * (riemannZeta 3).re| ≤ 9216 * d ^ 2 := by
  have hr0 : 0 ≤ Real.exp (-d) := (Real.exp_pos _).le
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0)
  have hmul_d : d * macMahonVar (Real.exp (-d)) =
      ∑' k : ℕ, tiltedVarKernel ((k + 1 : ℝ) * d) := by
    rw [macMahonVar_eq hr0 hr1, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hpow : (Real.exp (-d)) ^ (k + 1) = Real.exp (-((k + 1 : ℝ) * d)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hpow2 : (Real.exp (-d)) ^ (2 * (k + 1)) = Real.exp (-2 * ((k + 1 : ℝ) * d)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [tiltedVarKernel, hpow, hpow2]; ring
  have h6z : 6 * (riemannZeta 3).re / d ^ 3 = ∑' k : ℕ, 6 / (((k + 1 : ℝ) * d) ^ 3) := by
    rw [re_riemannZeta_three_eq_tsum', div_eq_mul_inv, mul_assoc, mul_comm _ (d ^ 3)⁻¹,
      ← mul_assoc, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by field_simp [hd0.ne']
  have hs_z : Summable fun k : ℕ ↦ 6 / (((k + 1 : ℝ) * d) ^ 3) :=
    (summable_inv_nat_add_one_cube'.mul_left (6 / d ^ 3)).congr fun k ↦ by field_simp [hd0.ne']
  have hs_diff : Summable fun k : ℕ ↦
      tiltedVarKernel ((k + 1 : ℝ) * d) - 6 / (((k + 1 : ℝ) * d) ^ 3) :=
    Summable.of_norm (((summable_inv_one_add_cube hd0).mul_left 3072).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [Real.norm_eq_abs, ← div_eq_mul_inv]
        exact abs_tiltedVarKernel_sub_le (u := (k + 1 : ℝ) * d) (by positivity))
  have hs_b : Summable fun k : ℕ ↦ tiltedVarKernel ((k + 1 : ℝ) * d) :=
    (hs_diff.add hs_z).congr fun k ↦ by ring
  have hsub : |d * macMahonVar (Real.exp (-d)) - 6 * (riemannZeta 3).re / d ^ 3| ≤ 9216 / d := by
    rw [hmul_d, h6z, ← hs_b.tsum_sub hs_z]
    have hle := abs_tsum_le_of_le_inv_cube (C := 3072) (by norm_num) hd0 hd1 fun k ↦
      abs_tiltedVarKernel_sub_le (u := (k + 1 : ℝ) * d) (by positivity)
    linarith
  have hmul3 : |macMahonVar (Real.exp (-d)) * d ^ 4 - 6 * (riemannZeta 3).re| =
      d ^ 3 * |d * macMahonVar (Real.exp (-d)) - 6 * (riemannZeta 3).re / d ^ 3| := by
    calc |macMahonVar (Real.exp (-d)) * d ^ 4 - 6 * (riemannZeta 3).re|
        = |d ^ 3 * (d * macMahonVar (Real.exp (-d)) - 6 * (riemannZeta 3).re / d ^ 3)| := by
          congr 1; field_simp [hd0.ne']
      _ = d ^ 3 * |d * macMahonVar (Real.exp (-d)) - 6 * (riemannZeta 3).re / d ^ 3| := by
          rw [abs_mul, abs_of_pos (pow_pos hd0 3)]
  rw [hmul3]
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by field_simp [hd0.ne'])

/-- **Tilted variance asymptotic**: $d^4 b(e^{-d}) \to 6 \zeta(3)$ as $d \searrow 0$. -/
theorem tendsto_macMahonVar_mul_pow :
    Tendsto (fun d : ℝ ↦ macMahonVar (Real.exp (-d)) * d ^ 4)
      (𝓝[>] 0) (𝓝 (6 * (riemannZeta 3).re)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (Real.sqrt_pos.mpr (by positivity :
    0 < ε / 9216)))] with d ⟨hd0, hd_lt⟩
  rw [Real.dist_eq]
  have hdsq : d ^ 2 < ε / 9216 := (pow_lt_pow_left₀ (hd_lt.trans_le (min_le_right _ _)) hd0.le
    two_ne_zero).trans_eq (Real.sq_sqrt (by positivity))
  exact (abs_macMahonVar_mul_pow_sub_le hd0 (hd_lt.trans_le (min_le_left _ _))).trans_lt
    (by linarith)

/-! ### Local Taylor approximation and off-arc decay -/

private lemma tendsto_neg_log_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa [Pi.neg_def] using
      (Real.continuousAt_log one_ne_zero).neg.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    exact Set.mem_Ioi.mpr (neg_pos.mpr (Real.log_neg hr0 hr1))

private lemma tendsto_one_sub_rpow_nhdsLT_one {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ ↦ (1 - r) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub tendsto_id :
      Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (1 - 1))).mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).continuousAt (x := 0)).tendsto.comp hsub

private lemma eventually_macMahonVar_le_div_pow :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), macMahonVar r ≤ 12 * (riemannZeta 3).re / (1 - r) ^ 4 := by
  have hcomp := tendsto_macMahonVar_mul_pow.comp tendsto_neg_log_nhdsLT_one
  have hlt : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      macMahonVar (Real.exp (-(-Real.log r))) * (-Real.log r) ^ 4 <
        12 * (riemannZeta 3).re :=
    hcomp.eventually (gt_mem_nhds (by linarith [re_riemannZeta_three_pos']))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hlt] with r ⟨hr0, hr1⟩ hbound
  have hr_eq : Real.exp (-(-Real.log r)) = r := by rw [neg_neg, Real.exp_log hr0]
  rw [hr_eq] at hbound
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_le : 1 - r ≤ -Real.log r := by
    have := Real.add_one_le_exp (Real.log r)
    rw [Real.exp_log hr0] at this; linarith
  have hpow : (1 - r) ^ 4 ≤ (-Real.log r) ^ 4 := pow_le_pow_left₀ h1r.le h1r_le 4
  have hpos : 0 ≤ macMahonVar r := (macMahonVar_pos hr0 hr1).le
  rw [le_div_iff₀ (pow_pos h1r 4)]
  exact (mul_le_mul_of_nonneg_left hpow hpos).trans hbound.le

private lemma norm_macMahonLog_circle_sub_quad_le {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖macMahonLog ((r : ℂ) * Complex.exp (Complex.I * θ)) -
      (macMahonLog r + Complex.I * (θ : ℂ) * (macMahonMean r : ℂ) -
        (θ : ℂ) ^ 2 * (macMahonVar r : ℂ) / 2)‖ ≤
      (375000 * (riemannZeta 3).re / (1 - r) ^ 5) * |θ| ^ 3 := by
  set z : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (Complex.I * t)
  set ψ : ℝ → ℂ := fun t ↦ macMahonLog (z t)
  have hzC : ∀ w : ℂ, HasDerivAt (fun s : ℂ ↦ (r : ℂ) * Complex.exp (Complex.I * s))
      (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * w))) w := fun w ↦ by
    simpa only [Function.comp_def, mul_one, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_exp (Complex.I * w)).comp w
        ((hasDerivAt_id' w).const_mul Complex.I)).const_mul (r : ℂ)
  have hmem : ∀ t : ℝ, z t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
    simpa [z, Metric.mem_ball, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_I_mul_ofReal] using hr1
  have hcomp : ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) →
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g (z s)) (Complex.I * z t * deriv g (z t)) t :=
    fun {g} hg t ↦ (by simpa only [Function.comp_def, mul_comm] using
      (hg _ (hmem t)).differentiableAt.hasDerivAt.comp (t : ℂ) (hzC t) :
      HasDerivAt (fun w : ℂ ↦ g ((r : ℂ) * Complex.exp (Complex.I * w))) _ (t : ℂ)).comp_ofReal
  have hd1 : ∀ t, HasDerivAt ψ (Complex.I * z t * deriv macMahonLog (z t)) t :=
    hcomp analyticOnNhd_macMahonLog
  have hd2 : ∀ t, HasDerivAt (deriv ψ)
      (-(z t * deriv macMahonLog (z t)) - z t ^ 2 * deriv (deriv macMahonLog) (z t)) t := fun t ↦ by
    rw [show deriv ψ = fun s ↦ Complex.I * z s * deriv macMahonLog (z s) from
      funext fun s ↦ (hd1 s).deriv]
    convert (((hzC t).comp_ofReal.const_mul Complex.I).mul
      (hcomp analyticOnNhd_macMahonLog.deriv t)) using 1
    linear_combination
      -(z t * deriv macMahonLog (z t) + z t ^ 2 * deriv (deriv macMahonLog) (z t)) * Complex.I_sq
  have hd3 : ∀ t, HasDerivAt (iteratedDeriv 2 ψ) (-Complex.I * (z t * deriv macMahonLog (z t) +
      3 * z t ^ 2 * deriv (deriv macMahonLog) (z t) +
      z t ^ 3 * iteratedDeriv 3 macMahonLog (z t))) t := fun t ↦ by
    rw [show iteratedDeriv 2 ψ = fun s ↦
      -(z s * deriv macMahonLog (z s)) - z s ^ 2 * deriv (deriv macMahonLog) (z s) from
      funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd2 s).deriv]
    convert (((hzC t).comp_ofReal.mul (hcomp analyticOnNhd_macMahonLog.deriv t)).neg.sub
      (((hzC t).comp_ofReal.pow 2).mul (hcomp analyticOnNhd_macMahonLog.deriv.deriv t))) using 1
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Pi.pow_apply, Nat.cast_ofNat]; ring
  set M : ℝ := 375000 * (riemannZeta 3).re / (1 - r) ^ 5
  have hM0 : 0 ≤ M := by positivity [re_riemannZeta_three_pos', sub_pos.mpr hr1]
  let F : ℝ → ℂ := fun t ↦
    ψ t + ((θ : ℂ) - t) * deriv ψ t + (((θ : ℂ) - t) ^ 2 / 2) * iteratedDeriv 2 ψ t
  have hF : ∀ t, HasDerivAt F ((((θ : ℂ) - t) ^ 2 / 2) * iteratedDeriv 3 ψ t) t := fun t ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ (θ : ℂ) - u) (-1) t := by
      simpa only [zero_sub, Complex.ofReal_one] using
        (hasDerivAt_const t (θ : ℂ)).fun_sub (hasDerivAt_id' t).ofReal_comp
    convert ((hd1 t).differentiableAt.hasDerivAt.fun_add
      (hsub.mul (hd2 t).differentiableAt.hasDerivAt)).fun_add
      (((hsub.fun_pow 2).div_const 2).mul (hd3 t).differentiableAt.hasDerivAt) using 1
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_ofNat]; ring
  have hmvt := (convex_Icc (min 0 θ) (max 0 θ)).norm_image_sub_le_of_norm_deriv_le
    (C := M * |θ| ^ 2) (fun t _ ↦ (hF t).differentiableAt) (fun t ht ↦ by
      rw [(hF t).deriv, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have ht1 : |θ - t| ≤ |θ| := by
        rcases le_total 0 θ with h | h
        · simp only [min_eq_left h, max_eq_right h] at ht
          rw [abs_of_nonneg h, abs_le]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
        · simp only [min_eq_right h, max_eq_left h] at ht
          rw [abs_of_nonpos h, abs_le]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have h3le : ‖iteratedDeriv 3 ψ t‖ ≤ M :=
        norm_iteratedDeriv_three_macMahonLog_circle_le hr0 hr1 t
      have h1 := mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht1 2)
        zero_le_two) h3le (norm_nonneg _) (by positivity)
      nlinarith [sq_nonneg |θ|])
    ⟨min_le_left 0 θ, le_max_left 0 θ⟩ ⟨min_le_right 0 θ, le_max_right 0 θ⟩
  simp only [F, sub_self, Complex.ofReal_zero, sub_zero, zero_pow two_ne_zero, zero_div, zero_mul,
    add_zero, Real.norm_eq_abs] at hmvt
  rw [mul_assoc, ← pow_succ] at hmvt
  have hψ0 : ψ 0 = macMahonLog r := by simp [ψ, z]
  have hdψ0 : deriv ψ 0 = Complex.I * (macMahonMean r : ℂ) :=
    deriv_macMahonLog_circle_zero hr0.le hr1
  have hd2ψ0 : iteratedDeriv 2 ψ 0 = -(macMahonVar r : ℂ) :=
    iteratedDeriv_two_macMahonLog_circle_zero hr0.le hr1
  rw [hψ0, hdψ0, hd2ψ0] at hmvt
  convert hmvt using 2
  ring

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

private lemma evalAt_macMahonSeries_ofReal_eq_cexp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (((PowerSeries.macMahonSeries ℝ).evalAt r : ℝ) : ℂ) = Complex.exp (macMahonLog r) := by
  have hrC : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  rw [← evalAt_macMahonSeries_eq_exp hrC]
  simp only [PowerSeries.evalAt_def, Algebra.smul_def, Complex.coe_algebraMap]
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

private lemma macMahon_local_approx :
    ∀ ε > 0, ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ∀ θ : ℝ, |θ| ≤ (1 - r) ^ (7 / 4 : ℝ) →
      ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
        ((((PowerSeries.macMahonSeries ℝ).evalAt r : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ) * (macMahonMean r : ℂ) -
            (θ : ℂ) ^ 2 * (macMahonVar r : ℂ) / 2)) - 1‖ ≤ ε := by
  intro ε hε
  have hs0 := tendsto_one_sub_rpow_nhdsLT_one (p := 1 / 4) (by norm_num)
  set C3 : ℝ := 375000 * (riemannZeta 3).re
  have hC3 : 0 < C3 := by positivity [re_riemannZeta_three_pos']
  have hsmall : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      (1 - r) ^ (1 / 4 : ℝ) < min 1 (ε / 2) / C3 :=
    hs0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hsmall] with r ⟨hr0, hr1⟩ hsm θ hθ
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz : ‖z‖ < 1 := by
    simpa [z, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_I_mul_ofReal]
      using hr1
  have hre_r := evalAt_macMahonSeries_ofReal_eq_cexp hr0.le hr1
  set w : ℂ := macMahonLog z - (macMahonLog r + Complex.I * (θ : ℂ) * (macMahonMean r : ℂ) -
    (θ : ℂ) ^ 2 * (macMahonVar r : ℂ) / 2)
  have hquot : (PowerSeries.macMahonSeries ℝ).evalAt z /
      ((((PowerSeries.macMahonSeries ℝ).evalAt r : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ : ℂ) * (macMahonMean r : ℂ) -
          (θ : ℂ) ^ 2 * (macMahonVar r : ℂ) / 2)) =
      Complex.exp w := by
    rw [evalAt_macMahonSeries_eq_exp hz, hre_r, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1; simp only [w]; ring
  rw [hquot]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hpow3 : |θ| ^ 3 ≤ (1 - r) ^ (21 / 4 : ℝ) := by
    calc |θ| ^ 3 ≤ ((1 - r) ^ (7 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hθ 3
      _ = (1 - r) ^ (21 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1r.le]; norm_num
  have hw_le : ‖w‖ ≤ min 1 (ε / 2) := by
    calc ‖w‖ ≤ (C3 / (1 - r) ^ 5) * |θ| ^ 3 := norm_macMahonLog_circle_sub_quad_le hr0 hr1
      _ ≤ (C3 / (1 - r) ^ 5) * (1 - r) ^ (21 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow3 (by positivity)
      _ = C3 * (1 - r) ^ (1 / 4 : ℝ) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_natCast (1 - r) 5, mul_div_assoc,
            ← Real.rpow_sub h1r]
          norm_num
      _ ≤ min 1 (ε / 2) := by
          have := (lt_div_iff₀ hC3).mp hsm; linarith
  have hexp := Complex.norm_exp_sub_one_le (hw_le.trans (min_le_left _ _))
  linarith [hw_le.trans (min_le_right _ _)]

private lemma norm_evalAt_macMahonSeries_le_of_sin_ge {r θ t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 ≤ t) (ht : t ≤ 4 * r * Real.sin (θ / 2) ^ 2) :
    ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
      (PowerSeries.macMahonSeries ℝ).evalAt r *
        Real.exp (-(r * t / ((1 - r) ^ 2 * ((1 - r) ^ 2 + t)))) := by
  set s : ℝ := 1 - r
  have hs0 : 0 < s := sub_pos.mpr hr1
  have hfpos : 0 < (PowerSeries.macMahonSeries ℝ).evalAt r :=
    evalAt_macMahonSeries_pos hr0.le hr1
  have hmono : t / (s ^ 2 + t) ≤
      (4 * r * Real.sin (θ / 2) ^ 2) / (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hs0]
  have hmul : r * t / (s ^ 2 * (s ^ 2 + t)) ≤
      4 * r ^ 2 * Real.sin (θ / 2) ^ 2 / (s ^ 2 * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
    calc r * t / (s ^ 2 * (s ^ 2 + t))
        = (r / s ^ 2) * (t / (s ^ 2 + t)) := (div_mul_div_comm r (s ^ 2) t (s ^ 2 + t)).symm
      _ ≤ (r / s ^ 2) * ((4 * r * Real.sin (θ / 2) ^ 2) /
            (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 4 * r ^ 2 * Real.sin (θ / 2) ^ 2 / (s ^ 2 * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
          rw [div_mul_div_comm]; ring
  have hexp_le : Real.exp (-(4 * r ^ 2 * Real.sin (θ / 2) ^ 2) /
      ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2))) ≤
      Real.exp (-(r * t / ((1 - r) ^ 2 * ((1 - r) ^ 2 + t)))) := by
    rw [neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hmul)
  exact (norm_evalAt_macMahonSeries_le hr0 hr1 θ).trans
    (mul_le_mul_of_nonneg_left hexp_le hfpos.le)

private lemma macMahon_off_arc_decay :
    ∀ ε > 0, ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ∀ θ : ℝ,
      (1 - r) ^ (7 / 4 : ℝ) ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt (macMahonVar r) *
        ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ε * (PowerSeries.macMahonSeries ℝ).evalAt r := by
  intro ε hε
  have hs0 := tendsto_one_sub_rpow_nhdsLT_one (p := 1 / 2) (by norm_num)
  set C0 : ℝ := Real.sqrt (12 * (riemannZeta 3).re) * (120 * (2 * Real.pi ^ 2) ^ 5)
  have hC0 : 0 < C0 := by positivity [re_riemannZeta_three_pos', Real.pi_pos]
  have hsmall : ∀ᶠ r in 𝓝[<] (1 : ℝ), (1 - r) ^ (1 / 2 : ℝ) < ε / C0 :=
    hs0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    eventually_macMahonVar_le_div_pow, hsmall] with r ⟨hr_half, hr1⟩ hvar_le hsm θ hθlo hθhi
  have hr0 : 0 < r := by linarith
  set s : ℝ := 1 - r
  have hs_pos : 0 < s := sub_pos.mpr hr1
  have hs_lt1 : s < 1 := by linarith
  have hsin : (1 - r) ^ (7 / 4 : ℝ) / Real.pi ≤ |Real.sin (θ / 2)| :=
    (div_le_div_of_nonneg_right hθlo Real.pi_pos.le).trans (abs_sin_half_ge_div_pi hθhi)
  have hsin_sq : s ^ (7 / 2 : ℝ) / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsin 2
    rw [sq_abs, div_pow, ← Real.rpow_natCast (s ^ (7 / 4 : ℝ)) 2,
      ← Real.rpow_mul hs_pos.le] at hsq
    norm_num at hsq; exact hsq
  set t0 : ℝ := 2 / Real.pi ^ 2 * s ^ (7 / 2 : ℝ)
  have ht0_pos : 0 < t0 := by positivity [Real.pi_pos]
  have ht0_le_t : t0 ≤ 4 * r * Real.sin (θ / 2) ^ 2 := by
    calc t0 = 2 * (s ^ (7 / 2 : ℝ) / Real.pi ^ 2) := by simp only [t0]; ring
      _ ≤ (4 * r) * Real.sin (θ / 2) ^ 2 :=
          mul_le_mul (by linarith) hsin_sq (by positivity) (by positivity)
  have ht0_le_s2 : t0 ≤ s ^ 2 := by
    have h72 : s ^ (7 / 2 : ℝ) ≤ s ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hs_pos hs_lt1.le (by norm_num)
    rw [Real.rpow_two] at h72
    have hpi : 2 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.two_le_pi]
    exact (mul_le_mul hpi h72 (by positivity) zero_le_one).trans_eq (one_mul _)
  set y : ℝ := 1 / (2 * Real.pi ^ 2) * s ^ (-1 / 2 : ℝ)
  have hy0 : 0 < y := by positivity [Real.pi_pos]
  have hexp_ge : y ≤ r * t0 / (s ^ 2 * (s ^ 2 + t0)) := by
    have h1 : r * t0 / (s ^ 2 * (2 * s ^ 2)) ≤ r * t0 / (s ^ 2 * (s ^ 2 + t0)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h2 : y ≤ r * t0 / (s ^ 2 * (2 * s ^ 2)) := by
      have hs4 : s ^ 2 * s ^ 2 = s ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs_pos]; norm_num
      have hsub : s ^ (7 / 2 : ℝ) / s ^ (4 : ℝ) = s ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_sub hs_pos]; norm_num
      have hy_eq : y = (1 / 2) * t0 / (s ^ 2 * (2 * s ^ 2)) := by
        simp only [y, t0]
        calc 1 / (2 * Real.pi ^ 2) * s ^ (-1 / 2 : ℝ)
            = 1 / (2 * Real.pi ^ 2) * (s ^ (7 / 2 : ℝ) / (s ^ 2 * s ^ 2)) := by rw [hs4, hsub]
          _ = (1 / 2) * (2 / Real.pi ^ 2 * s ^ (7 / 2 : ℝ)) / (s ^ 2 * (2 * s ^ 2)) := by
              field_simp [hs_pos.ne', Real.pi_pos.ne']
      rw [hy_eq]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    exact h2.trans h1
  have hexp_tail : Real.exp (-y) ≤ 120 * (2 * Real.pi ^ 2) ^ 5 * s ^ (5 / 2 : ℝ) := by
    have hfac := Real.pow_div_factorial_le_exp y hy0.le 5
    rw [show (Nat.factorial 5 : ℝ) = 120 by norm_num] at hfac
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) hfac).trans_eq ?_
    simp only [y, mul_pow, one_div, inv_pow, ← Real.rpow_natCast (s ^ (-1 / 2 : ℝ)) 5,
      ← Real.rpow_mul hs_pos.le]
    norm_num
    rw [Real.rpow_neg hs_pos.le]
    field_simp [(pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2) 5).ne',
      (Real.rpow_pos_of_pos hs_pos (5 / 2 : ℝ)).ne']
  have hsqrt_var : Real.sqrt (macMahonVar r) ≤ Real.sqrt (12 * (riemannZeta 3).re) / s ^ 2 := by
    calc Real.sqrt (macMahonVar r)
        ≤ Real.sqrt (12 * (riemannZeta 3).re / s ^ 4) := Real.sqrt_le_sqrt hvar_le
      _ = Real.sqrt (12 * (riemannZeta 3).re) / Real.sqrt (s ^ 4) :=
          Real.sqrt_div (by positivity [re_riemannZeta_three_pos']) _
      _ = Real.sqrt (12 * (riemannZeta 3).re) / s ^ 2 := by
          rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg s)]
  have hfpos : 0 < (PowerSeries.macMahonSeries ℝ).evalAt r := evalAt_macMahonSeries_pos hr0.le hr1
  have hprod_le : Real.sqrt (macMahonVar r) * Real.exp (-y) ≤ ε := by
    have hpow_sub : s ^ (5 / 2 : ℝ) / s ^ (2 : ℝ) = s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub hs_pos]; norm_num
    calc Real.sqrt (macMahonVar r) * Real.exp (-y)
        ≤ (Real.sqrt (12 * (riemannZeta 3).re) / s ^ 2) *
            (120 * (2 * Real.pi ^ 2) ^ 5 * s ^ (5 / 2 : ℝ)) :=
          mul_le_mul hsqrt_var hexp_tail (Real.exp_pos _).le (by positivity)
      _ = C0 * s ^ (1 / 2 : ℝ) := by
          simp only [C0]; rw [← Real.rpow_natCast s 2, Nat.cast_ofNat, ← hpow_sub]; ring
      _ ≤ ε := by have := (lt_div_iff₀ hC0).mp hsm; linarith
  have hexp_le : Real.exp (-(r * t0 / ((1 - r) ^ 2 * ((1 - r) ^ 2 + t0)))) ≤ Real.exp (-y) :=
    Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
  have hnorm := (norm_evalAt_macMahonSeries_le_of_sin_ge hr0 hr1 ht0_pos.le ht0_le_t).trans
    (mul_le_mul_of_nonneg_left hexp_le hfpos.le)
  calc Real.sqrt (macMahonVar r) *
        ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖
      ≤ Real.sqrt (macMahonVar r) * ((PowerSeries.macMahonSeries ℝ).evalAt r * Real.exp (-y)) :=
        mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
    _ = (Real.sqrt (macMahonVar r) * Real.exp (-y)) * (PowerSeries.macMahonSeries ℝ).evalAt r := by
        ring
    _ ≤ ε * (PowerSeries.macMahonSeries ℝ).evalAt r :=
        mul_le_mul_of_nonneg_right hprod_le hfpos.le

/-! ### Gaussian saddle-point integral and near-saddle asymptotics -/

private lemma gaussian_fourier_hayman (a b : ℝ) (hb : 0 < b) (n : ℕ) :
    ((Real.sqrt b / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      (∫ θ : ℝ, Complex.exp (Complex.I * ((a : ℂ) - (n : ℂ)) * (θ : ℂ) -
        ((b : ℂ) / 2) * (θ : ℂ) ^ 2)) =
      (Real.exp (-((a - (n : ℝ)) ^ 2) / (2 * b)) : ℂ) := by
  rw [show (∫ θ : ℝ, Complex.exp (Complex.I * ((a : ℂ) - (n : ℂ)) * (θ : ℂ) -
      ((b : ℂ) / 2) * (θ : ℂ) ^ 2)) = ∫ θ : ℝ, Complex.exp (Complex.I * ((a : ℂ) - (n : ℂ)) *
        (θ : ℂ)) * Complex.exp (-((b : ℂ) / 2) * (θ : ℂ) ^ 2) by
      congr 1; ext θ; rw [← Complex.exp_add]; congr 1; ring,
    fourierIntegral_gaussian (show 0 < ((b : ℂ) / 2).re by simp [hb]) ((a : ℂ) - n)]
  have hcpow : ((Real.pi : ℂ) / ((b : ℂ) / 2)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.pi / b) : ℂ) := by
    rw [show ((Real.pi : ℂ) / ((b : ℂ) / 2)) = (((2 * Real.pi / b : ℝ)) : ℂ) by
      push_cast; field_simp, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; norm_num
  have hexp_eq : Complex.exp (-((a : ℂ) - (n : ℂ)) ^ 2 / (4 * ((b : ℂ) / 2))) =
      (Real.exp (-((a - (n : ℝ)) ^ 2) / (2 * b)) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hcpow, hexp_eq, ← mul_assoc, ← Complex.ofReal_mul,
    show Real.sqrt b / Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi / b) = 1 by
      rw [Real.sqrt_div (by positivity)]
      field_simp [(Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr (by positivity)).ne'],
    Complex.ofReal_one, one_mul]

private lemma tendsto_gaussian_tail_compl :
    Tendsto (fun T : ℝ ↦ ∫ u in (Set.Ioc (-T) T)ᶜ, Real.exp (-(u ^ 2 / 2))) atTop (𝓝 0) := by
  have hint : Integrable fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)) := by
    simpa only [show ∀ u : ℝ, -(u ^ 2 / 2) = -(1 / 2) * u ^ 2 by intro u; ring] using
      integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  have hsub := (tendsto_const_nhds (x := ∫ u : ℝ, Real.exp (-(u ^ 2 / 2)))).sub
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id)
  rw [sub_self] at hsub; refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hsplit := integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hint
  have hioc : ∫ u in (-T)..T, Real.exp (-(u ^ 2 / 2)) =
      ∫ u in Set.Ioc (-T) T, Real.exp (-(u ^ 2 / 2)) :=
    intervalIntegral.integral_of_le (by linarith)
  dsimp only [id_eq]; linarith

private lemma integral_compl_Ioc_scale {b θ₀ : ℝ} (hb : 0 < b) :
    (∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, Real.exp (-(b * θ ^ 2 / 2))) = (Real.sqrt b)⁻¹ *
      ∫ u in (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ, Real.exp (-(u ^ 2 / 2)) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hpre : (fun θ : ℝ ↦ Real.sqrt b * θ) ⁻¹'
      (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ = (Set.Ioc (-θ₀) θ₀)ᶜ := by
    ext θ; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioc]
    constructor <;> intro h ⟨h1, h2⟩ <;> exact h ⟨by nlinarith, by nlinarith⟩
  rw [← integral_indicator measurableSet_Ioc.compl,
    ← integral_indicator measurableSet_Ioc.compl]
  have hind : ∀ θ : ℝ, ((Set.Ioc (-θ₀) θ₀)ᶜ.indicator (fun t : ℝ ↦ Real.exp (-(b * t ^ 2 / 2)))) θ
      = ((Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ.indicator
        (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)))) (Real.sqrt b * θ) := fun θ ↦ by
    by_cases hmem : θ ∈ (Set.Ioc (-θ₀) θ₀)ᶜ
    · have hmem' : Real.sqrt b * θ ∈ (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ := by
        rwa [← hpre] at hmem
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', mul_pow, Real.sq_sqrt hb.le]
    · have hmem' : Real.sqrt b * θ ∉ (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ := by
        rwa [← hpre] at hmem
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  simp_rw [hind]
  rw [Measure.integral_comp_mul_left (g := (Set.Ioc (-(θ₀ * Real.sqrt b))
      (θ₀ * Real.sqrt b))ᶜ.indicator fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) (Real.sqrt b),
    abs_of_pos (inv_pos.mpr hs), smul_eq_mul]

private lemma intervalIntegral_exp_neg_sq_le {b θ₀ : ℝ} (hb : 0 < b) (hθ : 0 < θ₀) :
    (∫ θ in (-θ₀)..θ₀, Real.exp (-(b * θ ^ 2 / 2))) ≤ Real.sqrt (2 * Real.pi / b) := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hg : Integrable fun θ : ℝ ↦ Real.exp (-(b * θ ^ 2 / 2)) := by
    simpa only [show ∀ θ : ℝ, -(b * θ ^ 2 / 2) = -(b / 2) * θ ^ 2 by intro θ; ring] using
      integrable_exp_neg_mul_sq (b := b / 2) (by positivity)
  refine (setIntegral_le_integral hg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_
  simpa only [show ∀ θ : ℝ, -(b * θ ^ 2 / 2) = -(b / 2) * θ ^ 2 by intro θ; ring,
    div_div_eq_mul_div, mul_comm Real.pi 2] using integral_gaussian (b / 2)

private noncomputable def macMahonHaymanError (r : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * macMahonVar r) * r ^ n *
      PowerSeries.coeff n (PowerSeries.macMahonSeries ℝ) /
      (PowerSeries.macMahonSeries ℝ).evalAt r -
    Real.exp (-((macMahonMean r - (n : ℝ)) ^ 2) / (2 * macMahonVar r))

private lemma abs_macMahonHaymanError_le_of_bounds {r θ₀ ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθpos : 0 < θ₀) (hθpi : θ₀ < Real.pi) (hε : 0 < ε)
    (hl : ∀ θ : ℝ, |θ| ≤ θ₀ →
      ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
        ((((PowerSeries.macMahonSeries ℝ).evalAt r : ℝ) : ℂ) *
          Complex.exp (Complex.I * θ * (macMahonMean r : ℂ) -
            (θ : ℂ) ^ 2 * (macMahonVar r : ℂ) / 2)) - 1‖ ≤ ε / 3)
    (hd : ∀ θ : ℝ, θ₀ ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt (macMahonVar r) *
        ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ε / (3 * Real.sqrt (2 * Real.pi)) * (PowerSeries.macMahonSeries ℝ).evalAt r)
    (htail : (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ u in (Set.Ioc (-(θ₀ * Real.sqrt (macMahonVar r)))
        (θ₀ * Real.sqrt (macMahonVar r)))ᶜ, Real.exp (-(u ^ 2 / 2)) ≤ ε / 3) (n : ℕ) :
    |macMahonHaymanError r n| ≤ ε := by
  set f := PowerSeries.macMahonSeries ℝ
  set a : ℝ := macMahonMean r; set b : ℝ := macMahonVar r
  have hfr : 0 < f.evalAt r := evalAt_macMahonSeries_pos hr0.le hr1
  have hb0 : 0 < b := macMahonVar_pos hr0 hr1
  set c_r : ℝ := Real.sqrt b / Real.sqrt (2 * Real.pi); have hc_pos : 0 < c_r := by positivity
  let H : ℝ → ℂ := fun θ ↦ (f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
    ((f.evalAt r : ℝ) : ℂ)) * Complex.exp (-(n : ℂ) * Complex.I * θ)
  let G : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * ((a : ℂ) - (n : ℂ)) * (θ : ℂ) - ((b : ℂ) / 2) * (θ : ℂ) ^ 2)
  have hH_cont : Continuous H :=
    ((continuous_evalAt_macMahonSeries_circle hr0.le hr1).div_const _).mul (by fun_prop)
  have hG_cont : Continuous G := by fun_prop
  have hG_int : Integrable G :=
    (integrable_cexp_quadratic (show 0 < ((b : ℂ) / 2).re by simp [hb0])
      (Complex.I * ((a : ℂ) - (n : ℂ))) 0).congr
      (ae_of_all _ fun θ ↦ by dsimp only [G]; congr 1; ring)
  have hG_norm : ∀ θ : ℝ, ‖G θ‖ = Real.exp (-(b * θ ^ 2 / 2)) := fun θ ↦ by
    dsimp only [G]; rw [Complex.norm_exp]; congr 1; simp [Complex.sub_re, Complex.mul_re, sq]; ring
  have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb0).ne'
  have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hmain_eq : (macMahonHaymanError r n : ℂ) =
      (c_r : ℂ) * ((∫ θ in (-Real.pi)..Real.pi, H θ) - ∫ θ : ℝ, G θ) := by
    have hterm1 : ((Real.sqrt (2 * Real.pi * b) * r ^ n * PowerSeries.coeff n f / f.evalAt r :
        ℝ) : ℂ) = (c_r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, H θ := by
      push_cast; rw [coeff_macMahonSeries_eq_polar_integral hr0 hr1 n]
      rw [show (∫ θ in (-Real.pi)..Real.pi, H θ) = (((f.evalAt r : ℝ) : ℂ))⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
          Complex.exp (-(n : ℂ) * Complex.I * θ) by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; dsimp only [H]; ring,
        ← show (Real.sqrt (2 * Real.pi * b) : ℂ) / (2 * Real.pi : ℂ) = (c_r : ℂ) by
          exact_mod_cast show Real.sqrt (2 * Real.pi * b) / (2 * Real.pi) = c_r by
            dsimp only [c_r]; rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
            field_simp; linarith]
      dsimp only [f]
      field_simp [pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne'),
        Complex.ofReal_ne_zero.mpr hfr.ne']
      congr 1
      exact intervalIntegral.integral_congr fun θ _ ↦ by congr 2; ring
    have hterm2 : (c_r : ℂ) * ∫ θ : ℝ, G θ = (Real.exp (-((a - (n : ℝ)) ^ 2) / (2 * b)) : ℂ) :=
      gaussian_fourier_hayman a b hb0 n
    rw [macMahonHaymanError, Complex.ofReal_sub, hterm1, ← hterm2, mul_sub]
  have hdiff_split : (∫ θ in (-Real.pi)..Real.pi, H θ) - (∫ θ : ℝ, G θ) =
      (∫ θ in (-θ₀)..θ₀, (H θ - G θ)) + (∫ θ in (-Real.pi)..(-θ₀), H θ) +
        (∫ θ in θ₀..Real.pi, H θ) - (∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hH_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) θ₀)
        (hH_cont.intervalIntegrable (μ := MeasureTheory.volume) θ₀ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hH_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-θ₀))
        (hH_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ₀) θ₀),
      show (∫ θ : ℝ, G θ) = (∫ θ in (-θ₀)..θ₀, G θ) + ∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact (integral_add_compl measurableSet_Ioc hG_int).symm,
      intervalIntegral.integral_sub (hH_cont.intervalIntegrable _ _)
        (hG_cont.intervalIntegrable _ _)]; ring
  have hB1 : c_r * ‖∫ θ in (-θ₀)..θ₀, (H θ - G θ)‖ ≤ ε / 3 := by
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (f := fun θ ↦ H θ - G θ)
      (by linarith : -θ₀ ≤ θ₀) (ae_of_all _ fun θ hθ ↦ by
        rw [show H θ - G θ = (f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
            (((f.evalAt r : ℝ) : ℂ) * Complex.exp (Complex.I * θ * (a : ℂ) -
              (θ : ℂ) ^ 2 * (b : ℂ) / 2)) - 1) * G θ by
          rw [sub_mul, one_mul, show G θ = Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ) -
            (θ : ℂ) ^ 2 * (b : ℂ) / 2) * Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) by
            dsimp only [G]; rw [← Complex.exp_add]; congr 1; ring]
          dsimp only [H]; field_simp [Complex.exp_ne_zero _, Complex.ofReal_ne_zero.mpr hfr.ne'],
          norm_mul, hG_norm]
        exact mul_le_mul_of_nonneg_right (hl θ (abs_le.mpr ⟨hθ.1.le, hθ.2⟩)) (Real.exp_pos _).le)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        (ε / 3) * Real.exp (-(b * θ ^ 2 / 2))).intervalIntegrable
          (μ := MeasureTheory.volume) _ _)
    rw [intervalIntegral.integral_const_mul] at hnorm_le
    have hcmul : c_r * Real.sqrt (2 * Real.pi / b) = 1 := by
      dsimp only [c_r]; rw [Real.sqrt_div (by positivity)]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hnorm_le hc_pos.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (intervalIntegral_exp_neg_sq_le hb0 hθpos) (by positivity : 0 ≤ ε / 3)) hc_pos.le]
  have hB2 : c_r * (‖∫ θ in (-Real.pi)..(-θ₀), H θ‖ + ‖∫ θ in θ₀..Real.pi, H θ‖) ≤ ε / 3 := by
    have hseg : ∀ u v : ℝ, u ≤ v → v - u ≤ Real.pi →
        (∀ θ ∈ Set.Ioc u v, θ₀ ≤ |θ| ∧ |θ| ≤ Real.pi) →
        ‖∫ θ in u..v, H θ‖ ≤ (ε / (3 * Real.sqrt (2 * Real.pi)) / Real.sqrt b) * Real.pi :=
      fun u v huv hlen hmem ↦ (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
        rw [Set.uIoc_of_le huv] at hθ; obtain ⟨h1, h2⟩ := hmem θ hθ
        dsimp only [H]; rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hfr.le,
          show -(n : ℂ) * Complex.I * (θ : ℂ) = Complex.I * (-(n : ℝ) * θ : ℝ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one, div_le_iff₀ hfr, div_mul_eq_mul_div,
          le_div_iff₀ (Real.sqrt_pos.mpr hb0)]; linarith [hd θ h1 h2]).trans
        (mul_le_mul_of_nonneg_left (by rwa [abs_of_nonneg (sub_nonneg.mpr huv)]) (by positivity))
    have hleft := hseg (-Real.pi) (-θ₀) (by linarith) (by linarith) fun θ hθ ↦
      ⟨by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2],
        abs_le.mpr ⟨hθ.1.le, by linarith [hθ.2, hθpos]⟩⟩
    have hright := hseg θ₀ Real.pi hθpi.le (by linarith) fun θ hθ ↦
      ⟨by rw [abs_of_pos (hθpos.trans hθ.1)]; exact hθ.1.le,
        abs_le.mpr ⟨by linarith [hθ.1, hθpos], hθ.2⟩⟩
    have hcalc : c_r * (2 * ((ε / (3 * Real.sqrt (2 * Real.pi)) / Real.sqrt b) * Real.pi)) =
        ε / 3 := by dsimp only [c_r]; field_simp; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hleft hright) hc_pos.le]
  have hB3 : c_r * ‖∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ‖ ≤ ε / 3 := by
    have h2 := mul_le_mul_of_nonneg_left (show ‖∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ‖ ≤
      (Real.sqrt b)⁻¹ * ∫ u in (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ,
        Real.exp (-(u ^ 2 / 2)) by
      rw [← integral_compl_Ioc_scale hb0]
      simpa only [hG_norm] using norm_integral_le_integral_norm G) hc_pos.le
    rw [show c_r * ((Real.sqrt b)⁻¹ * ∫ u in (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ,
      Real.exp (-(u ^ 2 / 2))) = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (Set.Ioc
        (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ, Real.exp (-(u ^ 2 / 2)) by
      dsimp only [c_r]; field_simp] at h2; exact h2.trans htail
  rw [show |macMahonHaymanError r n| = ‖(macMahonHaymanError r n : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs],
    hmain_eq, hdiff_split, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  nlinarith [norm_sub_le ((∫ θ in (-θ₀)..θ₀, (H θ - G θ)) + (∫ θ in (-Real.pi)..(-θ₀), H θ) +
      (∫ θ in θ₀..Real.pi, H θ)) (∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ),
    norm_add_le ((∫ θ in (-θ₀)..θ₀, (H θ - G θ)) + (∫ θ in (-Real.pi)..(-θ₀), H θ))
      (∫ θ in θ₀..Real.pi, H θ),
    norm_add_le (∫ θ in (-θ₀)..θ₀, (H θ - G θ)) (∫ θ in (-Real.pi)..(-θ₀), H θ),
    mul_le_mul_of_nonneg_left (norm_sub_le ((∫ θ in (-θ₀)..θ₀, (H θ - G θ)) +
      (∫ θ in (-Real.pi)..(-θ₀), H θ) + (∫ θ in θ₀..Real.pi, H θ))
      (∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ)) hc_pos.le]

private lemma tendsto_theta0_mul_sqrt_macMahonVar :
    Tendsto (fun r : ℝ ↦ (1 - r) ^ (7 / 4 : ℝ) * Real.sqrt (macMahonVar r))
      (𝓝[<] (1 : ℝ)) atTop := by
  have hcomp := tendsto_macMahonVar_mul_pow.comp tendsto_neg_log_nhdsLT_one
  have hge : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      3 * (riemannZeta 3).re ≤ macMahonVar r * (-Real.log r) ^ 4 := by
    filter_upwards [hcomp.eventually (lt_mem_nhds (by linarith [re_riemannZeta_three_pos'] :
        3 * (riemannZeta 3).re < 6 * (riemannZeta 3).re)),
      Ioo_mem_nhdsLT zero_lt_one] with r hr ⟨hr0, _⟩
    have h1 : Real.exp (-(-Real.log r)) = r := by rw [neg_neg, Real.exp_log hr0]
    dsimp only [Function.comp_apply] at hr; rw [h1] at hr; exact hr.le
  set c : ℝ := 2 ^ (-(7 / 4 : ℝ)) * Real.sqrt (3 * (riemannZeta 3).re)
  have hc : 0 < c := by positivity [re_riemannZeta_three_pos']
  have hd_top : Tendsto (fun r : ℝ ↦ c * (-Real.log r) ^ (-(1 / 4 : ℝ))) (𝓝[<] (1 : ℝ)) atTop := by
    have hinv : Tendsto (fun r : ℝ ↦ (-Real.log r)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp tendsto_neg_log_nhdsLT_one
    have hrpow : Tendsto (fun r : ℝ ↦ ((-Real.log r)⁻¹) ^ (1 / 4 : ℝ)) (𝓝[<] (1 : ℝ)) atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hinv
    refine (hrpow.const_mul_atTop hc).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hd0 : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    rw [Real.inv_rpow hd0.le, ← Real.rpow_neg hd0.le]
  refine tendsto_atTop_mono' _ ?_ hd_top
  filter_upwards [Ioo_mem_nhdsLT (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos)), hge]
    with r ⟨hr_lo, hr1⟩ hvar
  have hr0 : 0 < r := (Real.exp_pos (-1)).trans hr_lo
  set d : ℝ := -Real.log r
  have hd0 : 0 < d := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hd1 : d < 1 := by
    have := Real.log_lt_log (Real.exp_pos (-1)) hr_lo
    rw [Real.log_exp] at this; linarith
  have h1r_ge : d / 2 ≤ 1 - r := by
    have hexp : r ≤ 1 / (1 + d) := by
      rw [show r = Real.exp (-d) by simp [d, Real.exp_log hr0], Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp d])
    have h12 : d / 2 ≤ 1 - 1 / (1 + d) := by
      rw [show 1 - 1 / (1 + d) = d / (1 + d) by field_simp [(by linarith : 0 < 1 + d).ne']; ring]
      exact div_le_div_of_nonneg_left hd0.le (by positivity) (by linarith)
    linarith
  have hpow74 : 2 ^ (-(7 / 4 : ℝ)) * d ^ (7 / 4 : ℝ) ≤ (1 - r) ^ (7 / 4 : ℝ) := by
    have heq : 2 ^ (-(7 / 4 : ℝ)) * d ^ (7 / 4 : ℝ) = (d * 2⁻¹) ^ (7 / 4 : ℝ) := by
      rw [Real.mul_rpow hd0.le (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), mul_comm]
    rw [heq, ← div_eq_mul_inv]
    exact Real.rpow_le_rpow (by positivity) h1r_ge (by norm_num)
  have hsqrt_ge : Real.sqrt (3 * (riemannZeta 3).re) / d ^ 2 ≤ Real.sqrt (macMahonVar r) := by
    have hdiv : 3 * (riemannZeta 3).re / d ^ 4 ≤ macMahonVar r :=
      (div_le_iff₀ (pow_pos hd0 4)).mpr hvar
    calc Real.sqrt (3 * (riemannZeta 3).re) / d ^ 2
        = Real.sqrt (3 * (riemannZeta 3).re) / Real.sqrt (d ^ 4) := by
          rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg d)]
      _ = Real.sqrt (3 * (riemannZeta 3).re / d ^ 4) :=
          (Real.sqrt_div (by positivity [re_riemannZeta_three_pos']) _).symm
      _ ≤ Real.sqrt (macMahonVar r) := Real.sqrt_le_sqrt hdiv
  have hpow_sub : d ^ (7 / 4 : ℝ) / d ^ 2 = d ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast d 2, Nat.cast_ofNat, ← Real.rpow_sub hd0]; norm_num
  calc c * d ^ (-(1 / 4 : ℝ))
      = (2 ^ (-(7 / 4 : ℝ)) * d ^ (7 / 4 : ℝ)) * (Real.sqrt (3 * (riemannZeta 3).re) / d ^ 2) := by
        simp only [c]; rw [← hpow_sub]; ring
    _ ≤ (1 - r) ^ (7 / 4 : ℝ) * Real.sqrt (macMahonVar r) :=
        mul_le_mul hpow74 hsqrt_ge (by positivity [re_riemannZeta_three_pos']) (by positivity)

private lemma eventually_abs_macMahonHaymanError_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ∀ n : ℕ, |macMahonHaymanError r n| ≤ ε := by
  have htail_lim : Tendsto (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ u in (Set.Ioc (-((1 - r) ^ (7 / 4 : ℝ) * Real.sqrt (macMahonVar r)))
        ((1 - r) ^ (7 / 4 : ℝ) * Real.sqrt (macMahonVar r)))ᶜ,
        Real.exp (-(u ^ 2 / 2))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_gaussian_tail_compl.comp
      tendsto_theta0_mul_sqrt_macMahonVar).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, macMahon_local_approx (ε / 3) (by positivity),
    macMahon_off_arc_decay (ε / (3 * Real.sqrt (2 * Real.pi))) (by positivity),
    htail_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))] with
    r ⟨hr0, hr1⟩ hl hd htail n
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hθpos : 0 < (1 - r) ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos h1r _
  have hθpi : (1 - r) ^ (7 / 4 : ℝ) < Real.pi := by
    have hle1 : (1 - r) ^ (7 / 4 : ℝ) ≤ 1 := Real.rpow_le_one h1r.le (by linarith) (by norm_num)
    linarith [Real.two_le_pi]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (setIntegral_nonneg measurableSet_Ioc.compl fun _ _ ↦ (Real.exp_pos _).le))] at htail
  exact abs_macMahonHaymanError_le_of_bounds hr0 hr1 hθpos hθpi hε hl hd htail.le n

private lemma tendsto_exp_neg_nhdsLT_one {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦ Real.exp (-(d n))) atTop (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h0 : Tendsto d atTop (𝓝 0) := hd.mono_right nhdsWithin_le_nhds
    have hneg : Tendsto (fun n ↦ -(d n)) atTop (𝓝 0) := by simpa using h0.neg
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
  · filter_upwards [hd.eventually self_mem_nhdsWithin] with n hn
    exact Set.mem_Iio.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hn)))

private lemma tendsto_macMahonMean_sub_sq_div_macMahonVar {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝[>] 0))
    (hquad : Tendsto (fun n ↦ (2 * (riemannZeta 3).re / (d n) ^ 3 - (n : ℝ)) ^ 2 * (d n) ^ 4)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (macMahonMean (Real.exp (-(d n))) - (n : ℝ)) ^ 2 /
      macMahonVar (Real.exp (-(d n)))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hmean⟩ := exists_abs_macMahonMean_sub_le
  have hd0 : Tendsto d atTop (𝓝 0) := hd.mono_right nhdsWithin_le_nhds
  have hnum_upper : Tendsto (fun n : ℕ ↦
      2 * C ^ 2 * (d n) ^ 2 +
        2 * ((2 * (riemannZeta 3).re / (d n) ^ 3 - (n : ℝ)) ^ 2 * (d n) ^ 4))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * C ^ 2 * (d n) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((continuous_pow 2).continuousAt.tendsto.comp hd0)
    have h2 : Tendsto (fun n : ℕ ↦
        2 * ((2 * (riemannZeta 3).re / (d n) ^ 3 - (n : ℝ)) ^ 2 * (d n) ^ 4)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hquad
    simpa using h1.add h2
  have hnum : Tendsto (fun n : ℕ ↦
      (macMahonMean (Real.exp (-(d n))) - (n : ℝ)) ^ 2 * (d n) ^ 4)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hnum_upper
    filter_upwards [hd.eventually (Ioo_mem_nhdsGT one_pos)] with n ⟨hdn0, hdn1⟩
    have hm := hmean (d n) ⟨hdn0, hdn1⟩
    have hsq1 : (macMahonMean (Real.exp (-(d n))) - 2 * (riemannZeta 3).re / (d n) ^ 3) ^ 2 ≤
        (C / d n) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    have hsq2 : (macMahonMean (Real.exp (-(d n))) - (n : ℝ)) ^ 2 ≤
        2 * (macMahonMean (Real.exp (-(d n))) - 2 * (riemannZeta 3).re / (d n) ^ 3) ^ 2 +
        2 * (2 * (riemannZeta 3).re / (d n) ^ 3 - (n : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((macMahonMean (Real.exp (-(d n))) -
        2 * (riemannZeta 3).re / (d n) ^ 3) - (2 * (riemannZeta 3).re / (d n) ^ 3 - (n : ℝ)))]
    have hmul := mul_le_mul_of_nonneg_right hsq2 (pow_nonneg hdn0.le 4)
    have hpart1 : 2 * (macMahonMean (Real.exp (-(d n))) -
        2 * (riemannZeta 3).re / (d n) ^ 3) ^ 2 * (d n) ^ 4 ≤ 2 * C ^ 2 * (d n) ^ 2 := by
      calc 2 * (macMahonMean (Real.exp (-(d n))) -
            2 * (riemannZeta 3).re / (d n) ^ 3) ^ 2 * (d n) ^ 4
          ≤ 2 * (C / d n) ^ 2 * (d n) ^ 4 := by gcongr
        _ = 2 * C ^ 2 * (d n) ^ 2 := by field_simp [hdn0.ne']
    linarith
  have hden : Tendsto (fun n : ℕ ↦ macMahonVar (Real.exp (-(d n))) * (d n) ^ 4)
      atTop (𝓝 (6 * (riemannZeta 3).re)) :=
    tendsto_macMahonVar_mul_pow.comp hd
  have hquot := hnum.div hden (by positivity [re_riemannZeta_three_pos'])
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [hd.eventually self_mem_nhdsWithin] with n hn
  have hdn0 : 0 < d n := Set.mem_Ioi.mp hn
  simp only [Pi.div_apply]
  field_simp [(pow_pos hdn0 4).ne']

/-- **Near-saddle Hayman asymptotic for plane-partition counts**: for any sequence $d_n \searrow 0$
satisfying $(2 \zeta(3) d_n^{-3} - n)^2 d_n^4 \to 0$,
$\mathrm{card}\{\pi : \mathrm{volume}(\pi) = n\} \sim
\frac{M(e^{-d_n})}{\sqrt{2 \pi b(e^{-d_n})}} e^{n d_n}$ as $n \to \infty$. -/
theorem isEquivalent_natCard_volume_hayman {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝[>] 0))
    (hquad : Tendsto (fun n ↦ (2 * (riemannZeta 3).re / (d n) ^ 3 - (n : ℝ)) ^ 2 * (d n) ^ 4)
      atTop (𝓝 0)) :
    (fun n : ℕ ↦ (Nat.card {π : PlanePartition // π.volume = n} : ℝ)) ~[atTop]
      fun n ↦ (PowerSeries.macMahonSeries ℝ).evalAt (Real.exp (-(d n))) /
        Real.sqrt (2 * Real.pi * macMahonVar (Real.exp (-(d n)))) *
        (Real.exp (-(d n)) ^ n)⁻¹ := by
  have hr_tend := tendsto_exp_neg_nhdsLT_one hd
  have herr_tend : Tendsto (fun n ↦ macMahonHaymanError (Real.exp (-(d n))) n) atTop (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ (hr_tend.eventually
      (eventually_abs_macMahonHaymanError_le (half_pos hε))).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero]; exact (hn n).trans_lt (half_lt_self hε)
  have hexp_tend : Tendsto (fun n ↦ Real.exp (-((macMahonMean (Real.exp (-(d n))) -
      (n : ℝ)) ^ 2) / (2 * macMahonVar (Real.exp (-(d n)))))) atTop (𝓝 1) := by
    have hsq := (tendsto_macMahonMean_sub_sq_div_macMahonVar hd hquad).neg.div_const 2
    rw [neg_zero, zero_div] at hsq
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (hsq.congr fun _ ↦ by ring)
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine ((add_zero (1 : ℝ)) ▸ hexp_tend.add herr_tend).congr' ?_
  filter_upwards [hd.eventually self_mem_nhdsWithin] with n hn
  have hdn0 : 0 < d n := Set.mem_Ioi.mp hn
  have hr0 : 0 < Real.exp (-(d n)) := Real.exp_pos _
  have hr1 : Real.exp (-(d n)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hdn0)
  have hfr : 0 < (PowerSeries.macMahonSeries ℝ).evalAt (Real.exp (-(d n))) :=
    evalAt_macMahonSeries_pos hr0.le hr1
  have hb0 : 0 < macMahonVar (Real.exp (-(d n))) := macMahonVar_pos hr0 hr1
  have hpos : 0 < (PowerSeries.macMahonSeries ℝ).evalAt (Real.exp (-(d n))) /
      Real.sqrt (2 * Real.pi * macMahonVar (Real.exp (-(d n)))) *
      (Real.exp (-(d n)) ^ n)⁻¹ := by positivity [Real.pi_pos]
  have hcoeff : PowerSeries.coeff n (PowerSeries.macMahonSeries ℝ) =
      (Nat.card {π : PlanePartition // π.volume = n} : ℝ) := by
    rw [← generatingSeries_eq_macMahonSeries ℝ, coeff_generatingSeries ℝ n]
  simp only [Pi.div_apply, macMahonHaymanError, add_sub_cancel, hcoeff]
  field_simp [hpos.ne', hfr.ne', (Real.sqrt_pos.mpr (by positivity [Real.pi_pos] :
    0 < 2 * Real.pi * macMahonVar (Real.exp (-(d n))))).ne', (pow_ne_zero n hr0.ne')]

/-- **$L^1$ circle-integral bound for MacMahon's generating series**: there exists $C > 0$ such that
eventually as $r \nearrow 1$,
$\int_{-\pi}^{\pi} \|M(r e^{i\theta})\| \, d\theta \le C M(r) / \sqrt{b(r)}$. -/
theorem exists_integral_norm_evalAt_macMahonSeries_le :
    ∃ C > 0, ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
      ∫ θ in (-Real.pi)..Real.pi,
        ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
          C * (PowerSeries.macMahonSeries ℝ).evalAt r / Real.sqrt (macMahonVar r) := by
  set c1 : ℝ := 1 / (2 * Real.pi ^ 2)
  set c2 : ℝ := (2 / Real.pi ^ 2) / (1 + 2 / Real.pi ^ 2)
  have hc1 : 0 < c1 := by positivity [Real.pi_pos]
  have hc2 : 0 < c2 := by positivity [Real.pi_pos]
  set C_int : ℝ := Real.sqrt (Real.pi / c1) + 4 * Real.pi / c2
  set C : ℝ := C_int * Real.sqrt (12 * (riemannZeta 3).re)
  refine ⟨C, by positivity [re_riemannZeta_three_pos', Real.pi_pos], ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    eventually_macMahonVar_le_div_pow] with r ⟨hr_half, hr1⟩ hvar_le
  have hr0 : 0 < r := by linarith
  set s : ℝ := 1 - r
  have hs0 : 0 < s := sub_pos.mpr hr1
  have hfpos : 0 < (PowerSeries.macMahonSeries ℝ).evalAt r := evalAt_macMahonSeries_pos hr0.le hr1
  have hbpos : 0 < macMahonVar r := macMahonVar_pos hr0 hr1
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        (PowerSeries.macMahonSeries ℝ).evalAt r *
          (Real.exp (-(c1 / s ^ 4) * θ ^ 2) + (2 / c2) * s ^ 2) := by
    intro θ hθ
    have hsin_sq_lo : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      simpa [div_pow, sq_abs] using pow_le_pow_left₀ (by positivity)
        (abs_sin_half_ge_div_pi (abs_le.mpr hθ)) 2
    by_cases hθs : |θ| ≤ s
    · have hsin_sq_hi : Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 / 4 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [abs_div] using Real.abs_sin_le_abs (x := θ / 2)) 2
        norm_num [div_pow, sq_abs] at hsq; exact hsq
      have h4sin_le : 4 * r * Real.sin (θ / 2) ^ 2 ≤ s ^ 2 := by
        have hθ2 : θ ^ 2 ≤ s ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθs 2
        nlinarith [sq_nonneg (Real.sin (θ / 2))]
      have hexp_ge : (c1 / s ^ 4) * θ ^ 2 ≤
          4 * r ^ 2 * Real.sin (θ / 2) ^ 2 / (s ^ 2 * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
        have hnum : θ ^ 2 / Real.pi ^ 2 ≤ 4 * r ^ 2 * Real.sin (θ / 2) ^ 2 := by
          have hr4 : (1 : ℝ) ≤ 4 * r ^ 2 := by nlinarith
          calc θ ^ 2 / Real.pi ^ 2 ≤ 1 * Real.sin (θ / 2) ^ 2 := by linarith
            _ ≤ (4 * r ^ 2) * Real.sin (θ / 2) ^ 2 := mul_le_mul_of_nonneg_right hr4 (sq_nonneg _)
        have hden : s ^ 2 * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) ≤ 2 * s ^ 4 := by
          nlinarith [sq_pos_of_pos hs0]
        refine (show (c1 / s ^ 4) * θ ^ 2 = (θ ^ 2 / Real.pi ^ 2) / (2 * s ^ 4) by
          simp only [c1]; field_simp [hs0.ne', Real.pi_pos.ne']).trans_le
          (div_le_div₀ (by positivity) hnum (by positivity) hden)
      have hexp_le : Real.exp (-(4 * r ^ 2 * Real.sin (θ / 2) ^ 2) /
          (s ^ 2 * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2))) ≤
          Real.exp (-(c1 / s ^ 4) * θ ^ 2) := by
        rw [neg_div, neg_mul]; exact Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
      have hnorm := (norm_evalAt_macMahonSeries_le hr0 hr1 θ).trans
        (mul_le_mul_of_nonneg_left hexp_le hfpos.le)
      linarith [mul_le_mul_of_nonneg_left
        (by linarith [show (0 : ℝ) ≤ (2 / c2) * s ^ 2 by positivity] :
          Real.exp (-(c1 / s ^ 4) * θ ^ 2) ≤ Real.exp (-(c1 / s ^ 4) * θ ^ 2) + (2 / c2) * s ^ 2)
        hfpos.le]
    · push Not at hθs
      have hθ2 : s ^ 2 ≤ θ ^ 2 := by
        rw [← sq_abs θ]; exact pow_le_pow_left₀ hs0.le hθs.le 2
      set t : ℝ := 2 / Real.pi ^ 2 * s ^ 2
      have h4sin_ge : t ≤ 4 * r * Real.sin (θ / 2) ^ 2 := by
        calc t = 2 * (s ^ 2 / Real.pi ^ 2) := by simp only [t]; ring
          _ ≤ 2 * (θ ^ 2 / Real.pi ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hθ2 (by positivity)) zero_le_two
          _ ≤ (4 * r) * Real.sin (θ / 2) ^ 2 :=
              mul_le_mul (by linarith) hsin_sq_lo (by positivity) (by positivity)
      have hc2_eq : t / (s ^ 2 + t) = c2 := by
        simp only [t, c2]
        field_simp [(sq_pos_of_pos hs0).ne', (by positivity : (0 : ℝ) < 1 + 2 / Real.pi ^ 2).ne']
      have hexp_ge : c2 / (2 * s ^ 2) ≤ r * t / (s ^ 2 * (s ^ 2 + t)) := by
        rw [← div_mul_div_comm, hc2_eq]
        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith)
          (by positivity) : (1 / 2 : ℝ) / s ^ 2 ≤ r / s ^ 2) hc2.le).trans_eq'
          (by field_simp [hs0.ne'])
      have hexp_le : Real.exp (-(r * t / (s ^ 2 * (s ^ 2 + t)))) ≤ (2 / c2) * s ^ 2 := by
        have h3 : Real.exp (-(c2 / (2 * s ^ 2))) ≤ (2 / c2) * s ^ 2 := by
          rw [Real.exp_neg]
          refine (inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c2 / (2 * s ^ 2))] :
            c2 / (2 * s ^ 2) ≤ Real.exp (c2 / (2 * s ^ 2)))).trans_eq ?_
          field_simp [hc2.ne', hs0.ne']
        exact (Real.exp_le_exp.mpr (neg_le_neg hexp_ge)).trans h3
      have hnorm := (norm_evalAt_macMahonSeries_le_of_sin_ge hr0 hr1 (by positivity) h4sin_ge).trans
        (mul_le_mul_of_nonneg_left hexp_le hfpos.le)
      linarith [mul_le_mul_of_nonneg_left
        (by linarith [Real.exp_pos (-(c1 / s ^ 4) * θ ^ 2)] :
          (2 / c2) * s ^ 2 ≤ Real.exp (-(c1 / s ^ 4) * θ ^ 2) + (2 / c2) * s ^ 2) hfpos.le]
  have hcont_lhs : Continuous fun θ : ℝ ↦
      ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ :=
    (continuous_evalAt_macMahonSeries_circle hr0.le hr1).norm
  have hcont_gauss : Continuous fun θ : ℝ ↦ Real.exp (-(c1 / s ^ 4) * θ ^ 2) := by fun_prop
  have hint_mono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith [Real.pi_pos])
    (hcont_lhs.intervalIntegrable (-Real.pi) Real.pi)
    (((hcont_gauss.add continuous_const).const_mul _).intervalIntegrable (-Real.pi) Real.pi) hpt
  have hgauss_le : ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(c1 / s ^ 4) * θ ^ 2) ≤
      Real.sqrt (Real.pi / c1) * s ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hset : ∫ θ in Set.Ioc (-Real.pi) Real.pi, Real.exp (-(c1 / s ^ 4) * θ ^ 2) ≤
        ∫ θ : ℝ, Real.exp (-(c1 / s ^ 4) * θ ^ 2) :=
      setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    rw [integral_gaussian] at hset
    refine hset.trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm Real.pi (s ^ 4), mul_div_assoc,
      Real.sqrt_mul (pow_nonneg hs0.le 4), show s ^ 4 = (s ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg s), mul_comm]
  have hint_rhs : ∫ θ in (-Real.pi)..Real.pi, (PowerSeries.macMahonSeries ℝ).evalAt r *
      (Real.exp (-(c1 / s ^ 4) * θ ^ 2) + (2 / c2) * s ^ 2) ≤
      (PowerSeries.macMahonSeries ℝ).evalAt r * (C_int * s ^ 2) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcont_gauss.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hfpos.le
    have hconst : (Real.pi - -Real.pi) * ((2 / c2) * s ^ 2) = (4 * Real.pi / c2) * s ^ 2 := by ring
    simp only [C_int]; linarith [hgauss_le]
  have hs2_le : s ^ 2 ≤ Real.sqrt (12 * (riemannZeta 3).re) / Real.sqrt (macMahonVar r) := by
    have hsq := Real.sqrt_le_sqrt hvar_le
    rw [Real.sqrt_div (by positivity [re_riemannZeta_three_pos']),
      show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg s)] at hsq
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hbpos)]
    rwa [le_div_iff₀ (sq_pos_of_pos hs0), mul_comm] at hsq
  refine (hint_mono.trans hint_rhs).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs2_le (by positivity)) hfpos.le).trans_eq ?_)
  simp only [C]; ring

/-- **Uniform shifted-coefficient ratio bound for plane-partition counts**: for any sequence
$d_n \searrow 0$ satisfying $(2 \zeta(3) d_n^{-3} - n)^2 d_n^4 \to 0$, there exists $C > 0$ such
that eventually for all $n$ and all $j \le n$,
$\frac{\mathrm{card}\{\pi : \mathrm{volume}(\pi) = n - j\}}
{\mathrm{card}\{\pi : \mathrm{volume}(\pi) = n\}} \le C e^{-j d_n}$. -/
theorem eventually_natCard_volume_sub_div_le {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝[>] 0))
    (hquad : Tendsto (fun n ↦ (2 * (riemannZeta 3).re / (d n) ^ 3 - (n : ℝ)) ^ 2 * (d n) ^ 4)
      atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ j ≤ n,
      (Nat.card {π : PlanePartition // π.volume = n - j} : ℝ) /
        (Nat.card {π : PlanePartition // π.volume = n} : ℝ) ≤
          C * Real.exp (-(j : ℝ) * d n) := by
  obtain ⟨C₁, hC₁, hL1⟩ := exists_integral_norm_evalAt_macMahonSeries_le
  have hequiv := isEquivalent_natCard_volume_hayman hd hquad
  have hr_tend := tendsto_exp_neg_nhdsLT_one hd
  refine ⟨2 * C₁ / Real.sqrt (2 * Real.pi), by positivity [Real.pi_pos], ?_⟩
  filter_upwards [hd.eventually self_mem_nhdsWithin, hr_tend.eventually hL1,
    hequiv.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hL1n hbd j hj
  set r : ℝ := Real.exp (-(d n))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hn))
  have hfr : 0 < (PowerSeries.macMahonSeries ℝ).evalAt r := evalAt_macMahonSeries_pos hr0.le hr1
  have hb0 : 0 < macMahonVar r := macMahonVar_pos hr0 hr1
  set rhs : ℝ := (PowerSeries.macMahonSeries ℝ).evalAt r /
    Real.sqrt (2 * Real.pi * macMahonVar r) * (r ^ n)⁻¹
  have hrhs_pos : 0 < rhs := by positivity [Real.pi_pos]
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos hrhs_pos] at hbd
  have hcn_pos : 0 < (Nat.card {π : PlanePartition // π.volume = n} : ℝ) := by
    linarith [(abs_le.mp hbd).1]
  have hrhs_le : rhs ≤ 2 * (Nat.card {π : PlanePartition // π.volume = n} : ℝ) := by
    linarith [(abs_le.mp hbd).1]
  have hnorm_lhs :
      ‖((PowerSeries.coeff (R := ℝ) (n - j) (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ)‖ =
        (Nat.card {π : PlanePartition // π.volume = n - j} : ℝ) := by
    have hcoeff : PowerSeries.coeff (n - j) (PowerSeries.macMahonSeries ℝ) =
        (Nat.card {π : PlanePartition // π.volume = n - j} : ℝ) := by
      rw [← generatingSeries_eq_macMahonSeries ℝ, coeff_generatingSeries ℝ (n - j)]
    rw [hcoeff, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hnorm_int :
      ‖∫ θ in (-Real.pi)..Real.pi,
        (PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
          Complex.exp (-((n - j : ℕ) : ℂ) * Complex.I * θ)‖ ≤
        ∫ θ in (-Real.pi)..Real.pi,
          ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
      (ae_of_all _ fun θ _ ↦ ?_)
      ((continuous_evalAt_macMahonSeries_circle hr0.le hr1).norm.intervalIntegrable _ _)
    rw [norm_mul, show -((n - j : ℕ) : ℂ) * Complex.I * (θ : ℂ) =
        Complex.I * (-((n - j : ℕ) : ℝ) * θ : ℝ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hnorm_rhs := congrArg norm (coeff_macMahonSeries_eq_polar_integral hr0 hr1 (n - j))
  rw [hnorm_lhs, norm_mul, norm_div, norm_inv, norm_pow, Complex.norm_real, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr0.le,
    Real.norm_of_nonneg Real.pi_pos.le] at hnorm_rhs
  have hcoeff_le : (Nat.card {π : PlanePartition // π.volume = n - j} : ℝ) ≤
      ((r ^ (n - j))⁻¹ / (2 * Real.pi)) *
        (C₁ * (PowerSeries.macMahonSeries ℝ).evalAt r / Real.sqrt (macMahonVar r)) := by
    rw [hnorm_rhs]; exact mul_le_mul_of_nonneg_left (hnorm_int.trans hL1n) (by positivity)
  have hr_pow : (r ^ (n - j))⁻¹ = r ^ j * (r ^ n)⁻¹ := by
    rw [show r ^ n = r ^ j * r ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le hj], mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hr0.ne'), one_mul]
  have hexp_j : r ^ j = Real.exp (-(j : ℝ) * d n) := by
    dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
  have hcomb : ((r ^ (n - j))⁻¹ / (2 * Real.pi)) *
        (C₁ * (PowerSeries.macMahonSeries ℝ).evalAt r / Real.sqrt (macMahonVar r)) =
      (C₁ / Real.sqrt (2 * Real.pi)) * Real.exp (-(j : ℝ) * d n) * rhs := by
    rw [hr_pow, hexp_j]; dsimp only [rhs]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    field_simp [hsp, (Real.sqrt_pos.mpr hb0).ne']; nlinarith
  rw [div_le_iff₀ hcn_pos]
  calc (Nat.card {π : PlanePartition // π.volume = n - j} : ℝ)
      ≤ (C₁ / Real.sqrt (2 * Real.pi)) * Real.exp (-(j : ℝ) * d n) * rhs :=
        hcoeff_le.trans_eq hcomb
    _ ≤ (C₁ / Real.sqrt (2 * Real.pi)) * Real.exp (-(j : ℝ) * d n) *
          (2 * (Nat.card {π : PlanePartition // π.volume = n} : ℝ)) :=
        mul_le_mul_of_nonneg_left hrhs_le (by positivity)
    _ = (2 * C₁ / Real.sqrt (2 * Real.pi)) * Real.exp (-(j : ℝ) * d n) *
          (Nat.card {π : PlanePartition // π.volume = n} : ℝ) := by ring

end PlanePartition
