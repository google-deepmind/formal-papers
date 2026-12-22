/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Weight Sequences for Weighted Hardy Spaces on the Unit Disc

This module develops the regularity theory of positive weight sequences `β : ℕ → ℝ` governing
weighted Hardy spaces $H^2(\beta)$ of analytic power series $\sum_{n=0}^\infty a_n z^n$ with
$\sum_{n=0}^\infty |a_n|^2 \beta_n < \infty$ on `Metric.ball (0 : ℂ) 1`.

## Main declarations

* `Complex.IsDiscWeight`: positive disc-weight class (`0 < β n` and `1 ≤ liminf β_n^{1/n}` in
  `ℝ≥0∞`), geometric lower-bound characterization `isDiscWeight_iff_eventually_pow_le`, positive
  witnesses (`isDiscWeight_const`, `isDiscWeight_bergman`, `isDiscWeight_dirichlet`), and negative
  witness `not_isDiscWeight_half_pow`.
* `Complex.isDiscWeight_tfae`: equivalence of `IsDiscWeight β` with convergence of weighted
  $L^2(\beta)$ power series on `Metric.ball (0 : ℂ) 1` and summability of `∑' n, r ^ (2 * n) / β n`.
* `Complex.IsEssentiallyDecreasing`, `Complex.supTailWeight`, `Complex.IsSlowlyOscillating`,
  `Complex.HasPolynomialDecay`, `Complex.HasPolynomialGrowth`: regularity predicates, tail-supremum
  envelope, `(4/5, 5/4)` criterion, algebraic/shift/falling-factorial closures, and even-exponent
  polynomial growth.
* `Complex.factorialStepWeight`, `Complex.dyadicOscillatingWeight`: sharp separating witnesses for
  regularity inclusions.
* `Complex.hasPolynomialDecay_iff_kernel_tsum_le`,
  `Complex.IsSlowlyOscillating.exists_monotone_kernel_ratio_bound`: kernel series growth bounds.

## References

* Pascal Lefèvre, Daniel Li, Hervé Queffélec, Luis Rodríguez-Piazza, *Characterization of
  weighted Hardy spaces on which all composition operators are bounded*, arXiv:2312.03482 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Positive Disc-Weight Sequences -/

section DiscWeight

/-- A sequence `β : ℕ → ℝ` is a *disc weight* if every term is strictly positive and
`1 ≤ liminf_{n → ∞} β_n^{1/n}` in `ℝ≥0∞` (avoiding `ℝ`'s `liminf = 0` default on unbounded data). -/
class IsDiscWeight (β : ℕ → ℝ) : Prop where
  /-- Every weight term is strictly positive. -/
  pos : ∀ n : ℕ, 0 < β n
  /-- The extended-nonnegative-real root limit inferior is at least `1`. -/
  one_le_liminf_rpow :
    (1 : ℝ≥0∞) ≤ Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((β n) ^ ((n : ℝ)⁻¹))) Filter.atTop

theorem isDiscWeight_def (β : ℕ → ℝ) :
    IsDiscWeight β ↔ (∀ n : ℕ, 0 < β n) ∧
      (1 : ℝ≥0∞) ≤ Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((β n) ^ ((n : ℝ)⁻¹))) Filter.atTop :=
  ⟨fun h ↦ ⟨h.pos, h.one_le_liminf_rpow⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[simp, grind =]
theorem isDiscWeight_iff {β : ℕ → ℝ} :
    IsDiscWeight β ↔ (∀ n : ℕ, 0 < β n) ∧
      (1 : ℝ≥0∞) ≤ Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((β n) ^ ((n : ℝ)⁻¹))) Filter.atTop :=
  isDiscWeight_def β

/-- Every term of a disc weight is nonnegative. -/
theorem IsDiscWeight.nonneg {β : ℕ → ℝ} [IsDiscWeight β] (n : ℕ) : 0 ≤ β n :=
  (IsDiscWeight.pos (β := β) n).le

/-- Every term of a disc weight is nonzero. -/
theorem IsDiscWeight.ne_zero {β : ℕ → ℝ} [IsDiscWeight β] (n : ℕ) : β n ≠ 0 :=
  (IsDiscWeight.pos (β := β) n).ne'

/-- `β` is a disc weight iff every term is positive and `r ^ n ≤ β n` eventually on `[0, 1)`. -/
theorem isDiscWeight_iff_eventually_pow_le {β : ℕ → ℝ} :
    IsDiscWeight β ↔
      (∀ n : ℕ, 0 < β n) ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ᶠ n : ℕ in Filter.atTop, r ^ n ≤ β n := by
  rw [isDiscWeight_def]
  refine and_congr_right fun hpos ↦ ⟨fun hlim r hr ↦ ?_, fun hev ↦ ?_⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [zero_pow (by omega)]; exact (hpos n).le
    · rw [le_liminf_iff] at hlim
      have hr_lt : ENNReal.ofReal r < 1 := by
        simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr.2
      filter_upwards [hlim (ENNReal.ofReal r) hr_lt, eventually_ge_atTop 1] with n hn hn1
      have hroot : r ≤ (β n) ^ ((n : ℝ)⁻¹) :=
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0.le).mp hn).le
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      calc
        r ^ n = r ^ (n : ℝ) := (Real.rpow_natCast r n).symm
        _ ≤ ((β n) ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := Real.rpow_le_rpow hr0.le hroot hn_pos.le
        _ = β n := by rw [← Real.rpow_mul (hpos n).le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  · rw [le_liminf_iff]
    intro y hy
    have hy_top : y ≠ ⊤ := (hy.trans_le le_top).ne
    have hy_lt : y.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hy_top ENNReal.one_ne_top).mpr hy
    have hr_pos : 0 < (y.toReal + 1) / 2 := by linarith [ENNReal.toReal_nonneg (a := y)]
    have hr_mem : (y.toReal + 1) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, by linarith⟩
    filter_upwards [hev _ hr_mem, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hr_le : (y.toReal + 1) / 2 ≤ (β n) ^ ((n : ℝ)⁻¹) := by
      calc
        (y.toReal + 1) / 2 = (((y.toReal + 1) / 2) ^ n) ^ ((n : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hn_pos.ne',
            Real.rpow_one]
        _ ≤ (β n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hr_pos.le n) hn (inv_nonneg.mpr hn_pos.le)
    calc
      y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy_top).symm
      _ < ENNReal.ofReal ((y.toReal + 1) / 2) :=
        (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
      _ ≤ ENNReal.ofReal ((β n) ^ ((n : ℝ)⁻¹)) := ENNReal.ofReal_le_ofReal hr_le

/-- Every positive constant sequence is a disc weight. -/
theorem isDiscWeight_const {c : ℝ} (hc : 0 < c) : IsDiscWeight (fun _ : ℕ ↦ c) :=
  isDiscWeight_iff_eventually_pow_le.mpr ⟨fun _ ↦ hc, fun _ hr ↦
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).eventually
      (gt_mem_nhds hc)).mono fun _ hn ↦ hn.le⟩

/-- The constant weight `1` is a disc weight. -/
instance instIsDiscWeightConstOne : IsDiscWeight (fun _ : ℕ ↦ (1 : ℝ)) :=
  isDiscWeight_const zero_lt_one

/-- The Bergman weight `n ↦ 1 / (n + 1)` is a disc weight. -/
theorem isDiscWeight_bergman : IsDiscWeight (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
  rw [isDiscWeight_iff_eventually_pow_le]
  refine ⟨fun n ↦ by positivity, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega)]; positivity
  · have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 ((one_lt_inv₀ hr0).mpr hr.2)
    filter_upwards [eventually_ge_atTop 1,
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 hn
    have hnr : (n : ℝ) * r ^ n < 1 / 2 := by simpa [pow_one, div_inv_eq_mul, inv_pow] using hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnn : 0 ≤ r ^ n := pow_nonneg hr0.le n
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)

/-- The Dirichlet weight `n ↦ n + 1` is a disc weight. -/
theorem isDiscWeight_dirichlet : IsDiscWeight (fun n : ℕ ↦ (n : ℝ) + 1) :=
  isDiscWeight_iff_eventually_pow_le.mpr ⟨fun n ↦ by positivity, fun r hr ↦
    Eventually.of_forall fun n ↦ by
      linarith [pow_le_one₀ (n := n) hr.1 hr.2.le, Nat.cast_nonneg (α := ℝ) n]⟩

/-- Geometric decay `(1 / 2) ^ n` is not a disc weight. -/
theorem not_isDiscWeight_half_pow : ¬ IsDiscWeight (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := fun h ↦ by
  have hev := (isDiscWeight_iff_eventually_pow_le.mp h).2 (3 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨n, hn1, hle⟩ := (eventually_ge_atTop 1 |>.and hev).exists
  linarith [pow_lt_pow_left₀ (a := (1 / 2 : ℝ)) (b := 3 / 4) (by norm_num) (by norm_num)
    (by omega : n ≠ 0)]

end DiscWeight

/-! ### Section 2: Hadamard Holomorphy and Kernel Summability Characterizations -/

section HadamardRadius

private lemma summable_norm_mul_pow_of_summable_kernel {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    {a : ℕ → ℂ} (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)) {z : ℂ}
    (hk : Summable (fun n : ℕ ↦ ‖z‖ ^ (2 * n) / β n)) :
    Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ((ha.add hk).div_const 2)
  have hβ : 0 < β n := hpos n
  have hsq : 0 < Real.sqrt (β n) := Real.sqrt_pos.mpr hβ
  have huv : ‖a n * z ^ n‖ = (‖a n‖ * Real.sqrt (β n)) * (‖z‖ ^ n / Real.sqrt (β n)) := by
    rw [norm_mul, norm_pow]; field_simp [hsq.ne']
  have hu2 : (‖a n‖ * Real.sqrt (β n)) ^ 2 = ‖a n‖ ^ 2 * β n := by rw [mul_pow, Real.sq_sqrt hβ.le]
  have hv2 : (‖z‖ ^ n / Real.sqrt (β n)) ^ 2 = ‖z‖ ^ (2 * n) / β n := by
    rw [div_pow, Real.sq_sqrt hβ.le, ← pow_mul, mul_comm]
  linarith [sq_nonneg (‖a n‖ * Real.sqrt (β n) - ‖z‖ ^ n / Real.sqrt (β n))]

/-- For any disc weight `β` and `r ∈ [0, 1)`, `∑' n, r ^ (2 * n) / β n` is summable. -/
theorem IsDiscWeight.summable_pow_two_mul_div {β : ℕ → ℝ} [IsDiscWeight β] {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : Summable (fun n : ℕ ↦ r ^ (2 * n) / β n) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow (by omega : 2 * n ≠ 0)]
  · have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.2]
    have hs_pos : 0 < (r ^ 2 + 1) / 2 := by positivity
    have hs_mem : (r ^ 2 + 1) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨hs_pos.le, by linarith⟩
    have hgeom : Summable (fun n : ℕ ↦ (r ^ 2 / ((r ^ 2 + 1) / 2)) ^ n) :=
      summable_geometric_of_lt_one (by positivity) ((div_lt_one hs_pos).mpr (by linarith))
    refine Summable.of_norm_bounded_eventually_nat hgeom ?_
    filter_upwards [(isDiscWeight_iff_eventually_pow_le.mp ‹IsDiscWeight β›).2 _ hs_mem] with n hsn
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hr0.le _) (IsDiscWeight.nonneg n)),
      pow_mul, div_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg r) n) (pow_pos hs_pos n) hsn

/-- Weighted $L^2(\beta)$ power series converge absolutely on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscWeight.summable_norm_mul_pow {β : ℕ → ℝ} [IsDiscWeight β] {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) :=
  summable_norm_mul_pow_of_summable_kernel IsDiscWeight.pos ha
    (IsDiscWeight.summable_pow_two_mul_div ⟨norm_nonneg z, by simpa using hz⟩)

/-- Weighted $L^2(\beta)$ power series converge at every point of `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscWeight.summable_mul_pow {β : ℕ → ℝ} [IsDiscWeight β] {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ a n * z ^ n) :=
  Summable.of_norm (IsDiscWeight.summable_norm_mul_pow ha hz)

private lemma isDiscWeight_of_summable_mul_pow {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hhol : ∀ a : ℕ → ℂ, Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n)) :
    IsDiscWeight β := by
  rw [isDiscWeight_iff_eventually_pow_le]
  refine ⟨hpos, fun r₀ hr₀ ↦ ?_⟩
  rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀_pos
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega)]; exact (hpos n).le
  · let a : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (((n : ℝ) * Real.sqrt (β n))⁻¹ : ℝ)
    have ha_norm : ∀ {n : ℕ}, n ≠ 0 → ‖a n‖ = ((n : ℝ) * Real.sqrt (β n))⁻¹ := fun {n} hn0 ↦ by
      have hprod : 0 < (n : ℝ) * Real.sqrt (β n) :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (Real.sqrt_pos.mpr (hpos n))
      simp only [a, hn0, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hprod.le)]
    have ha_sum : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) := by
      refine (Real.summable_nat_pow_inv.mpr one_lt_two).congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [a]
      · rw [ha_norm hn0, inv_pow, mul_pow, Real.sq_sqrt (hpos n).le]
        field_simp [(hpos n).ne']
    have hs_pos : 0 < (r₀ + 1) / 2 := by linarith
    have hs_lt : (r₀ + 1) / 2 < 1 := by linarith [hr₀.2]
    let r : ℝ := Real.sqrt ((r₀ + 1) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
    have hr_lt : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs_pos.le hs_lt
    have hz_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hr_lt]
    have hterm_zero : Tendsto (fun n : ℕ ↦ ‖a n * (r : ℂ) ^ n‖) atTop (𝓝 0) :=
      tendsto_norm_zero.comp (hhol a ha_sum (r : ℂ) hz_mem).tendsto_atTop_zero
    have hpoly_geom := tendsto_pow_const_div_const_pow_of_one_lt 2
      ((one_lt_div hr₀_pos).mpr (by linarith [hr₀.2] : r₀ < (r₀ + 1) / 2))
    filter_upwards [eventually_ge_atTop 1, hterm_zero.eventually (gt_mem_nhds zero_lt_one),
      hpoly_geom.eventually (gt_mem_nhds zero_lt_one)] with n hn1 hterm hpg
    have hβn : 0 < β n := hpos n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hr_le : r ^ n ≤ (n : ℝ) * Real.sqrt (β n) := by
      have h1 : ‖a n * (r : ℂ) ^ n‖ ≤ 1 := hterm.le
      rw [norm_mul, ha_norm (by omega), norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, inv_mul_eq_div] at h1
      exact (div_le_one (mul_pos hn_pos (Real.sqrt_pos.mpr hβn))).mp h1
    have hs_le : ((r₀ + 1) / 2) ^ n ≤ (n : ℝ) ^ 2 * β n := by
      have hsq := pow_le_pow_left₀ (pow_nonneg hr_pos.le n) hr_le 2
      have hrs : (r ^ n) ^ 2 = ((r₀ + 1) / 2) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hs_pos.le]
      rwa [hrs, mul_pow, Real.sq_sqrt hβn.le] at hsq
    have hpg' : (n : ℝ) ^ 2 * r₀ ^ n ≤ ((r₀ + 1) / 2) ^ n := by
      have hle1 := (div_le_one (pow_pos (div_pos hs_pos hr₀_pos) n)).mp hpg.le
      rw [div_pow] at hle1
      exact (le_div_iff₀ (pow_pos hr₀_pos n)).mp hle1
    exact le_of_mul_le_mul_left (hpg'.trans hs_le) (pow_pos hn_pos 2)

/-- Four-way equivalence for positive `β`: `IsDiscWeight β`, absolute and conditional convergence
of weighted $L^2(\beta)$ power series on `Metric.ball (0 : ℂ) 1`, and kernel summability. -/
theorem isDiscWeight_tfae {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    List.TFAE
      [IsDiscWeight β,
       ∀ a : ℕ → ℂ, Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) →
         ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ ‖a n * z ^ n‖),
       ∀ a : ℕ → ℂ, Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) →
         ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n),
       ∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n : ℕ ↦ r ^ (2 * n) / β n)] := by
  tfae_have 1 → 4 := fun h r hr ↦ @IsDiscWeight.summable_pow_two_mul_div β h r hr
  tfae_have 4 → 2 := fun hk a ha z hz ↦ summable_norm_mul_pow_of_summable_kernel hpos ha
    (hk ‖z‖ ⟨norm_nonneg z, by simpa using hz⟩)
  tfae_have 2 → 3 := fun h a ha z hz ↦ Summable.of_norm (h a ha z hz)
  tfae_have 3 → 1 := isDiscWeight_of_summable_mul_pow hpos
  tfae_finish

/-- Characterization of `IsDiscWeight β` via absolute convergence of $L^2(\beta)$ power series. -/
theorem isDiscWeight_iff_summable_norm_mul_pow {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    IsDiscWeight β ↔ ∀ a : ℕ → ℂ, Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) :=
  (isDiscWeight_tfae hpos).out 1 2

/-- Characterization of `IsDiscWeight β` via convergence of $L^2(\beta)$ power series. -/
theorem isDiscWeight_iff_summable_mul_pow {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    IsDiscWeight β ↔ ∀ a : ℕ → ℂ, Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n) :=
  (isDiscWeight_tfae hpos).out 1 3

/-- Characterization of `IsDiscWeight β` via summability of `∑' n, r ^ (2 * n) / β n` on
`[0, 1)`. -/
theorem isDiscWeight_iff_summable_pow_two_mul_div {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    IsDiscWeight β ↔ ∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n : ℕ ↦ r ^ (2 * n) / β n) :=
  (isDiscWeight_tfae hpos).out 1 4

end HadamardRadius

/-! ### Section 3: Weight Regularity Classes and Basic API -/

section RegularityClasses

/-- A sequence `β : ℕ → ℝ` is *essentially decreasing* if `∃ C ≥ 1, ∀ n ≤ m, β m ≤ C * β n`. -/
def IsEssentiallyDecreasing (β : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n

theorem isEssentiallyDecreasing_def (β : ℕ → ℝ) :
    IsEssentiallyDecreasing β = (∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n) := rfl

@[simp, grind =]
theorem isEssentiallyDecreasing_iff {β : ℕ → ℝ} :
    IsEssentiallyDecreasing β ↔ ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n := Iff.rfl

/-- Every essentially decreasing sequence is bounded above. -/
theorem IsEssentiallyDecreasing.bddAbove {β : ℕ → ℝ} (h : IsEssentiallyDecreasing β) :
    BddAbove (Set.range β) := by
  obtain ⟨C, _, hle⟩ := h
  exact ⟨C * β 0, by rintro _ ⟨m, rfl⟩; exact hle (Nat.zero_le m)⟩

/-- Every antitone sequence `ℕ → ℝ` is essentially decreasing. -/
theorem _root_.Antitone.isEssentiallyDecreasing {β : ℕ → ℝ} (h : Antitone β) :
    IsEssentiallyDecreasing β :=
  ⟨1, le_rfl, fun _ _ hnm ↦ by simpa using h hnm⟩

/-- The non-increasing tail-supremum envelope `supTailWeight β n = sup_{m ≥ n} β m`. -/
noncomputable def supTailWeight (β : ℕ → ℝ) (n : ℕ) : ℝ := sSup (β '' Set.Ici n)

theorem supTailWeight_def (β : ℕ → ℝ) : supTailWeight β = fun n ↦ sSup (β '' Set.Ici n) := rfl

@[simp, grind =]
theorem supTailWeight_apply (β : ℕ → ℝ) (n : ℕ) : supTailWeight β n = sSup (β '' Set.Ici n) := rfl

private lemma bddAbove_image_Ici_iff_range {β : ℕ → ℝ} (n : ℕ) :
    BddAbove (β '' Set.Ici n) ↔ BddAbove (Set.range β) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono (Set.image_subset_range _ _)⟩
  have hunion : Set.range β = (β '' Set.Iio n) ∪ (β '' Set.Ici n) := by
    rw [← Set.image_union, Set.Iio_union_Ici, Set.image_univ]
  rw [hunion]
  exact (((Set.finite_Iio n).image β).bddAbove).union h

/-- The tail-supremum envelope `supTailWeight β` is antitone. -/
theorem antitone_supTailWeight (β : ℕ → ℝ) : Antitone (supTailWeight β) := by
  intro n m hnm
  by_cases hbdd : BddAbove (Set.range β)
  · exact csSup_le_csSup (hbdd.mono (Set.image_subset_range _ _)) ⟨β m, m, Set.self_mem_Ici, rfl⟩
      (Set.image_mono (Set.Ici_subset_Ici.mpr hnm))
  · simp [supTailWeight, Real.sSup_of_not_bddAbove (mt (bddAbove_image_Ici_iff_range n).mp hbdd),
      Real.sSup_of_not_bddAbove (mt (bddAbove_image_Ici_iff_range m).mp hbdd)]

/-- When `β` is bounded above, `β n ≤ supTailWeight β n` for all `n`. -/
theorem le_supTailWeight {β : ℕ → ℝ} (hbdd : BddAbove (Set.range β)) (n : ℕ) :
    β n ≤ supTailWeight β n :=
  le_csSup (hbdd.mono (Set.image_subset_range _ _)) ⟨n, Set.self_mem_Ici, rfl⟩

/-- `β` is essentially decreasing iff `β` is bounded above and `supTailWeight β n ≤ C * β n`. -/
theorem isEssentiallyDecreasing_iff_supTailWeight_le {β : ℕ → ℝ} :
    IsEssentiallyDecreasing β ↔
      BddAbove (Set.range β) ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, supTailWeight β n ≤ C * β n := by
  refine ⟨fun h ↦ ?_, fun ⟨hbdd, C, hC, hle⟩ ↦ ⟨C, hC, fun n m hnm ↦ ?_⟩⟩
  · obtain ⟨C, hC, hle⟩ := h
    exact ⟨IsEssentiallyDecreasing.bddAbove ⟨C, hC, hle⟩, C, hC,
      fun n ↦ csSup_le ⟨β n, n, Set.self_mem_Ici, rfl⟩ (by rintro _ ⟨m, hm, rfl⟩; exact hle hm)⟩
  · exact (le_csSup (hbdd.mono (Set.image_subset_range _ _)) ⟨m, hnm, rfl⟩).trans (hle n)

/-- If `β` is a bounded-above disc weight, then `supTailWeight β` is also a disc weight. -/
theorem IsDiscWeight.supTailWeight {β : ℕ → ℝ} [IsDiscWeight β] (hbdd : BddAbove (Set.range β)) :
    IsDiscWeight (Complex.supTailWeight β) := by
  rw [isDiscWeight_iff_eventually_pow_le]
  refine ⟨fun n ↦ (IsDiscWeight.pos n).trans_le (le_supTailWeight hbdd n), fun r hr ↦ ?_⟩
  filter_upwards [(isDiscWeight_iff_eventually_pow_le.mp ‹IsDiscWeight β›).2 r hr] with n hn
  exact hn.trans (le_supTailWeight hbdd n)

/-- A sequence `β : ℕ → ℝ` is *slowly oscillating* if there exist `0 < c < 1 < C` such that
`c ≤ β m / β n ≤ C` whenever `n / 2 ≤ m ≤ 2 * n`. -/
def IsSlowlyOscillating (β : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 1 < C ∧
    ∀ m n : ℕ, (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) → c ≤ β m / β n ∧ β m / β n ≤ C

theorem isSlowlyOscillating_def (β : ℕ → ℝ) :
    IsSlowlyOscillating β = (∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 1 < C ∧
      ∀ m n : ℕ, (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) →
        c ≤ β m / β n ∧ β m / β n ≤ C) := rfl

@[simp, grind =]
theorem isSlowlyOscillating_iff {β : ℕ → ℝ} :
    IsSlowlyOscillating β ↔ ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 1 < C ∧
      ∀ m n : ℕ, (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) →
        c ≤ β m / β n ∧ β m / β n ≤ C := Iff.rfl

/-- For positive `β`, slow oscillation is equivalent to an upper-only ratio bound `β m ≤ C * β n`
(`C > 1`) on `n / 2 ≤ m ≤ 2 * n`. -/
theorem isSlowlyOscillating_iff_exists_le_mul {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) :
    IsSlowlyOscillating β ↔ ∃ C : ℝ, 1 < C ∧
      ∀ m n : ℕ, (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) → β m ≤ C * β n := by
  refine ⟨fun ⟨_, C, _, _, h1C, h⟩ ↦ ⟨C, h1C, fun m n h1 h2 ↦
    (div_le_iff₀ (hpos n)).mp (h m n h1 h2).2⟩, fun ⟨C, h1C, h⟩ ↦ ?_⟩
  have hC0 : 0 < C := zero_lt_one.trans h1C
  refine ⟨C⁻¹, C, inv_pos.mpr hC0, inv_lt_one_of_one_lt₀ h1C, h1C, fun m n h1 h2 ↦ ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ (hpos n)]
    calc
      C⁻¹ * β n ≤ C⁻¹ * (C * β m) :=
        mul_le_mul_of_nonneg_left (h n m (by linarith) (by linarith)) (inv_nonneg.mpr hC0.le)
      _ = β m := inv_mul_cancel_left₀ hC0.ne' (β m)
  · exact (div_le_iff₀ (hpos n)).mpr (h m n h1 h2)

/-- Pointwise multiplication preserves slow oscillation. -/
theorem IsSlowlyOscillating.mul {β γ : ℕ → ℝ} (hβ : IsSlowlyOscillating β)
    (hγ : IsSlowlyOscillating γ) : IsSlowlyOscillating (fun n ↦ β n * γ n) := by
  obtain ⟨c₁, C₁, hc₁0, hc₁1, h1C₁, h₁⟩ := hβ
  obtain ⟨c₂, C₂, hc₂0, hc₂1, h1C₂, h₂⟩ := hγ
  refine ⟨c₁ * c₂, C₁ * C₂, mul_pos hc₁0 hc₂0, by nlinarith, by nlinarith, fun m n hlo hhi ↦ ?_⟩
  obtain ⟨hβ₁, hβ₂⟩ := h₁ m n hlo hhi
  obtain ⟨hγ₁, hγ₂⟩ := h₂ m n hlo hhi
  rw [mul_div_mul_comm]
  exact ⟨mul_le_mul hβ₁ hγ₁ hc₂0.le (hc₁0.le.trans hβ₁),
    mul_le_mul hβ₂ hγ₂ (hc₂0.le.trans hγ₁) (zero_le_one.trans h1C₁.le)⟩

/-- Pointwise inversion preserves slow oscillation. -/
theorem IsSlowlyOscillating.inv {β : ℕ → ℝ} (hβ : IsSlowlyOscillating β) :
    IsSlowlyOscillating (fun n ↦ (β n)⁻¹) := by
  obtain ⟨c, C, hc0, hc1, h1C, h⟩ := hβ
  have hC0 : 0 < C := zero_lt_one.trans h1C
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr hC0, inv_lt_one_of_one_lt₀ h1C,
    (one_lt_inv₀ hc0).mpr hc1, fun m n hlo hhi ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h m n hlo hhi
  rw [inv_div_inv, ← inv_div]
  exact ⟨inv_anti₀ (hc0.trans_le h₁) h₂, inv_anti₀ hc0 h₁⟩

/-- Pointwise division preserves slow oscillation. -/
theorem IsSlowlyOscillating.div {β γ : ℕ → ℝ} (hβ : IsSlowlyOscillating β)
    (hγ : IsSlowlyOscillating γ) : IsSlowlyOscillating (fun n ↦ β n / γ n) := by
  simpa only [div_eq_mul_inv] using hβ.mul hγ.inv

/-- Forward index shift `n ↦ β (n + k)` preserves slow oscillation. -/
theorem IsSlowlyOscillating.shift {β : ℕ → ℝ} (hβ : IsSlowlyOscillating β) (k : ℕ) :
    IsSlowlyOscillating (fun n ↦ β (n + k)) := by
  obtain ⟨c, C, hc0, hc1, h1C, h⟩ := hβ
  refine ⟨c, C, hc0, hc1, h1C, fun m n hlo hhi ↦ h (m + k) (n + k) ?_ ?_⟩ <;>
    (push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma isSlowlyOscillating_add_one : IsSlowlyOscillating (fun n : ℕ ↦ (n : ℝ) + 1) := by
  refine ⟨1 / 3, 3, by norm_num, by norm_num, by norm_num, fun m n hlo hhi ↦ ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  · rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

private lemma isSlowlyOscillating_descFactorial_add (k : ℕ) :
    IsSlowlyOscillating (fun n : ℕ ↦ ((n + k).descFactorial k : ℝ)) := by
  induction k with
  | zero => exact ⟨1 / 2, 2, by norm_num, by norm_num, by norm_num, fun _ _ _ _ ↦ by norm_num⟩
  | succ k ih =>
    have hlin : IsSlowlyOscillating (fun n : ℕ ↦ ((n + k : ℝ) + 1)) := by
      simpa [Nat.cast_add] using isSlowlyOscillating_add_one.shift k
    convert hlin.mul ih using 1
    ext n
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.succ_descFactorial_succ]
    push_cast; ring

/-- Dividing a shifted slowly oscillating sequence `β (n + k)` by `((n + k).descFactorial k) ^ 2`
preserves slow oscillation. -/
theorem IsSlowlyOscillating.shift_div_descFactorial_sq {β : ℕ → ℝ}
    (hβ : IsSlowlyOscillating β) (k : ℕ) :
    IsSlowlyOscillating (fun n ↦ β (n + k) / ((Nat.descFactorial (n + k) k : ℝ) ^ 2)) := by
  have hdf := isSlowlyOscillating_descFactorial_add k
  simpa only [sq] using (hβ.shift k).div (hdf.mul hdf)

/-- A sequence `β : ℕ → ℝ` has *polynomial decay* if `∃ c > 0, ∃ α > 0` with
`c * n ^ (-α) ≤ β n` for all `n ≥ 1`. -/
def HasPolynomialDecay (β : ℕ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (-α) ≤ β n

theorem hasPolynomialDecay_def (β : ℕ → ℝ) :
    HasPolynomialDecay β =
      (∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (-α) ≤ β n) := rfl

@[simp, grind =]
theorem hasPolynomialDecay_iff {β : ℕ → ℝ} :
    HasPolynomialDecay β ↔
      ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (-α) ≤ β n := Iff.rfl

/-- Every positive sequence with polynomial decay is a disc weight. -/
theorem HasPolynomialDecay.isDiscWeight {β : ℕ → ℝ} (hβ : HasPolynomialDecay β)
    (hpos : ∀ n : ℕ, 0 < β n) : IsDiscWeight β := by
  rcases hβ with ⟨c, hc, α, _, hle⟩
  rw [isDiscWeight_iff_eventually_pow_le]
  refine ⟨hpos, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega)]; exact (hpos n).le
  · obtain ⟨k, hk⟩ := exists_nat_ge α
    have hlim := tendsto_pow_const_div_const_pow_of_one_lt k ((one_lt_inv₀ hr0).mpr hr.2)
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hc)] with n hn1 hn
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
    have hpow_le : (n : ℝ) ^ α ≤ (n : ℝ) ^ k := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn_one hk
    have hrpow_ge : ((n : ℝ) ^ k)⁻¹ ≤ (n : ℝ) ^ (-α) := by
      rw [Real.rpow_neg hn_pos.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos α) hpow_le
    have hmul : (n : ℝ) ^ k * r ^ n ≤ c := by simpa [div_inv_eq_mul, inv_pow] using hn.le
    have hr_le : r ^ n ≤ c * ((n : ℝ) ^ k)⁻¹ := by
      rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hn_pos k)]; linarith
    exact hr_le.trans ((mul_le_mul_of_nonneg_left hrpow_ge hc.le).trans (hle n hn1))

/-- Geometric decay `(1 / 2) ^ n` does not have polynomial decay. -/
theorem not_hasPolynomialDecay_half_pow : ¬ HasPolynomialDecay (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
  fun h ↦ not_isDiscWeight_half_pow (h.isDiscWeight fun _ ↦ by positivity)

/-- A sequence `β : ℕ → ℝ` has *polynomial growth* if `∃ C > 0, ∃ γ > 0` with
`β n ≤ C * n ^ γ` for all `n ≥ 1`. -/
def HasPolynomialGrowth (β : ℕ → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → β n ≤ C * (n : ℝ) ^ γ

theorem hasPolynomialGrowth_def (β : ℕ → ℝ) :
    HasPolynomialGrowth β =
      (∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → β n ≤ C * (n : ℝ) ^ γ) := rfl

@[simp, grind =]
theorem hasPolynomialGrowth_iff {β : ℕ → ℝ} :
    HasPolynomialGrowth β ↔
      ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → β n ≤ C * (n : ℝ) ^ γ := Iff.rfl

/-- Equivalence of `HasPolynomialGrowth β` with an even integer exponent `2 * m` (`m ≥ 1`). -/
theorem hasPolynomialGrowth_iff_exists_even_nat_pow {β : ℕ → ℝ} :
    HasPolynomialGrowth β ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → β n ≤ C * (n : ℝ) ^ (2 * m) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, γ, _, hle⟩
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge γ
    refine ⟨m₀ + 1, by omega, C, hC, fun n hn1 ↦ (hle n hn1).trans ?_⟩
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hexp : γ ≤ ((2 * (m₀ + 1) : ℕ) : ℝ) := by push_cast; linarith
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one hexp) hC.le
  · rintro ⟨m, hm, C, hC, hle⟩
    refine ⟨C, hC, ((2 * m : ℕ) : ℝ), Nat.cast_pos.mpr (by omega), fun n hn1 ↦ ?_⟩
    rw [Real.rpow_natCast]; exact hle n hn1

/-- The Dirichlet weight `n ↦ n + 1` has polynomial growth. -/
theorem hasPolynomialGrowth_dirichlet : HasPolynomialGrowth (fun n : ℕ ↦ (n : ℝ) + 1) := by
  refine ⟨2, zero_lt_two, 1, zero_lt_one, fun n hn1 ↦ ?_⟩
  rw [Real.rpow_one]; linarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))]

/-- Geometric growth `2 ^ n` does not have polynomial growth. -/
theorem not_hasPolynomialGrowth_two_pow : ¬ HasPolynomialGrowth (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  rw [hasPolynomialGrowth_iff_exists_even_nat_pow]
  rintro ⟨m, _, C, hC, hle⟩
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2 * m) one_lt_two
  obtain ⟨n, hn1, hlt⟩ := (eventually_ge_atTop 1 |>.and
    (hlim.eventually (gt_mem_nhds (inv_pos.mpr hC)))).exists
  have h1 : (n : ℝ) ^ (2 * m) < C⁻¹ * (2 : ℝ) ^ n := (div_lt_iff₀ (by positivity)).mp hlt
  have h2 := mul_lt_mul_of_pos_left h1 hC
  rw [mul_inv_cancel_left₀ hC.ne'] at h2
  linarith [hle n hn1]

end RegularityClasses

/-! ### Section 4: Implications and Sharp Separating Counterexamples -/

section RegularityRelations

private lemma isSlowlyOscillating_natLog_bounds {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    {c C : ℝ} (hc0 : 0 < c) (h1C : 1 < C)
    (h : ∀ m n : ℕ, (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) →
      c ≤ β m / β n ∧ β m / β n ≤ C)
    {n : ℕ} (hn1 : 1 ≤ n) :
    c * β 1 * c ^ Nat.log 2 n ≤ β n ∧ β n ≤ C * β 1 * C ^ Nat.log 2 n := by
  have hC0 : 0 ≤ C := zero_le_one.trans h1C.le
  have hdyad : ∀ j : ℕ, c ^ j * β 1 ≤ β (2 ^ j) ∧ β (2 ^ j) ≤ C ^ j * β 1 := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have h2j_nn : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
      have hstep := h (2 ^ (j + 1)) (2 ^ j)
        (by rw [pow_succ, mul_comm]; push_cast; linarith)
        (by rw [pow_succ, mul_comm]; push_cast; linarith)
      have hlo := (le_div_iff₀ (hpos (2 ^ j))).mp hstep.1
      have hhi := (div_le_iff₀ (hpos (2 ^ j))).mp hstep.2
      rw [pow_succ' c j, pow_succ' C j]
      exact ⟨by nlinarith [ih.1], by nlinarith [ih.2]⟩
  let j : ℕ := Nat.log 2 n
  have hj_le : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hj_gt : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hn_le_2 : (n : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
    have : n ≤ 2 * 2 ^ j := by rw [pow_succ, mul_comm] at hj_gt; omega
    exact_mod_cast this
  have hstep := h n (2 ^ j)
    (by linarith [(Nat.cast_le (α := ℝ)).mpr hj_le, Nat.cast_nonneg (α := ℝ) (2 ^ j)]) hn_le_2
  exact ⟨by nlinarith [(le_div_iff₀ (hpos (2 ^ j))).mp hstep.1, (hdyad j).1],
    by nlinarith [(div_le_iff₀ (hpos (2 ^ j))).mp hstep.2, (hdyad j).2]⟩

/-- Every positive slowly oscillating sequence has polynomial decay. -/
theorem IsSlowlyOscillating.hasPolynomialDecay {β : ℕ → ℝ} (hβ : IsSlowlyOscillating β)
    (hpos : ∀ n : ℕ, 0 < β n) : HasPolynomialDecay β := by
  obtain ⟨c, C, hc0, hc1, h1C, h⟩ := hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let α : ℝ := Real.log (c⁻¹) / Real.log 2
  have hα_pos : 0 < α := div_pos (Real.log_pos ((one_lt_inv₀ hc0).mpr hc1)) hlog2
  have h2α : (2 : ℝ) ^ α = c⁻¹ := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hlog2.ne',
      Real.exp_log (inv_pos.mpr hc0)]
  refine ⟨c * β 1, mul_pos hc0 (hpos 1), α, hα_pos, fun n hn1 ↦ ?_⟩
  let j : ℕ := Nat.log 2 n
  have hj_le : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
  have hcinv_pow : (c⁻¹) ^ j ≤ (n : ℝ) ^ α := by
    calc
      (c⁻¹) ^ j = (((2 ^ j : ℕ) : ℝ)) ^ α := by
        rw [← h2α, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hj_le hα_pos.le
  have hrpow_le : (n : ℝ) ^ (-α) ≤ c ^ j := by
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    calc
      ((n : ℝ) ^ α)⁻¹ ≤ ((c⁻¹) ^ j)⁻¹ := inv_anti₀ (pow_pos (inv_pos.mpr hc0) j) hcinv_pow
      _ = c ^ j := by rw [inv_pow, inv_inv]
  exact (mul_le_mul_of_nonneg_left hrpow_le (mul_pos hc0 (hpos 1)).le).trans
    (isSlowlyOscillating_natLog_bounds hpos hc0 h1C h hn1).1

/-- Every positive slowly oscillating sequence has polynomial growth. -/
theorem IsSlowlyOscillating.hasPolynomialGrowth {β : ℕ → ℝ} (hβ : IsSlowlyOscillating β)
    (hpos : ∀ n : ℕ, 0 < β n) : HasPolynomialGrowth β := by
  obtain ⟨c, C, hc0, _, h1C, h⟩ := hβ
  have hC0 : 0 < C := zero_lt_one.trans h1C
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let γ : ℝ := Real.log C / Real.log 2
  have hγ_pos : 0 < γ := div_pos (Real.log_pos h1C) hlog2
  have h2γ : (2 : ℝ) ^ γ = C := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hlog2.ne', Real.exp_log hC0]
  refine ⟨C * β 1, mul_pos hC0 (hpos 1), γ, hγ_pos, fun n hn1 ↦ ?_⟩
  let j : ℕ := Nat.log 2 n
  have hj_le : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
  have hC_pow : C ^ j ≤ (n : ℝ) ^ γ := by
    calc
      C ^ j = (((2 ^ j : ℕ) : ℝ)) ^ γ := by
        rw [← h2γ, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) hj_le hγ_pos.le
  exact ((isSlowlyOscillating_natLog_bounds hpos hc0 h1C h hn1).2).trans
    (mul_le_mul_of_nonneg_left hC_pow (mul_pos hC0 (hpos 1)).le)

/-- Every positive slowly oscillating sequence has both polynomial decay and polynomial growth. -/
theorem IsSlowlyOscillating.hasPolynomialDecay_and_hasPolynomialGrowth {β : ℕ → ℝ}
    (hβ : IsSlowlyOscillating β) (hpos : ∀ n : ℕ, 0 < β n) :
    HasPolynomialDecay β ∧ HasPolynomialGrowth β :=
  ⟨hβ.hasPolynomialDecay hpos, hβ.hasPolynomialGrowth hpos⟩

/-- Every positive slowly oscillating sequence is a disc weight. -/
theorem IsSlowlyOscillating.isDiscWeight {β : ℕ → ℝ} (hβ : IsSlowlyOscillating β)
    (hpos : ∀ n : ℕ, 0 < β n) : IsDiscWeight β :=
  (hβ.hasPolynomialDecay hpos).isDiscWeight hpos

/-- Factorial-step weight sequence: `1` at `0, 1` and `(k!) ^ (-δ)` on `k! < n ≤ (k + 1)!`. -/
noncomputable def factorialStepWeight (δ : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then
    ((Nat.find (⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩ :
      ∃ k : ℕ, n ≤ (k + 1).factorial)).factorial : ℝ) ^ (-δ)
  else 1

theorem factorialStepWeight_def (δ : ℝ) (n : ℕ) :
    factorialStepWeight δ n = if 2 ≤ n then
      ((Nat.find (⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩ :
        ∃ k : ℕ, n ≤ (k + 1).factorial)).factorial : ℝ) ^ (-δ) else 1 := rfl

@[simp, grind =]
theorem factorialStepWeight_zero (δ : ℝ) : factorialStepWeight δ 0 = 1 := by
  simp [factorialStepWeight]

@[simp, grind =]
theorem factorialStepWeight_one (δ : ℝ) : factorialStepWeight δ 1 = 1 := by
  simp [factorialStepWeight]

private lemma factorialStep_find_spec {n : ℕ} (hn : 2 ≤ n) :
    let hex : ∃ k : ℕ, n ≤ (k + 1).factorial :=
      ⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩
    (Nat.find hex).factorial < n ∧ n ≤ (Nat.find hex + 1).factorial := by
  intro hex
  have hle : n ≤ (Nat.find hex + 1).factorial := Nat.find_spec hex
  have hk_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0] at hle; norm_num at hle; omega
  have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  rw [Nat.sub_add_cancel hk_pos] at hmin
  exact ⟨not_le.mp hmin, hle⟩

/-- On each block `k! < n ≤ (k + 1)!`, `factorialStepWeight δ n` equals `(k!) ^ (-δ)`. -/
theorem factorialStepWeight_of_factorial_lt_of_le (δ : ℝ) {n k : ℕ}
    (hk₁ : k.factorial < n) (hk₂ : n ≤ (k + 1).factorial) :
    factorialStepWeight δ n = (k.factorial : ℝ) ^ (-δ) := by
  have hk_ne : k ≠ 0 := by rintro rfl; norm_num at hk₁ hk₂; omega
  have hn2 : 2 ≤ n := by have := Nat.factorial_pos k; omega
  obtain ⟨hf₁, hf₂⟩ := factorialStep_find_spec hn2
  set m := Nat.find (⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩ :
    ∃ j : ℕ, n ≤ (j + 1).factorial)
  have heq : m = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.factorial_le (by omega : m + 1 ≤ k); omega
    · have := Nat.factorial_le (by omega : k + 1 ≤ m); omega
  simp only [factorialStepWeight, hn2, ↓reduceIte]
  rw [show Nat.find _ = k from heq]

/-- Every term of `factorialStepWeight δ` is strictly positive. -/
theorem factorialStepWeight_pos (δ : ℝ) (n : ℕ) : 0 < factorialStepWeight δ n := by
  by_cases hn : 2 ≤ n
  · simp only [factorialStepWeight, hn, ↓reduceIte]; positivity
  · simp [factorialStepWeight, hn]

/-- For `δ ≥ 0`, `factorialStepWeight δ` is antitone. -/
theorem antitone_factorialStepWeight {δ : ℝ} (hδ : 0 ≤ δ) : Antitone (factorialStepWeight δ) := by
  intro m n hmn
  by_cases hn : 2 ≤ n
  · obtain ⟨hfn₁, hfn₂⟩ := factorialStep_find_spec hn
    set kn := Nat.find (⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial (n + 1))⟩ :
      ∃ k : ℕ, n ≤ (k + 1).factorial)
    have hwn := factorialStepWeight_of_factorial_lt_of_le δ hfn₁ hfn₂
    by_cases hm : 2 ≤ m
    · obtain ⟨hfm₁, hfm₂⟩ := factorialStep_find_spec hm
      set km := Nat.find (⟨m, (Nat.le_succ m).trans (Nat.self_le_factorial (m + 1))⟩ :
        ∃ k : ℕ, m ≤ (k + 1).factorial)
      have hwm := factorialStepWeight_of_factorial_lt_of_le δ hfm₁ hfm₂
      have hkm_le : km ≤ kn := by
        by_contra hlt
        have := Nat.factorial_le (by omega : kn + 1 ≤ km); omega
      rw [hwm, hwn]
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.factorial_pos km))
        (Nat.cast_le.mpr (Nat.factorial_le hkm_le)) (neg_nonpos.mpr hδ)
    · rw [show factorialStepWeight δ m = 1 by simp [factorialStepWeight, hm], hwn]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.factorial_pos kn)
        (neg_nonpos.mpr hδ)
  · have hm : ¬ 2 ≤ m := by omega
    simp [factorialStepWeight, hm, hn]

/-- For `δ ≥ 0`, `factorialStepWeight δ` is essentially decreasing. -/
theorem isEssentiallyDecreasing_factorialStepWeight {δ : ℝ} (hδ : 0 ≤ δ) :
    IsEssentiallyDecreasing (factorialStepWeight δ) :=
  (antitone_factorialStepWeight hδ).isEssentiallyDecreasing

/-- For `δ > 0`, `factorialStepWeight δ` has polynomial decay (with exponent `δ`). -/
theorem hasPolynomialDecay_factorialStepWeight {δ : ℝ} (hδ : 0 < δ) :
    HasPolynomialDecay (factorialStepWeight δ) := by
  refine ⟨1, zero_lt_one, δ, hδ, fun n hn1 ↦ ?_⟩
  rw [one_mul]
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp
  · obtain ⟨hf₁, hf₂⟩ := factorialStep_find_spec (hn2 : 2 ≤ n)
    rw [factorialStepWeight_of_factorial_lt_of_le δ hf₁ hf₂]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_le.mpr hf₁.le) (neg_nonpos.mpr hδ.le)

/-- For `δ > 0`, `factorialStepWeight δ` is a disc weight. -/
theorem isDiscWeight_factorialStepWeight {δ : ℝ} (hδ : 0 < δ) :
    IsDiscWeight (factorialStepWeight δ) :=
  (hasPolynomialDecay_factorialStepWeight hδ).isDiscWeight (factorialStepWeight_pos δ)

/-- For `δ > 0`, `factorialStepWeight δ` is not slowly oscillating. -/
theorem not_isSlowlyOscillating_factorialStepWeight {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsSlowlyOscillating (factorialStepWeight δ) := by
  rintro ⟨c, C, hc0, _, _, h⟩
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk2, hlt⟩ := (eventually_ge_atTop 2 |>.and (hlim.eventually (gt_mem_nhds hc0))).exists
  have hkm1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hw_k : factorialStepWeight δ k.factorial = ((k - 1).factorial : ℝ) ^ (-δ) := by
    refine factorialStepWeight_of_factorial_lt_of_le δ ?_ (by rw [← hkm1])
    conv_rhs => rw [hkm1, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos (k - 1), (by omega : 1 < k)]
  have hw_2k : factorialStepWeight δ (2 * k.factorial) = (k.factorial : ℝ) ^ (-δ) := by
    refine factorialStepWeight_of_factorial_lt_of_le δ (by have := Nat.factorial_pos k; omega) ?_
    rw [Nat.factorial_succ]; nlinarith [Nat.factorial_pos k]
  have hratio : factorialStepWeight δ (2 * k.factorial) / factorialStepWeight δ k.factorial =
      (k : ℝ) ^ (-δ) := by
    rw [hw_2k, hw_k]
    have hk_eq : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      conv_lhs => rw [hkm1, Nat.factorial_succ]
      rw [Nat.cast_mul, ← hkm1]
    have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hk_eq, Real.mul_rpow (by positivity) hfac_pos.le,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hfac_pos (-δ)).ne']
  have hlo := (h (2 * k.factorial) k.factorial
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k.factorial]) (by push_cast; linarith)).1
  rw [hratio] at hlo
  linarith [show (k : ℝ) ^ (-δ) < c from hlt]

/-- Witness separating essentially decreasing polynomial-decay disc weights from slowly
oscillating ones. -/
theorem exists_isEssentiallyDecreasing_hasPolynomialDecay_not_isSlowlyOscillating :
    ∃ β : ℕ → ℝ, IsDiscWeight β ∧ IsEssentiallyDecreasing β ∧ HasPolynomialDecay β ∧
      ¬ IsSlowlyOscillating β :=
  ⟨factorialStepWeight 1, isDiscWeight_factorialStepWeight zero_lt_one,
    isEssentiallyDecreasing_factorialStepWeight zero_le_one,
    hasPolynomialDecay_factorialStepWeight zero_lt_one,
    not_isSlowlyOscillating_factorialStepWeight zero_lt_one⟩

/-- Lacunary V-shaped dyadic weight sequence on `[4 ^ (k ^ 2), 4 ^ ((k + 1) ^ 2))` with midpoint
`b_k = 2 ^ (2 * k ^ 2 + 2 * k + 1)`: `1` at `0`, `4 ^ (k ^ 2) / n` on `[4 ^ (k ^ 2), b_k)`, and
`n / 4 ^ ((k + 1) ^ 2)` on `[b_k, 4 ^ ((k + 1) ^ 2))`. -/
noncomputable def dyadicOscillatingWeight (n : ℕ) : ℝ :=
  if n = 0 then 1
  else
    let k := Nat.sqrt (Nat.log 2 n / 2)
    if n < 2 ^ (2 * k ^ 2 + 2 * k + 1) then ((4 ^ (k ^ 2) : ℕ) : ℝ) / (n : ℝ)
    else (n : ℝ) / ((4 ^ ((k + 1) ^ 2) : ℕ) : ℝ)

theorem dyadicOscillatingWeight_def (n : ℕ) :
    dyadicOscillatingWeight n = if n = 0 then 1 else
      let k := Nat.sqrt (Nat.log 2 n / 2)
      if n < 2 ^ (2 * k ^ 2 + 2 * k + 1) then ((4 ^ (k ^ 2) : ℕ) : ℝ) / (n : ℝ)
      else (n : ℝ) / ((4 ^ ((k + 1) ^ 2) : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem dyadicOscillatingWeight_zero : dyadicOscillatingWeight 0 = 1 := by
  simp [dyadicOscillatingWeight]

private lemma dyadicBlock_bounds {n : ℕ} (hn : n ≠ 0) :
    let k := Nat.sqrt (Nat.log 2 n / 2)
    4 ^ (k ^ 2) ≤ n ∧ n < 4 ^ ((k + 1) ^ 2) := by
  intro k
  let j := Nat.log 2 n
  have hj₁ : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn
  have hj₂ : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hk₁ : k ^ 2 ≤ j / 2 := by simpa [k, j, sq] using Nat.sqrt_le (j / 2)
  have hk₂ : j / 2 < (k + 1) ^ 2 := by simpa [k, j, sq] using Nat.lt_succ_sqrt (j / 2)
  simp only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact ⟨(Nat.pow_le_pow_right zero_lt_two (by omega)).trans hj₁,
    hj₂.trans_le (Nat.pow_le_pow_right zero_lt_two (by omega))⟩

private lemma dyadicBlock_unique {n k : ℕ} (hlo : 4 ^ (k ^ 2) ≤ n) (hhi : n < 4 ^ ((k + 1) ^ 2)) :
    Nat.sqrt (Nat.log 2 n / 2) = k := by
  have hn0 : n ≠ 0 := by have := Nat.one_le_pow (k ^ 2) 4 (by norm_num); omega
  obtain ⟨hb₁, hb₂⟩ := dyadicBlock_bounds hn0
  set m := Nat.sqrt (Nat.log 2 n / 2)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 4)
      (Nat.pow_le_pow_left (by omega : m + 1 ≤ k) 2)
    omega
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 4)
      (Nat.pow_le_pow_left (by omega : k + 1 ≤ m) 2)
    omega

private lemma dyadicOscillatingWeight_eq_max {n k : ℕ}
    (hlo : 4 ^ (k ^ 2) ≤ n) (hhi : n < 4 ^ ((k + 1) ^ 2)) :
    dyadicOscillatingWeight n =
      max (((4 ^ (k ^ 2) : ℕ) : ℝ) / (n : ℝ)) ((n : ℝ) / ((4 ^ ((k + 1) ^ 2) : ℕ) : ℝ)) := by
  have hn0 : n ≠ 0 := by have := Nat.one_le_pow (k ^ 2) 4 (by norm_num); omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have ha'_pos : (0 : ℝ) < ((4 ^ ((k + 1) ^ 2) : ℕ) : ℝ) := by positivity
  have hbsq_nat : (2 ^ (2 * k ^ 2 + 2 * k + 1)) ^ 2 = 4 ^ (k ^ 2) * 4 ^ ((k + 1) ^ 2) := by
    simp only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; ring
  simp only [dyadicOscillatingWeight, hn0, ↓reduceIte, dyadicBlock_unique hlo hhi]
  split_ifs with hmid
  · symm; refine max_eq_left ((div_le_div_iff₀ ha'_pos hn_pos).mpr ?_)
    have hsq : n * n ≤ 4 ^ (k ^ 2) * 4 ^ ((k + 1) ^ 2) := by
      rw [← hbsq_nat, sq]; exact Nat.mul_le_mul hmid.le hmid.le
    exact_mod_cast hsq
  · symm; refine max_eq_right ((div_le_div_iff₀ hn_pos ha'_pos).mpr ?_)
    have hsq : 4 ^ (k ^ 2) * 4 ^ ((k + 1) ^ 2) ≤ n * n := by
      rw [← hbsq_nat, sq]; exact Nat.mul_le_mul (not_lt.mp hmid) (not_lt.mp hmid)
    exact_mod_cast hsq

/-- Left-half formula `dyadicOscillatingWeight n = 4 ^ (k ^ 2) / n`. -/
theorem dyadicOscillatingWeight_of_mem_left {n k : ℕ}
    (hlo : 4 ^ (k ^ 2) ≤ n) (hmid : n < 2 ^ (2 * k ^ 2 + 2 * k + 1)) :
    dyadicOscillatingWeight n = ((4 ^ (k ^ 2) : ℕ) : ℝ) / (n : ℝ) := by
  have hn0 : n ≠ 0 := by have := Nat.one_le_pow (k ^ 2) 4 (by norm_num); omega
  have hpow : 2 ^ (2 * k ^ 2 + 2 * k + 1) ≤ 4 ^ ((k + 1) ^ 2) := by
    simp only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right zero_lt_two (by nlinarith)
  simp [dyadicOscillatingWeight, hn0, dyadicBlock_unique hlo (hmid.trans_le hpow), hmid]

/-- Right-half formula `dyadicOscillatingWeight n = n / 4 ^ ((k + 1) ^ 2)`. -/
theorem dyadicOscillatingWeight_of_mem_right {n k : ℕ}
    (hmid : 2 ^ (2 * k ^ 2 + 2 * k + 1) ≤ n) (hhi : n < 4 ^ ((k + 1) ^ 2)) :
    dyadicOscillatingWeight n = (n : ℝ) / ((4 ^ ((k + 1) ^ 2) : ℕ) : ℝ) := by
  have hpow : 4 ^ (k ^ 2) ≤ 2 ^ (2 * k ^ 2 + 2 * k + 1) := by
    simp only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right zero_lt_two (by omega)
  have hlo : 4 ^ (k ^ 2) ≤ n := hpow.trans hmid
  have hn0 : n ≠ 0 := by have := Nat.one_le_pow (k ^ 2) 4 (by norm_num); omega
  simp [dyadicOscillatingWeight, hn0, dyadicBlock_unique hlo hhi, not_lt.mpr hmid]

/-- Every term of `dyadicOscillatingWeight` is strictly positive. -/
theorem dyadicOscillatingWeight_pos (n : ℕ) : 0 < dyadicOscillatingWeight n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    simp only [dyadicOscillatingWeight, hn0, ↓reduceIte]
    split_ifs <;> positivity

/-- Every term of `dyadicOscillatingWeight` is at most `1`. -/
theorem dyadicOscillatingWeight_le_one (n : ℕ) : dyadicOscillatingWeight n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · obtain ⟨hlo, hhi⟩ := dyadicBlock_bounds hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [dyadicOscillatingWeight_eq_max hlo hhi]
    exact max_le ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hlo))
      ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hhi.le))

/-- The sequence `dyadicOscillatingWeight` is bounded above. -/
theorem bddAbove_range_dyadicOscillatingWeight : BddAbove (Set.range dyadicOscillatingWeight) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact dyadicOscillatingWeight_le_one n⟩

private lemma dyadicOscillatingWeight_step_mono {n : ℕ} (hn1 : 1 ≤ n) :
    (n : ℝ) * dyadicOscillatingWeight n ≤ (n + 1 : ℝ) * dyadicOscillatingWeight (n + 1) ∧
      dyadicOscillatingWeight (n + 1) / (n + 1 : ℝ) ≤ dyadicOscillatingWeight n / (n : ℝ) := by
  obtain ⟨hlo, hhi⟩ := dyadicBlock_bounds (by omega : n ≠ 0)
  set k := Nat.sqrt (Nat.log 2 n / 2)
  set a : ℝ := ((4 ^ (k ^ 2) : ℕ) : ℝ)
  set a' : ℝ := ((4 ^ ((k + 1) ^ 2) : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have ha'_pos : 0 < a' := by dsimp [a']; positivity
  have hwn : dyadicOscillatingWeight n = max (a / (n : ℝ)) ((n : ℝ) / a') :=
    dyadicOscillatingWeight_eq_max hlo hhi
  have hmul_eq : ∀ x : ℝ, 0 < x → x * max (a / x) (x / a') = max a (x ^ 2 / a') := fun x hx ↦ by
    rw [mul_max_of_nonneg _ _ hx.le, mul_div_cancel₀ _ hx.ne', ← mul_div_assoc, sq]
  have hdiv_eq : ∀ x : ℝ, 0 < x → max (a / x) (x / a') / x = max (a / x ^ 2) (1 / a') :=
    fun x hx ↦ by
      rw [div_eq_mul_inv, mul_comm, mul_max_of_nonneg _ _ (inv_nonneg.mpr hx.le)]
      congr 1 <;> field_simp [hx.ne', ha'_pos.ne']
  by_cases hnext : n + 1 < 4 ^ ((k + 1) ^ 2)
  · have hwn1 : dyadicOscillatingWeight (n + 1) = max (a / (n + 1 : ℝ)) ((n + 1 : ℝ) / a') := by
      simpa [a, a', Nat.cast_add, Nat.cast_one] using
        dyadicOscillatingWeight_eq_max (n := n + 1) (k := k) (by omega) hnext
    rw [hwn, hwn1, hmul_eq _ hn_pos, hmul_eq _ hn1_pos, hdiv_eq _ hn1_pos, hdiv_eq _ hn_pos]
    exact ⟨max_le_max le_rfl (div_le_div_of_nonneg_right (by nlinarith) ha'_pos.le),
      max_le_max (div_le_div_of_nonneg_left (by dsimp [a]; positivity)
        (pow_pos hn_pos 2) (by nlinarith)) le_rfl⟩
  · have heqa' : n + 1 = 4 ^ ((k + 1) ^ 2) := by omega
    have hb_next : 4 ^ ((k + 1) ^ 2) < 2 ^ (2 * (k + 1) ^ 2 + 2 * (k + 1) + 1) := by
      simp only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_lt_pow_right one_lt_two (by omega)
    have hwn1 : dyadicOscillatingWeight (n + 1) = 1 := by
      rw [heqa', dyadicOscillatingWeight_of_mem_left (k := k + 1) le_rfl hb_next,
        div_self ha'_pos.ne']
    have ha'_cast : (n + 1 : ℝ) = a' := by dsimp [a']; exact_mod_cast heqa'
    have hna' : (n : ℝ) ≤ a' := by linarith
    have ha_le : a ≤ a' := by
      dsimp [a, a']
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 4)
        (Nat.pow_le_pow_left (Nat.le_succ k) 2)
    rw [hwn, hwn1, hmul_eq _ hn_pos, hdiv_eq _ hn_pos, mul_one, ha'_cast]
    exact ⟨max_le ha_le ((div_le_iff₀ ha'_pos).mpr (by nlinarith)), le_max_right _ _⟩

/-- The sequence `dyadicOscillatingWeight` is slowly oscillating. -/
theorem isSlowlyOscillating_dyadicOscillatingWeight :
    IsSlowlyOscillating dyadicOscillatingWeight := by
  have hmono : ∀ ⦃n m : ℕ⦄, 1 ≤ n → n ≤ m →
      (n : ℝ) * dyadicOscillatingWeight n ≤ (m : ℝ) * dyadicOscillatingWeight m ∧
        dyadicOscillatingWeight m / (m : ℝ) ≤ dyadicOscillatingWeight n / (n : ℝ) := by
    intro n m hn1 hnm
    refine Nat.le_induction ⟨le_rfl, le_rfl⟩ (fun j hj ih ↦ ?_) m hnm
    obtain ⟨hs₁, hs₂⟩ := dyadicOscillatingWeight_step_mono (hn1.trans hj)
    have hs₂' : dyadicOscillatingWeight (j + 1) / ((j + 1 : ℕ) : ℝ) ≤
        dyadicOscillatingWeight j / (j : ℝ) := by simpa [Nat.cast_add, Nat.cast_one] using hs₂
    exact ⟨ih.1.trans (by simpa [Nat.cast_add, Nat.cast_one] using hs₁), hs₂'.trans ih.2⟩
  rw [isSlowlyOscillating_iff_exists_le_mul dyadicOscillatingWeight_pos]
  refine ⟨2, one_lt_two, fun m n hlo hhi ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · have hm0 : m = 0 := Nat.cast_nonpos.mp (by simpa using hhi : (m : ℝ) ≤ 0)
    subst hm0; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1 : 1 ≤ m := Nat.cast_pos.mp hm_pos
    rcases le_total n m with hnm | hmn
    · have h1 := (div_le_iff₀ hm_pos).mp (hmono hn1 hnm).2
      have h2 : dyadicOscillatingWeight m ≤ ((m : ℝ) / (n : ℝ)) * dyadicOscillatingWeight n := by
        linarith [show dyadicOscillatingWeight n / (n : ℝ) * (m : ℝ) =
          ((m : ℝ) / (n : ℝ)) * dyadicOscillatingWeight n by ring]
      exact h2.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hn_pos).mpr hhi)
        (dyadicOscillatingWeight_pos n).le)
    · have h1 := (hmono hm1 hmn).1
      have h2 : dyadicOscillatingWeight m ≤ ((n : ℝ) / (m : ℝ)) * dyadicOscillatingWeight n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; linarith
      exact h2.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mpr (by linarith))
        (dyadicOscillatingWeight_pos n).le)

/-- The sequence `dyadicOscillatingWeight` is a disc weight. -/
theorem isDiscWeight_dyadicOscillatingWeight : IsDiscWeight dyadicOscillatingWeight :=
  isSlowlyOscillating_dyadicOscillatingWeight.isDiscWeight dyadicOscillatingWeight_pos

/-- `dyadicOscillatingWeight` is not essentially decreasing. -/
theorem not_isEssentiallyDecreasing_dyadicOscillatingWeight :
    ¬ IsEssentiallyDecreasing dyadicOscillatingWeight := by
  rintro ⟨C, _, hle⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let bk : ℕ := 2 ^ (2 * k ^ 2 + 2 * k + 1)
  let ak1 : ℕ := 4 ^ ((k + 1) ^ 2)
  have hbk_lt : bk < ak1 := by
    dsimp [bk, ak1]; simp only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by nlinarith)
  have hwb := dyadicOscillatingWeight_of_mem_right (k := k) le_rfl hbk_lt
  have hb_next : ak1 < 2 ^ (2 * (k + 1) ^ 2 + 2 * (k + 1) + 1) := by
    dsimp [ak1]; simp only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by omega)
  have hwa : dyadicOscillatingWeight ak1 = 1 := by
    rw [dyadicOscillatingWeight_of_mem_left (n := ak1) (k := k + 1) le_rfl hb_next]
    exact div_self (by dsimp [ak1]; positivity)
  have hstep := hle hbk_lt.le
  rw [hwa, hwb] at hstep
  have hak1_eq : (ak1 : ℝ) = (bk : ℝ) * ((2 ^ (2 * k + 1) : ℕ) : ℝ) := by
    have hnat : ak1 = bk * 2 ^ (2 * k + 1) := by
      dsimp [ak1, bk]; simp only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1; ring
    exact_mod_cast hnat
  have hbk_pos : (0 : ℝ) < (bk : ℝ) := by dsimp [bk]; positivity
  rw [hak1_eq, div_mul_eq_div_div, div_self hbk_pos.ne', mul_one_div] at hstep
  have hpow_pos : (0 : ℝ) < ((2 ^ (2 * k + 1) : ℕ) : ℝ) := by positivity
  have hpow_le : ((2 ^ (2 * k + 1) : ℕ) : ℝ) ≤ C := by
    linarith [(le_div_iff₀ hpow_pos).mp hstep]
  have hk_lt_pow : (k : ℝ) < ((2 ^ (2 * k + 1) : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.lt_two_pow_self (n := k))
      (Nat.pow_le_pow_right zero_lt_two (by omega))
  linarith

/-- Witness separating bounded slowly oscillating disc weights from essentially decreasing ones. -/
theorem exists_bddAbove_isSlowlyOscillating_not_isEssentiallyDecreasing :
    ∃ β : ℕ → ℝ, IsDiscWeight β ∧ BddAbove (Set.range β) ∧ IsSlowlyOscillating β ∧
      ¬ IsEssentiallyDecreasing β :=
  ⟨dyadicOscillatingWeight, isDiscWeight_dyadicOscillatingWeight,
    bddAbove_range_dyadicOscillatingWeight, isSlowlyOscillating_dyadicOscillatingWeight,
    not_isEssentiallyDecreasing_dyadicOscillatingWeight⟩

end RegularityRelations

/-! ### Section 5: Kernel Series Polynomial and Ratio Bounds -/

section KernelSeriesGrowth

private lemma nat_pow_le_factorial_mul_choose (n m : ℕ) :
    n ^ m ≤ m.factorial * (n + m).choose m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      n ^ (m + 1) = n * n ^ m := pow_succ' n m
      _ ≤ (n + m + 1) * (n + m).descFactorial m := Nat.mul_le_mul (by omega) ih
      _ = (n + (m + 1)).descFactorial (m + 1) := by
        rw [show n + (m + 1) = (n + m) + 1 by omega, Nat.succ_descFactorial_succ]

private lemma exp_neg_four_le_one_sub_inv_pow {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (-4) ≤ (1 - 1 / (k : ℝ)) ^ (2 * k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hrec : 1 - 1 / (k : ℝ) = (1 + 1 / ((k : ℝ) - 1))⁻¹ := by
    field_simp [hk_pos.ne', hk1_pos.ne']; ring
  have hstep : 1 + 1 / ((k : ℝ) - 1) ≤ Real.exp (2 / (k : ℝ)) := by
    have h1 : 1 + 1 / ((k : ℝ) - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((k : ℝ) - 1))]
    exact h1.trans (Real.exp_le_exp.mpr ((div_le_div_iff₀ hk1_pos hk_pos).mpr (by linarith)))
  have hpow : (1 + 1 / ((k : ℝ) - 1)) ^ (2 * k) ≤ Real.exp 4 := by
    calc
      (1 + 1 / ((k : ℝ) - 1)) ^ (2 * k) ≤ (Real.exp (2 / (k : ℝ))) ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) hstep (2 * k)
      _ = Real.exp (((2 * k : ℕ) : ℝ) * (2 / (k : ℝ))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp 4 := by congr 1; push_cast; field_simp [hk_pos.ne']; ring
  rw [hrec, inv_pow, Real.exp_neg]
  exact inv_anti₀ (by positivity) hpow

/-- A disc weight `β` has polynomial decay iff `Real.sqrt (∑' n, r ^ (2 * n) / β n)` grows at most
polynomially in `(1 - r)⁻¹` on `[0, 1)`. -/
theorem hasPolynomialDecay_iff_kernel_tsum_le {β : ℕ → ℝ} [IsDiscWeight β] :
    HasPolynomialDecay β ↔
      ∃ C > (0 : ℝ), ∃ s > (0 : ℝ), ∀ r ∈ Set.Ico (0 : ℝ) 1,
        Real.sqrt (∑' n : ℕ, r ^ (2 * n) / β n) ≤ C / (1 - r) ^ s := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, α, _, hdecay⟩
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge α
    let m : ℕ := m₀ + 1
    have hβ0_pos : 0 < β 0 := IsDiscWeight.pos 0
    let K : ℝ := 1 / β 0 + c⁻¹ * (m.factorial : ℝ)
    have hK_pos : 0 < K := by
      have : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      positivity
    refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK_pos, ((m + 1 : ℕ) : ℝ) / 2, by positivity,
      fun r hr ↦ ?_⟩
    have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1]; exact hr.2
    have hsum_lhs := IsDiscWeight.summable_pow_two_mul_div (β := β) hr
    have hsum_rhs := (summable_choose_mul_geometric_of_norm_lt_one m hr_norm).mul_left K
    have hterm : ∀ n : ℕ, r ^ (2 * n) / β n ≤ K * (((n + m).choose m : ℝ) * r ^ n) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · have : 0 ≤ c⁻¹ * (m.factorial : ℝ) := mul_nonneg (inv_nonneg.mpr hc.le) (Nat.cast_nonneg _)
        simp only [mul_zero, pow_zero, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
        dsimp [K]; linarith
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
        have hinv_β : (β n)⁻¹ ≤ c⁻¹ * (n : ℝ) ^ α := by
          calc
            (β n)⁻¹ ≤ (c * (n : ℝ) ^ (-α))⁻¹ :=
              inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hn_pos _)) (hdecay n hn1)
            _ = c⁻¹ * (n : ℝ) ^ α := by rw [mul_inv, Real.rpow_neg hn_pos.le, inv_inv]
        have hα_m : (n : ℝ) ^ α ≤ (m.factorial : ℝ) * ((n + m).choose m : ℝ) := by
          have hexp : α ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
          exact (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn_one hexp
            : (n : ℝ) ^ α ≤ (n : ℝ) ^ m).trans
            (by exact_mod_cast nat_pow_le_factorial_mul_choose n m)
        have hcoeff : (β n)⁻¹ ≤ K * ((n + m).choose m : ℝ) := by
          have h1 := hinv_β.trans (mul_le_mul_of_nonneg_left hα_m (inv_nonneg.mpr hc.le))
          have h2 : c⁻¹ * (m.factorial : ℝ) ≤ K := by
            dsimp [K]; linarith [div_pos zero_lt_one hβ0_pos]
          nlinarith [Nat.cast_nonneg (α := ℝ) ((n + m).choose m)]
        have hmul := mul_le_mul hcoeff (pow_le_pow_of_le_one hr.1 hr.2.le (by omega : n ≤ 2 * n))
          (pow_nonneg hr.1 _) (by positivity)
        linarith [show r ^ (2 * n) / β n = (β n)⁻¹ * r ^ (2 * n) by ring,
          show K * (((n + m).choose m : ℝ) * r ^ n) = (K * ((n + m).choose m : ℝ)) * r ^ n by ring]
    have htsum_le : ∑' n : ℕ, r ^ (2 * n) / β n ≤ K / (1 - r) ^ (m + 1) := by
      calc
        ∑' n : ℕ, r ^ (2 * n) / β n ≤ ∑' n : ℕ, K * (((n + m).choose m : ℝ) * r ^ n) :=
          hsum_lhs.tsum_le_tsum hterm hsum_rhs
        _ = K / (1 - r) ^ (m + 1) := by
          rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one m hr_norm, mul_one_div]
    calc
      Real.sqrt (∑' n : ℕ, r ^ (2 * n) / β n) ≤ Real.sqrt (K / (1 - r) ^ (m + 1)) :=
        Real.sqrt_le_sqrt htsum_le
      _ = Real.sqrt K / Real.sqrt ((1 - r) ^ (m + 1)) := Real.sqrt_div hK_pos.le _
      _ = Real.sqrt K / (1 - r) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hr.2).le]
        ring_nf
  · rintro ⟨C, hC, s, hs, hbound⟩
    let c : ℝ := min (β 1) (Real.exp (-4) / C ^ 2)
    refine ⟨c, lt_min (IsDiscWeight.pos 1) (by positivity), 2 * s, by positivity, fun k hk1 ↦ ?_⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [Nat.cast_one, Real.one_rpow, mul_one]; exact min_le_left _ _
    · have hk2' : 2 ≤ k := hk2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      let r : ℝ := 1 - 1 / (k : ℝ)
      have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := by
        have hinv_le := one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hk2' : (2 : ℝ) ≤ k)
        dsimp [r]; exact ⟨by linarith, by linarith [show 0 < 1 / (k : ℝ) by positivity]⟩
      have h1r : 1 - r = (k : ℝ)⁻¹ := by dsimp [r]; ring
      have hsum := IsDiscWeight.summable_pow_two_mul_div (β := β) hr_mem
      have hle_tsum := hsum.le_tsum k fun j _ ↦
        div_nonneg (pow_nonneg hr_mem.1 _) (IsDiscWeight.nonneg j)
      have htsum_nn := (div_nonneg (pow_nonneg hr_mem.1 _) (IsDiscWeight.nonneg k)).trans hle_tsum
      have hrhs_eq : (C / (1 - r) ^ s) ^ 2 = C ^ 2 * (k : ℝ) ^ (2 * s) := by
        rw [h1r, Real.inv_rpow hk_pos.le, div_inv_eq_mul, mul_pow,
          ← Real.rpow_natCast ((k : ℝ) ^ s) 2, ← Real.rpow_mul hk_pos.le]
        push_cast; ring_nf
      have hexp_le : Real.exp (-4) / β k ≤ C ^ 2 * (k : ℝ) ^ (2 * s) :=
        ((div_le_div_of_nonneg_right (exp_neg_four_le_one_sub_inv_pow hk2')
          (IsDiscWeight.nonneg k)).trans hle_tsum).trans
          ((Real.sq_sqrt htsum_nn).symm.le.trans
            ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbound r hr_mem) 2).trans_eq hrhs_eq))
      have hβk_lo : (Real.exp (-4) / C ^ 2) * (k : ℝ) ^ (-(2 * s)) ≤ β k := by
        have hmul := (div_le_iff₀ (IsDiscWeight.pos (β := β) k)).mp hexp_le
        have hden : 0 < C ^ 2 * (k : ℝ) ^ (2 * s) :=
          mul_pos (sq_pos_of_pos hC) (Real.rpow_pos_of_pos hk_pos _)
        rw [Real.rpow_neg hk_pos.le, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
        exact (div_le_iff₀ hden).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg hk_pos.le _)).trans hβk_lo

private noncomputable def kernelDiagSum (β : ℕ → ℝ) (r : ℝ) : ℝ := ∑' n : ℕ, r ^ (2 * n) / β n

private lemma kernelDiagSum_mono {β : ℕ → ℝ} [IsDiscWeight β] {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ico (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Ico (0 : ℝ) 1) (hle : r₁ ≤ r₂) :
    kernelDiagSum β r₁ ≤ kernelDiagSum β r₂ :=
  (IsDiscWeight.summable_pow_two_mul_div hr₁).tsum_le_tsum
    (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.1 hle _) (IsDiscWeight.nonneg n))
    (IsDiscWeight.summable_pow_two_mul_div hr₂)

private lemma inv_beta_zero_le_kernelDiagSum {β : ℕ → ℝ} [IsDiscWeight β] {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : (β 0)⁻¹ ≤ kernelDiagSum β r := by
  simpa [kernelDiagSum, one_div] using
    (IsDiscWeight.summable_pow_two_mul_div (β := β) hr).le_tsum 0
      fun j _ ↦ div_nonneg (pow_nonneg hr.1 _) (IsDiscWeight.nonneg j)

private lemma kernelDiagSum_le_five_mul_sq {β : ℕ → ℝ} [IsDiscWeight β] {c C : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hSO : ∀ m n : ℕ, (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) →
      c ≤ β m / β n ∧ β m / β n ≤ C)
    {r : ℝ} (hr_half : 1 / 2 ≤ r) (hr_lt : r < 1) :
    kernelDiagSum β r ≤ 5 * c⁻¹ * kernelDiagSum β (r ^ 2) := by
  have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, hr_lt⟩
  have hr2_mem : r ^ 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨sq_nonneg r, by nlinarith⟩
  let t : ℝ := r ^ 2
  have ht_quarter : 1 / 4 ≤ t := by dsimp [t]; nlinarith
  have ht_nn : 0 ≤ t := by linarith
  have hsum_r : Summable (fun n : ℕ ↦ t ^ n / β n) := by
    simpa [t, pow_mul] using IsDiscWeight.summable_pow_two_mul_div (β := β) hr_mem
  have hsum_r2 := IsDiscWeight.summable_pow_two_mul_div (β := β) hr2_mem
  have heven_sum : Summable (fun n : ℕ ↦ t ^ (2 * n) / β (2 * n)) :=
    hsum_r.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hodd_sum : Summable (fun n : ℕ ↦ t ^ (2 * n + 1) / β (2 * n + 1)) :=
    hsum_r.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsplit : kernelDiagSum β r =
      (∑' n : ℕ, t ^ (2 * n) / β (2 * n)) + ∑' n : ℕ, t ^ (2 * n + 1) / β (2 * n + 1) := by
    have hcongr : kernelDiagSum β r = ∑' n : ℕ, t ^ n / β n := by
      dsimp [kernelDiagSum, t]; congr 1; ext n; rw [pow_mul]
    rw [hcongr, ← tsum_even_add_odd heven_sum hodd_sum]
  have hM_gt : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr hc1
  have heven_le : ∑' n : ℕ, t ^ (2 * n) / β (2 * n) ≤ c⁻¹ * kernelDiagSum β (r ^ 2) := by
    change ∑' n : ℕ, t ^ (2 * n) / β (2 * n) ≤ c⁻¹ * ∑' n : ℕ, t ^ (2 * n) / β n
    rw [← tsum_mul_left]
    refine heven_sum.tsum_le_tsum (fun n ↦ ?_) (hsum_r2.mul_left c⁻¹)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [mul_zero, pow_zero, one_div]
      linarith [mul_le_mul_of_nonneg_right hM_gt.le
        (inv_nonneg.mpr (IsDiscWeight.nonneg (β := β) 0))]
    · have hstep := (hSO (2 * n) n (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
        (by push_cast; linarith)).1
      have hβn : 0 < β n := IsDiscWeight.pos n
      have hinv : (β (2 * n))⁻¹ ≤ c⁻¹ * (β n)⁻¹ := by
        rw [← mul_inv]; exact inv_anti₀ (mul_pos hc0 hβn) ((le_div_iff₀ hβn).mp hstep)
      calc
        t ^ (2 * n) / β (2 * n) = (β (2 * n))⁻¹ * t ^ (2 * n) := by ring
        _ ≤ (c⁻¹ * (β n)⁻¹) * t ^ (2 * n) := mul_le_mul_of_nonneg_right hinv (pow_nonneg ht_nn _)
        _ = c⁻¹ * (t ^ (2 * n) / β n) := by ring
  have hodd_le : ∑' n : ℕ, t ^ (2 * n + 1) / β (2 * n + 1) ≤
      4 * c⁻¹ * kernelDiagSum β (r ^ 2) := by
    have hshift_sum : Summable (fun n : ℕ ↦ t ^ (2 * (n + 1)) / β (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_r2
    have htsum_tail : ∑' n : ℕ, t ^ (2 * (n + 1)) / β (n + 1) ≤ kernelDiagSum β (r ^ 2) := by
      have hzero_add := hsum_r2.tsum_eq_zero_add
      have hf0 : 0 ≤ t ^ (2 * 0) / β 0 := div_nonneg (by norm_num) (IsDiscWeight.nonneg 0)
      change ∑' n : ℕ, t ^ (2 * (n + 1)) / β (n + 1) ≤ ∑' n : ℕ, t ^ (2 * n) / β n
      linarith
    have hterm_odd : ∑' n : ℕ, t ^ (2 * n + 1) / β (2 * n + 1) ≤
        4 * c⁻¹ * ∑' n : ℕ, t ^ (2 * (n + 1)) / β (n + 1) := by
      rw [← tsum_mul_left]
      refine hodd_sum.tsum_le_tsum (fun n ↦ ?_) (hshift_sum.mul_left (4 * c⁻¹))
      have hstep := (hSO (2 * n + 1) (n + 1)
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])).1
      have hβn1 : 0 < β (n + 1) := IsDiscWeight.pos (n + 1)
      have hinv : (β (2 * n + 1))⁻¹ ≤ c⁻¹ * (β (n + 1))⁻¹ := by
        rw [← mul_inv]; exact inv_anti₀ (mul_pos hc0 hβn1) ((le_div_iff₀ hβn1).mp hstep)
      have ht_pow : t ^ (2 * n + 1) ≤ 4 * t ^ (2 * (n + 1)) := by
        have hpow_nn : 0 ≤ t ^ (2 * n + 1) := pow_nonneg ht_nn _
        have heq_pow : t ^ (2 * (n + 1)) = t ^ (2 * n + 1) * t := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
        rw [heq_pow]; nlinarith
      calc
        t ^ (2 * n + 1) / β (2 * n + 1) = (β (2 * n + 1))⁻¹ * t ^ (2 * n + 1) := by ring
        _ ≤ (c⁻¹ * (β (n + 1))⁻¹) * (4 * t ^ (2 * (n + 1))) :=
          mul_le_mul hinv ht_pow (pow_nonneg ht_nn _) (by positivity)
        _ = 4 * c⁻¹ * (t ^ (2 * (n + 1)) / β (n + 1)) := by ring
    exact hterm_odd.trans (mul_le_mul_of_nonneg_left htsum_tail (by positivity))
  linarith

private def iterSq (r : ℝ) : ℕ → ℝ
  | 0 => r
  | j + 1 => (iterSq r j) ^ 2

private lemma iterSq_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (j : ℕ) :
    0 < iterSq r j ∧ iterSq r j < 1 := by
  induction j with
  | zero => exact ⟨hr0, hr1⟩
  | succ j ih => dsimp [iterSq]; exact ⟨pow_pos ih.1 2, by nlinarith [ih.1, ih.2]⟩

private lemma iterSq_step_estimates {β : ℕ → ℝ} [IsDiscWeight β] {c C : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hSO : ∀ m n : ℕ, (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) →
      c ≤ β m / β n ∧ β m / β n ≤ C)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ j : ℕ, (∀ i < j, 1 / 2 ≤ iterSq r i) →
      (3 / 2 : ℝ) ^ j * (1 - r) ≤ 1 - iterSq r j ∧
        kernelDiagSum β r ≤ (5 * c⁻¹) ^ j * kernelDiagSum β (iterSq r j) := by
  intro j
  induction j with
  | zero => intro _; simp [iterSq]
  | succ j ih =>
    intro hall
    obtain ⟨hgap, hker⟩ := ih (fun i hi ↦ hall i (Nat.lt_succ_of_lt hi))
    have hj_half : 1 / 2 ≤ iterSq r j := hall j (Nat.lt_succ_self j)
    have hj_lt : iterSq r j < 1 := (iterSq_mem_Ioo hr0 hr1 j).2
    have hstep_gap : (3 / 2 : ℝ) * (1 - iterSq r j) ≤ 1 - iterSq r (j + 1) := by
      dsimp [iterSq]; nlinarith [hj_half, hj_lt]
    have hstep_ker : kernelDiagSum β (iterSq r j) ≤
        5 * c⁻¹ * kernelDiagSum β (iterSq r (j + 1)) :=
      kernelDiagSum_le_five_mul_sq hc0 hc1 hSO hj_half hj_lt
    rw [pow_succ', pow_succ']
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 3 / 2)],
      by nlinarith [pow_pos (by positivity : 0 < 5 * c⁻¹) j]⟩

/-- For any slowly oscillating disc weight `β`, there exists a monotone nonnegative `h : ℝ → ℝ`
such that `Real.sqrt (∑' n, r ^ (2 * n) / β n) / Real.sqrt (∑' n, s ^ (2 * n) / β n) ≤
h ((1 - s) / (1 - r))` for all `r, s ∈ [0, 1)`. -/
theorem IsSlowlyOscillating.exists_monotone_kernel_ratio_bound {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : IsSlowlyOscillating β) :
    ∃ h : ℝ → ℝ, Monotone h ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∧
      ∀ r s : ℝ, r ∈ Set.Ico (0 : ℝ) 1 → s ∈ Set.Ico (0 : ℝ) 1 →
        Real.sqrt (∑' n : ℕ, r ^ (2 * n) / β n) /
          Real.sqrt (∑' n : ℕ, s ^ (2 * n) / β n) ≤ h ((1 - s) / (1 - r)) := by
  obtain ⟨c, C, hc0, hc1, _, hSO⟩ := hβ
  let M : ℝ := 5 * c⁻¹
  have hM_gt1 : 1 < M := by have := (one_lt_inv₀ hc0).mpr hc1; dsimp [M]; linarith
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have hβ0_pos : 0 < β 0 := IsDiscWeight.pos 0
  let B : ℝ := β 0 * kernelDiagSum β (1 / 2)
  have hB_ge1 : 1 ≤ B := by
    have := inv_beta_zero_le_kernelDiagSum (β := β) (r := 1 / 2) ⟨by norm_num, by norm_num⟩
    calc
      (1 : ℝ) = β 0 * (β 0)⁻¹ := (mul_inv_cancel₀ hβ0_pos.ne').symm
      _ ≤ B := mul_le_mul_of_nonneg_left this hβ0_pos.le
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge1
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  let α : ℝ := Real.log M / Real.log (3 / 2)
  have hα_pos : 0 < α := div_pos (Real.log_pos hM_gt1) hlog32
  have h32_α : (3 / 2 : ℝ) ^ α = M := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog32.ne', Real.exp_log hM_pos]
  let h : ℝ → ℝ := fun t ↦ Real.sqrt (B * M) * (max 1 t) ^ (α / 2)
  refine ⟨h, fun t₁ t₂ ht ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (max_le_max_left 1 ht) (by positivity))
      (Real.sqrt_nonneg _),
    fun _ _ ↦ by dsimp [h]; positivity, fun r s hr hs ↦ ?_⟩
  let s' : ℝ := max s (1 / 2)
  have hs'_half : 1 / 2 ≤ s' := le_max_right _ _
  have hs'_mem : s' ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, max_lt hs.2 (by norm_num)⟩
  have hfs_pos : 0 < kernelDiagSum β s :=
    (inv_pos.mpr hβ0_pos).trans_le (inv_beta_zero_le_kernelDiagSum hs)
  have hfs'_le_B : kernelDiagSum β s' ≤ B * kernelDiagSum β s := by
    by_cases hs_half : 1 / 2 ≤ s
    · rw [show s' = s from max_eq_left hs_half]; nlinarith
    · rw [show s' = 1 / 2 from max_eq_right (le_of_not_ge hs_half)]
      calc
        kernelDiagSum β (1 / 2) = B * (β 0)⁻¹ := by dsimp [B]; field_simp [hβ0_pos.ne']
        _ ≤ B * kernelDiagSum β s :=
          mul_le_mul_of_nonneg_left (inv_beta_zero_le_kernelDiagSum hs) hB_pos.le
  have hratio_sq : kernelDiagSum β r / kernelDiagSum β s ≤
      B * M * (max 1 ((1 - s) / (1 - r))) ^ α := by
    by_cases hrs' : r ≤ s'
    · have hdiv_le_B : kernelDiagSum β r / kernelDiagSum β s ≤ B :=
        (div_le_iff₀ hfs_pos).mpr ((kernelDiagSum_mono hr hs'_mem hrs').trans hfs'_le_B)
      have h1_pow : 1 ≤ (max 1 ((1 - s) / (1 - r))) ^ α :=
        Real.one_le_rpow (le_max_left _ _) hα_pos.le
      calc
        kernelDiagSum β r / kernelDiagSum β s ≤ B * 1 * 1 := by linarith
        _ ≤ B * M * (max 1 ((1 - s) / (1 - r))) ^ α :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_gt1.le hB_pos.le) h1_pow zero_le_one
            (by positivity)
    · have hs'_lt_r : s' < r := lt_of_not_ge hrs'
      have hr_pos : 0 < r := (by linarith : 0 < s').trans hs'_lt_r
      have hex : ∃ j : ℕ, iterSq r j ≤ s' := by
        by_contra hnot
        push Not at hnot
        have hlim : Tendsto (fun j : ℕ ↦ (3 / 2 : ℝ) ^ j * (1 - r)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (sub_pos.mpr hr.2)
        obtain ⟨j, hj⟩ := (hlim.eventually_gt_atTop 1).exists
        have hgap := (iterSq_step_estimates hc0 hc1 hSO hr_pos hr.2 j
          fun i _ ↦ hs'_half.trans (hnot i).le).1
        linarith [(iterSq_mem_Ioo hr_pos hr.2 j).1]
      classical
      let k : ℕ := Nat.find hex
      have hk_spec : iterSq r k ≤ s' := Nat.find_spec hex
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
        have : r ≤ s' := by simpa [k, hk0, iterSq] using hk_spec
        linarith
      have hall_gt : ∀ i < k, s' < iterSq r i := fun i hi ↦ not_le.mp (Nat.find_min hex hi)
      have hall_half : ∀ i < k, 1 / 2 ≤ iterSq r i := fun i hi ↦ hs'_half.trans (hall_gt i hi).le
      have hker_k : kernelDiagSum β r ≤ M ^ k * kernelDiagSum β s' :=
        ((iterSq_step_estimates hc0 hc1 hSO hr_pos hr.2 k hall_half).2).trans
          (mul_le_mul_of_nonneg_left
            (kernelDiagSum_mono ⟨(iterSq_mem_Ioo hr_pos hr.2 k).1.le,
              (iterSq_mem_Ioo hr_pos hr.2 k).2⟩ hs'_mem hk_spec) (pow_nonneg hM_pos.le k))
      have hgap_km1 := (iterSq_step_estimates hc0 hc1 hSO hr_pos hr.2 (k - 1)
        fun i hi ↦ hall_half i (by omega)).1
      have hkm1_gt := hall_gt (k - 1) (by omega)
      have hs_le_s' : s ≤ s' := le_max_left _ _
      have h32_le : (3 / 2 : ℝ) ^ (k - 1) ≤ max 1 ((1 - s) / (1 - r)) :=
        ((le_div_iff₀ (sub_pos.mpr hr.2)).mpr (by linarith)).trans (le_max_right _ _)
      have hMk_le : M ^ k ≤ M * (max 1 ((1 - s) / (1 - r))) ^ α := by
        calc
          M ^ k = M * M ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
          _ = M * ((3 / 2 : ℝ) ^ (k - 1)) ^ α := by
            congr 1
            rw [← h32_α, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
              Real.rpow_mul (by positivity), Real.rpow_natCast]
          _ ≤ M * (max 1 ((1 - s) / (1 - r))) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) h32_le hα_pos.le) hM_pos.le
      have hdiv_le : kernelDiagSum β r / kernelDiagSum β s ≤ B * M ^ k := by
        rw [div_le_iff₀ hfs_pos]; nlinarith [pow_nonneg hM_pos.le k]
      nlinarith
  have hfr_nn : 0 ≤ kernelDiagSum β r :=
    (inv_nonneg.mpr (IsDiscWeight.nonneg 0)).trans (inv_beta_zero_le_kernelDiagSum hr)
  calc
    Real.sqrt (∑' n : ℕ, r ^ (2 * n) / β n) / Real.sqrt (∑' n : ℕ, s ^ (2 * n) / β n)
        = Real.sqrt (kernelDiagSum β r / kernelDiagSum β s) := (Real.sqrt_div hfr_nn _).symm
    _ ≤ Real.sqrt (B * M * (max 1 ((1 - s) / (1 - r))) ^ α) := Real.sqrt_le_sqrt hratio_sq
    _ = Real.sqrt (B * M) * Real.sqrt ((max 1 ((1 - s) / (1 - r))) ^ α) :=
      Real.sqrt_mul (by positivity) _
    _ = h ((1 - s) / (1 - r)) := by
      dsimp [h]; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf

end KernelSeriesGrowth

end Complex
