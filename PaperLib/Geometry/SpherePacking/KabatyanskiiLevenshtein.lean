module

public import PaperLib.Geometry.SpherePacking.KissingNumber
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Geometry.SpherePacking.GegenbauerDelsarte
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Kabatyanskii–Levenshtein Kissing Number Bounds

Asymptotic exponential upper bounds on the maximum unit spherical code cardinality `A(n, 5 / 11)`
and the Euclidean kissing number `τ_d`, combining Delsarte's Gegenbauer linear programming bound at
threshold `c₀ = 5 / 11`, the spherical cap-lift inequality at height `t = 1 / √12`, and
dimension-uniform Euclidean cap-volume asymptotics.

## Main declarations

- `EuclideanGeometry.eventually_sphericalCodeMaxCard_five_elevenths_le`:
  eventually `A(n, 5 / 11) ≤ 2 ^ (0.33825 * n)`.
- `EuclideanGeometry.kissingNumber_mul_capVolume_inv_sqrt_twelve_le`:
  for `d ≥ 1`, `τ_d * C_d(1 / √12) ≤ A(d + 1, 5 / 11)`.
- `EuclideanGeometry.eventually_logb_two_kissingNumber_le`,
  `EuclideanGeometry.eventually_logb_two_kissingNumber_le_of_le`:
  eventually `log₂ τ_d ≤ 0.40105 * d` (and `≤ c * d` for every `c ≥ 0.40105`, in particular
  `0.4011 * d`).
- `EuclideanGeometry.eventually_kissingNumber_le_rpow`,
  `EuclideanGeometry.eventually_kissingNumber_le_two_pow`,
  `EuclideanGeometry.exists_kissingNumber_le_pow_and_lt_two_rpow`:
  eventually `τ_d ≤ 1.3205 ^ d < 2 ^ (0.4011 * d)`.
- `EuclideanGeometry.exists_tendsto_zero_logb_two_kissingNumber_le`,
  `EuclideanGeometry.exists_tendsto_zero_kissingNumber_le`:
  uniform `1 + o(1)` upper bounds valid for every dimension `d ≥ 1`,
  `log₂ τ_d ≤ 0.4011 * d * (1 + ε_d)`, `τ_d ≤ 2 ^ (0.4011 * d * (1 + ε_d))`, and
  `τ_d ≤ 1.3205 ^ (d * (1 + ε_d))` with `ε_d ≥ 0` and `ε_d → 0`.

## References

* Nikolay Dolbilin, Alexey Garber, Egon Schulte, Marjorie Senechal, *Bounds for the Regularity
  Radius of Delone Sets*, arXiv:2306.11127 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

open Filter Metric Real Set

/-! ### Numerical logarithm and exponential estimates -/

private lemma half_mul_log_twelve_div_eleven_le :
    (1 / 2 : ℝ) * Real.log (12 / 11 : ℝ) ≤ (0.06277 : ℝ) * Real.log 2 := by
  have hlog_inv : Real.log (12 / 11 : ℝ) = -Real.log (1 - (1 / 12 : ℝ)) := by
    rw [show (12 / 11 : ℝ) = (1 - (1 / 12 : ℝ))⁻¹ by norm_num, Real.log_inv]
  have habs := Real.abs_log_sub_add_sum_range_le (x := (1 / 12 : ℝ)) (by norm_num) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty] at habs
  have hlo := (abs_le.mp habs).1
  norm_num at hlo
  rw [hlog_inv]
  linarith [Real.log_two_gt_d9]

private lemma log_one_point_three_two_zero_five_bounds :
    (0.40108 : ℝ) * Real.log 2 < Real.log (1.3205 : ℝ) ∧
      Real.log (1.3205 : ℝ) < (0.4011 : ℝ) * Real.log 2 := by
  have hdecomp : Real.log (1.3205 : ℝ) =
      2 * Real.log 2 - Real.log 3 + Real.log (7923 / 8000 : ℝ) := by
    rw [show (1.3205 : ℝ) = ((2 : ℝ) ^ 2 / 3) * (7923 / 8000 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    rfl
  have habs := Real.abs_log_sub_add_sum_range_le (x := (77 / 8000 : ℝ)) (by norm_num) 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at habs
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  norm_num at hlo hhi
  rw [hdecomp]
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9],
    by linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9]⟩

private lemma two_rpow_lt_and_lt_two_rpow :
    (2 : ℝ) ^ (0.40108 : ℝ) < (1.3205 : ℝ) ∧ (1.3205 : ℝ) < (2 : ℝ) ^ (0.4011 : ℝ) := by
  obtain ⟨h1, h2⟩ := log_one_point_three_two_zero_five_bounds
  constructor
  · rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (by norm_num : (0 : ℝ) < 1.3205)]
    exact Real.exp_lt_exp.mpr (by linarith)
  · rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (by norm_num : (0 : ℝ) < 1.3205)]
    exact Real.exp_lt_exp.mpr (by linarith)

private lemma eventually_mul_natCast_le_two_rpow {M δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in Filter.atTop, M * (d : ℝ) ≤ (2 : ℝ) ^ (δ * (d : ℝ)) := by
  set c : ℝ := δ * Real.log 2
  have hc : 0 < c := mul_pos hδ (Real.log_pos one_lt_two)
  refine Filter.eventually_atTop.mpr ⟨⌈2 * max M 0 / c ^ 2⌉₊, fun d hd ↦ ?_⟩
  have hd_ge : 2 * max M 0 / c ^ 2 ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hMd : M * (d : ℝ) ≤ (c * (d : ℝ)) ^ 2 / 2 := by
    have hmax : max M 0 ≤ c ^ 2 * (d : ℝ) / 2 := by
      have h := (div_le_iff₀ (pow_pos hc 2)).mp hd_ge
      linarith
    have hle : M * (d : ℝ) ≤ max M 0 * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left M 0) (Nat.cast_nonneg d)
    linarith [mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg d),
      show max M 0 * (d : ℝ) ≤ c ^ 2 * (d : ℝ) / 2 * (d : ℝ) from
        mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg d),
      show c ^ 2 * (d : ℝ) / 2 * (d : ℝ) = (c * (d : ℝ)) ^ 2 / 2 by ring]
  have hexp : 1 + c * (d : ℝ) + (c * (d : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (d : ℝ)) :=
    Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (Nat.cast_nonneg d))
  rw [Real.rpow_def_of_pos two_pos,
    show Real.log 2 * (δ * (d : ℝ)) = c * (d : ℝ) by dsimp [c]; ring]
  linarith [mul_nonneg hc.le (Nat.cast_nonneg d)]

/-! ### Kabatyanskii–Levenshtein spherical-code and cap-lift bounds -/

/-- Asymptotic Kabatyanskii–Levenshtein upper bound on the maximum spherical-code cardinality at
threshold `5 / 11`: eventually for all sufficiently large ambient dimensions `n`,
`(sphericalCodeMaxCard n (5 / 11) : ℝ) ≤ 2 ^ (0.33825 * n)`. -/
theorem eventually_sphericalCodeMaxCard_five_elevenths_le :
    ∀ᶠ n in Filter.atTop,
      (sphericalCodeMaxCard n (5 / 11) : ℝ) ≤ (2 : ℝ) ^ ((0.33825 : ℝ) * (n : ℝ)) := by
  filter_upwards [eventually_spherical_code_ncard_le_five_elevenths le_rfl] with n hn
  obtain ⟨C, hCfin, hCcard, hC⟩ :=
    exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard n (by norm_num : (5 / 11 : ℝ) < 1)
  rw [← hCcard]
  exact hn C hCfin hC.1 hC.2

private lemma inv_sqrt_twelve_mem_Ioo : (1 / Real.sqrt 12 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hs_gt : (1 : ℝ) < Real.sqrt 12 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨div_pos one_pos (lt_trans zero_lt_one hs_gt),
    (div_lt_one (lt_trans zero_lt_one hs_gt)).mpr hs_gt⟩

private lemma inv_sqrt_twelve_sq : (1 / Real.sqrt 12 : ℝ) ^ 2 = 1 / 12 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]

/-- Specializing the spherical cap-lift inequality to cap threshold `t = 1 / √12` transforms
`(1 / 2 - t ^ 2) / (1 - t ^ 2)` into `5 / 11`: for every `d ≥ 1`,
`τ_d * C_d(1 / √12) ≤ A(d + 1, 5 / 11)`. -/
theorem kissingNumber_mul_capVolume_inv_sqrt_twelve_le {d : ℕ} (hd : 1 ≤ d) :
    (kissingNumber d : ℝ) * Metric.capVolume d (1 / Real.sqrt 12) ≤
      (sphericalCodeMaxCard (d + 1) (5 / 11) : ℝ) := by
  have h := kissingNumber_mul_capVolume_le_sphericalCodeMaxCard hd inv_sqrt_twelve_mem_Ioo
  rwa [inv_sqrt_twelve_sq,
    show ((1 / 2 : ℝ) - 1 / 12) / (1 - 1 / 12) = 5 / 11 by norm_num] at h

private lemma capVolume_inv_sqrt_twelve_lower {d : ℕ} (hd : 1 ≤ d) :
    (Real.exp (-1) / (4 * Real.sqrt (2 * Real.pi)) * (11 / 12 : ℝ) ^ (1 / 2 : ℝ)) *
        ((11 / 12 : ℝ) ^ ((d : ℝ) / 2) / (d : ℝ)) ≤
      Metric.capVolume d (1 / Real.sqrt 12) := by
  have ht_mem : (1 / Real.sqrt 12 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self inv_sqrt_twelve_mem_Ioo
  have hasymp := (Metric.capVolume_asymp hd ht_mem).1
  rw [inv_sqrt_twelve_sq, show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num] at hasymp
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt_le : Real.sqrt d ≤ (d : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hden_le : (1 / Real.sqrt 12 : ℝ) * Real.sqrt d + 1 ≤ 2 * (d : ℝ) := by
    nlinarith [inv_sqrt_twelve_mem_Ioo.1, inv_sqrt_twelve_mem_Ioo.2, Real.sqrt_nonneg d]
  have hden_pos : 0 < (1 / Real.sqrt 12 : ℝ) * Real.sqrt d + 1 := by
    nlinarith [inv_sqrt_twelve_mem_Ioo.1, Real.sqrt_nonneg d]
  have hrpow_split : (11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) =
      (11 / 12 : ℝ) ^ (1 / 2 : ℝ) * (11 / 12 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [show ((d : ℝ) + 1) / 2 = (1 / 2 : ℝ) + (d : ℝ) / 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 11 / 12)]
  have hdiv : (11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) / (2 * (d : ℝ)) ≤
      (11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) / ((1 / Real.sqrt 12 : ℝ) * Real.sqrt d + 1) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  refine le_trans ?_ hasymp
  calc (Real.exp (-1) / (4 * Real.sqrt (2 * Real.pi)) * (11 / 12 : ℝ) ^ (1 / 2 : ℝ)) *
          ((11 / 12 : ℝ) ^ ((d : ℝ) / 2) / (d : ℝ))
      = (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
          ((11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) / (2 * (d : ℝ))) := by
        rw [hrpow_split]; ring
    _ ≤ (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
          ((11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) / ((1 / Real.sqrt 12 : ℝ) * Real.sqrt d + 1)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)

private lemma twelve_div_eleven_half_rpow_le (d : ℕ) :
    (12 / 11 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((0.06277 : ℝ) * (d : ℝ)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 12 / 11), Real.rpow_def_of_pos two_pos]
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_right half_mul_log_twelve_div_eleven_le (Nat.cast_nonneg d)
  linarith [show Real.log (12 / 11 : ℝ) * ((d : ℝ) / 2) =
      ((1 / 2 : ℝ) * Real.log (12 / 11 : ℝ)) * (d : ℝ) by ring,
    show Real.log 2 * ((0.06277 : ℝ) * (d : ℝ)) = ((0.06277 : ℝ) * Real.log 2) * (d : ℝ) by ring]

/-! ### Asymptotic Kabatyanskii–Levenshtein kissing-number bounds -/

private lemma eventually_kissingNumber_le_two_rpow_aux :
    ∀ᶠ d in Filter.atTop, (kissingNumber d : ℝ) ≤ (2 : ℝ) ^ ((0.40105 : ℝ) * (d : ℝ)) := by
  set c₀ : ℝ := Real.exp (-1) / (4 * Real.sqrt (2 * Real.pi)) * (11 / 12 : ℝ) ^ (1 / 2 : ℝ)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  set M : ℝ := c₀⁻¹ * (2 : ℝ) ^ (0.33825 : ℝ)
  have hcode_shift : ∀ᶠ d : ℕ in Filter.atTop,
      (sphericalCodeMaxCard (d + 1) (5 / 11) : ℝ) ≤
        (2 : ℝ) ^ ((0.33825 : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
    (tendsto_add_atTop_nat 1).eventually eventually_sphericalCodeMaxCard_five_elevenths_le
  filter_upwards [Filter.eventually_ge_atTop 1, hcode_shift,
    eventually_mul_natCast_le_two_rpow (M := M) (by norm_num : (0 : ℝ) < 0.00003)]
    with d hd hcode hpoly
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcap_lo := capVolume_inv_sqrt_twelve_lower hd
  have hmul : (kissingNumber d : ℝ) * (c₀ * ((11 / 12 : ℝ) ^ ((d : ℝ) / 2) / (d : ℝ))) ≤
      (sphericalCodeMaxCard (d + 1) (5 / 11) : ℝ) :=
    (mul_le_mul_of_nonneg_left hcap_lo (Nat.cast_nonneg _)).trans
      (kissingNumber_mul_capVolume_inv_sqrt_twelve_le hd)
  have hpos_fac : 0 < c₀ * ((11 / 12 : ℝ) ^ ((d : ℝ) / 2) / (d : ℝ)) := by positivity
  have hinv_rpow : ((11 / 12 : ℝ) ^ ((d : ℝ) / 2))⁻¹ = (12 / 11 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 11 / 12)]
    norm_num
  have hstep1 : (kissingNumber d : ℝ) ≤
      (M * (d : ℝ)) * (2 : ℝ) ^ ((0.33825 : ℝ) * (d : ℝ)) * (12 / 11 : ℝ) ^ ((d : ℝ) / 2) := by
    have hdiv := (le_div_iff₀ hpos_fac).mpr (hmul.trans hcode)
    have hsplit_code : (2 : ℝ) ^ ((0.33825 : ℝ) * ((d + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (0.33825 : ℝ) * (2 : ℝ) ^ ((0.33825 : ℝ) * (d : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one,
        show (0.33825 : ℝ) * ((d : ℝ) + 1) = (0.33825 : ℝ) + (0.33825 : ℝ) * (d : ℝ) by ring,
        Real.rpow_add two_pos]
    refine hdiv.trans_eq ?_
    rw [hsplit_code, div_eq_mul_inv, mul_inv, inv_div, div_eq_mul_inv, hinv_rpow]
    dsimp only [M]
    ring
  calc (kissingNumber d : ℝ)
      ≤ (M * (d : ℝ)) * (2 : ℝ) ^ ((0.33825 : ℝ) * (d : ℝ)) * (12 / 11 : ℝ) ^ ((d : ℝ) / 2) :=
        hstep1
    _ ≤ (2 : ℝ) ^ ((0.00003 : ℝ) * (d : ℝ)) * (2 : ℝ) ^ ((0.33825 : ℝ) * (d : ℝ)) *
          (2 : ℝ) ^ ((0.06277 : ℝ) * (d : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hpoly (by positivity))
          (twelve_div_eleven_half_rpow_le d) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((0.40105 : ℝ) * (d : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring

/-- Kabatyanskii–Levenshtein logarithmic upper bound on the Euclidean kissing number: eventually for
all sufficiently large dimensions `d`, `log₂ τ_d ≤ 0.40105 * d`. -/
theorem eventually_logb_two_kissingNumber_le :
    ∀ᶠ d in Filter.atTop, Real.logb 2 (kissingNumber d : ℝ) ≤ (0.40105 : ℝ) * (d : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_kissingNumber_le_two_rpow_aux]
    with d hd hle
  exact (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (kissingNumber_pos hd))).mpr hle

/-- Monotone-constant form of the Kabatyanskii–Levenshtein logarithmic upper bound: for every
`c ≥ 0.40105` (in particular `c = 0.4011`), eventually `log₂ τ_d ≤ c * d`. -/
theorem eventually_logb_two_kissingNumber_le_of_le {c : ℝ} (hc : (0.40105 : ℝ) ≤ c) :
    ∀ᶠ d in Filter.atTop, Real.logb 2 (kissingNumber d : ℝ) ≤ c * (d : ℝ) := by
  filter_upwards [eventually_logb_two_kissingNumber_le] with d hd
  exact hd.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d))

/-- Kabatyanskii–Levenshtein exponential upper bound with base `1.3205`: eventually for all
sufficiently large dimensions `d`, `(kissingNumber d : ℝ) ≤ 1.3205 ^ (d : ℝ)`. -/
theorem eventually_kissingNumber_le_rpow :
    ∀ᶠ d in Filter.atTop, (kissingNumber d : ℝ) ≤ (1.3205 : ℝ) ^ (d : ℝ) := by
  have hbase : (2 : ℝ) ^ (0.40105 : ℝ) ≤ 1.3205 :=
    ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (0.40105 : ℝ) ≤ 0.40108)).trans
      two_rpow_lt_and_lt_two_rpow.1.le)
  filter_upwards [eventually_kissingNumber_le_two_rpow_aux] with d hd
  calc (kissingNumber d : ℝ)
      ≤ (2 : ℝ) ^ ((0.40105 : ℝ) * (d : ℝ)) := hd
    _ = ((2 : ℝ) ^ (0.40105 : ℝ)) ^ (d : ℝ) := Real.rpow_mul two_pos.le _ _
    _ ≤ (1.3205 : ℝ) ^ (d : ℝ) := Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg d)

/-- Kabatyanskii–Levenshtein exponential upper bound with base `2`: eventually for all sufficiently
large dimensions `d`, `(kissingNumber d : ℝ) ≤ 2 ^ (0.4011 * d)`. -/
theorem eventually_kissingNumber_le_two_pow :
    ∀ᶠ d in Filter.atTop, (kissingNumber d : ℝ) ≤ (2 : ℝ) ^ ((0.4011 : ℝ) * (d : ℝ)) := by
  filter_upwards [eventually_kissingNumber_le_two_rpow_aux] with d hd
  exact hd.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg d)))

/-- Explicit threshold form of the Kabatyanskii–Levenshtein bound: there exists `D₀ : ℕ` such that
for every `d ≥ D₀`, `(kissingNumber d : ℝ) ≤ 1.3205 ^ d < 2 ^ (0.4011 * d)`. -/
theorem exists_kissingNumber_le_pow_and_lt_two_rpow :
    ∃ D₀ : ℕ, ∀ d ≥ D₀,
      (kissingNumber d : ℝ) ≤ (1.3205 : ℝ) ^ d ∧
        (1.3205 : ℝ) ^ d < (2 : ℝ) ^ ((0.4011 : ℝ) * (d : ℝ)) := by
  obtain ⟨D₁, hD₁⟩ := Filter.eventually_atTop.mp eventually_kissingNumber_le_rpow
  refine ⟨max 1 D₁, fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := (le_max_left 1 D₁).trans hd
  have hdD₁ : D₁ ≤ d := (le_max_right 1 D₁).trans hd
  rw [← Real.rpow_natCast (1.3205 : ℝ) d]
  refine ⟨hD₁ d hdD₁, ?_⟩
  calc (1.3205 : ℝ) ^ (d : ℝ)
      < ((2 : ℝ) ^ (0.4011 : ℝ)) ^ (d : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) two_rpow_lt_and_lt_two_rpow.2 (Nat.cast_pos.mpr hd1)
    _ = (2 : ℝ) ^ ((0.4011 : ℝ) * (d : ℝ)) := (Real.rpow_mul two_pos.le _ _).symm

/-- Global `1 + o(1)` upper bounds on the Euclidean kissing number valid for every positive
dimension `d ≥ 1`: there exists `ε : ℕ → ℝ` with `ε_d ≥ 0` and `ε_d → 0` as `d → ∞` such that
`(kissingNumber d : ℝ) ≤ 2 ^ (0.4011 * d * (1 + ε_d))` and
`(kissingNumber d : ℝ) ≤ 1.3205 ^ (d * (1 + ε_d))` for all `d ≥ 1`. -/
theorem exists_tendsto_zero_kissingNumber_le :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      (∀ d : ℕ, 0 ≤ ε d) ∧
      ∀ d : ℕ, 1 ≤ d →
        (kissingNumber d : ℝ) ≤ (2 : ℝ) ^ ((0.4011 : ℝ) * (d : ℝ) * (1 + ε d)) ∧
          (kissingNumber d : ℝ) ≤ (1.3205 : ℝ) ^ ((d : ℝ) * (1 + ε d)) := by
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp eventually_logb_two_kissingNumber_le
  let ε : ℕ → ℝ := fun d ↦ if d < D₀ then 3 else 0
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨D₀, fun d hd ↦ by
      simp [ε, not_lt.mpr hd]⟩
  have hε_nonneg : ∀ d : ℕ, 0 ≤ ε d := fun d ↦ by dsimp only [ε]; split_ifs <;> norm_num
  refine ⟨ε, hε_tendsto, hε_nonneg, fun d hd ↦ ?_⟩
  have hk_pos : 0 < (kissingNumber d : ℝ) := Nat.cast_pos.mpr (kissingNumber_pos hd)
  have hrpow_bound : (kissingNumber d : ℝ) ≤ (1.3205 : ℝ) ^ ((d : ℝ) * (1 + ε d)) := by
    dsimp only [ε]
    split_ifs with hlt
    · have h3 : (kissingNumber d : ℝ) ≤ (3 : ℝ) ^ d := by
        exact_mod_cast kissingNumber_le_three_pow d
      calc (kissingNumber d : ℝ)
          ≤ (3 : ℝ) ^ d := h3
        _ ≤ ((1.3205 : ℝ) ^ 4) ^ d :=
            pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ (1.3205 : ℝ) ^ 4) d
        _ = (1.3205 : ℝ) ^ ((d : ℝ) * (1 + 3)) := by
            rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
            congr 1; ring
    · have hdD₀ : D₀ ≤ d := not_lt.mp hlt
      have h2 := (Real.logb_le_iff_le_rpow one_lt_two hk_pos).mp (hD₀ d hdD₀)
      have hbase : (2 : ℝ) ^ (0.40105 : ℝ) ≤ 1.3205 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (0.40105 : ℝ) ≤ 0.40108)).trans
          two_rpow_lt_and_lt_two_rpow.1.le
      rw [add_zero, mul_one]
      calc (kissingNumber d : ℝ)
          ≤ (2 : ℝ) ^ ((0.40105 : ℝ) * (d : ℝ)) := h2
        _ = ((2 : ℝ) ^ (0.40105 : ℝ)) ^ (d : ℝ) := Real.rpow_mul two_pos.le _ _
        _ ≤ (1.3205 : ℝ) ^ (d : ℝ) := Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg d)
  refine ⟨?_, hrpow_bound⟩
  have hexp_nn : 0 ≤ (d : ℝ) * (1 + ε d) :=
    mul_nonneg (Nat.cast_nonneg d) (by linarith [hε_nonneg d])
  calc (kissingNumber d : ℝ)
      ≤ (1.3205 : ℝ) ^ ((d : ℝ) * (1 + ε d)) := hrpow_bound
    _ ≤ ((2 : ℝ) ^ (0.4011 : ℝ)) ^ ((d : ℝ) * (1 + ε d)) :=
        Real.rpow_le_rpow (by norm_num) two_rpow_lt_and_lt_two_rpow.2.le hexp_nn
    _ = (2 : ℝ) ^ ((0.4011 : ℝ) * (d : ℝ) * (1 + ε d)) := by
        rw [← Real.rpow_mul two_pos.le, mul_assoc]

/-- Global `1 + o(1)` logarithmic upper bound on the Euclidean kissing number valid for every
positive dimension `d ≥ 1`: there exists `ε : ℕ → ℝ` with `ε_d ≥ 0` and `ε_d → 0` as `d → ∞` such
that `log₂ τ_d ≤ 0.4011 * d * (1 + ε_d)` for all `d ≥ 1`. -/
theorem exists_tendsto_zero_logb_two_kissingNumber_le :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      (∀ d : ℕ, 0 ≤ ε d) ∧
      ∀ d : ℕ, 1 ≤ d →
        Real.logb 2 (kissingNumber d : ℝ) ≤ (0.4011 : ℝ) * (d : ℝ) * (1 + ε d) := by
  obtain ⟨ε, hε_tendsto, hε_nonneg, hε⟩ := exists_tendsto_zero_kissingNumber_le
  refine ⟨ε, hε_tendsto, hε_nonneg, fun d hd ↦ ?_⟩
  exact (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (kissingNumber_pos hd))).mpr
    (hε d hd).1

end EuclideanGeometry
