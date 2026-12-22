module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Lacunary Trigonometric Sums: `L¹`–`L²`–`L⁴` and `BMO` Estimates

This module establishes the `L²` identity, `L⁴` Khintchine-type upper bound, `L¹` Hölder lower
bound, and `BMO(ℝ)` upper bound for weighted base-`4` and base-`2` lacunary trigonometric sums.

## Main declarations

* `MeasureTheory.base4_four_sum_eq_zero_imp`: uniqueness of four-term signed base-`4` cancellations.
* `MeasureTheory.lacunaryCos4`, `MeasureTheory.lacunarySin4`, `MeasureTheory.lacunaryCos2`,
  `MeasureTheory.lacunarySin2` (with `_def`, `_zero`, `continuous_*`, and zero-mean lemmas).
* `L²`, `L⁴`, and `L¹` estimates:
  `MeasureTheory.integral_lacunaryCos4_sq`, `MeasureTheory.integral_lacunarySin4_sq`,
  `MeasureTheory.integral_lacunaryCos2_sq`, `MeasureTheory.integral_lacunarySin2_sq`,
  `MeasureTheory.integral_lacunaryCos4_pow_four_le`,
  `MeasureTheory.integral_lacunarySin4_pow_four_le`,
  `MeasureTheory.integral_lacunaryCos2_pow_four_le`,
  `MeasureTheory.integral_lacunarySin2_pow_four_le`,
  `MeasureTheory.integral_abs_lacunaryCos4_ge`, `MeasureTheory.integral_abs_lacunarySin4_ge`,
  `MeasureTheory.integral_abs_lacunarySin2_ge`, `MeasureTheory.integral_abs_lacunaryCos2_ge`.
* Lacunary `BMO` upper bound:
  `MeasureTheory.bmoSeminorm_lacunaryCos4_one_le`, `MeasureTheory.memBMO_lacunaryCos4_one`.
-/

@[expose] public section

open Filter Finset Metric MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Signed Base-4 Cancellation and Lacunary Definitions -/

section LacunaryDefs

private lemma pow_four_le_pred {x y : ℕ} (h : x < y) : 4 ^ x ≤ 4 ^ (y - 1) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma pow_four_eq_four_mul {y : ℕ} (hy : 0 < y) : 4 ^ y = 4 * 4 ^ (y - 1) := by
  conv_lhs => rw [show y = (y - 1) + 1 by omega, pow_succ']

private lemma base4_one_ne_three (a b c d : ℕ) :
    (4 : ℤ) ^ a ≠ (4 : ℤ) ^ b + (4 : ℤ) ^ c + (4 : ℤ) ^ d := by
  intro h; have hnat : 4 ^ a = 4 ^ b + 4 ^ c + 4 ^ d := by exact_mod_cast h
  by_cases hlt : b < a ∧ c < a ∧ d < a
  · have := pow_four_le_pred hlt.1; have := pow_four_le_pred hlt.2.1
    have := pow_four_le_pred hlt.2.2; have := pow_four_eq_four_mul (by omega : 0 < a)
    have : 0 < 4 ^ (a - 1) := (by positivity); omega
  · push Not at hlt
    have : 0 < 4 ^ b ∧ 0 < 4 ^ c ∧ 0 < 4 ^ d := ⟨by positivity, by positivity, by positivity⟩
    by_cases hb : a ≤ b
    · have := Nat.pow_le_pow_right (by norm_num : 0 < 4) hb; omega
    · by_cases hc : a ≤ c
      · have := Nat.pow_le_pow_right (by norm_num : 0 < 4) hc; omega
      · have := Nat.pow_le_pow_right (by norm_num : 0 < 4) (hlt (by omega) (by omega)); omega

private lemma four_pow_add_lt_of_max_lt {a b c d : ℕ} (h : max a b < max c d) :
    4 ^ a + 4 ^ b < 4 ^ c + 4 ^ d := by
  have := pow_four_le_pred (lt_of_le_of_lt (le_max_left a b) h)
  have := pow_four_le_pred (lt_of_le_of_lt (le_max_right a b) h)
  have := pow_four_eq_four_mul (by omega : 0 < max c d)
  have hge : 4 ^ max c d ≤ 4 ^ c + 4 ^ d := by
    rcases le_total c d with h | h <;> simp [h]
  have : 0 < 4 ^ (max c d - 1) := (by positivity); omega

private lemma base4_two_eq_two {a b c d : ℕ}
    (h : (4 : ℤ) ^ a + (4 : ℤ) ^ b = (4 : ℤ) ^ c + (4 : ℤ) ^ d) :
    ({a, b} : Multiset ℕ) = {c, d} := by
  have hnat : 4 ^ a + 4 ^ b = 4 ^ c + 4 ^ d := by exact_mod_cast h
  have hmax : max a b = max c d := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (four_pow_add_lt_of_max_lt hlt).ne hnat
    · exact (four_pow_add_lt_of_max_lt hgt).ne hnat.symm
  have hinj : ∀ x y : ℕ, 4 ^ x = 4 ^ y → x = y := fun _ _ hxy ↦
    Nat.pow_right_injective (by norm_num) hxy
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rw [max_eq_right hab, max_eq_right hcd] at hmax; subst hmax; rw [hinj a c (by omega)]
  · rw [max_eq_right hab, max_eq_left hdc] at hmax; subst hmax
    rw [hinj a d (by omega), Multiset.pair_comm]
  · rw [max_eq_left hba, max_eq_right hcd] at hmax; subst hmax
    rw [hinj b c (by omega), Multiset.pair_comm]
  · rw [max_eq_left hba, max_eq_left hdc] at hmax; subst hmax; rw [hinj b d (by omega)]

/-- **Uniqueness of four-term signed base-`4` cancellations.** If `σ₁, σ₂, σ₃, σ₄ ∈ {-1, 1}` and
`σ₁ 4^{k₁} + σ₂ 4^{k₂} + σ₃ 4^{k₃} + σ₄ 4^{k₄} = 0`, then the multiset of exponents carrying sign
`+1` equals the multiset of exponents carrying sign `-1`. -/
theorem base4_four_sum_eq_zero_imp {σ₁ σ₂ σ₃ σ₄ : ℤ} {k₁ k₂ k₃ k₄ : ℕ}
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    (hσ₃ : σ₃ = 1 ∨ σ₃ = -1) (hσ₄ : σ₄ = 1 ∨ σ₄ = -1)
    (hsum : σ₁ * (4 : ℤ) ^ k₁ + σ₂ * (4 : ℤ) ^ k₂ +
      σ₃ * (4 : ℤ) ^ k₃ + σ₄ * (4 : ℤ) ^ k₄ = 0) :
    ((({(σ₁, k₁), (σ₂, k₂), (σ₃, k₃), (σ₄, k₄)} : Multiset (ℤ × ℕ)).filter
        (fun p ↦ p.1 = 1)).map Prod.snd) =
    ((({(σ₁, k₁), (σ₂, k₂), (σ₃, k₃), (σ₄, k₄)} : Multiset (ℤ × ℕ)).filter
        (fun p ↦ p.1 = -1)).map Prod.snd) := by
  have h4pos : ∀ n : ℕ, (0 : ℤ) < (4 : ℤ) ^ n := fun n ↦ by positivity
  have hne : (1 : ℤ) ≠ -1 := by decide
  have hne' : (-1 : ℤ) ≠ 1 := by decide
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;>
    rcases hσ₃ with rfl | rfl <;> rcases hσ₄ with rfl | rfl <;>
    simp only [one_mul, neg_mul] at hsum ⊢ <;>
    first
    | linarith [h4pos k₁, h4pos k₂, h4pos k₃, h4pos k₄]
    | exact absurd (by linarith) (base4_one_ne_three k₁ k₂ k₃ k₄)
    | exact absurd (by linarith) (base4_one_ne_three k₂ k₁ k₃ k₄)
    | exact absurd (by linarith) (base4_one_ne_three k₃ k₁ k₂ k₄)
    | exact absurd (by linarith) (base4_one_ne_three k₄ k₁ k₂ k₃)
    | simpa [Multiset.filter_singleton, hne, hne'] using base4_two_eq_two (by linarith)

/-- Weighted base-`4` lacunary cosine sum `∑_{k=1}^N c_k cos(2π 4^k t)`. -/
noncomputable def lacunaryCos4 (c : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, c k * Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t)

/-- Weighted base-`4` lacunary sine sum `∑_{k=1}^N c_k sin(2π 4^k t)`. -/
noncomputable def lacunarySin4 (c : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, c k * Real.sin (2 * Real.pi * (4 : ℝ) ^ k * t)

/-- Weighted base-`2` lacunary cosine sum `∑_{k=1}^N c_k cos(2π 2^k t)`. -/
noncomputable def lacunaryCos2 (c : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * t)

/-- Weighted base-`2` lacunary sine sum `∑_{k=1}^N c_k sin(2π 2^k t)`. -/
noncomputable def lacunarySin2 (c : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, c k * Real.sin (2 * Real.pi * (2 : ℝ) ^ k * t)

theorem lacunaryCos4_def (c : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    lacunaryCos4 c N t = ∑ k ∈ Finset.Icc 1 N, c k * Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t) := rfl

theorem lacunarySin4_def (c : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    lacunarySin4 c N t = ∑ k ∈ Finset.Icc 1 N, c k * Real.sin (2 * Real.pi * (4 : ℝ) ^ k * t) := rfl

theorem lacunaryCos2_def (c : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    lacunaryCos2 c N t = ∑ k ∈ Finset.Icc 1 N, c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * t) := rfl

theorem lacunarySin2_def (c : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    lacunarySin2 c N t = ∑ k ∈ Finset.Icc 1 N, c k * Real.sin (2 * Real.pi * (2 : ℝ) ^ k * t) := rfl

@[simp] theorem lacunaryCos4_zero (c : ℕ → ℝ) (t : ℝ) : lacunaryCos4 c 0 t = 0 := by
  simp [lacunaryCos4_def]

@[simp] theorem lacunarySin4_zero (c : ℕ → ℝ) (t : ℝ) : lacunarySin4 c 0 t = 0 := by
  simp [lacunarySin4_def]

@[simp] theorem lacunaryCos2_zero (c : ℕ → ℝ) (t : ℝ) : lacunaryCos2 c 0 t = 0 := by
  simp [lacunaryCos2_def]

@[simp] theorem lacunarySin2_zero (c : ℕ → ℝ) (t : ℝ) : lacunarySin2 c 0 t = 0 := by
  simp [lacunarySin2_def]

@[fun_prop] theorem continuous_lacunaryCos4 (c : ℕ → ℝ) (N : ℕ) :
    Continuous (lacunaryCos4 c N) := by unfold lacunaryCos4; fun_prop

@[fun_prop] theorem continuous_lacunarySin4 (c : ℕ → ℝ) (N : ℕ) :
    Continuous (lacunarySin4 c N) := by unfold lacunarySin4; fun_prop

@[fun_prop] theorem continuous_lacunaryCos2 (c : ℕ → ℝ) (N : ℕ) :
    Continuous (lacunaryCos2 c N) := by unfold lacunaryCos2; fun_prop

@[fun_prop] theorem continuous_lacunarySin2 (c : ℕ → ℝ) (N : ℕ) :
    Continuous (lacunarySin2 c N) := by unfold lacunarySin2; fun_prop

end LacunaryDefs

/-! ### 2. `L²`, `L⁴`, and `L¹` Lacunary Estimates -/

section LacunaryLp

private lemma cos_mul_cos_eq (a b : ℝ) :
    Real.cos a * Real.cos b = (Real.cos (a - b) + Real.cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma sin_mul_sin_eq (a b : ℝ) :
    Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma integral_sum_cont {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t :=
  intervalIntegral.integral_finsetSum fun i hi ↦ (hf i hi).intervalIntegrable _ _

private lemma periodic_half_lacunary4 {φ : ℝ → ℝ} (hper : Function.Periodic φ (2 * Real.pi))
    (c : ℕ → ℝ) (N : ℕ) :
    Function.Periodic (fun t ↦ ∑ k ∈ Finset.Icc 1 N, c k * φ (2 * Real.pi * (4 : ℝ) ^ k * t))
      (1 / 2) := fun t ↦ Finset.sum_congr rfl fun k hk ↦ by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
  have h4k : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [show 2 * Real.pi * (4 : ℝ) ^ k * (t + 1 / 2) =
      2 * Real.pi * (4 : ℝ) ^ k * t + ((2 * 4 ^ (k - 1) : ℕ) : ℝ) * (2 * Real.pi) by
    push_cast; rw [h4k]; ring, (hper.nat_mul (2 * 4 ^ (k - 1))) _]

private lemma integral_cos_two_pi_int_unit (a : ℝ) (n : ℤ) :
    ∫ t in a..(a + 1), Real.cos (2 * Real.pi * (n : ℝ) * t) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hcomp := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := a) (b := a + 1)
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.2 hn))
    rw [integral_cos, show 2 * Real.pi * (n : ℝ) * (a + 1) =
        2 * Real.pi * (n : ℝ) * a + (n : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, sub_self, smul_zero] at hcomp
    simpa [mul_assoc] using hcomp

private lemma integral_cos_two_pi_int (n : ℤ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * t) =
      if n = 0 then 1 else 0 := by
  simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] using integral_cos_two_pi_int_unit (-1 / 2) n

private lemma integral_sin_two_pi_int (n : ℤ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.sin (2 * Real.pi * (n : ℝ) * t) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hcomp := intervalIntegral.integral_comp_mul_left (f := Real.sin)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.2 hn))
    rw [integral_sin, show 2 * Real.pi * (n : ℝ) * (1 / 2) = (n : ℝ) * Real.pi by ring,
      show 2 * Real.pi * (n : ℝ) * (-1 / 2) = -((n : ℝ) * Real.pi) by ring,
      Real.cos_neg, sub_self, smul_zero] at hcomp
    simpa [mul_assoc] using hcomp

/-- The base-`4` lacunary cosine sum has zero mean on `[-1/2, 1/2]`. -/
theorem integral_lacunaryCos4_eq_zero (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), lacunaryCos4 c N t = 0 := by
  simp only [lacunaryCos4_def]; rw [integral_sum_cont _ fun _ _ ↦ by fun_prop]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h := integral_cos_two_pi_int ((4 : ℤ) ^ k)
  simp only [(by positivity : (4 : ℤ) ^ k ≠ 0), ↓reduceIte] at h; push_cast at h
  rw [intervalIntegral.integral_const_mul, h, mul_zero]

/-- The base-`4` lacunary sine sum has zero mean on `[-1/2, 1/2]`. -/
theorem integral_lacunarySin4_eq_zero (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), lacunarySin4 c N t = 0 := by
  simp only [lacunarySin4_def]; rw [integral_sum_cont _ fun _ _ ↦ by fun_prop]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h := integral_sin_two_pi_int ((4 : ℤ) ^ k); push_cast at h
  rw [intervalIntegral.integral_const_mul, h, mul_zero]

private lemma integral_trig_sq_general {s : Finset ℕ} {f : ℕ → ℕ} {φ : ℝ → ℝ} (σ a : ℝ)
    (hφ_cont : Continuous φ)
    (hφ_mul : ∀ x y, φ x * φ y = (Real.cos (x - y) + σ * Real.cos (x + y)) / 2)
    (hf_pos : ∀ k ∈ s, 0 < f k) (hf_inj : Set.InjOn f s) (c : ℕ → ℝ) :
    ∫ t in a..(a + 1), (∑ k ∈ s, c k * φ (2 * Real.pi * (f k : ℝ) * t)) ^ 2 =
      (1 / 2) * ∑ k ∈ s, (c k) ^ 2 := by
  have hpair : ∀ k ∈ s, ∀ j ∈ s,
      ∫ t in a..(a + 1), φ (2 * Real.pi * (f k : ℝ) * t) * φ (2 * Real.pi * (f j : ℝ) * t) =
        if k = j then 1 / 2 else 0 := fun k hk j hj ↦ by
    have hsub : ((f k : ℤ) - (f j : ℤ) = 0) ↔ k = j :=
      ⟨fun h ↦ hf_inj hk hj (by omega), fun h ↦ by subst h; simp⟩
    have hadd : (f k : ℤ) + (f j : ℤ) ≠ 0 := by have := hf_pos k hk; have := hf_pos j hj; omega
    have hfj : f j ≠ 0 := (hf_pos j hj).ne'
    rw [show (fun t : ℝ ↦ φ (2 * Real.pi * (f k : ℝ) * t) * φ (2 * Real.pi * (f j : ℝ) * t)) =
          fun t ↦ (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (((f k : ℤ) - (f j : ℤ) : ℤ) : ℝ) * t) +
            σ * Real.cos (2 * Real.pi * (((f k : ℤ) + (f j : ℤ) : ℤ) : ℝ) * t)) by
        ext t; rw [hφ_mul]; push_cast; ring_nf,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_cos_two_pi_int_unit, integral_cos_two_pi_int_unit]
    by_cases hkj : k = j <;> simp [hadd, hsub, hkj, hfj]
  rw [show (fun t : ℝ ↦ (∑ k ∈ s, c k * φ (2 * Real.pi * (f k : ℝ) * t)) ^ 2) =
        fun t ↦ ∑ k ∈ s, ∑ j ∈ s, (c k * c j) *
          (φ (2 * Real.pi * (f k : ℝ) * t) * φ (2 * Real.pi * (f j : ℝ) * t)) by
      ext t; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_sum_cont _ fun _ _ ↦ by fun_prop, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_sum_cont _ fun _ _ ↦ by fun_prop,
    Finset.sum_congr rfl fun j hj ↦ by rw [intervalIntegral.integral_const_mul, hpair k hk j hj],
    Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ absurd hk h)]
  simp [sq]; ring

private lemma integral_lacunary_pow_sq {b : ℕ} (hb : 2 ≤ b) {φ : ℝ → ℝ} (σ a d : ℝ)
    (had : d = a + 1) (hφ_cont : Continuous φ)
    (hφ_mul : ∀ x y, φ x * φ y = (Real.cos (x - y) + σ * Real.cos (x + y)) / 2)
    (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in a..d, (∑ k ∈ Finset.Icc 1 N, c k * φ (2 * Real.pi * ((b : ℝ) ^ k) * t)) ^ 2 =
      (1 / 2) * ∑ k ∈ Finset.Icc 1 N, (c k) ^ 2 := by
  subst had
  simpa only [Nat.cast_pow] using integral_trig_sq_general σ a hφ_cont hφ_mul
    (s := Finset.Icc 1 N) (f := fun k ↦ b ^ k) (fun _ _ ↦ pow_pos (by omega) _)
    (fun _ _ _ _ h ↦ Nat.pow_right_injective hb h) c

/-- Exact `L²` identity for weighted base-`4` lacunary cosine sums on `[-1/2, 1/2]`. -/
theorem integral_lacunaryCos4_sq (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), (lacunaryCos4 c N t) ^ 2 =
      (1 / 2) * ∑ k ∈ Finset.Icc 1 N, (c k) ^ 2 :=
  integral_lacunary_pow_sq (b := 4) (by norm_num) 1 (-1 / 2) (1 / 2) (by norm_num)
    Real.continuous_cos (fun x y ↦ by simpa using cos_mul_cos_eq x y) c N

/-- Exact `L²` identity for weighted base-`4` lacunary sine sums on `[-1/2, 1/2]`. -/
theorem integral_lacunarySin4_sq (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), (lacunarySin4 c N t) ^ 2 =
      (1 / 2) * ∑ k ∈ Finset.Icc 1 N, (c k) ^ 2 :=
  integral_lacunary_pow_sq (b := 4) (by norm_num) (-1) (-1 / 2) (1 / 2) (by norm_num)
    Real.continuous_sin (fun x y ↦ by rw [sin_mul_sin_eq]; ring) c N

/-- Exact `L²` identity for weighted base-`2` lacunary cosine sums on `[0, 1]`. -/
theorem integral_lacunaryCos2_sq (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (0 : ℝ)..1, (lacunaryCos2 c N t) ^ 2 = (1 / 2) * ∑ k ∈ Finset.Icc 1 N, (c k) ^ 2 :=
  integral_lacunary_pow_sq (b := 2) (by norm_num) 1 0 1 (by norm_num)
    Real.continuous_cos (fun x y ↦ by simpa using cos_mul_cos_eq x y) c N

/-- Exact `L²` identity for weighted base-`2` lacunary sine sums on `[0, 1]`. -/
theorem integral_lacunarySin2_sq (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (0 : ℝ)..1, (lacunarySin2 c N t) ^ 2 = (1 / 2) * ∑ k ∈ Finset.Icc 1 N, (c k) ^ 2 :=
  integral_lacunary_pow_sq (b := 2) (by norm_num) (-1) 0 1 (by norm_num)
    Real.continuous_sin (fun x y ↦ by rw [sin_mul_sin_eq]; ring) c N

private lemma trig_mul_four_eq {φ : ℝ → ℝ} {σ : ℝ}
    (hφ : ∀ x y, φ x * φ y = (Real.cos (x - y) + σ * Real.cos (x + y)) / 2) (a b c d : ℝ) :
    φ a * φ b * φ c * φ d = (1 / 8 : ℝ) *
      (σ ^ 2 * Real.cos (a + b + c + d) + σ ^ 2 * Real.cos (a + b - c - d) +
       σ * Real.cos (a + b + c - d) + σ * Real.cos (a + b - c + d) +
       σ * Real.cos (a - b + c + d) + σ * Real.cos (a - b - c - d) +
       Real.cos (a - b + c - d) + Real.cos (a - b - c + d)) := by
  have h1 := cos_mul_cos_eq (a - b) (c - d); have h2 := cos_mul_cos_eq (a - b) (c + d)
  have h3 := cos_mul_cos_eq (a + b) (c - d); have h4 := cos_mul_cos_eq (a + b) (c + d)
  rw [show φ a * φ b * φ c * φ d = (φ a * φ b) * (φ c * φ d) by ring, hφ a b, hφ c d]
  ring_nf at h1 h2 h3 h4 ⊢
  linear_combination (1 / 4 : ℝ) * h1 + (σ / 4) * h2 + (σ / 4) * h3 + (σ ^ 2 / 4) * h4

private lemma integral_trig4_four_prod {φ : ℝ → ℝ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hφ : ∀ x y, φ x * φ y = (Real.cos (x - y) + σ * Real.cos (x + y)) / 2) (k₁ k₂ k₃ k₄ : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      φ (2 * Real.pi * (4 : ℝ) ^ k₁ * t) * φ (2 * Real.pi * (4 : ℝ) ^ k₂ * t) *
      φ (2 * Real.pi * (4 : ℝ) ^ k₃ * t) * φ (2 * Real.pi * (4 : ℝ) ^ k₄ * t) =
    (1 / 8 : ℝ) *
      ((if (4 : ℤ) ^ k₁ + (4 : ℤ) ^ k₂ = (4 : ℤ) ^ k₃ + (4 : ℤ) ^ k₄ then 1 else 0) +
       (if (4 : ℤ) ^ k₁ + (4 : ℤ) ^ k₃ = (4 : ℤ) ^ k₂ + (4 : ℤ) ^ k₄ then 1 else 0) +
       (if (4 : ℤ) ^ k₁ + (4 : ℤ) ^ k₄ = (4 : ℤ) ^ k₂ + (4 : ℤ) ^ k₃ then 1 else 0)) := by
  have hint_c (α : ℝ) (n : ℤ) :
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), α * Real.cos (2 * Real.pi * (n : ℝ) * t) =
        α * (if n = 0 then 1 else 0) := by
    rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_int]
  set p1 : ℤ := (4 : ℤ) ^ k₁; set p2 : ℤ := (4 : ℤ) ^ k₂
  set p3 : ℤ := (4 : ℤ) ^ k₃; set p4 : ℤ := (4 : ℤ) ^ k₄
  have h1 : p1 + p2 + p3 + p4 ≠ 0 := by positivity
  have h2 : p1 + p2 + p3 - p4 ≠ 0 := fun h ↦ base4_one_ne_three k₄ k₁ k₂ k₃ (by linarith)
  have h3 : p1 + p2 - p3 + p4 ≠ 0 := fun h ↦ base4_one_ne_three k₃ k₁ k₂ k₄ (by linarith)
  have h4 : p1 - p2 + p3 + p4 ≠ 0 := fun h ↦ base4_one_ne_three k₂ k₁ k₃ k₄ (by linarith)
  have h5 : p1 - p2 - p3 - p4 ≠ 0 := fun h ↦ base4_one_ne_three k₁ k₂ k₃ k₄ (by linarith)
  rw [show (fun t : ℝ ↦ φ (2 * Real.pi * (4 : ℝ) ^ k₁ * t) * φ (2 * Real.pi * (4 : ℝ) ^ k₂ * t) *
        φ (2 * Real.pi * (4 : ℝ) ^ k₃ * t) * φ (2 * Real.pi * (4 : ℝ) ^ k₄ * t)) =
      fun t ↦ (1 / 8 : ℝ) *
        (Real.cos (2 * Real.pi * ((p1 + p2 + p3 + p4 : ℤ) : ℝ) * t) +
         Real.cos (2 * Real.pi * ((p1 + p2 - p3 - p4 : ℤ) : ℝ) * t) +
         σ * Real.cos (2 * Real.pi * ((p1 + p2 + p3 - p4 : ℤ) : ℝ) * t) +
         σ * Real.cos (2 * Real.pi * ((p1 + p2 - p3 + p4 : ℤ) : ℝ) * t) +
         σ * Real.cos (2 * Real.pi * ((p1 - p2 + p3 + p4 : ℤ) : ℝ) * t) +
         σ * Real.cos (2 * Real.pi * ((p1 - p2 - p3 - p4 : ℤ) : ℝ) * t) +
         Real.cos (2 * Real.pi * ((p1 - p2 + p3 - p4 : ℤ) : ℝ) * t) +
         Real.cos (2 * Real.pi * ((p1 - p2 - p3 + p4 : ℤ) : ℝ) * t)) by
      ext t; rw [trig_mul_four_eq hφ, hσ]; dsimp [p1, p2, p3, p4]; push_cast; congr 1; ring_nf,
    intervalIntegral.integral_const_mul]
  repeat rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [integral_cos_two_pi_int, integral_cos_two_pi_int, hint_c, hint_c, hint_c, hint_c,
    integral_cos_two_pi_int, integral_cos_two_pi_int]
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, mul_zero, zero_add, add_zero,
    show (p1 + p2 - p3 - p4 = 0) ↔ p1 + p2 = p3 + p4 by omega,
    show (p1 - p2 + p3 - p4 = 0) ↔ p1 + p3 = p2 + p4 by omega,
    show (p1 - p2 - p3 + p4 = 0) ↔ p1 + p4 = p2 + p3 by omega]

private lemma sum_ite_pair {s : Finset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (v : ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, (if x = a ∧ y = b then v else 0) = v := by
  rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp [ha]),
    Finset.sum_eq_single b (fun _ _ h ↦ by simp [h]) (by simp [hb])]; simp

private lemma sum_base4_pair_le (c : ℕ → ℝ) (s : Finset ℕ) :
    ∑ k₁ ∈ s, ∑ k₂ ∈ s, ∑ k₃ ∈ s, ∑ k₄ ∈ s,
      (if (4 : ℤ) ^ k₁ + (4 : ℤ) ^ k₂ = (4 : ℤ) ^ k₃ + (4 : ℤ) ^ k₄
        then c k₁ * c k₂ * c k₃ * c k₄ else 0) ≤
      2 * (∑ k ∈ s, (c k) ^ 2) ^ 2 := by
  have hinner : ∀ k₁ ∈ s, ∀ k₂ ∈ s,
      ∑ k₃ ∈ s, ∑ k₄ ∈ s,
        (if (4 : ℤ) ^ k₁ + (4 : ℤ) ^ k₂ = (4 : ℤ) ^ k₃ + (4 : ℤ) ^ k₄
          then c k₁ * c k₂ * c k₃ * c k₄ else 0) ≤ 2 * ((c k₁) ^ 2 * (c k₂) ^ 2) :=
    fun k₁ hk₁ k₂ hk₂ ↦ calc
      ∑ k₃ ∈ s, ∑ k₄ ∈ s, _
          ≤ ∑ k₃ ∈ s, ∑ k₄ ∈ s,
              ((if k₃ = k₁ ∧ k₄ = k₂ then (c k₁) ^ 2 * (c k₂) ^ 2 else 0) +
               (if k₃ = k₂ ∧ k₄ = k₁ then (c k₁) ^ 2 * (c k₂) ^ 2 else 0)) := by
            refine Finset.sum_le_sum fun k₃ _ ↦ Finset.sum_le_sum fun k₄ _ ↦ ?_
            split_ifs with h h1 h2 h2
            · rw [h1.1, h1.2]; nlinarith [sq_nonneg (c k₁ * c k₂)]
            · rw [h1.1, h1.2]; ring_nf; linarith
            · rw [h2.1, h2.2]; ring_nf; linarith
            · exfalso; have hm := base4_two_eq_two h
              rcases Multiset.mem_cons.1 (by rw [hm]; simp : k₃ ∈ ({k₁, k₂} : Multiset ℕ))
                with rfl | hmem2
              · exact h1 ⟨rfl, (Multiset.singleton_inj.1 (by
                  simpa [Multiset.erase_cons_head] using congrArg (Multiset.erase · k₃) hm)).symm⟩
              · have hk3 : k₃ = k₂ := Multiset.mem_singleton.1 hmem2; subst hk3
                have := congrArg (Multiset.erase · k₃) hm; rw [Multiset.pair_comm k₁ k₃] at this
                exact h2 ⟨rfl, (Multiset.singleton_inj.1
                  (by simpa [Multiset.erase_cons_head] using this)).symm⟩
            all_goals positivity
      _ = 2 * ((c k₁) ^ 2 * (c k₂) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, sum_ite_pair hk₁ hk₂, sum_ite_pair hk₂ hk₁]; ring
  calc ∑ k₁ ∈ s, ∑ k₂ ∈ s, ∑ k₃ ∈ s, ∑ k₄ ∈ s, _
      ≤ ∑ k₁ ∈ s, ∑ k₂ ∈ s, 2 * ((c k₁) ^ 2 * (c k₂) ^ 2) :=
        Finset.sum_le_sum fun k₁ hk₁ ↦ Finset.sum_le_sum fun k₂ hk₂ ↦ hinner k₁ hk₁ k₂ hk₂
    _ = 2 * (∑ k ∈ s, (c k) ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]

private lemma integral_lacunary4_pow_four_le_aux (c : ℕ → ℝ) (N : ℕ) {φ : ℝ → ℝ} {σ : ℝ}
    (hφ_cont : Continuous φ) (hσ : σ ^ 2 = 1)
    (hφ_mul : ∀ x y, φ x * φ y = (Real.cos (x - y) + σ * Real.cos (x + y)) / 2) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      (∑ k ∈ Finset.Icc 1 N, c k * φ (2 * Real.pi * (4 : ℝ) ^ k * t)) ^ 4 ≤
      (3 / 4) * (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) ^ 2 := by
  set s := Finset.Icc 1 N; set g : ℕ → ℝ → ℝ := fun k t ↦ φ (2 * Real.pi * (4 : ℝ) ^ k * t)
  have hint_eq : ∫ t in (-1 / 2 : ℝ)..(1 / 2), (∑ k ∈ s, c k * g k t) ^ 4 =
      ∑ k₁ ∈ s, ∑ k₂ ∈ s, ∑ k₃ ∈ s, ∑ k₄ ∈ s, (c k₁ * c k₂ * c k₃ * c k₄) *
        ∫ t in (-1 / 2 : ℝ)..(1 / 2), g k₁ t * g k₂ t * g k₃ t * g k₄ t := by
    rw [show (fun t : ℝ ↦ (∑ k ∈ s, c k * g k t) ^ 4) = fun t ↦
        ∑ k₁ ∈ s, ∑ k₂ ∈ s, ∑ k₃ ∈ s, ∑ k₄ ∈ s,
          (c k₁ * c k₂ * c k₃ * c k₄) * (g k₁ t * g k₂ t * g k₃ t * g k₄ t) by
      ext t; rw [show (∑ k ∈ s, c k * g k t) ^ 4 =
        ((∑ k ∈ s, c k * g k t) * (∑ k ∈ s, c k * g k t)) *
        ((∑ k ∈ s, c k * g k t) * (∑ k ∈ s, c k * g k t)) by ring]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    iterate 4
      rw [integral_sum_cont _ fun _ _ ↦ by fun_prop]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    exact intervalIntegral.integral_const_mul _ _
  rw [hint_eq]
  set P := fun k₁ k₂ k₃ k₄ ↦
    if (4 : ℤ) ^ k₁ + (4 : ℤ) ^ k₂ = (4 : ℤ) ^ k₃ + (4 : ℤ) ^ k₄
      then c k₁ * c k₂ * c k₃ * c k₄ else 0
  have hterm (k₁ k₂ k₃ k₄ : ℕ) : (c k₁ * c k₂ * c k₃ * c k₄) *
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), g k₁ t * g k₂ t * g k₃ t * g k₄ t) =
      (1 / 8 : ℝ) * (P k₁ k₂ k₃ k₄ + P k₁ k₃ k₂ k₄ + P k₁ k₄ k₂ k₃) := by
    rw [integral_trig4_four_prod hσ hφ_mul]; dsimp [P]; split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hS2 : ∑ k₁ ∈ s, ∑ k₂ ∈ s, ∑ k₃ ∈ s, ∑ k₄ ∈ s, P k₁ k₃ k₂ k₄ =
      ∑ k₁ ∈ s, ∑ k₂ ∈ s, ∑ k₃ ∈ s, ∑ k₄ ∈ s, P k₁ k₂ k₃ k₄ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hS3 : ∑ k₁ ∈ s, ∑ k₂ ∈ s, ∑ k₃ ∈ s, ∑ k₄ ∈ s, P k₁ k₄ k₂ k₃ =
      ∑ k₁ ∈ s, ∑ k₂ ∈ s, ∑ k₃ ∈ s, ∑ k₄ ∈ s, P k₁ k₂ k₃ k₄ :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      Finset.sum_comm
  rw [hS2, hS3]; linarith [sum_base4_pair_le c s]

/-- `L⁴` upper bound for weighted base-`4` lacunary cosine sums on `[-1/2, 1/2]`. -/
theorem integral_lacunaryCos4_pow_four_le (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), (lacunaryCos4 c N t) ^ 4 ≤
      (3 / 4) * (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) ^ 2 :=
  integral_lacunary4_pow_four_le_aux c N Real.continuous_cos (by norm_num : (1 : ℝ) ^ 2 = 1)
    (fun x y ↦ by simpa using cos_mul_cos_eq x y)

/-- `L⁴` upper bound for weighted base-`4` lacunary sine sums on `[-1/2, 1/2]`. -/
theorem integral_lacunarySin4_pow_four_le (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), (lacunarySin4 c N t) ^ 4 ≤
      (3 / 4) * (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) ^ 2 :=
  integral_lacunary4_pow_four_le_aux c N Real.continuous_sin (by norm_num : (-1 : ℝ) ^ 2 = 1)
    (fun x y ↦ by rw [sin_mul_sin_eq]; ring)

private lemma cauchy_schwarz_interval {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : Continuous u) (hv : Continuous v) :
    (∫ t in a..b, u t * v t) ^ 2 ≤ (∫ t in a..b, (u t) ^ 2) * (∫ t in a..b, (v t) ^ 2) := by
  have hquad (s : ℝ) : 0 ≤ s ^ 2 * (∫ t in a..b, (u t) ^ 2) -
      2 * s * (∫ t in a..b, u t * v t) + (∫ t in a..b, (v t) ^ 2) := by
    have hnn : 0 ≤ ∫ t in a..b, (s * u t - v t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rwa [show (fun t ↦ (s * u t - v t) ^ 2) =
        fun t ↦ s ^ 2 * (u t) ^ 2 - 2 * s * (u t * v t) + (v t) ^ 2 by ext t; ring,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  set A := ∫ t in a..b, (u t) ^ 2; set B := ∫ t in a..b, u t * v t; set C := ∫ t in a..b, (v t) ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB; have h1 := hquad ((C + 1) / (2 * B))
      have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB]
      rw [← hA0] at h1; linarith
    rw [hB0, ← hA0]; norm_num
  · have h1 := hquad (B / A)
    rw [show (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A by
      field_simp [hA_pos.ne']; ring] at h1
    linarith [(div_nonneg_iff.1 h1).resolve_right (fun h ↦ not_lt.2 h.2 hA_pos) |>.1]

private lemma holder_l2_l1_l4_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) :
    (∫ t in a..b, (f t) ^ 2) ^ 3 ≤ (∫ t in a..b, |f t|) ^ 2 * (∫ t in a..b, (f t) ^ 4) := by
  have h1 := cauchy_schwarz_interval hab (u := fun t ↦ Real.sqrt |f t|)
    (v := fun t ↦ Real.sqrt |f t| * |f t|) (by fun_prop) (by fun_prop)
  simp_rw [show ∀ t, Real.sqrt |f t| * (Real.sqrt |f t| * |f t|) = (f t) ^ 2 from fun t ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs],
    Real.sq_sqrt (abs_nonneg _), mul_pow, Real.sq_sqrt (abs_nonneg _),
    show ∀ t, |f t| * |f t| ^ 2 = |f t| ^ 3 from fun _ ↦ by ring] at h1
  have h2 := cauchy_schwarz_interval hab (u := fun t ↦ |f t|) (v := fun t ↦ (f t) ^ 2)
    (by fun_prop) (by fun_prop)
  simp_rw [show ∀ t, |f t| * (f t) ^ 2 = |f t| ^ 3 from fun t ↦ by rw [← sq_abs (f t)]; ring,
    sq_abs, show ∀ t, ((f t) ^ 2) ^ 2 = (f t) ^ 4 from fun _ ↦ by ring] at h2
  set I1 := ∫ t in a..b, |f t|; set I2 := ∫ t in a..b, (f t) ^ 2
  set I3 := ∫ t in a..b, |f t| ^ 3; set I4 := ∫ t in a..b, (f t) ^ 4
  have hI2 : 0 ≤ I2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hI2 with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity)
  · have h3 : (I2 ^ 2) ^ 2 ≤ (I1 * I3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg I1)]

private lemma l1_lower_from_l2_l4 {f : ℝ → ℝ} {a b S K D : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hS : 0 ≤ S) (hK : 0 < K) (hD : Real.sqrt (8 * K) = D)
    (h2 : ∫ t in a..b, (f t) ^ 2 = (1 / 2) * S) (h4 : ∫ t in a..b, (f t) ^ 4 ≤ K * S ^ 2) :
    Real.sqrt S / D ≤ ∫ t in a..b, |f t| := by
  subst hD
  have hI1 : 0 ≤ ∫ t in a..b, |f t| := intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hS with rfl | hS_pos
  · simp [hI1]
  · have hstep : ((1 / 2) * S) ^ 3 ≤ (∫ t in a..b, |f t|) ^ 2 * (K * S ^ 2) :=
      (h2 ▸ holder_l2_l1_l4_interval hab hf).trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
    have hdiv : S / (8 * K) ≤ (∫ t in a..b, |f t|) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hS_pos]
    simpa [Real.sqrt_div hS, Real.sqrt_sq hI1] using Real.sqrt_le_sqrt hdiv

/-- **`L¹` lower bound for weighted base-`4` lacunary cosine sums.** -/
theorem integral_abs_lacunaryCos4_ge (c : ℕ → ℝ) (N : ℕ) :
    Real.sqrt (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) / Real.sqrt 6 ≤
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), |lacunaryCos4 c N t| :=
  l1_lower_from_l2_l4 (by norm_num) (continuous_lacunaryCos4 c N)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    (integral_lacunaryCos4_sq c N) (integral_lacunaryCos4_pow_four_le c N)

/-- **`L¹` lower bound for weighted base-`4` lacunary sine sums.** -/
theorem integral_abs_lacunarySin4_ge (c : ℕ → ℝ) (N : ℕ) :
    Real.sqrt (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) / Real.sqrt 6 ≤
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), |lacunarySin4 c N t| :=
  l1_lower_from_l2_l4 (by norm_num) (continuous_lacunarySin4 c N)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    (integral_lacunarySin4_sq c N) (integral_lacunarySin4_pow_four_le c N)

private lemma sum_Icc_split_even_odd (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k =
      (∑ j ∈ Finset.Icc 1 (N / 2), f (2 * j)) +
      (∑ j ∈ Finset.Icc 1 ((N + 1) / 2), f (2 * j - 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih]
    rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show (n + 1) / 2 = m by omega, show n / 2 = m - 1 by omega,
        show (n + 1 + 1) / 2 = m by omega,
        show ∑ j ∈ Finset.Icc 1 m, f (2 * j) =
            (∑ j ∈ Finset.Icc 1 (m - 1), f (2 * j)) + f (2 * m) by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1), show m - 1 + 1 = m by omega],
        show 2 * m = n + 1 by omega]; ring
    · rw [show (n + 1) / 2 = m by omega, show n / 2 = m by omega,
        show (n + 1 + 1) / 2 = m + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        show 2 * (m + 1) - 1 = n + 1 by omega]; ring

private lemma integral_half_arg_eq_of_periodic_half {g : ℝ → ℝ}
    (hg : Function.Periodic g (1 / 2)) (hcont : Continuous g) :
    ∫ t in (0 : ℝ)..1, g (t / 2) = ∫ t in (-1 / 2 : ℝ)..(1 / 2), g t := by
  have hcomp := intervalIntegral.integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := (1 : ℝ))
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [show (fun t : ℝ ↦ g (t / 2)) = fun t ↦ g ((1 / 2 : ℝ) * t) by ext t; ring_nf, hcomp]; norm_num
  have hshift := hg.intervalIntegral_add_eq (0 : ℝ) (1 / 2 : ℝ); norm_num at hshift
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2 : ℝ) 1)).symm
  have hshift1 := (by simpa using hg.nat_mul 2 : Function.Periodic g 1).intervalIntegral_add_eq
    (0 : ℝ) (-1 / 2 : ℝ)
  norm_num at hshift1; rw [show -(1 / 2 : ℝ) = -1 / 2 by ring] at hshift1; linarith

private lemma integral_lacunary2_pow_four_le_aux (c : ℕ → ℝ) (N : ℕ)
    {T E G : ℝ → ℝ} (hE_cont : Continuous E) (hG_cont : Continuous G)
    (hE_per : Function.Periodic E (1 / 2)) (hG_per : Function.Periodic G (1 / 2))
    (hsplit : ∀ t, T t = E t + G (t / 2))
    (hE_le : ∫ t in (-1 / 2 : ℝ)..(1 / 2), (E t) ^ 4 ≤
      (3 / 4) * (∑ j ∈ Finset.Icc 1 (N / 2), (c (2 * j)) ^ 2) ^ 2)
    (hG_le : ∫ t in (-1 / 2 : ℝ)..(1 / 2), (G t) ^ 4 ≤
      (3 / 4) * (∑ j ∈ Finset.Icc 1 ((N + 1) / 2), (c (2 * j - 1)) ^ 2) ^ 2) :
    ∫ t in (0 : ℝ)..1, (T t) ^ 4 ≤ 6 * (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) ^ 2 := by
  have h1 : ∫ t in (0 : ℝ)..1, (T t) ^ 4 ≤
      8 * ((∫ t in (0 : ℝ)..1, (E t) ^ 4) + ∫ t in (0 : ℝ)..1, (G (t / 2)) ^ 4) := by
    rw [show (fun t ↦ (T t) ^ 4) = fun t ↦ (E t + G (t / 2)) ^ 4 by ext t; rw [hsplit]]
    refine (intervalIntegral.integral_mono_on (g := fun t ↦ 8 * ((E t) ^ 4 + (G (t / 2)) ^ 4))
      zero_le_one ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ ↦ by
        have : 0 ≤ (E t - G (t / 2)) ^ 2 *
          (2 * (E t) ^ 2 + 2 * (G (t / 2)) ^ 2 + 5 * (E t + G (t / 2)) ^ 2) := by positivity
        linarith).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hE_eq : ∫ t in (0 : ℝ)..1, (E t) ^ 4 = ∫ t in (-1 / 2 : ℝ)..(1 / 2), (E t) ^ 4 := by
    have h := ((by simpa using hE_per.nat_mul 2 : Function.Periodic E 1).comp (· ^ 4))
      |>.intervalIntegral_add_eq (0 : ℝ) (-1 / 2 : ℝ)
    norm_num at h; rwa [show -(1 / 2 : ℝ) = -1 / 2 by ring] at h
  rw [hE_eq, integral_half_arg_eq_of_periodic_half (g := fun t ↦ (G t) ^ 4)
    (fun t ↦ by dsimp; rw [hG_per t]) (by fun_prop)] at h1
  have hSE : 0 ≤ ∑ j ∈ Finset.Icc 1 (N / 2), (c (2 * j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSO : 0 ≤ ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), (c (2 * j - 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_Icc_split_even_odd (fun k ↦ (c k) ^ 2) N]; nlinarith

private lemma lacunary2_split_trig (φ : ℝ → ℝ) (c : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.Icc 1 N, c k * φ (2 * Real.pi * (2 : ℝ) ^ k * t) =
      (∑ j ∈ Finset.Icc 1 (N / 2), c (2 * j) * φ (2 * Real.pi * (4 : ℝ) ^ j * t)) +
      (∑ j ∈ Finset.Icc 1 ((N + 1) / 2),
        c (2 * j - 1) * φ (2 * Real.pi * (4 : ℝ) ^ j * (t / 2))) := by
  rw [sum_Icc_split_even_odd]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j by rw [pow_mul]; norm_num]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have h2 : (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
    have h3 : (2 : ℝ) ^ (2 * j) = 2 * (2 : ℝ) ^ (2 * j - 1) := by
      conv_lhs => rw [show 2 * j = (2 * j - 1) + 1 by omega, pow_succ']
    rw [show 2 * Real.pi * (2 : ℝ) ^ (2 * j - 1) * t = 2 * Real.pi * (4 : ℝ) ^ j * (t / 2) by
      rw [← h2, h3]; ring]

/-- `L⁴` upper bound for weighted base-`2` lacunary cosine sums on `[0, 1]`. -/
theorem integral_lacunaryCos2_pow_four_le (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (0 : ℝ)..1, (lacunaryCos2 c N t) ^ 4 ≤ 6 * (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) ^ 2 :=
  integral_lacunary2_pow_four_le_aux c N (continuous_lacunaryCos4 _ _) (continuous_lacunaryCos4 _ _)
    (periodic_half_lacunary4 Real.cos_periodic _ _) (periodic_half_lacunary4 Real.cos_periodic _ _)
    (lacunary2_split_trig Real.cos c N)
    (integral_lacunaryCos4_pow_four_le _ _) (integral_lacunaryCos4_pow_four_le _ _)

/-- `L⁴` upper bound for weighted base-`2` lacunary sine sums on `[0, 1]`. -/
theorem integral_lacunarySin2_pow_four_le (c : ℕ → ℝ) (N : ℕ) :
    ∫ t in (0 : ℝ)..1, (lacunarySin2 c N t) ^ 4 ≤ 6 * (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) ^ 2 :=
  integral_lacunary2_pow_four_le_aux c N (continuous_lacunarySin4 _ _) (continuous_lacunarySin4 _ _)
    (periodic_half_lacunary4 Real.sin_periodic _ _) (periodic_half_lacunary4 Real.sin_periodic _ _)
    (lacunary2_split_trig Real.sin c N)
    (integral_lacunarySin4_pow_four_le _ _) (integral_lacunarySin4_pow_four_le _ _)

private lemma sqrt_eight_mul_six : Real.sqrt (8 * 6) = 4 * Real.sqrt 3 := by
  rw [show (8 * 6 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- **`L¹` lower bound for weighted base-`2` lacunary sine sums on `[0, 1]`.** -/
theorem integral_abs_lacunarySin2_ge (c : ℕ → ℝ) (N : ℕ) :
    Real.sqrt (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) / (4 * Real.sqrt 3) ≤
      ∫ t in (0 : ℝ)..1, |lacunarySin2 c N t| :=
  l1_lower_from_l2_l4 zero_le_one (continuous_lacunarySin2 c N)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num : (0 : ℝ) < 6) sqrt_eight_mul_six
    (integral_lacunarySin2_sq c N) (integral_lacunarySin2_pow_four_le c N)

/-- **`L¹` lower bound for weighted base-`2` lacunary cosine sums on `[0, 1]`.** -/
theorem integral_abs_lacunaryCos2_ge (c : ℕ → ℝ) (N : ℕ) :
    Real.sqrt (∑ k ∈ Finset.Icc 1 N, (c k) ^ 2) / (4 * Real.sqrt 3) ≤
      ∫ t in (0 : ℝ)..1, |lacunaryCos2 c N t| :=
  l1_lower_from_l2_l4 zero_le_one (continuous_lacunaryCos2 c N)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num : (0 : ℝ) < 6) sqrt_eight_mul_six
    (integral_lacunaryCos2_sq c N) (integral_lacunaryCos2_pow_four_le c N)

end LacunaryLp

/-! ### 3. Lacunary BMO Upper Bound -/

section LacunaryBMO

private lemma inv_len_mul_integral_abs_le_sqrt {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : Continuous g) :
    (b - a)⁻¹ * ∫ t in a..b, |g t| ≤ Real.sqrt ((b - a)⁻¹ * ∫ t in a..b, (g t) ^ 2) := by
  have hlen : 0 < b - a := sub_pos.2 hab
  have hcs := cauchy_schwarz_interval hab.le (u := fun t ↦ |g t|) (v := fun _ ↦ 1)
    (by fun_prop) continuous_const
  simp only [mul_one, sq_abs, one_pow, intervalIntegral.integral_const, smul_eq_mul] at hcs
  have hnn : 0 ≤ (b - a)⁻¹ * ∫ t in a..b, |g t| := mul_nonneg (inv_nonneg.2 hlen.le)
    (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _)
  have hsq : ((b - a)⁻¹ * ∫ t in a..b, |g t|) ^ 2 ≤ (b - a)⁻¹ * ∫ t in a..b, (g t) ^ 2 := by
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul,
      div_le_div_iff₀ (sq_pos_of_pos hlen) hlen]; nlinarith
  simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

private lemma abs_integral_cos_mul_le (a b : ℝ) {ω c : ℝ} (hc : 0 < c) (hω : c ≤ ω) :
    |∫ t in a..b, Real.cos (ω * t)| ≤ 2 / c := by
  have hω0 : 0 < ω := hc.trans_le hω
  have h := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := a) (b := b) hω0.ne'
  rw [integral_cos] at h; rw [h, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hω0]
  have hsin : |Real.sin (ω * b) - Real.sin (ω * a)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (ω * b), Real.abs_sin_le_one (ω * a)])
  calc ω⁻¹ * |Real.sin (ω * b) - Real.sin (ω * a)| ≤ ω⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left hsin (inv_nonneg.2 hω0.le)
    _ = 2 / ω := by ring
    _ ≤ 2 / c := div_le_div_of_nonneg_left zero_le_two hc hω

private lemma abs_integral_cos4_mul_cos4_le (a b : ℝ) {k j : ℕ} (hkj : k < j) :
    |∫ t in a..b, Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t) *
      Real.cos (2 * Real.pi * (4 : ℝ) ^ j * t)| ≤ (4 / (3 * Real.pi)) * (1 / 4 : ℝ) ^ j := by
  have h4k : (4 : ℝ) ^ k ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ j := by
    have h1 : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (4 : ℝ) ^ j = 4 * (4 : ℝ) ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    linarith
  set c : ℝ := 2 * Real.pi * ((3 / 4 : ℝ) * (4 : ℝ) ^ j)
  have hc : 0 < c := by positivity
  rw [show (fun t : ℝ ↦ Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t) *
        Real.cos (2 * Real.pi * (4 : ℝ) ^ j * t)) = fun t ↦
      (1 / 2 : ℝ) * (Real.cos ((2 * Real.pi * ((4 : ℝ) ^ j - (4 : ℝ) ^ k)) * t) +
        Real.cos ((2 * Real.pi * ((4 : ℝ) ^ j + (4 : ℝ) ^ k)) * t)) by
      ext t; rw [cos_mul_cos_eq,
        show 2 * Real.pi * (4 : ℝ) ^ k * t - 2 * Real.pi * (4 : ℝ) ^ j * t =
          -((2 * Real.pi * ((4 : ℝ) ^ j - (4 : ℝ) ^ k)) * t) by ring, Real.cos_neg,
        show 2 * Real.pi * (4 : ℝ) ^ k * t + 2 * Real.pi * (4 : ℝ) ^ j * t =
          (2 * Real.pi * ((4 : ℝ) ^ j + (4 : ℝ) ^ k)) * t by ring]; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb1 := abs_integral_cos_mul_le a b (ω := 2 * Real.pi * ((4 : ℝ) ^ j - (4 : ℝ) ^ k)) hc
    (by dsimp [c]; nlinarith [Real.pi_pos])
  have hb2 := abs_integral_cos_mul_le a b (ω := 2 * Real.pi * ((4 : ℝ) ^ j + (4 : ℝ) ^ k)) hc
    (by dsimp [c]; have hk0 : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
        nlinarith [Real.pi_pos])
  have hval : 2 / c = (4 / (3 * Real.pi)) * (1 / 4 : ℝ) ^ j := by
    dsimp [c]; rw [one_div_pow]; field_simp [Real.pi_ne_zero]
  linarith [(abs_add_le _ _).trans (add_le_add hb1 hb2)]

private lemma sum_tail_cross_quarter_le (m N : ℕ) :
    ∑ j ∈ Finset.Icc (m + 1) N, ∑ _k ∈ Finset.Icc (m + 1) (j - 1), (1 / 4 : ℝ) ^ j ≤
      (1 / 9 : ℝ) * (1 / 4 : ℝ) ^ m := by
  have hexact (K : ℕ) :
      ∑ j ∈ Finset.Icc (m + 1) (m + K), ∑ _k ∈ Finset.Icc (m + 1) (j - 1), (1 / 4 : ℝ) ^ j =
        (1 / 9 : ℝ) * (1 / 4 : ℝ) ^ m -
          ((1 / 9 : ℝ) + (1 / 3 : ℝ) * (K : ℝ)) * (1 / 4 : ℝ) ^ (m + K) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih,
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show m + k + 1 - 1 + 1 - (m + 1) = k by omega, pow_succ]
      push_cast; ring
  by_cases hmN : N ≤ m
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · rw [show N = m + (N - m) by omega, hexact (N - m)]
    have : 0 ≤ ((1 / 9 : ℝ) + (1 / 3 : ℝ) * ((N - m : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ (m + (N - m)) := by
      positivity
    linarith

private lemma sum_Icc_sq_eq (g : ℕ → ℝ) (m N : ℕ) :
    (∑ k ∈ Finset.Icc (m + 1) N, g k) ^ 2 =
      (∑ k ∈ Finset.Icc (m + 1) N, (g k) ^ 2) +
        2 * ∑ j ∈ Finset.Icc (m + 1) N, ∑ k ∈ Finset.Icc (m + 1) (j - 1), g k * g j := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : m + 1 ≤ n + 1
    · rw [Finset.sum_Icc_succ_top hn, Finset.sum_Icc_succ_top hn, Finset.sum_Icc_succ_top hn,
        add_sq, ih, show n + 1 - 1 = n by omega, ← Finset.sum_mul]; ring
    · simp [Finset.Icc_eq_empty hn]

private lemma integral_tail_lacunaryCos4_sq_le {a b : ℝ} (hab : a ≤ b) (m N : ℕ) :
    ∫ t in a..b, (∑ k ∈ Finset.Icc (m + 1) N, Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t)) ^ 2 ≤
      (N : ℝ) * (b - a) + (8 / (27 * Real.pi)) * (1 / 4 : ℝ) ^ m := by
  set s := Finset.Icc (m + 1) N
  rw [show (fun t : ℝ ↦ (∑ k ∈ s, Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t)) ^ 2) =
      fun t ↦ (∑ k ∈ s, (Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t)) ^ 2) +
        2 * ∑ j ∈ s, ∑ k ∈ Finset.Icc (m + 1) (j - 1),
          Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t) * Real.cos (2 * Real.pi * (4 : ℝ) ^ j * t) by
      ext t; exact sum_Icc_sq_eq _ m N,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_sum_cont _ fun _ _ ↦ by fun_prop,
    integral_sum_cont _ fun _ _ ↦ by fun_prop]
  have hdiag : ∑ k ∈ s, ∫ t in a..b, (Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t)) ^ 2 ≤
      (N : ℝ) * (b - a) := calc
    ∑ k ∈ s, ∫ t in a..b, (Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t)) ^ 2
        ≤ ∑ _k ∈ s, ∫ _t in a..b, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ intervalIntegral.integral_mono_on hab
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun _ _ ↦ Real.cos_sq_le_one _
    _ = (s.card : ℝ) * (b - a) := by simp; ring
    _ ≤ (N : ℝ) * (b - a) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simp only [s, Nat.card_Icc]; omega))
          (sub_nonneg.2 hab)
  have hcross : ∑ j ∈ s, ∫ t in a..b, ∑ k ∈ Finset.Icc (m + 1) (j - 1),
        Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t) * Real.cos (2 * Real.pi * (4 : ℝ) ^ j * t) ≤
      (4 / (27 * Real.pi)) * (1 / 4 : ℝ) ^ m := calc
    ∑ j ∈ s, ∫ t in a..b, ∑ k ∈ Finset.Icc (m + 1) (j - 1), _
        = ∑ j ∈ s, ∑ k ∈ Finset.Icc (m + 1) (j - 1),
            ∫ t in a..b, Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t) *
              Real.cos (2 * Real.pi * (4 : ℝ) ^ j * t) :=
          Finset.sum_congr rfl fun _ _ ↦ integral_sum_cont _ fun _ _ ↦ by fun_prop
    _ ≤ ∑ j ∈ s, ∑ _k ∈ Finset.Icc (m + 1) (j - 1), (4 / (3 * Real.pi)) * (1 / 4 : ℝ) ^ j :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦
          (le_abs_self _).trans (abs_integral_cos4_mul_cos4_le a b
            (by simp only [s, Finset.mem_Icc] at hj hk; omega))
    _ = (4 / (3 * Real.pi)) * ∑ j ∈ s, ∑ _k ∈ Finset.Icc (m + 1) (j - 1), (1 / 4 : ℝ) ^ j := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (4 / (3 * Real.pi)) * ((1 / 9 : ℝ) * (1 / 4 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (sum_tail_cross_quarter_le m N) (by positivity)
    _ = (4 / (27 * Real.pi)) * (1 / 4 : ℝ) ^ m := by ring
  calc _ ≤ (N : ℝ) * (b - a) + 2 * ((4 / (27 * Real.pi)) * (1 / 4 : ℝ) ^ m) := by linarith
    _ = (N : ℝ) * (b - a) + (8 / (27 * Real.pi)) * (1 / 4 : ℝ) ^ m := by ring

private lemma sum_four_pow_Icc_le (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (4 : ℝ) ^ k ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), pow_succ]; linarith

private lemma exists_quarter_pow_bracket {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ m : ℕ, (1 / 4 : ℝ) ^ (m + 1) < r ∧ r ≤ (1 / 4 : ℝ) ^ m := by
  classical
  have hex : ∃ n : ℕ, (1 / 4 : ℝ) ^ n < r := exists_pow_lt_of_lt_one hr0 (by norm_num)
  set n := Nat.find hex
  have hn : (1 / 4 : ℝ) ^ n < r := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0; rw [show n = 0 by omega, pow_zero] at hn; linarith
  exact ⟨n - 1, by rwa [show n - 1 + 1 = n by omega],
    not_lt.1 (Nat.find_min hex (by omega : n - 1 < n))⟩

/-- **BMO upper bound for unweighted base-`4` lacunary cosine sums.**
For every `N : ℕ`, `‖S_N‖_{BMO(ℝ)} ≤ 12 √N`. -/
theorem bmoSeminorm_lacunaryCos4_one_le (N : ℕ) :
    TauCeti.bmoSeminorm (lacunaryCos4 (fun _ ↦ 1) N) volume ≤
      ENNReal.ofReal (12 * Real.sqrt N) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [show lacunaryCos4 (fun _ ↦ 1) 0 = 0 from funext fun _ ↦ by simp, TauCeti.bmoSeminorm_zero]
    exact zero_le
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hsqrtN1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 hN1
  have hsqrtN2 : Real.sqrt ((N : ℝ) + 1) ≤ (3 / 2 : ℝ) * Real.sqrt N := by
    rw [show (3 / 2 : ℝ) * Real.sqrt N = Real.sqrt ((9 / 4 : ℝ) * (N : ℝ)) by
      rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set S := lacunaryCos4 (fun _ ↦ 1) N
  refine TauCeti.bmoSeminorm_le fun c ρ ↦ ?_
  rcases le_or_gt ρ 0 with hρ | hρ
  · simp [Metric.ball_eq_empty.2 hρ]
  rw [Real.ball_eq_Ioo]
  set a := c - ρ; set b := c + ρ; have hab : a < b := by dsimp [a, b]; linarith
  set r := b - a; have hr_pos : 0 < r := sub_pos.2 hab
  have hvr : (volume (Set.Ioo a b)).toReal = r := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal hr_pos.le]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hm_ex : ∃ m : ℕ, (1 / 4 : ℝ) ^ m ≤ 4 * r ∧ (m = 0 ∨ r * (4 : ℝ) ^ m ≤ 1) := by
    by_cases hr1 : 1 ≤ r
    · exact ⟨0, by norm_num; linarith, Or.inl rfl⟩
    · obtain ⟨m, hm_lt, hm_le⟩ := exists_quarter_pow_bracket hr_pos (not_le.1 hr1)
      refine ⟨m, by rw [pow_succ] at hm_lt; linarith, Or.inr ?_⟩
      have : (1 / 4 : ℝ) ^ m * (4 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      linarith [mul_le_mul_of_nonneg_right hm_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ m)]
  obtain ⟨m, hm_lt, hm_le⟩ := hm_ex
  set L : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 (min m N), Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t)
  set H : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc (m + 1) N, Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t)
  have hsplit (t : ℝ) : S t = L t + H t := by
    simp only [S, lacunaryCos4_def, one_mul, L, H]
    by_cases hmN : m ≤ N
    · rw [min_eq_left hmN, ← Finset.sum_union (Finset.disjoint_left.2 fun k h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega),
        show Finset.Icc 1 m ∪ Finset.Icc (m + 1) N = Finset.Icc 1 N by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega]
    · rw [min_eq_right (by omega), Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ N),
        Finset.sum_empty, add_zero]
  have hL_lip : ∀ t ∈ Set.Icc a b, |L t - L c| ≤ 4 * Real.pi / 3 := fun t ht ↦ by
    rcases hm_le with rfl | h4m
    · simp only [L, zero_min, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, sub_self,
        abs_zero]; positivity
    have htc : |t - c| ≤ r / 2 := by
      rw [abs_le]; dsimp [r, a, b] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
    calc |L t - L c|
        ≤ ∑ k ∈ Finset.Icc 1 (min m N), |Real.cos (2 * Real.pi * (4 : ℝ) ^ k * t) -
            Real.cos (2 * Real.pi * (4 : ℝ) ^ k * c)| := by
          dsimp [L]; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 m, (Real.pi * r) * (4 : ℝ) ^ k :=
          (Finset.sum_le_sum fun k _ ↦ by
            have h1 := Real.abs_cos_sub_cos_le
              (2 * Real.pi * (4 : ℝ) ^ k * t) (2 * Real.pi * (4 : ℝ) ^ k * c)
            rw [show |2 * Real.pi * (4 : ℝ) ^ k * t - 2 * Real.pi * (4 : ℝ) ^ k * c| =
                2 * Real.pi * (4 : ℝ) ^ k * |t - c| by
              rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]] at h1
            linarith [mul_le_mul_of_nonneg_left htc
              (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (4 : ℝ) ^ k)]).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_left _ _))
              fun _ _ _ ↦ by positivity)
      _ = (Real.pi * r) * ∑ k ∈ Finset.Icc 1 m, (4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.pi * r) * ((4 / 3 : ℝ) * (4 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (sum_four_pow_Icc_le m) (by positivity)
      _ = (4 * Real.pi / 3) * (r * (4 : ℝ) ^ m) := by ring
      _ ≤ 4 * Real.pi / 3 := by nlinarith [Real.pi_pos]
  have hS_int : IntegrableOn S (Set.Ioo a b) volume :=
    (continuous_lacunaryCos4 _ _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsub_int : IntegrableOn (fun y ↦ S y - L c) (Set.Ioo a b) volume :=
    ((continuous_lacunaryCos4 _ _).sub continuous_const).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  refine (TauCeti.setLAverage_enorm_sub_setAverage_le hS_int (L c)).trans ?_
  rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hsub_int,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show ⨍ y in Set.Ioo a b, ‖S y - L c‖ = r⁻¹ * ∫ t in a..b, |S t - L c| by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    simp only [Real.norm_eq_abs, setAverage_eq, smul_eq_mul, measureReal_def, hvr]]
  have htri_int : r⁻¹ * ∫ t in a..b, |S t - L c| ≤
      4 * Real.pi / 3 + r⁻¹ * ∫ t in a..b, |H t| := by
    have h1 : ∫ t in a..b, |S t - L c| ≤ ∫ t in a..b, (4 * Real.pi / 3 + |H t|) :=
      intervalIntegral.integral_mono_on hab.le
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht ↦ by
          rw [show S t - L c = (L t - L c) + H t by rw [hsplit t]; ring]
          linarith [abs_add_le (L t - L c) (H t), hL_lip t ht]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hr_pos.le)
    rwa [show r⁻¹ * (r * (4 * Real.pi / 3) + ∫ t in a..b, |H t|) =
        4 * Real.pi / 3 + r⁻¹ * ∫ t in a..b, |H t| by field_simp [hr_pos.ne']] at h2
  have hH_l2 : r⁻¹ * ∫ t in a..b, (H t) ^ 2 ≤ (N : ℝ) + 1 := by
    have h1 : r⁻¹ * ((N : ℝ) * r) = (N : ℝ) := by field_simp [hr_pos.ne']
    have h3 := mul_le_mul_of_nonneg_left hm_lt (by positivity : (0 : ℝ) ≤ 8 / (27 * Real.pi))
    have h4 : r⁻¹ * ((8 / (27 * Real.pi)) * (4 * r)) = 32 / (27 * Real.pi) := by
      field_simp [hr_pos.ne', Real.pi_ne_zero]; ring
    have h5 : 32 / (27 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_left (integral_tail_lacunaryCos4_sq_le hab.le m N)
        (inv_nonneg.2 hr_pos.le),
      mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hr_pos.le),
      mul_add r⁻¹ ((N : ℝ) * r) ((8 / (27 * Real.pi)) * (1 / 4 : ℝ) ^ m)]
  have hH_l1 : r⁻¹ * ∫ t in a..b, |H t| ≤ (3 / 2 : ℝ) * Real.sqrt N :=
    ((inv_len_mul_integral_abs_le_sqrt hab (by fun_prop)).trans
      (Real.sqrt_le_sqrt hH_l2)).trans hsqrtN2
  linarith

/-- Every unweighted base-`4` lacunary cosine sum belongs to `BMO(ℝ)`. -/
theorem memBMO_lacunaryCos4_one (N : ℕ) :
    TauCeti.MemBMO (lacunaryCos4 (fun _ ↦ 1) N) volume :=
  TauCeti.memBMO_iff.2 ⟨(continuous_lacunaryCos4 (fun _ ↦ 1) N).locallyIntegrable,
    (bmoSeminorm_lacunaryCos4_one_le N).trans_lt ENNReal.ofReal_lt_top⟩

end LacunaryBMO

end MeasureTheory
