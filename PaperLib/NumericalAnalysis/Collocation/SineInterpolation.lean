module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Odd Periodic Trigonometric Sine Interpolation and Finite Cotangent Sums

This module develops closed-form cotangent and tangent identities for linearly weighted discrete
sine and cosine-sine sums, existence and uniqueness of odd `2 * b`-periodic sine trigonometric
interpolants on equispaced grids, and `C^∞` plateau cut-off functions and odd periodic extensions
from `[0, b]` to `ℝ`.

## Main declarations

* **Pole-guarded cotangent and finite-sum identities**:
  `SineCollocation.cotZero`, `SineCollocation.cotZero_def`,
  `SineCollocation.cotZero_of_not_int_mul_pi`, `SineCollocation.cotZero_int_mul_pi`,
  `SineCollocation.cotZero_zero`, `SineCollocation.cotZero_neg`,
  `SineCollocation.cotZero_eq_cot_of_sin_ne_zero`,
  `SineCollocation.sin_pi_mul_div_two_mul_pos`, `SineCollocation.cos_pi_mul_div_two_mul_pos`,
  `SineCollocation.sum_mul_sin_eq_cot`, `SineCollocation.sum_Ico_mul_sin_eq_cot`,
  `SineCollocation.sum_alt_mul_sin_eq_tan`, `SineCollocation.sum_alt_mul_sin_eq_tan_of_even`,
  `SineCollocation.sum_alt_mul_tan_eq_sum_mul_cot`, `SineCollocation.cotPairKernel`,
  `SineCollocation.cotPairKernel_def`, `SineCollocation.cotPairKernel_self`,
  `SineCollocation.sum_mul_cos_mul_sin_eq_cotPairKernel`.
* **Odd periodic sine interpolation and smooth cut-off extension**:
  `SineCollocation.sinePoly`, `SineCollocation.sinePoly_def`, `SineCollocation.sinePoly_apply`,
  `SineCollocation.odd_sinePoly`, `SineCollocation.periodic_sinePoly`,
  `SineCollocation.contDiff_sinePoly`, `SineCollocation.oddPeriodicGridNode`,
  `SineCollocation.oddSineInterpCoeff`, `SineCollocation.oddSineInterpCoeff_eq_sum_univ`,
  `SineCollocation.oddSineInterpCoeff_eq_halfGrid`,
  `SineCollocation.oddSineInterpCoeff_eq_posHalfGrid`,
  `SineCollocation.sinePoly_oddSineInterpCoeff_eq`,
  `SineCollocation.existsUnique_sinePoly_interp_of_odd_periodic`,
  `SineCollocation.smoothCutoff`, `SineCollocation.contDiff_smoothCutoff`,
  `SineCollocation.smoothCutoff_eq_one_of_mem_Icc`, `SineCollocation.smoothCutoff_eq_zero_of_le`,
  `SineCollocation.smoothCutoff_eq_zero_of_ge`, `SineCollocation.oddPeriodicExtend`,
  `SineCollocation.periodic_oddPeriodicExtend`, `SineCollocation.oddPeriodicExtend_eq_of_mem_Icc`,
  `SineCollocation.odd_oddPeriodicExtend`.

## References

* Xiaorong Zou, *Trigonometric Interpolation Based Approach for Second Order ODE with Mixed
  Boundary Conditions*, arXiv:2505.07183 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix

namespace SineCollocation

/-! ### 1. Pole-Guarded Cotangent and Trigonometric Finite-Sum Identities -/

section TrigSums

/-- Pole-guarded cotangent returning `0` at integer multiples of `π` and `Real.cot x` otherwise. -/
noncomputable def cotZero (x : ℝ) : ℝ :=
  @ite ℝ (∃ z : ℤ, x = (z : ℝ) * Real.pi) (Classical.propDecidable _) 0 (Real.cot x)

theorem cotZero_def (x : ℝ) :
    cotZero x =
      @ite ℝ (∃ z : ℤ, x = (z : ℝ) * Real.pi) (Classical.propDecidable _) 0 (Real.cot x) := rfl

/-- Away from integer multiples of `π`, `cotZero` agrees with `Real.cot`. -/
theorem cotZero_of_not_int_mul_pi {x : ℝ} (h : ¬ ∃ z : ℤ, x = (z : ℝ) * Real.pi) :
    cotZero x = Real.cot x := by
  rw [cotZero_def, ite_eq_right h]

@[simp, grind =]
theorem cotZero_int_mul_pi (z : ℤ) : cotZero ((z : ℝ) * Real.pi) = 0 := by
  rw [cotZero_def, ite_eq_left ⟨z, rfl⟩]

@[simp, grind =]
theorem cotZero_zero : cotZero 0 = 0 := by simpa using cotZero_int_mul_pi 0

@[simp, grind =]
theorem cotZero_neg (x : ℝ) : cotZero (-x) = -cotZero x := by
  by_cases h : ∃ z : ℤ, x = (z : ℝ) * Real.pi
  · rcases h with ⟨z, rfl⟩
    rw [show -((z : ℝ) * Real.pi) = ((-z : ℤ) : ℝ) * Real.pi by push_cast; ring,
      cotZero_int_mul_pi, cotZero_int_mul_pi, neg_zero]
  · have h' : ¬ ∃ z : ℤ, -x = (z : ℝ) * Real.pi := fun ⟨z, hz⟩ ↦ h ⟨-z, by push_cast; linarith⟩
    rw [cotZero_of_not_int_mul_pi h', cotZero_of_not_int_mul_pi h, Real.cot_eq_cos_div_sin,
      Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

/-- Whenever `Real.sin x ≠ 0`, `cotZero x` equals `Real.cot x`. -/
theorem cotZero_eq_cot_of_sin_ne_zero {x : ℝ} (h : Real.sin x ≠ 0) :
    cotZero x = Real.cot x :=
  cotZero_of_not_int_mul_pi fun ⟨z, hz⟩ ↦ h (hz ▸ Real.sin_int_mul_pi z)

/-- Strict positivity of `sin(π k / (2 M))` for `1 ≤ M` and `0 < k < 2 * M`. -/
theorem sin_pi_mul_div_two_mul_pos {M k : ℕ} (hM : 1 ≤ M) (hk0 : 0 < k) (hkN : k < 2 * M) :
    0 < Real.sin (Real.pi * (k : ℝ) / (2 * (M : ℝ))) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hM
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkN' : (k : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hkN
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hk0') (by positivity)) ?_
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

/-- Strict positivity of `cos(π k / (2 M))` for `2 ≤ M` and `0 < k < M`. -/
theorem cos_pi_mul_div_two_mul_pos {M k : ℕ} (hM : 2 ≤ M) (hk0 : 0 < k) (hkM : k < M) :
    0 < Real.cos (Real.pi * (k : ℝ) / (2 * (M : ℝ))) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hM
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkM' : (k : ℝ) < (M : ℝ) := by exact_mod_cast hkM
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · linarith [div_pos (mul_pos Real.pi_pos hk0') (show (0 : ℝ) < 2 * M by positivity), Real.pi_pos]
  · rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]

/-- **Weighted discrete sine cotangent identity**:
`∑_{j = 0}^{M - 1} j sin(2π j k / (2 M)) = (-1)^(k + 1) * (M / 2) * cot(π k / (2 M))`. -/
theorem sum_mul_sin_eq_cot {M k : ℕ} (hM : 1 ≤ M) (hk0 : 0 < k) (hkN : k < 2 * M) :
    (∑ j ∈ Finset.range M,
      (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * (k : ℝ) / (2 * (M : ℝ)))) =
      (-1 : ℝ) ^ (k + 1) * ((M : ℝ) / 2) * Real.cot (Real.pi * (k : ℝ) / (2 * (M : ℝ))) := by
  let φ : ℝ := Real.pi * (k : ℝ) / (2 * (M : ℝ))
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM).ne'
  have hsin_ne : Real.sin φ ≠ 0 := (sin_pi_mul_div_two_mul_pos hM hk0 hkN).ne'
  have h2sin_ne : 2 * Real.sin φ ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
  let c : ℕ → ℝ := fun r ↦ Real.cos ((2 * (r : ℝ) - 1) * φ)
  let g : ℕ → ℝ := fun r ↦ (r : ℝ) * c r
  have hprod : ∀ j : ℕ, 2 * Real.sin φ * ((j : ℝ) *
      Real.sin (2 * Real.pi * (j : ℝ) * (k : ℝ) / (2 * (M : ℝ)))) =
      (g j - g (j + 1)) + c (j + 1) := fun j ↦ by
    have htrig : 2 * Real.sin φ * Real.sin (2 * (j : ℝ) * φ) = c j - c (j + 1) := by
      dsimp [c]
      rw [show (2 * (j : ℝ) - 1) * φ = 2 * (j : ℝ) * φ - φ by ring,
        show (2 * ((j + 1 : ℕ) : ℝ) - 1) * φ = 2 * (j : ℝ) * φ + φ by push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring
    rw [show 2 * Real.pi * (j : ℝ) * (k : ℝ) / (2 * (M : ℝ)) = 2 * (j : ℝ) * φ by dsimp [φ]; ring,
      show 2 * Real.sin φ * ((j : ℝ) * Real.sin (2 * (j : ℝ) * φ)) =
        (j : ℝ) * (2 * Real.sin φ * Real.sin (2 * (j : ℝ) * φ)) by ring, htrig]
    dsimp [g]; push_cast; ring
  have h2Mφ : 2 * (M : ℝ) * φ = (k : ℝ) * Real.pi := by dsimp [φ]; field_simp
  have hcos_sum : (∑ j ∈ Finset.range M, c (j + 1)) = 0 := by
    let s : ℕ → ℝ := fun r ↦ Real.sin (2 * (r : ℝ) * φ)
    have hstep : ∀ j : ℕ, 2 * Real.sin φ * c (j + 1) = s (j + 1) - s j := fun j ↦ by
      dsimp [c, s]
      rw [show (2 * ((j + 1 : ℕ) : ℝ) - 1) * φ = (2 * (j : ℝ) + 1) * φ by push_cast; ring,
        show 2 * ((j + 1 : ℕ) : ℝ) * φ = (2 * (j : ℝ) + 1) * φ + φ by push_cast; ring,
        show 2 * (j : ℝ) * φ = (2 * (j : ℝ) + 1) * φ - φ by ring, Real.sin_add, Real.sin_sub]; ring
    have htelesc : (2 * Real.sin φ) * (∑ j ∈ Finset.range M, c (j + 1)) = s M - s 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_range_sub]
    have hsM : s M = 0 := by dsimp [s]; rw [h2Mφ, Real.sin_nat_mul_pi]
    exact mul_left_cancel₀ h2sin_ne (by rw [htelesc, hsM]; simp [s])
  have hg_tel : (∑ j ∈ Finset.range M, (g j - g (j + 1))) = g 0 - g M := by
    have := Finset.sum_range_sub (fun r ↦ -g r) M
    linarith [show (∑ j ∈ Finset.range M, (-g (j + 1) - -g j)) =
      ∑ j ∈ Finset.range M, (g j - g (j + 1)) from Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hcM : c M = (-1 : ℝ) ^ k * Real.cos φ := by
    dsimp [c]
    rw [show (2 * (M : ℝ) - 1) * φ = (k : ℝ) * Real.pi - φ by linarith [h2Mφ],
      Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  refine mul_left_cancel₀ h2sin_ne ?_
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hprod j, Finset.sum_add_distrib, hg_tel,
    hcos_sum, add_zero]
  change g 0 - g M = (2 * Real.sin φ) * ((-1 : ℝ) ^ (k + 1) * ((M : ℝ) / 2) * Real.cot φ)
  dsimp [g]
  rw [hcM, Nat.cast_zero, zero_mul, zero_sub, Real.cot_eq_cos_div_sin, pow_succ]
  field_simp [hsin_ne]

/-- `Finset.Ico 1 M` form of `sum_mul_sin_eq_cot`. -/
theorem sum_Ico_mul_sin_eq_cot {M k : ℕ} (hM : 1 ≤ M) (hk0 : 0 < k) (hkN : k < 2 * M) :
    (∑ j ∈ Finset.Ico 1 M,
      (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * (k : ℝ) / (2 * (M : ℝ)))) =
      (-1 : ℝ) ^ (k + 1) * ((M : ℝ) / 2) * Real.cot (Real.pi * (k : ℝ) / (2 * (M : ℝ))) := by
  rw [← sum_mul_sin_eq_cot hM hk0 hkN]
  have hsplit : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; simp

/-- **Alternating weighted discrete sine tangent identity** for `2 ≤ M` and `0 < k < M`. -/
theorem sum_alt_mul_sin_eq_tan {M k : ℕ} (hM : 2 ≤ M) (hk0 : 0 < k) (hkM : k < M) :
    (∑ j ∈ Finset.Ico 1 M,
      (-1 : ℝ) ^ j * (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * (k : ℝ) / (2 * (M : ℝ)))) =
      (-1 : ℝ) ^ (M + k) * ((M : ℝ) / 2) * Real.tan (Real.pi * (k : ℝ) / (2 * (M : ℝ))) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  let k' : ℕ := M - k
  have hk'_cast : (k' : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM.le
  have hterm : ∀ j : ℕ,
      (-1 : ℝ) ^ j * (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * (k : ℝ) / (2 * (M : ℝ))) =
        -((j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * (k' : ℝ) / (2 * (M : ℝ)))) := fun j ↦ by
    have harg : 2 * Real.pi * (j : ℝ) * (k' : ℝ) / (2 * (M : ℝ)) =
        (j : ℝ) * Real.pi - 2 * Real.pi * (j : ℝ) * (k : ℝ) / (2 * (M : ℝ)) := by
      rw [hk'_cast]; field_simp
    rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  have hk'0 : 0 < k' := by dsimp [k']; omega
  have hk'N : k' < 2 * M := by dsimp [k']; omega
  simp_rw [hterm, Finset.sum_neg_distrib]
  rw [sum_Ico_mul_sin_eq_cot (by omega) hk'0 hk'N]
  have hcot_tan : Real.cot (Real.pi * (k' : ℝ) / (2 * (M : ℝ))) =
      Real.tan (Real.pi * (k : ℝ) / (2 * (M : ℝ))) := by
    rw [show Real.pi * (k' : ℝ) / (2 * (M : ℝ)) = Real.pi / 2 - Real.pi * (k : ℝ) / (2 * (M : ℝ))
      by rw [hk'_cast]; field_simp,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.tan_eq_sin_div_cos]
  have hsign : -((-1 : ℝ) ^ (k' + 1)) = (-1 : ℝ) ^ (M + k) := by
    rw [show M + k = k' + 2 * k by omega, pow_succ, pow_add (-1 : ℝ) k' (2 * k),
      (even_two_mul k).neg_one_pow]; ring
  rw [hcot_tan]
  linear_combination ((M : ℝ) / 2) * Real.tan (Real.pi * (k : ℝ) / (2 * (M : ℝ))) * hsign

/-- Specialization of `sum_alt_mul_sin_eq_tan` for `Even M`, where `(-1)^(M + k) = (-1)^k`. -/
theorem sum_alt_mul_sin_eq_tan_of_even {M k : ℕ} (hM : 2 ≤ M) (hEven : Even M)
    (hk0 : 0 < k) (hkM : k < M) :
    (∑ j ∈ Finset.Ico 1 M,
      (-1 : ℝ) ^ j * (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * (k : ℝ) / (2 * (M : ℝ)))) =
      (-1 : ℝ) ^ k * ((M : ℝ) / 2) * Real.tan (Real.pi * (k : ℝ) / (2 * (M : ℝ))) := by
  rw [sum_alt_mul_sin_eq_tan hM hk0 hkM, pow_add, hEven.neg_one_pow, one_mul]

/-- **Cotangent-tangent weighted finite-sum duality** for even `M ≥ 2`. -/
theorem sum_alt_mul_tan_eq_sum_mul_cot {M : ℕ} (hM : 2 ≤ M) (hEven : Even M) :
    (∑ k ∈ Finset.Ico 1 M,
      (-1 : ℝ) ^ (k + 1) * (k : ℝ) * Real.tan (Real.pi * (k : ℝ) / (2 * (M : ℝ)))) =
      ∑ i ∈ Finset.Ico 1 M, (i : ℝ) * Real.cot (Real.pi * (i : ℝ) / (2 * (M : ℝ))) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hM
  let f : ℕ → ℕ → ℝ := fun i k ↦
    (-1 : ℝ) ^ i * (i : ℝ) * (k : ℝ) *
      Real.sin (2 * Real.pi * (i : ℝ) * (k : ℝ) / (2 * (M : ℝ)))
  have h1 : (∑ i ∈ Finset.Ico 1 M, ∑ k ∈ Finset.Ico 1 M, f i k) =
      -((M : ℝ) / 2) * ∑ i ∈ Finset.Ico 1 M,
        (i : ℝ) * Real.cot (Real.pi * (i : ℝ) / (2 * (M : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Ico.mp hi with ⟨hi0, hiM⟩
    have hinner : (∑ k ∈ Finset.Ico 1 M, f i k) = (-1 : ℝ) ^ i * (i : ℝ) *
        ∑ k ∈ Finset.Ico 1 M,
          (k : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (i : ℝ) / (2 * (M : ℝ))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; ring_nf
    have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (i + 1) = -1 := by
      rw [← pow_add, show i + (i + 1) = 2 * i + 1 by omega, pow_add, (even_two_mul i).neg_one_pow]
      norm_num
    rw [hinner, sum_Ico_mul_sin_eq_cot (by omega) hi0 (by omega)]
    linear_combination
      (i : ℝ) * ((M : ℝ) / 2) * Real.cot (Real.pi * (i : ℝ) / (2 * (M : ℝ))) * hpow
  have h2 : (∑ k ∈ Finset.Ico 1 M, ∑ i ∈ Finset.Ico 1 M, f i k) =
      -((M : ℝ) / 2) * ∑ k ∈ Finset.Ico 1 M,
        (-1 : ℝ) ^ (k + 1) * (k : ℝ) * Real.tan (Real.pi * (k : ℝ) / (2 * (M : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk0, hkM⟩
    have hinner : (∑ i ∈ Finset.Ico 1 M, f i k) = (k : ℝ) * ∑ i ∈ Finset.Ico 1 M,
        (-1 : ℝ) ^ i * (i : ℝ) * Real.sin (2 * Real.pi * (i : ℝ) * (k : ℝ) / (2 * (M : ℝ))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [f]; ring
    rw [hinner, sum_alt_mul_sin_eq_tan_of_even hM hEven hk0 hkM, pow_succ]; ring
  have hcomm := Finset.sum_comm (s := Finset.Ico 1 M) (t := Finset.Ico 1 M) (f := f)
  rw [h1, h2] at hcomm
  exact mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero hM_pos.ne' two_ne_zero)) hcomm.symm

/-- Paired cotangent kernel `cotZero((k + i) π / N) + cotZero((k - i) π / N)`. -/
noncomputable def cotPairKernel (N k i : ℕ) : ℝ :=
  cotZero (((k + i : ℕ) : ℝ) * Real.pi / (N : ℝ)) +
    cotZero ((((k : ℤ) - (i : ℤ) : ℤ) : ℝ) * Real.pi / (N : ℝ))

theorem cotPairKernel_def (N k i : ℕ) :
    cotPairKernel N k i =
      cotZero (((k + i : ℕ) : ℝ) * Real.pi / (N : ℝ)) +
        cotZero ((((k : ℤ) - (i : ℤ) : ℤ) : ℝ) * Real.pi / (N : ℝ)) := rfl

@[simp, grind =]
theorem cotPairKernel_self (N i : ℕ) :
    cotPairKernel N i i = cotZero (2 * (i : ℝ) * Real.pi / (N : ℝ)) := by
  rw [cotPairKernel_def, sub_self, Int.cast_zero, zero_mul, zero_div, cotZero_zero, add_zero]
  congr 1; push_cast; ring

/-- **Weighted cosine-sine paired cotangent identity** for `2 ≤ M`, `0 < i < M`, `0 < k < M`. -/
theorem sum_mul_cos_mul_sin_eq_cotPairKernel {M i k : ℕ} (hM : 2 ≤ M)
    (hi0 : 0 < i) (hiM : i < M) (hk0 : 0 < k) (hkM : k < M) :
    (∑ j ∈ Finset.Ico 1 M,
      (j : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * (j : ℝ) / (2 * (M : ℝ))) *
        Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (M : ℝ)))) =
      (-1 : ℝ) ^ (i + k + 1) * ((M : ℝ) / 4) * cotPairKernel (2 * M) k i := by
  have hM1 : 1 ≤ M := by omega
  have hpos_eval : ∀ d : ℕ, 0 < d → d < 2 * M →
      (∑ j ∈ Finset.Ico 1 M, (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * (d : ℝ) / (2 * (M : ℝ)))) =
        (-1 : ℝ) ^ (d + 1) * ((M : ℝ) / 2) * cotZero ((d : ℝ) * Real.pi / ((2 * M : ℕ) : ℝ)) :=
    fun d hd0 hdN ↦ by
      rw [sum_Ico_mul_sin_eq_cot hM1 hd0 hdN,
        show ((d : ℝ) * Real.pi / ((2 * M : ℕ) : ℝ)) = Real.pi * (d : ℝ) / (2 * (M : ℝ)) by
          push_cast; ring,
        cotZero_eq_cot_of_sin_ne_zero (sin_pi_mul_div_two_mul_pos hM1 hd0 hdN).ne']
  have hsplit : ∀ j : ℕ,
      (j : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * (j : ℝ) / (2 * (M : ℝ))) *
        Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (M : ℝ))) =
      (1 / 2 : ℝ) *
        ((j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * ((k + i : ℕ) : ℝ) / (2 * (M : ℝ))) +
          (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * ((k : ℝ) - (i : ℝ)) / (2 * (M : ℝ)))) :=
    fun j ↦ by
      rw [show 2 * Real.pi * (j : ℝ) * ((k + i : ℕ) : ℝ) / (2 * (M : ℝ)) =
          2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (M : ℝ)) +
            2 * Real.pi * (i : ℝ) * (j : ℝ) / (2 * (M : ℝ)) by push_cast; ring,
        show 2 * Real.pi * (j : ℝ) * ((k : ℝ) - (i : ℝ)) / (2 * (M : ℝ)) =
          2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (M : ℝ)) -
            2 * Real.pi * (i : ℝ) * (j : ℝ) / (2 * (M : ℝ)) by ring,
        Real.sin_add, Real.sin_sub]; ring
  simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum_add :
      (∑ j ∈ Finset.Ico 1 M,
        (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * ((k + i : ℕ) : ℝ) / (2 * (M : ℝ)))) =
      (-1 : ℝ) ^ (i + k + 1) * ((M : ℝ) / 2) *
        cotZero (((k + i : ℕ) : ℝ) * Real.pi / ((2 * M : ℕ) : ℝ)) := by
    rw [hpos_eval (k + i) (by omega) (by omega), show k + i + 1 = i + k + 1 by omega]
  have hsum_sub :
      (∑ j ∈ Finset.Ico 1 M,
        (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * ((k : ℝ) - (i : ℝ)) / (2 * (M : ℝ)))) =
      (-1 : ℝ) ^ (i + k + 1) * ((M : ℝ) / 2) *
        cotZero ((((k : ℤ) - (i : ℤ) : ℤ) : ℝ) * Real.pi / ((2 * M : ℕ) : ℝ)) := by
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · let d : ℕ := i - k
      have hd_sub : (k : ℝ) - (i : ℝ) = -(d : ℝ) := by
        have : (d : ℝ) = (i : ℝ) - (k : ℝ) := Nat.cast_sub hlt.le; linarith
      have hterm_neg : ∀ j : ℕ,
          (j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * ((k : ℝ) - (i : ℝ)) / (2 * (M : ℝ))) =
            -((j : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) * (d : ℝ) / (2 * (M : ℝ)))) := fun j ↦ by
        rw [hd_sub, show 2 * Real.pi * (j : ℝ) * -(d : ℝ) / (2 * (M : ℝ)) =
          -(2 * Real.pi * (j : ℝ) * (d : ℝ) / (2 * (M : ℝ))) by ring, Real.sin_neg]; ring
      have hpow : (-1 : ℝ) ^ (i + k + 1) = (-1 : ℝ) ^ (d + 1) := by
        rw [show i + k + 1 = (d + 1) + 2 * k by omega, pow_add, (even_two_mul k).neg_one_pow,
          mul_one]
      simp_rw [hterm_neg, Finset.sum_neg_distrib, hpos_eval d (by omega) (by omega)]
      rw [show ((((k : ℤ) - (i : ℤ) : ℤ) : ℝ) * Real.pi / ((2 * M : ℕ) : ℝ)) =
          -((d : ℝ) * Real.pi / ((2 * M : ℕ) : ℝ)) by push_cast; rw [hd_sub]; ring,
        cotZero_neg, hpow]; ring
    · simp
    · let d : ℕ := k - i
      have hd_sub : (k : ℝ) - (i : ℝ) = (d : ℝ) := (Nat.cast_sub hgt.le).symm
      have hpow : (-1 : ℝ) ^ (i + k + 1) = (-1 : ℝ) ^ (d + 1) := by
        rw [show i + k + 1 = (d + 1) + 2 * i by omega, pow_add, (even_two_mul i).neg_one_pow,
          mul_one]
      simp_rw [hd_sub]
      rw [hpos_eval d (by omega) (by omega),
        show ((((k : ℤ) - (i : ℤ) : ℤ) : ℝ) * Real.pi / ((2 * M : ℕ) : ℝ)) =
          (d : ℝ) * Real.pi / ((2 * M : ℕ) : ℝ) by push_cast; rw [hd_sub], hpow]
  rw [hsum_add, hsum_sub, cotPairKernel_def]; ring

end TrigSums

/-! ### 2. Odd `2b`-Periodic Sine Trigonometric Interpolation and Cut-Off Extension -/

section OddSineInterp

/-- Sine trigonometric polynomial `∑_{j = 0}^{M - 2} c_j sin((j + 1) π x / b)` on `[-b, b]`. -/
noncomputable def sinePoly (b : ℝ) (M : ℕ) (c : Fin (M - 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (M - 1), c j * Real.sin (((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b)

theorem sinePoly_def (b : ℝ) (M : ℕ) (c : Fin (M - 1) → ℝ) :
    sinePoly b M c =
      fun x ↦ ∑ j : Fin (M - 1), c j * Real.sin (((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b) := rfl

@[simp, grind =]
theorem sinePoly_apply (b : ℝ) (M : ℕ) (c : Fin (M - 1) → ℝ) (x : ℝ) :
    sinePoly b M c x =
      ∑ j : Fin (M - 1), c j * Real.sin (((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b) := rfl

/-- Every sine trigonometric polynomial `sinePoly b M c` is odd on `ℝ`. -/
theorem odd_sinePoly (b : ℝ) (M : ℕ) (c : Fin (M - 1) → ℝ) :
    Function.Odd (sinePoly b M c) := fun x ↦ by
  simp only [sinePoly_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((j.val + 1 : ℕ) : ℝ) * Real.pi * (-x) / b =
    -(((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b) by ring, Real.sin_neg]; ring

/-- Every sine trigonometric polynomial `sinePoly b M c` is `2 * b`-periodic when `b ≠ 0`. -/
theorem periodic_sinePoly {b : ℝ} (hb : b ≠ 0) (M : ℕ) (c : Fin (M - 1) → ℝ) :
    Function.Periodic (sinePoly b M c) (2 * b) := fun x ↦ by
  simp only [sinePoly_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((j.val + 1 : ℕ) : ℝ) * Real.pi * (x + 2 * b) / b =
    ((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b + ((j.val + 1 : ℕ) : ℝ) * (2 * Real.pi) by field_simp,
    Real.sin_add_nat_mul_two_pi]

/-- Every sine trigonometric polynomial `sinePoly b M c` is `C^n` on `ℝ`. -/
theorem contDiff_sinePoly {n : WithTop ℕ∞} (b : ℝ) (M : ℕ) (c : Fin (M - 1) → ℝ) :
    ContDiff ℝ n (sinePoly b M c) := by
  rw [sinePoly_def]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    ((contDiff_const.mul contDiff_id).div_const b |>.sin)

/-- The `k`-th equispaced node `-b + k * (2 * b / (2 * M))` on `[-b, b)`. -/
noncomputable def oddPeriodicGridNode (b : ℝ) (M : ℕ) (k : ℕ) : ℝ :=
  -b + (k : ℝ) * (2 * b / (2 * (M : ℝ)))

theorem oddPeriodicGridNode_def (b : ℝ) (M : ℕ) (k : ℕ) :
    oddPeriodicGridNode b M k = -b + (k : ℝ) * (2 * b / (2 * (M : ℝ))) := rfl

@[simp, grind =]
theorem oddPeriodicGridNode_apply (b : ℝ) (M : ℕ) (k : ℕ) :
    oddPeriodicGridNode b M k = -b + (k : ℝ) * (2 * b / (2 * (M : ℝ))) := rfl

/-- Discrete sine interpolation coefficient for `2 * M`-periodic odd sample data `y`. -/
noncomputable def oddSineInterpCoeff (M : ℕ) (y : Fin (2 * M) → ℝ) (j : Fin (M - 1)) : ℝ :=
  (2 / (2 * (M : ℝ))) *
    ∑ k : Fin (2 * M),
      if 0 < k.val then
        (-1 : ℝ) ^ (j.val + 1) * y k *
          Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * (k.val : ℝ) / (2 * (M : ℝ)))
      else 0

theorem oddSineInterpCoeff_def (M : ℕ) (y : Fin (2 * M) → ℝ) (j : Fin (M - 1)) :
    oddSineInterpCoeff M y j =
      (2 / (2 * (M : ℝ))) *
        ∑ k : Fin (2 * M),
          if 0 < k.val then
            (-1 : ℝ) ^ (j.val + 1) * y k *
              Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * (k.val : ℝ) / (2 * (M : ℝ)))
          else 0 := rfl

@[simp, grind =]
theorem oddSineInterpCoeff_apply (M : ℕ) (y : Fin (2 * M) → ℝ) (j : Fin (M - 1)) :
    oddSineInterpCoeff M y j =
      (2 / (2 * (M : ℝ))) *
        ∑ k : Fin (2 * M),
          if 0 < k.val then
            (-1 : ℝ) ^ (j.val + 1) * y k *
              Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * (k.val : ℝ) / (2 * (M : ℝ)))
          else 0 := rfl

/-- Unconditional full-grid sum representation of `oddSineInterpCoeff`, since `sin 0 = 0`. -/
theorem oddSineInterpCoeff_eq_sum_univ (M : ℕ) (y : Fin (2 * M) → ℝ) (j : Fin (M - 1)) :
    oddSineInterpCoeff M y j =
      (2 / (2 * (M : ℝ))) *
        ∑ k : Fin (2 * M),
          (-1 : ℝ) ^ (j.val + 1) * y k *
            Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * (k.val : ℝ) / (2 * (M : ℝ))) := by
  rw [oddSineInterpCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 < k.val
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk, show k.val = 0 by omega, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
      mul_zero]

private lemma odd_periodic_eval_at_end {b : ℝ} {f : ℝ → ℝ}
    (hodd : Function.Odd f) (hper : Function.Periodic f (2 * b)) :
    f b = 0 ∧ f (-b) = 0 := by
  have hb1 : f b = f (-b) := by simpa [show -b + 2 * b = b by ring] using hper (-b)
  have hb2 : f (-b) = -f b := hodd b
  exact ⟨by linarith, by linarith⟩

/-- Half-grid reduction of `oddSineInterpCoeff` over `1 ≤ r < M` on `[-b, 0)` for odd `f`. -/
theorem oddSineInterpCoeff_eq_halfGrid {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    {f : ℝ → ℝ} (hodd : Function.Odd f) (j : Fin (M - 1)) :
    oddSineInterpCoeff M (fun k ↦ f (oddPeriodicGridNode b M k.val)) j =
      (2 / (M : ℝ)) *
        ∑ r ∈ Finset.Ico 1 M,
          (-1 : ℝ) ^ (j.val + 1) * f (oddPeriodicGridNode b M r) *
            Real.sin (Real.pi * ((j.val + 1 : ℕ) : ℝ) * (r : ℝ) / (M : ℝ)) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM).ne'
  rw [oddSineInterpCoeff_eq_sum_univ]
  let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (j.val + 1) * f (oddPeriodicGridNode b M k) *
    Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ)))
  have hfin : (∑ k : Fin (2 * M), g k.val) = ∑ k ∈ Finset.range (2 * M), g k :=
    Fin.sum_univ_eq_sum_range g (2 * M)
  change (2 / (2 * (M : ℝ))) * (∑ k : Fin (2 * M), g k.val) = _
  rw [hfin, show 2 * M = M + M by omega, Finset.sum_range_add]
  have hsplit : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsumL : (∑ k ∈ Finset.range M, g k) = ∑ r ∈ Finset.Ico 1 M, g r := by
    rw [hsplit, Finset.sum_insert (by simp)]; simp [g]
  have hgM : g M = 0 := by
    dsimp [g]
    rw [show 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * (M : ℝ) / (2 * (M : ℝ)) =
      ((j.val + 1 : ℕ) : ℝ) * Real.pi by field_simp, Real.sin_nat_mul_pi, mul_zero]
  have hsumR : (∑ k ∈ Finset.range M, g (M + k)) = ∑ r ∈ Finset.Ico 1 M, g r := by
    rw [hsplit, Finset.sum_insert (by simp), add_zero, hgM, zero_add]
    refine Finset.sum_bij (fun r _ ↦ M - r)
      (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
      (fun r hr ↦ ⟨M - r, by rw [Finset.mem_Ico] at hr ⊢; omega,
        by rw [Finset.mem_Ico] at hr; omega⟩)
      (fun r hr ↦ ?_)
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrM⟩
    have hcast : ((M + r : ℕ) : ℝ) = 2 * (M : ℝ) - ((M - r : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hrM.le]; ring
    have hnode : oddPeriodicGridNode b M (M + r) = -oddPeriodicGridNode b M (M - r) := by
      simp only [oddPeriodicGridNode_apply, hcast]; field_simp [hb, hM_ne]; ring
    have hsin : Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((M + r : ℕ) : ℝ) /
        (2 * (M : ℝ))) =
        -Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((M - r : ℕ) : ℝ) / (2 * (M : ℝ))) := by
      rw [show 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((M + r : ℕ) : ℝ) / (2 * (M : ℝ)) =
        -(2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((M - r : ℕ) : ℝ) / (2 * (M : ℝ))) +
          ((j.val + 1 : ℕ) : ℝ) * (2 * Real.pi) by rw [hcast]; field_simp; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    change (-1 : ℝ) ^ (j.val + 1) * f (oddPeriodicGridNode b M (M + r)) *
        Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((M + r : ℕ) : ℝ) / (2 * (M : ℝ))) =
      (-1 : ℝ) ^ (j.val + 1) * f (oddPeriodicGridNode b M (M - r)) *
        Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((M - r : ℕ) : ℝ) / (2 * (M : ℝ)))
    rw [hnode, hodd, hsin]; ring
  rw [hsumL, hsumR, show (2 / (2 * (M : ℝ))) * ((∑ r ∈ Finset.Ico 1 M, g r) +
      ∑ r ∈ Finset.Ico 1 M, g r) = (2 / (M : ℝ)) * ∑ r ∈ Finset.Ico 1 M, g r by
    field_simp; ring]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp [g]; congr 2; field_simp

/-- Positive half-grid `(0, b)` reduction of `oddSineInterpCoeff` via `Matrix.discreteSineMode`. -/
theorem oddSineInterpCoeff_eq_posHalfGrid {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    {f : ℝ → ℝ} (hodd : Function.Odd f) (j : Fin (M - 1)) :
    oddSineInterpCoeff M (fun k ↦ f (oddPeriodicGridNode b M k.val)) j =
      (2 / (M : ℝ)) *
        ∑ i : Fin (M - 1),
          f (((i.val + 1 : ℕ) : ℝ) * (b / (M : ℝ))) * Matrix.discreteSineMode (M - 1) j i := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM).ne'
  have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  rw [oddSineInterpCoeff_eq_halfGrid hb hM hodd]
  congr 1
  refine (Finset.sum_bij (fun (i : Fin (M - 1)) _ ↦ M - (i.val + 1))
    (fun i _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
    (fun r hr ↦ ⟨⟨M - r - 1, by rw [Finset.mem_Ico] at hr; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Ico] at hr; dsimp; omega⟩) (fun i _ ↦ ?_)).symm
  have hsub : ((M - (i.val + 1) : ℕ) : ℝ) = (M : ℝ) - ((i.val + 1 : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
  have hnode : oddPeriodicGridNode b M (M - (i.val + 1)) =
      -(((i.val + 1 : ℕ) : ℝ) * (b / (M : ℝ))) := by
    simp only [oddPeriodicGridNode_apply, hsub]; field_simp [hM_ne]; ring
  have hsin : Real.sin (Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((M - (i.val + 1) : ℕ) : ℝ) / (M : ℝ)) =
      -((-1 : ℝ) ^ (j.val + 1) * Matrix.discreteSineMode (M - 1) j i) := by
    rw [Matrix.discreteSineMode_apply,
      show Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((M - (i.val + 1) : ℕ) : ℝ) / (M : ℝ) =
        ((j.val + 1 : ℕ) : ℝ) * Real.pi -
          ((((i.val + 1) * (j.val + 1) : ℕ) : ℝ) * Real.pi / (((M - 1 : ℕ) : ℝ) + 1)) by
        rw [hsub, hm1]; push_cast; field_simp,
      Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
  have hpow : (-1 : ℝ) ^ (j.val + 1) * (-1 : ℝ) ^ (j.val + 1) = 1 := by
    rw [← pow_add, ← two_mul]; exact (even_two_mul (j.val + 1)).neg_one_pow
  rw [hnode, hodd, hsin]
  linear_combination
    -f (((i.val + 1 : ℕ) : ℝ) * (b / (M : ℝ))) * Matrix.discreteSineMode (M - 1) j i * hpow

private lemma sinePoly_eq_at_all_nodes_iff {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    {f : ℝ → ℝ} (hodd : Function.Odd f) (hper : Function.Periodic f (2 * b))
    (c : Fin (M - 1) → ℝ) :
    (∀ k : Fin (2 * M),
      sinePoly b M c (oddPeriodicGridNode b M k.val) = f (oddPeriodicGridNode b M k.val)) ↔
    ∀ i : Fin (M - 1),
      (∑ j : Fin (M - 1), Matrix.discreteSineMode (M - 1) j i * c j) =
        f (((i.val + 1 : ℕ) : ℝ) * (b / (M : ℝ))) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM).ne'
  have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  have hp_odd := odd_sinePoly b M c
  have hp_per := periodic_sinePoly hb M c
  have h_eval_pos : ∀ i : Fin (M - 1),
      sinePoly b M c (((i.val + 1 : ℕ) : ℝ) * (b / (M : ℝ))) =
        ∑ j : Fin (M - 1), Matrix.discreteSineMode (M - 1) j i * c j := fun i ↦ by
    rw [sinePoly_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.discreteSineMode_apply, hm1, mul_comm (c j)]
    congr 2; push_cast; field_simp [hb, hM_ne]
  constructor
  · intro hall i
    let k : Fin (2 * M) := ⟨M + (i.val + 1), by omega⟩
    have hnode : oddPeriodicGridNode b M k.val = ((i.val + 1 : ℕ) : ℝ) * (b / (M : ℝ)) := by
      rw [oddPeriodicGridNode_apply]; dsimp [k]; push_cast; field_simp [hM_ne]; ring
    have hk := hall k; rwa [hnode, h_eval_pos i] at hk
  · intro hhalf k
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · rw [show oddPeriodicGridNode b M k.val = -b by simp [oddPeriodicGridNode_apply, hk0],
        (odd_periodic_eval_at_end hp_odd hp_per).2, (odd_periodic_eval_at_end hodd hper).2]
    · rcases lt_trichotomy k.val M with hlt | hkeq | hgt
      · let i : Fin (M - 1) := ⟨M - k.val - 1, by omega⟩
        have hnode : oddPeriodicGridNode b M k.val = -(((i.val + 1 : ℕ) : ℝ) * (b / (M : ℝ))) := by
          rw [show k.val = M - (i.val + 1) by dsimp [i]; omega, oddPeriodicGridNode_apply,
            Nat.cast_sub (by omega)]; field_simp [hM_ne]; ring
        rw [hnode, hp_odd, hodd, h_eval_pos i, hhalf i]
      · rw [show oddPeriodicGridNode b M k.val = 0 by
            rw [hkeq, oddPeriodicGridNode_apply]; field_simp [hM_ne]; ring,
          hp_odd.map_zero, hodd.map_zero]
      · let i : Fin (M - 1) := ⟨k.val - M - 1, by omega⟩
        have hnode : oddPeriodicGridNode b M k.val = ((i.val + 1 : ℕ) : ℝ) * (b / (M : ℝ)) := by
          rw [show k.val = M + (i.val + 1) by dsimp [i]; omega, oddPeriodicGridNode_apply]
          push_cast; field_simp [hM_ne]; ring
        rw [hnode, h_eval_pos i, hhalf i]

/-- `sinePoly` with coefficients `oddSineInterpCoeff` interpolates any odd `2 * b`-periodic
function `f` at all `2 * M` equispaced grid nodes on `[-b, b)`. -/
theorem sinePoly_oddSineInterpCoeff_eq {b : ℝ} (hb : 0 < b) {M : ℕ} (hM : 1 ≤ M)
    {f : ℝ → ℝ} (hodd : Function.Odd f) (hper : Function.Periodic f (2 * b))
    (k : Fin (2 * M)) :
    sinePoly b M (oddSineInterpCoeff M (fun r ↦ f (oddPeriodicGridNode b M r.val)))
      (oddPeriodicGridNode b M k.val) = f (oddPeriodicGridNode b M k.val) := by
  refine (sinePoly_eq_at_all_nodes_iff hb.ne' hM hodd hper _).mpr (fun i ↦ ?_) k
  let w : Fin (M - 1) → ℝ := fun r ↦ f (((r.val + 1 : ℕ) : ℝ) * (b / (M : ℝ)))
  have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  have hsq : Real.sqrt (2 / (((M - 1 : ℕ) : ℝ) + 1)) *
      Real.sqrt (2 / (((M - 1 : ℕ) : ℝ) + 1)) = 2 / (M : ℝ) := by
    rw [Real.mul_self_sqrt (by positivity), hm1]
  have hcoeff : ∀ j : Fin (M - 1),
      oddSineInterpCoeff M (fun r ↦ f (oddPeriodicGridNode b M r.val)) j =
        Real.sqrt (2 / (((M - 1 : ℕ) : ℝ) + 1)) * (Matrix.dstOneMatrix (M - 1) *ᵥ w) j := fun j ↦ by
    rw [oddSineInterpCoeff_eq_posHalfGrid hb.ne' hM hodd j, ← hsq]
    simp only [Matrix.mulVec, dotProduct, Matrix.dstOneMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcomm : Matrix.discreteSineMode (M - 1) r j = Matrix.discreteSineMode (M - 1) j r := by
      simp only [Matrix.discreteSineMode_apply, mul_comm (j.val + 1)]
    rw [hcomm]; dsimp [w]; ring
  simp_rw [hcoeff]
  have hlhs : (∑ j : Fin (M - 1),
      Matrix.discreteSineMode (M - 1) j i *
        (Real.sqrt (2 / (((M - 1 : ℕ) : ℝ) + 1)) * (Matrix.dstOneMatrix (M - 1) *ᵥ w) j)) =
      (Matrix.dstOneMatrix (M - 1) *ᵥ (Matrix.dstOneMatrix (M - 1) *ᵥ w)) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.dstOneMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, Matrix.mulVec_mulVec, Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec]

/-- **Existence and uniqueness of odd `2 * b`-periodic sine trigonometric interpolation**. -/
theorem existsUnique_sinePoly_interp_of_odd_periodic {b : ℝ} {M : ℕ} (hb : 0 < b) (hM : 1 ≤ M)
    {f : ℝ → ℝ} (hodd : Function.Odd f) (hper : Function.Periodic f (2 * b)) :
    ∃! c : Fin (M - 1) → ℝ,
      ∀ k : Fin (2 * M),
        sinePoly b M c (oddPeriodicGridNode b M k.val) = f (oddPeriodicGridNode b M k.val) := by
  refine ⟨oddSineInterpCoeff M (fun r ↦ f (oddPeriodicGridNode b M r.val)),
    sinePoly_oddSineInterpCoeff_eq hb hM hodd hper, fun c hc ↦ ?_⟩
  let a := oddSineInterpCoeff M (fun r ↦ f (oddPeriodicGridNode b M r.val))
  have ha := (sinePoly_eq_at_all_nodes_iff hb.ne' hM hodd hper a).mp
    (sinePoly_oddSineInterpCoeff_eq hb hM hodd hper)
  have hc' := (sinePoly_eq_at_all_nodes_iff hb.ne' hM hodd hper c).mp hc
  have hQ : Matrix.dstOneMatrix (M - 1) *ᵥ c = Matrix.dstOneMatrix (M - 1) *ᵥ a := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.dstOneMatrix_apply]
    have h1 : ∀ d : Fin (M - 1) → ℝ,
        (∑ j : Fin (M - 1),
          Real.sqrt (2 / (((M - 1 : ℕ) : ℝ) + 1)) * Matrix.discreteSineMode (M - 1) j i * d j) =
        Real.sqrt (2 / (((M - 1 : ℕ) : ℝ) + 1)) *
          ∑ j : Fin (M - 1), Matrix.discreteSineMode (M - 1) j i * d j := fun d ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1 c, h1 a, hc' i, ha i]
  calc c = (Matrix.dstOneMatrix (M - 1) * Matrix.dstOneMatrix (M - 1)) *ᵥ c := by
          rw [Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec]
    _ = Matrix.dstOneMatrix (M - 1) *ᵥ (Matrix.dstOneMatrix (M - 1) *ᵥ c) := by
          rw [Matrix.mulVec_mulVec]
    _ = Matrix.dstOneMatrix (M - 1) *ᵥ (Matrix.dstOneMatrix (M - 1) *ᵥ a) := by rw [hQ]
    _ = a := by rw [Matrix.mulVec_mulVec, Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec]

/-- Smooth plateau cut-off equal to `1` on `[s, e]` and `0` outside `(s - δ, e + δ)` (`0 < δ`). -/
noncomputable def smoothCutoff (s e δ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (s - δ)) / δ) * Real.smoothTransition (((e + δ) - x) / δ)

theorem smoothCutoff_def (s e δ : ℝ) :
    smoothCutoff s e δ =
      fun x ↦ Real.smoothTransition ((x - (s - δ)) / δ) *
        Real.smoothTransition (((e + δ) - x) / δ) := rfl

@[simp, grind =]
theorem smoothCutoff_apply (s e δ x : ℝ) :
    smoothCutoff s e δ x =
      Real.smoothTransition ((x - (s - δ)) / δ) *
        Real.smoothTransition (((e + δ) - x) / δ) := rfl

/-- `smoothCutoff s e δ` is `C^n` (in particular `C^∞`) on `ℝ`. -/
theorem contDiff_smoothCutoff {n : ℕ∞} (s e δ : ℝ) :
    ContDiff ℝ n (smoothCutoff s e δ) := by
  rw [smoothCutoff_def]
  exact ((Real.smoothTransition.contDiff (n := n)).comp
      ((contDiff_id.sub contDiff_const).div_const δ)).mul
    ((Real.smoothTransition.contDiff (n := n)).comp
      ((contDiff_const.sub contDiff_id).div_const δ))

/-- On `[s, e]`, `smoothCutoff s e δ` evaluates to `1` whenever `0 < δ`. -/
theorem smoothCutoff_eq_one_of_mem_Icc {s e δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Set.Icc s e) :
    smoothCutoff s e δ x = 1 := by
  rw [smoothCutoff_apply,
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith [hx.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith [hx.2])), mul_one]

/-- Below `s - δ`, `smoothCutoff s e δ` vanishes whenever `0 < δ`. -/
theorem smoothCutoff_eq_zero_of_le {s e δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ s - δ) :
    smoothCutoff s e δ x = 0 := by
  rw [smoothCutoff_apply,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
    zero_mul]

/-- Above `e + δ`, `smoothCutoff s e δ` vanishes whenever `0 < δ`. -/
theorem smoothCutoff_eq_zero_of_ge {s e δ x : ℝ} (hδ : 0 < δ) (hx : e + δ ≤ x) :
    smoothCutoff s e δ x = 0 := by
  rw [smoothCutoff_apply]
  have h2 : Real.smoothTransition (((e + δ) - x) / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  rw [h2, mul_zero]

/-- Odd `2 * b`-periodic extension of `g : ℝ → ℝ` from `[0, b]` to `ℝ`. -/
noncomputable def oddPeriodicExtend (b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  let w : ℝ := x - (⌊(x + b) / (2 * b)⌋ : ℝ) * (2 * b)
  if w < 0 then -g (-w) else g w

theorem oddPeriodicExtend_def (b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    oddPeriodicExtend b g x =
      (let w : ℝ := x - (⌊(x + b) / (2 * b)⌋ : ℝ) * (2 * b)
       if w < 0 then -g (-w) else g w) := rfl

/-- `oddPeriodicExtend b g` is `2 * b`-periodic whenever `b ≠ 0`. -/
theorem periodic_oddPeriodicExtend {b : ℝ} (hb : b ≠ 0) (g : ℝ → ℝ) :
    Function.Periodic (oddPeriodicExtend b g) (2 * b) := fun x ↦ by
  have hw : x + 2 * b - (⌊(x + 2 * b + b) / (2 * b)⌋ : ℝ) * (2 * b) =
      x - (⌊(x + b) / (2 * b)⌋ : ℝ) * (2 * b) := by
    rw [show (x + 2 * b + b) / (2 * b) = (x + b) / (2 * b) + 1 by field_simp; ring,
      Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
  simp only [oddPeriodicExtend_def, hw]

/-- On `[0, b]`, `oddPeriodicExtend b g` agrees with `g` whenever `0 < b` and `g b = 0`. -/
theorem oddPeriodicExtend_eq_of_mem_Icc {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hgb : g b = 0)
    {x : ℝ} (hx : x ∈ Set.Icc 0 b) : oddPeriodicExtend b g x = g x := by
  rcases lt_or_eq_of_le hx.2 with hlt | hxb
  · have hfl : ⌊(x + b) / (2 * b)⌋ = 0 := by
      rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
      exact ⟨div_nonneg (by linarith [hx.1]) (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith)⟩
    simp only [oddPeriodicExtend_def, hfl, Int.cast_zero, zero_mul, sub_zero,
      ite_eq_right (not_lt.mpr hx.1)]
  · subst x
    have hw : b - (⌊(b + b) / (2 * b)⌋ : ℝ) * (2 * b) = -b := by
      rw [show (b + b) / (2 * b) = 1 by field_simp [hb.ne']; ring, Int.floor_one, Int.cast_one]
      ring
    simp only [oddPeriodicExtend_def, hw, ite_eq_left (neg_lt_zero.mpr hb), neg_neg, hgb, neg_zero]

/-- Whenever `0 < b`, `g 0 = 0`, and `g b = 0`, `oddPeriodicExtend b g` is odd on `ℝ`. -/
theorem odd_oddPeriodicExtend {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hg0 : g 0 = 0) (hgb : g b = 0) :
    Function.Odd (oddPeriodicExtend b g) := by
  have hper := periodic_oddPeriodicExtend hb.ne' g
  have hfund : ∀ y ∈ Set.Ico (-b) b,
      oddPeriodicExtend b g (-y) = -oddPeriodicExtend b g y := fun y hy ↦ by
    have hfl_y : ⌊(y + b) / (2 * b)⌋ = 0 := by
      rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
      exact ⟨div_nonneg (by linarith [hy.1]) (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith [hy.2])⟩
    have hey : oddPeriodicExtend b g y = if y < 0 then -g (-y) else g y := by
      simp only [oddPeriodicExtend_def, hfl_y, Int.cast_zero, zero_mul, sub_zero]
    rcases eq_or_lt_of_le hy.1 with hyb | hgt_nb
    · subst y
      rw [neg_neg, hey, ite_eq_left (neg_lt_zero.mpr hb), neg_neg, neg_neg, hgb,
        oddPeriodicExtend_eq_of_mem_Icc hb hgb ⟨hb.le, le_rfl⟩, hgb]
    · rcases lt_trichotomy y 0 with hyn | rfl | hyp
      · rw [hey, ite_eq_left hyn, neg_neg]
        exact oddPeriodicExtend_eq_of_mem_Icc hb hgb ⟨by linarith, by linarith⟩
      · simp [hey, hg0]
      · have hfl_ny : ⌊(-y + b) / (2 * b)⌋ = 0 := by
          rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
          exact ⟨div_nonneg (by linarith [hy.2]) (by positivity),
            (div_lt_one (by positivity)).mpr (by linarith)⟩
        rw [hey, ite_eq_right (not_lt.mpr hyp.le)]
        simp only [oddPeriodicExtend_def, hfl_ny, Int.cast_zero, zero_mul, sub_zero,
          ite_eq_left (neg_lt_zero.mpr hyp), neg_neg]
  intro x
  let m : ℤ := ⌊(x + b) / (2 * b)⌋
  let y : ℝ := x - (m : ℝ) * (2 * b)
  have h2b_pos : 0 < 2 * b := by positivity
  have hy_mem : y ∈ Set.Ico (-b) b := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((x + b) / (2 * b))) h2b_pos.le
    have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((x + b) / (2 * b))) h2b_pos
    rw [div_mul_cancel₀ _ h2b_pos.ne'] at h1 h2
    exact ⟨by dsimp [y, m] at *; linarith, by dsimp [y, m] at *; linarith⟩
  have hx : oddPeriodicExtend b g x = oddPeriodicExtend b g y := by
    have h := hper.int_mul m y; rwa [show y + (m : ℝ) * (2 * b) = x by dsimp [y]; ring] at h
  have hnx : oddPeriodicExtend b g (-x) = oddPeriodicExtend b g (-y) := by
    have h := hper.int_mul (-m) (-y)
    rwa [Int.cast_neg, show -y + -(m : ℝ) * (2 * b) = -x by dsimp [y]; ring] at h
  rw [hnx, hx, hfund y hy_mem]

end OddSineInterp

end SineCollocation
