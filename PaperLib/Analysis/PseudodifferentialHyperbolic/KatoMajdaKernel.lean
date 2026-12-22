/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaMollifier
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSymbol
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# First-Moment Bessel Kernel Bounds and Elementary Helpers for Kato–Majda

This module provides the elementary harmonic-analysis helpers and uniform Bessel kernel estimates
used across `KatoMajdaParaproduct`, `KatoMajdaCommutator`, and `KatoMajdaMoser`:

1. **Elementary helpers & `C₀ · L²` pairing**: discrete Schur's test (`schur_test_sum_sq`),
   pointwise dyadic `M`-split lemma (`sum_mul_le_of_dyadic_bounds`), continuous bilinear
   `C₀ · L² → L²` multiplication (`c0MulLp`), and continuous gradient `C₀`-seminorm `kmGradBound`.

2. **First-moment Bessel kernel bounds**: alongside TauCeti's `L¹` kernel estimate
   `TauCeti.exists_integral_norm_fourierInv_one_add_norm_sq_rpow_mul_le`, we prove the
   corresponding first-moment bound `∫ ‖x‖ ‖𝓕⁻ (⟨·⟩^s χ) x‖ dx ≤ C R^(s - 1)` and instantiate both
   uniformly for the mollified enlarged cutoffs `χ_{j, ε}(ξ) = φ(ε ξ) Ψ_{3, j}(ξ)` across all
   `j ∈ ℕ` and `ε ∈ [0, 1]`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Filter Topology BesselPotentialSpace
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff LineDeriv RealInnerProductSpace

namespace TauCeti

/-! ### Section 1: Elementary Real-Analysis Helpers and `C₀ · L²` Pairing -/

section ElementaryHelpers

/-- **Discrete Schur's test** on finite index sets: if a nonnegative kernel `K : ι → κ → ℝ` has
row sums bounded by `A ≥ 0` and column sums bounded by `B`, then
`∑ i ∈ s, (∑ j ∈ t, K i j * b j) ^ 2 ≤ A * B * ∑ j ∈ t, b j ^ 2`. -/
theorem schur_test_sum_sq {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (K : ι → κ → ℝ) (b : κ → ℝ) {A B : ℝ} (hA0 : 0 ≤ A)
    (hK : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ K i j)
    (hrow : ∀ i ∈ s, ∑ j ∈ t, K i j ≤ A)
    (hcol : ∀ j ∈ t, ∑ i ∈ s, K i j ≤ B) :
    ∑ i ∈ s, (∑ j ∈ t, K i j * b j) ^ 2 ≤ A * B * ∑ j ∈ t, b j ^ 2 := by
  have hstep : ∀ i ∈ s, (∑ j ∈ t, K i j * b j) ^ 2 ≤
      (∑ j ∈ t, K i j) * (∑ j ∈ t, K i j * b j ^ 2) := fun i hi ↦ by
    have hsplit : ∑ j ∈ t, K i j * b j =
        ∑ j ∈ t, Real.sqrt (K i j) * (Real.sqrt (K i j) * b j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hK i hi j hj)]
    rw [hsplit]
    refine (Finset.sum_mul_sq_le_sq_mul_sq t (fun j ↦ Real.sqrt (K i j))
      (fun j ↦ Real.sqrt (K i j) * b j)).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ Real.sq_sqrt (hK i hi j hj)
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hK i hi j hj)]
  calc ∑ i ∈ s, (∑ j ∈ t, K i j * b j) ^ 2
      ≤ ∑ i ∈ s, A * (∑ j ∈ t, K i j * b j ^ 2) := by
        refine Finset.sum_le_sum fun i hi ↦ (hstep i hi).trans ?_
        exact mul_le_mul_of_nonneg_right (hrow i hi)
          (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hK i hi j hj) (sq_nonneg _))
    _ = A * ∑ j ∈ t, (∑ i ∈ s, K i j) * b j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    _ ≤ A * ∑ j ∈ t, B * b j ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) hA0
        exact mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg _)
    _ = A * B * ∑ j ∈ t, b j ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]

/-- **Pointwise dyadic `M`-split lemma** for the high-high commutator remainder: for `s > 1`,
`0 ≤ a j ≤ A₀ 2^{-j}`, and `0 ≤ b j ≤ B₀ 2^{j s}` on `j ∈ Ico 1 N`,
`∑ j ∈ Ico 1 N, a j * b j ≤ C(s) * (A₀ * S_b + B₀ * S_a)`
where `S_a = √(∑ (2^{js} a j)²)` and `S_b = √(∑ (2^{-j} b j)²)`. -/
theorem sum_mul_le_of_dyadic_bounds {s : ℝ} (hs : 1 < s) (N : ℕ)
    {A₀ B₀ : ℝ} (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) {a b : ℕ → ℝ}
    (ha0 : ∀ j ∈ Finset.Ico 1 N, 0 ≤ a j)
    (hb0 : ∀ j ∈ Finset.Ico 1 N, 0 ≤ b j)
    (ha : ∀ j ∈ Finset.Ico 1 N, a j ≤ A₀ * ((2 : ℝ) ^ j)⁻¹)
    (hb : ∀ j ∈ Finset.Ico 1 N, b j ≤ B₀ * ((2 : ℝ) ^ j) ^ s) :
    ∑ j ∈ Finset.Ico 1 N, a j * b j ≤
      ((2 : ℝ) ^ (s - 1) / ((2 : ℝ) ^ (s - 1) - 1) + (2 : ℝ) ^ (s - 1)) *
        (A₀ * Real.sqrt (∑ j ∈ Finset.Ico 1 N, (((2 : ℝ) ^ j)⁻¹ * b j) ^ 2) +
          B₀ * Real.sqrt (∑ j ∈ Finset.Ico 1 N, (((2 : ℝ) ^ j) ^ s * a j) ^ 2)) := by
  set r : ℝ := (2 : ℝ) ^ (s - 1)
  have hs1 : 0 < s - 1 := by linarith
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two hs1
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hC0 : 0 ≤ r / (r - 1) + r := by positivity
  set Sa : ℝ := Real.sqrt (∑ j ∈ Finset.Ico 1 N, (((2 : ℝ) ^ j) ^ s * a j) ^ 2)
  set Sb : ℝ := Real.sqrt (∑ j ∈ Finset.Ico 1 N, (((2 : ℝ) ^ j)⁻¹ * b j) ^ 2)
  have hSa0 : 0 ≤ Sa := Real.sqrt_nonneg _
  have hSb0 : 0 ≤ Sb := Real.sqrt_nonneg _
  by_cases hzero : A₀ * B₀ = 0 ∨ Sa * Sb = 0
  · have hterm : ∀ j ∈ Finset.Ico 1 N, a j * b j = 0 := fun j hj ↦ by
      rcases hzero with hAB | hSS
      · rcases mul_eq_zero.mp hAB with rfl | rfl
        · have : a j = 0 := le_antisymm (by simpa using ha j hj) (ha0 j hj)
          rw [this, zero_mul]
        · have : b j = 0 := le_antisymm (by simpa using hb j hj) (hb0 j hj)
          rw [this, mul_zero]
      · rcases mul_eq_zero.mp hSS with hSa | hSb
        · have hsum0 : ∑ k ∈ Finset.Ico 1 N, (((2 : ℝ) ^ k) ^ s * a k) ^ 2 = 0 :=
            (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hSa
          have hk0 : (((2 : ℝ) ^ j) ^ s * a j) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j hj
          have haj : a j = 0 := by
            rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hk0) with h1 | h2
            · exact absurd h1 (Real.rpow_pos_of_pos (by positivity) _).ne'
            · exact h2
          rw [haj, zero_mul]
        · have hsum0 : ∑ k ∈ Finset.Ico 1 N, (((2 : ℝ) ^ k)⁻¹ * b k) ^ 2 = 0 :=
            (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hSb
          have hk0 : (((2 : ℝ) ^ j)⁻¹ * b j) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j hj
          have hbj : b j = 0 := by
            rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hk0) with h1 | h2
            · exact absurd h1 (inv_ne_zero (by positivity))
            · exact h2
          rw [hbj, mul_zero]
    rw [Finset.sum_eq_zero hterm]
    exact mul_nonneg hC0 (add_nonneg (mul_nonneg hA₀ hSb0) (mul_nonneg hB₀ hSa0))
  · push Not at hzero
    have hAB_pos : 0 < A₀ * B₀ := lt_of_le_of_ne (mul_nonneg hA₀ hB₀) (Ne.symm hzero.1)
    have hSS_pos : 0 < Sa * Sb := lt_of_le_of_ne (mul_nonneg hSa0 hSb0) (Ne.symm hzero.2)
    set t : ℝ := Real.sqrt (Sa * Sb / (A₀ * B₀))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hSS_pos hAB_pos)
    set lt2 : ℝ := Real.log t / Real.log 2
    have htwo_lt2 : (2 : ℝ) ^ lt2 = t := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      rw [show Real.log 2 * lt2 = Real.log t by dsimp only [lt2]; field_simp,
        Real.exp_log ht_pos]
    set M : ℤ := ⌊lt2 / (s - 1)⌋
    have hM_le : (M : ℝ) * (s - 1) ≤ lt2 := (le_div_iff₀ hs1).mp (Int.floor_le _)
    have hM_lt : lt2 < ((M : ℝ) + 1) * (s - 1) := (div_lt_iff₀ hs1).mp (Int.lt_floor_add_one _)
    have hrM_le : (2 : ℝ) ^ ((M : ℝ) * (s - 1)) ≤ t := by
      calc (2 : ℝ) ^ ((M : ℝ) * (s - 1))
          ≤ (2 : ℝ) ^ lt2 := Real.rpow_le_rpow_of_exponent_le one_le_two hM_le
        _ = t := htwo_lt2
    have ht_le : t ≤ r * (2 : ℝ) ^ ((M : ℝ) * (s - 1)) := by
      calc t = (2 : ℝ) ^ lt2 := htwo_lt2.symm
        _ ≤ (2 : ℝ) ^ (((M : ℝ) + 1) * (s - 1)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hM_lt.le
        _ = (2 : ℝ) ^ ((M : ℝ) * (s - 1) + (s - 1)) := by ring_nf
        _ = (2 : ℝ) ^ ((M : ℝ) * (s - 1)) * r := Real.rpow_add zero_lt_two _ _
        _ = r * (2 : ℝ) ^ ((M : ℝ) * (s - 1)) := mul_comm _ _
    set s₁ : Finset ℕ := (Finset.Ico 1 N).filter fun j : ℕ ↦ (j : ℤ) ≤ M
    set s₂ : Finset ℕ := (Finset.Ico 1 N).filter fun j : ℕ ↦ ¬((j : ℤ) ≤ M)
    have hpart : ∑ j ∈ Finset.Ico 1 N, a j * b j =
        (∑ j ∈ s₁, a j * b j) + (∑ j ∈ s₂, a j * b j) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlow : ∑ j ∈ s₁, a j * b j ≤
        (r / (r - 1)) * (A₀ * B₀) * (2 : ℝ) ^ ((M : ℝ) * (s - 1)) := by
      have hterm : ∀ j ∈ s₁, a j * b j ≤ A₀ * B₀ * r ^ j := fun j hj ↦ by
        have hjI := (Finset.mem_filter.mp hj).1
        calc a j * b j ≤ (A₀ * ((2 : ℝ) ^ j)⁻¹) * (B₀ * ((2 : ℝ) ^ j) ^ s) :=
              mul_le_mul (ha j hjI) (hb j hjI) (hb0 j hjI) (by positivity)
          _ = A₀ * B₀ * (((2 : ℝ) ^ j) ^ s / (2 : ℝ) ^ j) := by ring
          _ = A₀ * B₀ * r ^ j := by
              congr 1
              rw [← Real.rpow_sub_one (by positivity : ((2 : ℝ) ^ j) ≠ 0),
                ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_natCast r j, ← Real.rpow_mul zero_le_two]
              congr 1; ring
      have hgeom : ∑ j ∈ s₁, r ^ j ≤ (r / (r - 1)) * (2 : ℝ) ^ ((M : ℝ) * (s - 1)) := by
        by_cases hM1 : M < 1
        · have hemp : s₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun j hj ↦ by
            have := (Finset.mem_Ico.mp hj).1
            omega
          rw [hemp, Finset.sum_empty]
          positivity
        · push Not at hM1
          set M' : ℕ := M.toNat
          have hM' : (M' : ℝ) = (M : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega)
          have hsub : s₁ ⊆ Finset.range (M' + 1) := fun j hj ↦ by
            have hle := (Finset.mem_filter.mp hj).2
            rw [Finset.mem_range]
            omega
          calc ∑ j ∈ s₁, r ^ j ≤ ∑ j ∈ Finset.range (M' + 1), r ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0.le _
            _ = (r ^ (M' + 1) - 1) / (r - 1) := geom_sum_eq hr1.ne' (M' + 1)
            _ ≤ r ^ (M' + 1) / (r - 1) :=
                div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hr1).le
            _ = (r / (r - 1)) * r ^ M' := by rw [pow_succ]; ring
            _ = (r / (r - 1)) * (2 : ℝ) ^ ((M : ℝ) * (s - 1)) := by
                congr 1
                rw [← Real.rpow_natCast r M', ← Real.rpow_mul zero_le_two, hM', mul_comm]
      calc ∑ j ∈ s₁, a j * b j ≤ ∑ j ∈ s₁, A₀ * B₀ * r ^ j := Finset.sum_le_sum hterm
        _ = A₀ * B₀ * ∑ j ∈ s₁, r ^ j := (Finset.mul_sum ..).symm
        _ ≤ A₀ * B₀ * ((r / (r - 1)) * (2 : ℝ) ^ ((M : ℝ) * (s - 1))) :=
            mul_le_mul_of_nonneg_left hgeom hAB_pos.le
        _ = (r / (r - 1)) * (A₀ * B₀) * (2 : ℝ) ^ ((M : ℝ) * (s - 1)) := by ring
    have hhigh : ∑ j ∈ s₂, a j * b j ≤
        ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ * (Sa * Sb) := by
      have hterm : ∀ j ∈ s₂, a j * b j ≤
          ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ *
            ((((2 : ℝ) ^ j) ^ s * a j) * (((2 : ℝ) ^ j)⁻¹ * b j)) := fun j hj ↦ by
        have hjI := (Finset.mem_filter.mp hj).1
        have hMj : (M : ℝ) ≤ (j : ℝ) := by
          have : M < (j : ℤ) := not_le.mp (Finset.mem_filter.mp hj).2
          exact_mod_cast this.le
        have hpow : (2 : ℝ) ^ ((M : ℝ) * (s - 1)) ≤ ((2 : ℝ) ^ j) ^ (s - 1) := by
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_right hMj hs1.le)
        have hinv : (((2 : ℝ) ^ j) ^ (s - 1))⁻¹ ≤ ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) hpow
        have hid : a j * b j = (((2 : ℝ) ^ j) ^ (s - 1))⁻¹ *
            ((((2 : ℝ) ^ j) ^ s * a j) * (((2 : ℝ) ^ j)⁻¹ * b j)) := by
          have h1 : ((2 : ℝ) ^ j) ^ (s - 1) = ((2 : ℝ) ^ j) ^ s * ((2 : ℝ) ^ j)⁻¹ :=
            Real.rpow_sub_one (by positivity) s
          have hpos : (0 : ℝ) < ((2 : ℝ) ^ j) ^ (s - 1) :=
            Real.rpow_pos_of_pos (by positivity) _
          rw [show ((((2 : ℝ) ^ j) ^ s * a j) * (((2 : ℝ) ^ j)⁻¹ * b j)) =
            (((2 : ℝ) ^ j) ^ s * ((2 : ℝ) ^ j)⁻¹) * (a j * b j) by ring, ← h1, ← mul_assoc,
            inv_mul_cancel₀ hpos.ne', one_mul]
        rw [hid]
        exact mul_le_mul_of_nonneg_right hinv
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (ha0 j hjI))
            (mul_nonneg (by positivity) (hb0 j hjI)))
      have hcs : ∑ j ∈ s₂, (((2 : ℝ) ^ j) ^ s * a j) * (((2 : ℝ) ^ j)⁻¹ * b j) ≤ Sa * Sb := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq s₂
          (fun j ↦ ((2 : ℝ) ^ j) ^ s * a j) (fun j ↦ ((2 : ℝ) ^ j)⁻¹ * b j)
        have hsub : s₂ ⊆ Finset.Ico 1 N := Finset.filter_subset _ _
        have hle1 : ∑ j ∈ s₂, (((2 : ℝ) ^ j) ^ s * a j) ^ 2 ≤ Sa ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        have hle2 : ∑ j ∈ s₂, (((2 : ℝ) ^ j)⁻¹ * b j) ^ 2 ≤ Sb ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        have hprod : (∑ j ∈ s₂, (((2 : ℝ) ^ j) ^ s * a j) * (((2 : ℝ) ^ j)⁻¹ * b j)) ^ 2 ≤
            (Sa * Sb) ^ 2 := by
          rw [mul_pow]
          exact hsq.trans (mul_le_mul hle1 hle2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (sq_nonneg _))
        exact le_of_sq_le_sq hprod (mul_nonneg hSa0 hSb0)
      calc ∑ j ∈ s₂, a j * b j
          ≤ ∑ j ∈ s₂, ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ *
              ((((2 : ℝ) ^ j) ^ s * a j) * (((2 : ℝ) ^ j)⁻¹ * b j)) := Finset.sum_le_sum hterm
        _ = ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ *
              ∑ j ∈ s₂, (((2 : ℝ) ^ j) ^ s * a j) * (((2 : ℝ) ^ j)⁻¹ * b j) :=
            (Finset.mul_sum ..).symm
        _ ≤ ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ * (Sa * Sb) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
    have hlow' : A₀ * B₀ * (2 : ℝ) ^ ((M : ℝ) * (s - 1)) ≤ Real.sqrt (A₀ * B₀ * (Sa * Sb)) := by
      calc A₀ * B₀ * (2 : ℝ) ^ ((M : ℝ) * (s - 1))
          ≤ A₀ * B₀ * t := mul_le_mul_of_nonneg_left hrM_le hAB_pos.le
        _ = Real.sqrt ((A₀ * B₀) ^ 2 * (Sa * Sb / (A₀ * B₀))) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hAB_pos.le]
        _ = Real.sqrt (A₀ * B₀ * (Sa * Sb)) := by
            congr 1; field_simp
    have hhigh' : ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ * (Sa * Sb) ≤
        r * Real.sqrt (A₀ * B₀ * (Sa * Sb)) := by
      have hinv : ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ ≤ r / t := by
        rw [le_div_iff₀ ht_pos, inv_mul_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)]
        exact ht_le.trans_eq (mul_comm _ _)
      calc ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ * (Sa * Sb)
          ≤ (r / t) * (Sa * Sb) := mul_le_mul_of_nonneg_right hinv hSS_pos.le
        _ = r * (Sa * Sb / t) := by ring
        _ = r * Real.sqrt (A₀ * B₀ * (Sa * Sb)) := by
            congr 1
            have ht2 : t ^ 2 = Sa * Sb / (A₀ * B₀) := Real.sq_sqrt (by positivity)
            have hsq_eq : (Sa * Sb / t) ^ 2 = A₀ * B₀ * (Sa * Sb) := by
              rw [div_pow, ht2]; field_simp
            rw [← Real.sqrt_sq (div_nonneg hSS_pos.le ht_pos.le), hsq_eq]
    have hamgm : Real.sqrt (A₀ * B₀ * (Sa * Sb)) ≤ A₀ * Sb + B₀ * Sa := by
      have hsq : Real.sqrt (A₀ * B₀ * (Sa * Sb)) ^ 2 ≤ (A₀ * Sb + B₀ * Sa) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (A₀ * Sb - B₀ * Sa)]
      exact le_of_sq_le_sq hsq (add_nonneg (mul_nonneg hA₀ hSb0) (mul_nonneg hB₀ hSa0))
    calc ∑ j ∈ Finset.Ico 1 N, a j * b j
        = (∑ j ∈ s₁, a j * b j) + (∑ j ∈ s₂, a j * b j) := hpart
      _ ≤ (r / (r - 1)) * (A₀ * B₀ * (2 : ℝ) ^ ((M : ℝ) * (s - 1))) +
            ((2 : ℝ) ^ ((M : ℝ) * (s - 1)))⁻¹ * (Sa * Sb) := by
          linarith [hlow, hhigh]
      _ ≤ (r / (r - 1)) * Real.sqrt (A₀ * B₀ * (Sa * Sb)) +
            r * Real.sqrt (A₀ * B₀ * (Sa * Sb)) :=
          add_le_add (mul_le_mul_of_nonneg_left hlow' (by positivity)) hhigh'
      _ = (r / (r - 1) + r) * Real.sqrt (A₀ * B₀ * (Sa * Sb)) := by ring
      _ ≤ (r / (r - 1) + r) * (A₀ * Sb + B₀ * Sa) :=
          mul_le_mul_of_nonneg_left hamgm hC0

/-- In any finite-dimensional real inner product space, `‖x‖ ≤ ∑ i, |⟪x, e i⟫|` for the standard
orthonormal basis `e`. -/
private lemma norm_le_sum_abs_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) :
    ‖x‖ ≤ ∑ i : Fin (Module.finrank ℝ E), |⟪x, stdOrthonormalBasis ℝ E i⟫| := by
  set e := stdOrthonormalBasis ℝ E
  have hsum_nonneg : 0 ≤ ∑ i : Fin (Module.finrank ℝ E), |⟪x, e i⟫| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine le_of_sq_le_sq ?_ hsum_nonneg
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), |⟪x, e i⟫| ^ 2 := by
    refine (e.sum_sq_inner_right x).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [sq_abs, real_inner_comm]
  rw [hsq]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      |⟪x, e i⟫| ^ 2 ≤ |⟪x, e i⟫| * ∑ j, |⟪x, e j⟫| := fun i _ ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ |⟪x, e j⟫|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      (abs_nonneg _)
  exact (Finset.sum_le_sum hle).trans_eq (by rw [← Finset.sum_mul, sq])

/-- Pointwise norm bound `‖a x‖ ≤ ‖a‖` for `a : C₀(E, ℂ)`. -/
private lemma norm_zeroAtInfty_apply_le {E : Type*} [NormedAddCommGroup E]
    (a : ZeroAtInftyContinuousMap E ℂ) (x : E) : ‖a x‖ ≤ ‖a‖ :=
  (a.toBCF.norm_coe_le_norm x).trans_eq a.norm_toBCF_eq_norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `L²` membership of the pointwise product of a `C₀(E, ℂ)` function and an `L²` function. -/
private lemma memLp_c0MulLp (a : ZeroAtInftyContinuousMap E ℂ)
    (h : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun x ↦ a x * (h : E → ℂ) x) 2 volume := by
  refine (Lp.memLp h).of_le_mul (c := ‖a‖)
    (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
    (.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_zeroAtInfty_apply_le a x) (norm_nonneg _)

/-- Underlying function for `c0MulLp`, kept separate to avoid unfolding inside `mkContinuous₂`. -/
private def c0MulLpFun (a : ZeroAtInftyContinuousMap E ℂ)
    (h : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  (memLp_c0MulLp a h).toLp (fun x ↦ a x * (h : E → ℂ) x)

/-- Almost-everywhere evaluation of `c0MulLpFun`. -/
private lemma coeFn_c0MulLpFun (a : ZeroAtInftyContinuousMap E ℂ)
    (h : Lp ℂ 2 (volume : Measure E)) :
    (c0MulLpFun a h : E → ℂ) =ᵐ[volume] fun x ↦ a x * (h : E → ℂ) x :=
  (memLp_c0MulLp a h).coeFn_toLp

/-- `L²` norm bound for `c0MulLpFun`. -/
private lemma norm_c0MulLpFun_le (a : ZeroAtInftyContinuousMap E ℂ)
    (h : Lp ℂ 2 (volume : Measure E)) :
    ‖c0MulLpFun a h‖ ≤ ‖a‖ * ‖h‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm (c0MulLpFun a h : E → ℂ) 2 volume ≤
      ENNReal.ofReal ‖a‖ * eLpNorm (h : E → ℂ) 2 volume := by
    rw [eLpNorm_congr_ae (coeFn_c0MulLpFun a h)]
    calc eLpNorm (fun x ↦ a x * (h : E → ℂ) x) 2 volume
        ≤ eLpNorm (‖a‖ • (h : E → ℂ)) 2 volume :=
          eLpNorm_mono_ae (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
            (.of_forall fun x ↦ by
              simp only [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg (norm_nonneg a)]
              exact mul_le_mul_of_nonneg_right (norm_zeroAtInfty_apply_le a x) (norm_nonneg _))
      _ = ENNReal.ofReal ‖a‖ * eLpNorm (h : E → ℂ) 2 volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg a)]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp h).eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg a)] at h2

/-- Additivity of `c0MulLpFun` in the `L²` argument. -/
private lemma c0MulLpFun_add_right (a : ZeroAtInftyContinuousMap E ℂ)
    (h₁ h₂ : Lp ℂ 2 (volume : Measure E)) :
    c0MulLpFun a (h₁ + h₂) = c0MulLpFun a h₁ + c0MulLpFun a h₂ := Lp.ext <| by
  filter_upwards [coeFn_c0MulLpFun a (h₁ + h₂), Lp.coeFn_add h₁ h₂,
    Lp.coeFn_add (c0MulLpFun a h₁) (c0MulLpFun a h₂),
    coeFn_c0MulLpFun a h₁, coeFn_c0MulLpFun a h₂] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h2 h3
  rw [h1, h2, h3, h4, h5, mul_add]

/-- Scalar homogeneity of `c0MulLpFun` in the `L²` argument. -/
private lemma c0MulLpFun_smul_right (a : ZeroAtInftyContinuousMap E ℂ) (c : ℂ)
    (h : Lp ℂ 2 (volume : Measure E)) :
    c0MulLpFun a (c • h) = c • c0MulLpFun a h := Lp.ext <| by
  filter_upwards [coeFn_c0MulLpFun a (c • h), Lp.coeFn_smul c h,
    Lp.coeFn_smul c (c0MulLpFun a h), coeFn_c0MulLpFun a h] with x h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h2 h3 ⊢
  rw [h1, h2, h3, h4]; ring

/-- Additivity of `c0MulLpFun` in the `C₀` argument. -/
private lemma c0MulLpFun_add_left (a₁ a₂ : ZeroAtInftyContinuousMap E ℂ)
    (h : Lp ℂ 2 (volume : Measure E)) :
    c0MulLpFun (a₁ + a₂) h = c0MulLpFun a₁ h + c0MulLpFun a₂ h := Lp.ext <| by
  filter_upwards [coeFn_c0MulLpFun (a₁ + a₂) h,
    Lp.coeFn_add (c0MulLpFun a₁ h) (c0MulLpFun a₂ h),
    coeFn_c0MulLpFun a₁ h, coeFn_c0MulLpFun a₂ h] with x h1 h2 h3 h4
  simp only [Pi.add_apply] at h2 ⊢
  rw [h1, h2, h3, h4, FunLike.coe_add, Pi.add_apply, add_mul]

/-- Scalar homogeneity of `c0MulLpFun` in the `C₀` argument. -/
private lemma c0MulLpFun_smul_left (c : ℂ) (a : ZeroAtInftyContinuousMap E ℂ)
    (h : Lp ℂ 2 (volume : Measure E)) :
    c0MulLpFun (c • a) h = c • c0MulLpFun a h := Lp.ext <| by
  filter_upwards [coeFn_c0MulLpFun (c • a) h,
    Lp.coeFn_smul c (c0MulLpFun a h), coeFn_c0MulLpFun a h] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
  rw [h1, h2, h3, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Continuous bilinear pointwise multiplication `C₀(E, ℂ) →L[ℂ] L²(E, ℂ) →L[ℂ] L²(E, ℂ)`. -/
def c0MulLp : ZeroAtInftyContinuousMap E ℂ →L[ℂ]
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearMap.mkContinuous₂
    { toFun a :=
        { toFun := c0MulLpFun a
          map_add' := c0MulLpFun_add_right a
          map_smul' := c0MulLpFun_smul_right a }
      map_add' a₁ a₂ := LinearMap.ext (c0MulLpFun_add_left a₁ a₂)
      map_smul' c a := LinearMap.ext (c0MulLpFun_smul_left c a) }
    1 fun a h ↦ by
      change ‖c0MulLpFun a h‖ ≤ 1 * ‖a‖ * ‖h‖
      rw [one_mul]
      exact norm_c0MulLpFun_le a h

/-- Almost-everywhere evaluation of `c0MulLp`. -/
theorem coeFn_c0MulLp (a : ZeroAtInftyContinuousMap E ℂ) (h : Lp ℂ 2 (volume : Measure E)) :
    (c0MulLp a h : E → ℂ) =ᵐ[volume] fun x ↦ a x * (h : E → ℂ) x :=
  coeFn_c0MulLpFun a h

/-- Norm bound for `c0MulLp`: `‖c0MulLp a h‖ ≤ ‖a‖ * ‖h‖`. -/
theorem norm_c0MulLp_le (a : ZeroAtInftyContinuousMap E ℂ) (h : Lp ℂ 2 (volume : Measure E)) :
    ‖c0MulLp a h‖ ≤ ‖a‖ * ‖h‖ :=
  norm_c0MulLpFun_le a h

/-- Continuous gradient `C₀`-seminorm on `H^s(E, ℂ)` for `dim E < 2 (s - 1)`, given by the sum of
the `C₀` norms of the directional derivatives along the standard orthonormal basis. -/
def kmGradBound {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1)) (u : H^{s}(E, ℂ)) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ‖toZeroAtInftyCLM hs1 (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i) u)‖

/-- Definitional unfolding of `kmGradBound`. -/
theorem kmGradBound_def {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1)) (u : H^{s}(E, ℂ)) :
    kmGradBound hs1 u = ∑ i : Fin (Module.finrank ℝ E),
      ‖toZeroAtInftyCLM hs1 (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i) u)‖ := by rfl

/-- `kmGradBound` is non-negative. -/
theorem kmGradBound_nonneg {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1)) (u : H^{s}(E, ℂ)) :
    0 ≤ kmGradBound hs1 u :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `kmGradBound` is continuous on `H^s(E, ℂ)`. -/
theorem continuous_kmGradBound {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1)) :
    Continuous (kmGradBound (E := E) hs1) := by
  unfold kmGradBound
  fun_prop

/-- On Schwartz functions `f : 𝓢(E, ℂ)`, `toZeroAtInftyCLM` agrees pointwise with `f`. -/
theorem toZeroAtInftyCLM_toBesselPotentialSpaceCLM_apply {r : ℝ}
    (hr : Module.finrank ℝ E < 2 * r) (f : 𝓢(E, ℂ)) (x : E) :
    toZeroAtInftyCLM hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 f) x = f x := by
  rw [toZeroAtInftyCLM_toBesselPotentialSpaceCLM hr f]
  rfl

/-- On Schwartz functions `f : 𝓢(E, ℂ)`, `‖f x‖ ≤ ‖toZeroAtInftyCLM hr (toBessel f)‖`. -/
theorem norm_schwartz_le_norm_toZeroAtInftyCLM {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (f : 𝓢(E, ℂ)) (x : E) :
    ‖f x‖ ≤ ‖toZeroAtInftyCLM hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 f)‖ := by
  rw [← toZeroAtInftyCLM_toBesselPotentialSpaceCLM_apply hr f x]
  exact norm_zeroAtInfty_apply_le _ x

/-- On Schwartz functions `f : 𝓢(E, ℂ)`, `‖fderiv ℝ f x‖ ≤ kmGradBound hs1 (toBessel f)`. -/
theorem norm_fderiv_schwartz_le_kmGradBound {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (f : 𝓢(E, ℂ)) (x : E) :
    ‖fderiv ℝ (f : E → ℂ) x‖ ≤ kmGradBound hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) := by
  set e := stdOrthonormalBasis ℝ E
  refine ContinuousLinearMap.opNorm_le_bound _ (kmGradBound_nonneg hs1 _) fun v ↦ ?_
  have hv : v = ∑ i : Fin (Module.finrank ℝ E), ⟪e i, v⟫ • e i := (e.sum_repr' v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [kmGradBound_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  have hinner : |⟪e i, v⟫| ≤ ‖v‖ := by
    calc |⟪e i, v⟫| ≤ ‖e i‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖v‖ := by rw [e.orthonormal.1 i, one_mul]
  have hderiv : fderiv ℝ (f : E → ℂ) x (e i) = (∂_{e i} f) x := by
    rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [hderiv, mul_comm]
  refine mul_le_mul ?_ hinner (abs_nonneg _) (norm_nonneg _)
  rw [besselLineDerivCLM_toBesselPotentialSpaceCLM]
  exact norm_schwartz_le_norm_toZeroAtInftyCLM hs1 (∂_{e i} f) x

end ElementaryHelpers

/-! ### Section 2: First-Moment Bessel Kernel Bound & Uniform Mollified Cutoffs -/

section KernelBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **First-moment kernel bound for Bessel-weighted dyadic symbols.** Companion to
`TauCeti.exists_integral_norm_fourierInv_one_add_norm_sq_rpow_mul_le`: if `2 N > dim E`, `a > 0`,
and `χ` is smooth with `a R² ≤ 1 + ‖ξ‖² ≤ b R²` on `tsupport χ` and `‖D^k χ‖ ≤ B k / R^k` for
`k ≤ N + 1`, then
`∫ x, ‖x‖ * ‖𝓕⁻ (⟨·⟩^s χ) x‖ dx ≤ C * R^(s - 1)`. -/
theorem exists_integral_norm_mul_norm_fourierInv_one_add_norm_sq_rpow_mul_le (s : ℝ) {a b : ℝ}
    (ha : 0 < a) {N : ℕ} (hN : Module.finrank ℝ E < 2 * N) (B : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (χ : E → ℝ), 0 < R → ContDiff ℝ ∞ χ →
      (∀ ξ ∈ tsupport χ, a * R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧ 1 + ‖ξ‖ ^ 2 ≤ b * R ^ 2) →
      (∀ k ≤ N + 1, ∀ ξ, ‖iteratedFDeriv ℝ k χ ξ‖ ≤ B k / R ^ k) →
      ∫ x : E, ‖x‖ * ‖𝓕⁻ (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * χ ξ : ℝ) : ℂ)) x‖ ≤
        C * R ^ (s - 1) := by
  set e := stdOrthonormalBasis ℝ E
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := ℂ) e hN
  choose Cw hCw using fun i ↦
    exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) (s / 2) i
  set W : ℝ := ∑ i ∈ Finset.range (N + 2), max (Cw i) 0
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hW : ∀ i ≤ N + 1, ∀ ξ : E,
      ‖iteratedFDeriv ℝ i (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) ξ‖ ≤
        W * (1 + ‖ξ‖ ^ 2) ^ ((s - (i : ℝ)) / 2) := fun i hi ξ ↦ by
    refine (hCw i ξ).trans ?_
    rw [sub_div]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact (le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (Cw j) 0) (Finset.mem_range.mpr (by omega)))
  obtain ⟨K₀, hK₀, hKχ⟩ := exists_norm_iteratedFDeriv_cutoff_smul_le
    (E := E) (G := ℝ) (N + 1) s (b := b) ha B
  obtain ⟨K, hK, hK_eq⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = K₀ * W := ⟨K₀ * W, mul_nonneg hK₀ hW0, rfl⟩
  refine ⟨(Module.finrank ℝ E : ℝ) * (2 * Real.pi)⁻¹ * (C₀ * (K * (Real.sqrt b + 1) ^ N)),
    by positivity, fun R χ hR hχ hsupp hB ↦ ?_⟩
  have hKχ : ∀ k ≤ N + 1, ∀ ξ, ‖iteratedFDeriv ℝ k
      (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) * χ ξ) ξ‖ ≤ K * R ^ s / R ^ k := fun k hk ξ ↦ by
    simpa only [hK_eq, smul_eq_mul, mul_comm (χ _)] using
      hKχ (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) W (contDiff_one_add_norm_sq_rpow (E := E) (s / 2))
        hW R χ hR (hχ.of_le (by exact_mod_cast le_top)) hsupp hB k hk ξ
  set g : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) * χ ξ
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ξ ↦ by positivity).mul hχ
  set t : ℝ := (Real.sqrt b + 1) * R
  have ht : 0 < t := by positivity
  have hball : tsupport χ ⊆ closedBall 0 t := fun ξ hξ ↦ by
    have h := hsupp ξ hξ
    have hb : 0 ≤ b := nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2).trans
      h.2) (by positivity)
    have hξR : ‖ξ‖ ≤ Real.sqrt b * R := by
      rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_sq hR.le, ← Real.sqrt_mul hb]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [mem_closedBall_zero_iff]
    nlinarith
  have hcs : HasCompactSupport χ :=
    (isCompact_closedBall (0 : E) t).of_isClosed_subset (isClosed_tsupport χ) hball
  set σ : 𝓢(E, ℂ) := (hcs.mul_left.comp_left Complex.ofReal_zero : HasCompactSupport
    fun ξ ↦ (g ξ : ℂ)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hσ : ⇑σ = fun ξ ↦ (g ξ : ℂ) := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hσD (k : ℕ) (ξ : E) : ‖iteratedFDeriv ℝ k σ ξ‖ = ‖iteratedFDeriv ℝ k g ξ‖ := by
    rw [hσ]
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast le_top)
  have hσ_tsupp : tsupport (σ : E → ℂ) ⊆ closedBall 0 t := by
    refine closure_minimal (fun ξ hξ ↦ hball (subset_tsupport _ ?_)) isClosed_closedBall
    rw [Function.mem_support] at hξ ⊢
    intro hχξ
    simp [hσ, g, hχξ] at hξ
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      ∫ x : E, |⟪x, e i⟫| * ‖𝓕⁻ (σ : E → ℂ) x‖ ≤
        (2 * Real.pi)⁻¹ * (C₀ * (K * (Real.sqrt b + 1) ^ N * R ^ (s - 1))) := fun i ↦ by
    set σi : 𝓢(E, ℂ) := ∂_{e i} σ
    have hσi_supp : Function.support σi ⊆ closedBall 0 t := by
      intro ξ hξ
      refine hσ_tsupp ?_
      by_contra hnot
      apply hξ
      have h0 : (σ : E → ℂ) =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      change (∂_{e i} σ) ξ = 0
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h0.fderiv_eq,
        show (0 : E → ℂ) = Function.const E 0 from rfl, fderiv_const]
      simp
    have hσi_A (ξ : E) : ‖σi ξ‖ ≤ K * (Real.sqrt b + 1) ^ N * R ^ (s - 1) := by
      have h1 : ‖σi ξ‖ ≤ ‖iteratedFDeriv ℝ 1 σ ξ‖ := by
        have hv : σi ξ = (∂^{fun _ : Fin 1 ↦ e i} σ) ξ := by
          rw [LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp]
          simp [σi]
        rw [hv, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
        refine ((iteratedFDeriv ℝ 1 σ ξ).le_opNorm _).trans_eq ?_
        simp [e.orthonormal.1 i]
      refine h1.trans ?_
      rw [hσD 1 ξ]
      refine (hKχ 1 (by omega) ξ).trans ?_
      rw [pow_one, mul_div_assoc, ← Real.rpow_sub_one hR.ne', mul_right_comm]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_left (Real.sqrt_nonneg b)))
    have hσi_N (j : Fin (Module.finrank ℝ E)) (ξ : E) :
        ‖(∂_{e j})^[N] σi ξ‖ ≤ K * (Real.sqrt b + 1) ^ N * R ^ (s - 1) / t ^ N := by
      let v : Fin (N + 1) → E := Fin.snoc (fun _ ↦ e j) (e i)
      have hv : (∂_{e j})^[N] σi ξ = (∂^{v} σ) ξ := by
        rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp]
        have hs : ∂^{v} σ = ∂^{fun _ : Fin N ↦ e j} (∂_{e i} σ) := by
          rw [LineDeriv.iteratedLineDerivOp_succ_right]
          simp [v]
        rw [hs]
      rw [hv, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      refine ((iteratedFDeriv ℝ (N + 1) σ ξ).le_opNorm _).trans ?_
      have hprod : ∏ m : Fin (N + 1), ‖v m‖ = 1 := by
        refine Finset.prod_eq_one fun m _ ↦ ?_
        refine Fin.lastCases ?_ (fun k ↦ ?_) m <;> simp [v, e.orthonormal.1]
      rw [hprod, mul_one, hσD (N + 1) ξ]
      refine (hKχ (N + 1) le_rfl ξ).trans_eq ?_
      rw [pow_succ, mul_div_assoc, div_mul_eq_div_div_swap, ← Real.rpow_sub_one hR.ne']
      simp only [t, mul_pow]
      field_simp
    have hint := hC₀ σi ht hσi_supp hσi_A hσi_N
    have hpt : ∀ x : E, |⟪x, e i⟫| * ‖𝓕⁻ (σ : E → ℂ) x‖ =
        (2 * Real.pi)⁻¹ * ‖(𝓕⁻ σi : 𝓢(E, ℂ)) x‖ := fun x ↦ by
      have h1 := SchwartzMap.fourierInv_iterate_lineDerivOp_apply σ (e i) 1 x
      have hnorm : ‖(𝓕⁻ σi : 𝓢(E, ℂ)) x‖ = 2 * Real.pi * |⟪x, e i⟫| * ‖𝓕⁻ σ x‖ := by
        simpa [σi, Function.iterate_one, pow_one, norm_smul, norm_mul, norm_neg, Complex.norm_I,
          Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          mul_assoc, mul_comm, mul_left_comm] using congrArg norm h1
      rw [← SchwartzMap.fourierInv_coe, hnorm]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp
    simp_rw [hpt, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hint (by positivity)
  have hint_coord : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x : E ↦ |⟪x, e i⟫| * ‖𝓕⁻ (σ : E → ℂ) x‖) volume := fun i ↦ by
    have hpt : (fun x : E ↦ |⟪x, e i⟫| * ‖𝓕⁻ (σ : E → ℂ) x‖) =
        fun x : E ↦ (2 * Real.pi)⁻¹ * ‖(𝓕⁻ (∂_{e i} σ) : 𝓢(E, ℂ)) x‖ := by
      ext x
      have h1 := SchwartzMap.fourierInv_iterate_lineDerivOp_apply σ (e i) 1 x
      have hnorm : ‖(𝓕⁻ (∂_{e i} σ) : 𝓢(E, ℂ)) x‖ = 2 * Real.pi * |⟪x, e i⟫| * ‖𝓕⁻ σ x‖ := by
        simpa [Function.iterate_one, pow_one, norm_smul, norm_mul, norm_neg, Complex.norm_I,
          Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          mul_assoc, mul_comm, mul_left_comm] using congrArg norm h1
      rw [← SchwartzMap.fourierInv_coe, hnorm]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp
    rw [hpt]
    exact (SchwartzMap.integrable (𝓕⁻ (∂_{e i} σ))).norm.const_mul _
  have hint_lhs : Integrable (fun x : E ↦ ‖x‖ * ‖𝓕⁻ (σ : E → ℂ) x‖) volume := by
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i) ?_
      (.of_forall fun x ↦ ?_)
    · rw [← SchwartzMap.fourierInv_coe]
      exact (continuous_norm.mul (𝓕⁻ σ).continuous.norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_sum_abs_inner x) (norm_nonneg _)
  rw [← hσ]
  calc ∫ x : E, ‖x‖ * ‖𝓕⁻ (σ : E → ℂ) x‖
      ≤ ∫ x : E, ∑ i : Fin (Module.finrank ℝ E), |⟪x, e i⟫| * ‖𝓕⁻ (σ : E → ℂ) x‖ := by
        refine integral_mono hint_lhs (integrable_finsetSum _ fun i _ ↦ hint_coord i) fun x ↦ ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (norm_le_sum_abs_inner x) (norm_nonneg _)
    _ = ∑ i : Fin (Module.finrank ℝ E), ∫ x : E, |⟪x, e i⟫| * ‖𝓕⁻ (σ : E → ℂ) x‖ :=
        integral_finsetSum _ fun i _ ↦ hint_coord i
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
          (2 * Real.pi)⁻¹ * (C₀ * (K * (Real.sqrt b + 1) ^ N * R ^ (s - 1))) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (Module.finrank ℝ E : ℝ) * (2 * Real.pi)⁻¹ * (C₀ * (K * (Real.sqrt b + 1) ^ N)) *
          R ^ (s - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end KernelBounds

section EnlargedMoll

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mollified enlarged Littlewood–Paley cutoff `χ_{j, ε}(ξ) = φ(ε ξ) Ψ_{3, j}(ξ)` built from
`kmBump E`, used to localize `J_ε Λ^s` onto dyadic shells uniformly in `j ∈ ℕ` and `ε ∈ [0, 1]`. -/
def kmEnlargedMoll (ε : ℝ) (j : ℕ) (ξ : E) : ℝ :=
  kmBump E (ε • ξ) * (kmBump E).enlargedLittlewoodPaley 3 j ξ

/-- Unfolding `kmEnlargedMoll`. -/
@[simp]
theorem kmEnlargedMoll_apply (ε : ℝ) (j : ℕ) (ξ : E) :
    kmEnlargedMoll ε j ξ = kmBump E (ε • ξ) * (kmBump E).enlargedLittlewoodPaley 3 j ξ := by rfl

/-- `kmEnlargedMoll` is smooth. -/
theorem contDiff_kmEnlargedMoll (ε : ℝ) (j : ℕ) : ContDiff ℝ ∞ (kmEnlargedMoll (E := E) ε j) :=
  ((kmBump E).contDiff.comp (contDiff_const_smul ε)).mul
    ((kmBump E).contDiff_enlargedLittlewoodPaley 3 j)

/-- `tsupport (kmEnlargedMoll ε j)` is contained in `tsupport Ψ_{3, j}`. -/
theorem tsupport_kmEnlargedMoll_subset (ε : ℝ) (j : ℕ) :
    tsupport (kmEnlargedMoll (E := E) ε j) ⊆
      tsupport ((kmBump E).enlargedLittlewoodPaley 3 j) :=
  tsupport_mul_subset_right

/-- Uniform derivative bounds `‖D^k (kmEnlargedMoll ε j) ξ‖ ≤ B k / (2^j)^k` across all
`j ∈ ℕ` and `ε ∈ [0, 1]`. -/
private lemma exists_norm_iteratedFDeriv_kmEnlargedMoll_le [FiniteDimensional ℝ E] :
    ∃ B : ℕ → ℝ, ∀ k : ℕ, ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (j : ℕ) (ξ : E),
      ‖iteratedFDeriv ℝ k (kmEnlargedMoll (E := E) ε j) ξ‖ ≤ B k / ((2 : ℝ) ^ j) ^ k := by
  choose Bψ hBψ0 hBψ using fun k ↦
    (kmBump E).exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le 3 k
  have hMφ_ex : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E,
      ‖iteratedFDeriv ℝ k (kmBump E) x‖ ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := ((kmBump E).contDiff.continuous_iteratedFDeriv (m := k) (mod_cast le_top)
      |>.norm).bounded_above_of_compact_support ((kmBump E).hasCompactSupport.iteratedFDeriv k).norm
    simp only [norm_norm] at hM
    exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩
  choose Mφ hMφ0 hMφ using hMφ_ex
  let B : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (16 ^ i * Mφ i) * Bψ (k - i)
  refine ⟨B, fun k ε hε j ξ ↦ ?_⟩
  have hB0 : 0 ≤ B k := Finset.sum_nonneg fun i _ ↦ by
    have := hMφ0 i; have := hBψ0 (k - i); positivity
  by_cases hkill : 3 ≤ j ∧ 2 ≤ ε * (2 : ℝ) ^ (j - 3)
  · have hzero : kmEnlargedMoll (E := E) ε j = 0 := by
      ext η
      simp only [kmEnlargedMoll_apply, Pi.zero_apply]
      by_cases hη : η ∈ tsupport ((kmBump E).enlargedLittlewoodPaley 3 j)
      · have hlow := (kmBump E).tsupport_enlargedLittlewoodPaley_subset_of_le hkill.1 hη
        simp only [kmBump_rIn, mul_one, Set.mem_ofPred_eq] at hlow
        have hdist : 2 ≤ dist (ε • η) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.1]
          exact hkill.2.trans (mul_le_mul_of_nonneg_left hlow hε.1)
        rw [(kmBump E).zero_of_le_dist (by simpa [kmBump_rOut] using hdist), zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hη, mul_zero]
    rw [hzero, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact div_nonneg hB0 (by positivity)
  · have hε_le : ε ≤ 16 / (2 : ℝ) ^ j := by
      by_cases hj3 : 3 ≤ j
      · have hlt : ε * (2 : ℝ) ^ (j - 3) < 2 := not_le.mp fun h ↦ hkill ⟨hj3, h⟩
        rw [le_div_iff₀ (by positivity)]
        have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - 3) * 8 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add, Nat.sub_add_cancel hj3]
        rw [hpow]; linarith
      · have hj_le : (2 : ℝ) ^ j ≤ 4 := by
          have : j ≤ 2 := by omega
          calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ one_le_two this
            _ = 4 := by norm_num
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hε.1, hε.2]
    have hleib := norm_iteratedFDeriv_mul_le
      ((kmBump E).contDiff.comp (contDiff_const_smul ε))
      ((kmBump E).contDiff_enlargedLittlewoodPaley 3 j) ξ (n := k) (mod_cast le_top)
    refine hleib.trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hφi : ‖iteratedFDeriv ℝ i (fun y : E ↦ kmBump E (ε • y)) ξ‖ ≤
        16 ^ i * Mφ i / ((2 : ℝ) ^ j) ^ i := by
      rw [iteratedFDeriv_comp_const_smul ε (kmBump E).contDiff, norm_smul, norm_pow,
        Real.norm_of_nonneg hε.1]
      calc ε ^ i * ‖iteratedFDeriv ℝ i (kmBump E) (ε • ξ)‖
          ≤ (16 / (2 : ℝ) ^ j) ^ i * Mφ i :=
            mul_le_mul (pow_le_pow_left₀ hε.1 hε_le i) (hMφ i _) (norm_nonneg _) (by positivity)
        _ = 16 ^ i * Mφ i / ((2 : ℝ) ^ j) ^ i := by rw [div_pow]; ring
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : E ↦ kmBump E (ε • y)) ξ‖ *
          ‖iteratedFDeriv ℝ (k - i) ((kmBump E).enlargedLittlewoodPaley 3 j) ξ‖
        ≤ (k.choose i : ℝ) * (16 ^ i * Mφ i / ((2 : ℝ) ^ j) ^ i) *
            (Bψ (k - i) / ((2 : ℝ) ^ j) ^ (k - i)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hφi (Nat.cast_nonneg _))
            (hBψ (k - i) j ξ) (norm_nonneg _) ?_
          have := hMφ0 i; positivity
      _ = (k.choose i : ℝ) * (16 ^ i * Mφ i) * Bψ (k - i) / ((2 : ℝ) ^ j) ^ k := by
          rw [← Nat.add_sub_cancel' hik, pow_add]
          simp only [Nat.add_sub_cancel_left]
          field_simp

end EnlargedMoll

section EnlargedMollKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform `L¹` kernel bound for `⟨·⟩^s · kmEnlargedMoll ε j` across `j ∈ ℕ` and `ε ∈ [0, 1]`. -/
theorem exists_integral_norm_fourierInv_kmEnlargedMoll_le (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ,
      ∫ x : E, ‖𝓕⁻ (fun ξ : E ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * kmEnlargedMoll ε j ξ : ℝ) : ℂ)) x‖ ≤
        C * ((2 : ℝ) ^ j) ^ s := by
  obtain ⟨a, b, ha, hab⟩ :=
    (kmBump E).exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley 3
  obtain ⟨B, hB⟩ := exists_norm_iteratedFDeriv_kmEnlargedMoll_le (E := E)
  let N : ℕ := Module.finrank ℝ E + 1
  have hN : Module.finrank ℝ E < 2 * N := by omega
  choose Cg hCg using fun i ↦
    exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le (E := E) s i
  set W : ℝ := ∑ i ∈ Finset.range (N + 1), max (Cg i) 0
  have hW : ∀ i ≤ N, ∀ ξ : E,
      ‖iteratedFDeriv ℝ i (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ξ‖ ≤
        W * (1 + ‖ξ‖ ^ 2) ^ ((s - (i : ℝ)) / 2) := fun i hi ξ ↦ by
    refine (hCg i ξ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact (le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (Cg j) 0) (Finset.mem_range.mpr (by omega)))
  obtain ⟨C, hC⟩ := exists_integral_norm_fourierInv_cutoff_smul_le
    (E := E) (H := ℂ) s hN (b := b) ha B
  refine ⟨max (C * W) 0, le_max_right _ _, fun ε hε j ↦ ?_⟩
  have hrew : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * kmEnlargedMoll ε j ξ : ℝ) : ℂ)) =
      fun ξ ↦ kmEnlargedMoll ε j ξ • (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by
    ext ξ; simp [Complex.real_smul, mul_comm]
  rw [hrew]
  refine (hC (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) W
    (contDiff_ofReal_one_add_norm_sq_rpow (E := E) (s / 2)) hW
    ((2 : ℝ) ^ j) (kmEnlargedMoll ε j) (by positivity) (contDiff_kmEnlargedMoll ε j)
    (fun ξ hξ ↦ hab j ξ (tsupport_kmEnlargedMoll_subset ε j hξ))
    (fun k _ ξ ↦ hB k ε hε j ξ)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left (C * W) 0) (Real.rpow_nonneg (by positivity) _)

/-- Uniform first-moment kernel bound for `⟨·⟩^s · kmEnlargedMoll ε j` across `j ∈ ℕ` and
`ε ∈ [0, 1]`. -/
theorem exists_integral_norm_mul_norm_fourierInv_kmEnlargedMoll_le (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ,
      ∫ x : E, ‖x‖ * ‖𝓕⁻ (fun ξ : E ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * kmEnlargedMoll ε j ξ : ℝ) : ℂ)) x‖ ≤
        C * ((2 : ℝ) ^ j) ^ (s - 1) := by
  obtain ⟨a, b, ha, hab⟩ :=
    (kmBump E).exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley 3
  obtain ⟨B, hB⟩ := exists_norm_iteratedFDeriv_kmEnlargedMoll_le (E := E)
  let N : ℕ := Module.finrank ℝ E + 1
  have hN : Module.finrank ℝ E < 2 * N := by omega
  obtain ⟨C, hC0, hC⟩ :=
    exists_integral_norm_mul_norm_fourierInv_one_add_norm_sq_rpow_mul_le (E := E) s ha hN B
  exact ⟨C, hC0, fun ε hε j ↦ hC ((2 : ℝ) ^ j) (kmEnlargedMoll ε j) (by positivity)
    (contDiff_kmEnlargedMoll ε j)
    (fun ξ hξ ↦ hab j ξ (tsupport_kmEnlargedMoll_subset ε j hξ))
    (fun k _ ξ ↦ hB k ε hε j ξ)⟩

end EnlargedMollKernel

end TauCeti
