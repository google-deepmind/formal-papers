module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log

/-!
# Smooth Frequency-Domain Bells, DCT-IV Matrix, and Bell Spatial Decay

This module provides the frequency-domain building blocks for the 1D analytic
Malvar–Coifman–Meyer DCT-IV polynomial wavelet basis:

1. **Smooth rising step `smoothStep`**: `sin (π / 2 * smoothTransition ((t + 1) / 2))` satisfying
   `smoothStep t ^ 2 + smoothStep (-t) ^ 2 = 1` and uniform global bounds on all derivatives.
2. **Dyadic frequency partition and smooth bells**: `scaleStart`, `scaleLen`, `scaleOverlap`,
   `scaleOfNat`, `wavSupp`, `bellReal`, and `bell`, with exact quadratic partition of unity and
   reflection symmetry across every dyadic boundary `scaleStart (j + 1) - 1/2`.
3. **Symmetric DCT-IV local cosine matrix `dctCos`**: even/odd boundary symmetries and exact
   column/row orthonormality.
4. **Arbitrary-order spatial decay of the unmodulated bell sum** `exists_bell_sum_decay` via
   `M`-fold discrete summation by parts and iterated forward-difference MVT bounds.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open PolydiscHardyCore

namespace PolydiscHardyWavelet

/-! ### Section 1: Smooth Step Function -/

section SmoothStep

/-- Smooth rising cutoff function `τ(t) = sin(π/2 * smoothTransition((t + 1)/2))` supported on
`(-1, ∞)`, equal to `1` on `[1, ∞)`, and satisfying `τ(t)² + τ(-t)² = 1`. -/
noncomputable def smoothStep (t : ℝ) : ℝ :=
  Real.sin (Real.pi / 2 * Real.smoothTransition ((t + 1) / 2))

private lemma smoothTransition_add_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  simp only [Real.smoothTransition, sub_sub_cancel]
  have hpos : 0 < expNegInvGlue x + expNegInvGlue (1 - x) :=
    Real.smoothTransition.pos_denom x
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, div_self hpos.ne']

theorem smoothStep_eq_zero_of_le {t : ℝ} (ht : t ≤ -1) : smoothStep t = 0 := by
  have h : (t + 1) / 2 ≤ 0 := by linarith
  unfold smoothStep
  rw [Real.smoothTransition.zero_of_nonpos h, mul_zero, Real.sin_zero]

theorem smoothStep_eq_one_of_ge {t : ℝ} (ht : 1 ≤ t) : smoothStep t = 1 := by
  have h : 1 ≤ (t + 1) / 2 := by linarith
  unfold smoothStep
  rw [Real.smoothTransition.one_of_one_le h, mul_one, Real.sin_pi_div_two]

theorem smoothStep_nonneg (t : ℝ) : 0 ≤ smoothStep t := by
  unfold smoothStep
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  · calc
      Real.pi / 2 * Real.smoothTransition ((t + 1) / 2)
          ≤ Real.pi / 2 * 1 :=
            mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by positivity)
      _ ≤ Real.pi := by linarith [Real.pi_pos]

theorem smoothStep_le_one (t : ℝ) : smoothStep t ≤ 1 :=
  Real.sin_le_one _

theorem smoothStep_sq_add_neg (t : ℝ) : smoothStep t ^ 2 + smoothStep (-t) ^ 2 = 1 := by
  have harg : (-t + 1) / 2 = 1 - (t + 1) / 2 := by ring
  have hsum := smoothTransition_add_one_sub ((t + 1) / 2)
  have hneg : smoothStep (-t) = Real.cos (Real.pi / 2 * Real.smoothTransition ((t + 1) / 2)) := by
    unfold smoothStep
    rw [harg, show Real.smoothTransition (1 - (t + 1) / 2) =
        1 - Real.smoothTransition ((t + 1) / 2) by linarith,
      mul_sub, mul_one, Real.sin_pi_div_two_sub]
  rw [hneg]
  unfold smoothStep
  exact Real.sin_sq_add_cos_sq _

theorem contDiff_smoothStep {n : ℕ∞} : ContDiff ℝ n smoothStep := by
  unfold smoothStep
  refine Real.contDiff_sin.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp ?_))
  exact (contDiff_id.add contDiff_const).div_const 2

/-- Every derivative of `smoothStep` is globally bounded on `ℝ`. -/
theorem exists_bound_iteratedDeriv_smoothStep (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv M smoothStep t‖ ≤ C := by
  cases M with
  | zero =>
    refine ⟨1, zero_le_one, fun t ↦ ?_⟩
    rw [iteratedDeriv_zero, Real.norm_of_nonneg (smoothStep_nonneg t)]
    exact smoothStep_le_one t
  | succ m =>
    have hcd : ContDiff ℝ (⊤ : ℕ∞) smoothStep := contDiff_smoothStep
    have hcont : Continuous (iteratedDeriv (m + 1) smoothStep) :=
      hcd.continuous_iteratedDeriv (m + 1) (by simp)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht1 : t < -1
    · have hev : smoothStep =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht1] with x hx
        exact smoothStep_eq_zero_of_le (le_of_lt hx)
      have h0 : iteratedDeriv (m + 1) smoothStep t = 0 := by
        rw [(hev.iteratedDeriv (m + 1)).eq_of_nhds, iteratedDeriv_const]
        simp
      rw [h0, norm_zero]
      exact le_max_right _ _
    · by_cases ht2 : 1 < t
      · have hev : smoothStep =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht2] with x hx
          exact smoothStep_eq_one_of_ge (le_of_lt hx)
        have h0 : iteratedDeriv (m + 1) smoothStep t = 0 := by
          rw [(hev.iteratedDeriv (m + 1)).eq_of_nhds, iteratedDeriv_const]
          simp
        rw [h0, norm_zero]
        exact le_max_right _ _
      · exact (hB t ⟨not_lt.mp ht1, not_lt.mp ht2⟩).trans (le_max_left _ _)

end SmoothStep

/-! ### Section 2: Dyadic Frequency Partition and Smooth Bells -/

section FrequencyBells

/-- Left endpoint of the `j`-th dyadic frequency block: `a 0 = 0`, `a j = 2 ^ (j + 1)` for
`j ≥ 1`. -/
def scaleStart (j : ℕ) : ℕ :=
  if j = 0 then 0 else 2 ^ (j + 1)

/-- Length of the `j`-th dyadic frequency block: `L 0 = 4`, `L j = 2 ^ (j + 1)` for `j ≥ 1`. -/
def scaleLen (j : ℕ) : ℕ :=
  scaleStart (j + 1) - scaleStart j

/-- Dyadic exponent of `scaleLen j`, so `scaleLen j = 2 ^ scalePow j`. -/
def scalePow (j : ℕ) : ℕ :=
  if j = 0 then 2 else j + 1

/-- Overlap half-width `ε_j = 2 ^ (j - 1)` around the boundary `scaleStart j - 1/2` for
`j ≥ 1`. -/
def scaleOverlap (j : ℕ) : ℕ :=
  2 ^ (j - 1)

/-- Unique dyadic scale `j` such that `scaleStart j ≤ n < scaleStart (j + 1)`. -/
def scaleOfNat (n : ℕ) : ℕ :=
  if n < 4 then 0 else Nat.log 2 n - 1

@[simp]
theorem scaleStart_zero : scaleStart 0 = 0 := rfl

theorem scaleStart_def (j : ℕ) : scaleStart j = if j = 0 then 0 else 2 ^ (j + 1) := rfl

theorem scaleLen_def (j : ℕ) : scaleLen j = scaleStart (j + 1) - scaleStart j := rfl

theorem scaleOverlap_def (j : ℕ) : scaleOverlap j = 2 ^ (j - 1) := rfl

theorem scaleStart_succ (j : ℕ) : scaleStart (j + 1) = 2 ^ (j + 2) := by
  simp [scaleStart]

theorem scaleStart_succ_succ (j : ℕ) : scaleStart (j + 2) = 2 * scaleStart (j + 1) := by
  rw [scaleStart_succ, scaleStart_succ, pow_succ, mul_comm]

@[simp]
theorem scaleLen_zero : scaleLen 0 = 4 := by
  simp [scaleLen, scaleStart]

theorem scaleLen_succ (j : ℕ) : scaleLen (j + 1) = 2 ^ (j + 2) := by
  unfold scaleLen
  rw [scaleStart_succ_succ, scaleStart_succ]
  omega

theorem scaleLen_eq_two_pow (j : ℕ) : scaleLen j = 2 ^ scalePow j := by
  cases j with
  | zero => simp [scaleLen_zero, scalePow]
  | succ j => simp [scaleLen_succ, scalePow]

theorem scaleLen_ge_four (j : ℕ) : 4 ≤ scaleLen j := by
  rw [scaleLen_eq_two_pow]
  have h2 : 2 ≤ scalePow j := by
    cases j with
    | zero => simp [scalePow]
    | succ j => simp [scalePow]
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ scalePow j := Nat.pow_le_pow_right (by norm_num) h2

theorem scaleLen_pos (j : ℕ) : 0 < scaleLen j :=
  lt_of_lt_of_le (by norm_num) (scaleLen_ge_four j)

theorem scaleStart_add_scaleLen (j : ℕ) : scaleStart j + scaleLen j = scaleStart (j + 1) := by
  cases j with
  | zero => simp [scaleStart, scaleLen]
  | succ j =>
    rw [scaleStart_succ_succ, scaleLen_succ, scaleStart_succ]
    omega

theorem scaleStart_lt_succ (j : ℕ) : scaleStart j < scaleStart (j + 1) := by
  rw [← scaleStart_add_scaleLen]
  exact Nat.lt_add_of_pos_right (scaleLen_pos j)

theorem scaleStart_strictMono : StrictMono scaleStart :=
  strictMono_nat_of_lt_succ scaleStart_lt_succ

theorem scaleOverlap_succ (j : ℕ) : scaleOverlap (j + 1) = 2 ^ j := by
  simp [scaleOverlap]

theorem scaleOverlap_pos (j : ℕ) : 0 < scaleOverlap j := by
  unfold scaleOverlap; positivity

theorem scaleStart_succ_eq_four_mul_overlap (j : ℕ) :
    scaleStart (j + 1) = 4 * scaleOverlap (j + 1) := by
  rw [scaleStart_succ, scaleOverlap_succ, pow_succ, pow_succ]
  ring

theorem scaleLen_succ_eq_four_mul_overlap (j : ℕ) :
    scaleLen (j + 1) = 4 * scaleOverlap (j + 1) := by
  rw [scaleLen_succ, scaleOverlap_succ, pow_succ, pow_succ]
  ring

theorem scaleOverlap_succ_succ (j : ℕ) :
    scaleOverlap (j + 2) = 2 * scaleOverlap (j + 1) := by
  rw [scaleOverlap_succ, scaleOverlap_succ, pow_succ, mul_comm]

theorem scaleOverlap_succ_le_scaleStart (j : ℕ) :
    scaleOverlap (j + 1) ≤ scaleStart (j + 1) := by
  have := scaleStart_succ_eq_four_mul_overlap j; omega

theorem scaleStart_le_of_scaleOfNat (n : ℕ) : scaleStart (scaleOfNat n) ≤ n := by
  unfold scaleOfNat
  split_ifs with h
  · simp [scaleStart]
  · have h4 : 4 ≤ n := not_lt.mp h
    have hlog : 2 ≤ Nat.log 2 n := by
      have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 n := Nat.log_mono_right (by simpa using h4)
      rwa [Nat.log_pow (by norm_num)] at this
    have hne : Nat.log 2 n - 1 ≠ 0 := by omega
    simp only [scaleStart, hne, ↓reduceIte]
    rw [show Nat.log 2 n - 1 + 1 = Nat.log 2 n by omega]
    exact Nat.pow_log_le_self 2 (by omega)

theorem lt_scaleStart_succ_of_scaleOfNat (n : ℕ) : n < scaleStart (scaleOfNat n + 1) := by
  unfold scaleOfNat
  split_ifs with h
  · simpa [scaleStart] using h
  · have h4 : 4 ≤ n := not_lt.mp h
    have hlog : 2 ≤ Nat.log 2 n := by
      have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 n := Nat.log_mono_right (by simpa using h4)
      rwa [Nat.log_pow (by norm_num)] at this
    rw [scaleStart_succ]
    rw [show Nat.log 2 n - 1 + 2 = Nat.log 2 n + 1 by omega]
    exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem scaleOfNat_eq_iff (n j : ℕ) :
    scaleOfNat n = j ↔ scaleStart j ≤ n ∧ n < scaleStart (j + 1) := by
  constructor
  · rintro rfl
    exact ⟨scaleStart_le_of_scaleOfNat n, lt_scaleStart_succ_of_scaleOfNat n⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : scaleOfNat n + 1 ≤ j := hlt
      have := (scaleStart_strictMono.monotone hle).trans h1
      exact not_lt_of_ge this (lt_scaleStart_succ_of_scaleOfNat n)
    · have hle : j + 1 ≤ scaleOfNat n := hgt
      have := (scaleStart_strictMono.monotone hle).trans (scaleStart_le_of_scaleOfNat n)
      exact not_lt_of_ge this h2

/-- Finite integer frequency support of the `j`-th scale bell. -/
def wavSupp (j : ℕ) : Finset ℕ :=
  Finset.Ico (if j = 0 then 0 else scaleStart j - scaleOverlap j)
    (scaleStart (j + 1) + scaleOverlap (j + 1))

theorem wavSupp_def (j : ℕ) :
    wavSupp j = Finset.Ico (if j = 0 then 0 else scaleStart j - scaleOverlap j)
      (scaleStart (j + 1) + scaleOverlap (j + 1)) := rfl

theorem card_wavSupp_le (j : ℕ) : (wavSupp j).card ≤ 2 * scaleLen j := by
  unfold wavSupp
  rw [Nat.card_Ico]
  cases j with
  | zero =>
    simp [scaleStart, scaleOverlap, scaleLen]
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    change scaleStart (j + 2) + scaleOverlap (j + 2) - (scaleStart (j + 1) - scaleOverlap (j + 1)) ≤
      2 * scaleLen (j + 1)
    have h1 := scaleStart_succ_eq_four_mul_overlap j
    have h2 := scaleLen_succ_eq_four_mul_overlap j
    have h3 := scaleOverlap_succ_succ j
    have h4 := scaleStart_succ_succ j
    omega

theorem wavSupp_zero : wavSupp 0 = Finset.range 5 := by
  ext n
  simp [wavSupp, scaleStart, scaleOverlap]

theorem mem_wavSupp_succ_bounds {j n : ℕ} (hn : n ∈ wavSupp (j + 1)) :
    3 * 2 ^ j ≤ n ∧ n < 5 * 2 ^ (j + 1) := by
  simp only [wavSupp, Nat.succ_ne_zero, ↓reduceIte, Finset.mem_Ico] at hn
  change scaleStart (j + 1) - scaleOverlap (j + 1) ≤ n ∧
    n < scaleStart (j + 2) + scaleOverlap (j + 2) at hn
  have h1 := scaleStart_succ_eq_four_mul_overlap j
  have h2 := scaleOverlap_succ j
  have h3 := scaleStart_succ_succ j
  have h4 := scaleOverlap_succ_succ j
  have h5 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
  omega

/-- If `j + 2 ≤ j'` and `m < scaleStart (j + 1)`, then `m ∉ wavSupp j'`. -/
theorem notMem_wavSupp_of_lt {j j' m : ℕ} (h : j + 2 ≤ j') (hm : m < scaleStart (j + 1)) :
    m ∉ wavSupp j' := by
  simp only [wavSupp, Finset.mem_Ico, not_and_or, not_le]
  left
  have hj'0 : j' ≠ 0 := by omega
  simp only [hj'0, ↓reduceIte]
  rcases (⟨j' - 1, by omega⟩ : ∃ r, j' = r + 1) with ⟨r, hr⟩
  rw [hr]
  have h1 := scaleStart_succ_eq_four_mul_overlap r
  have h2 := scaleOverlap_succ r
  have h3 := scaleStart_succ j
  have hpow : 2 ^ (j + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
  omega

/-- If `j' + 2 ≤ j` and `scaleStart j ≤ m`, then `m ∉ wavSupp j'`. -/
theorem notMem_wavSupp_of_ge {j j' m : ℕ} (h : j' + 2 ≤ j) (hm : scaleStart j ≤ m) :
    m ∉ wavSupp j' := by
  simp only [wavSupp, Finset.mem_Ico, not_and_or, not_lt]
  right
  have hj0 : j ≠ 0 := by omega
  rcases (⟨j - 1, by omega⟩ : ∃ r, j = r + 1) with ⟨r, hr⟩
  rw [hr] at hm
  have h1 := scaleStart_succ_eq_four_mul_overlap r
  have h2 := scaleOverlap_succ r
  have h3 := scaleStart_succ j'
  have h4 := scaleOverlap_succ j'
  have hpow : 2 ^ (j' + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by rw [pow_succ, mul_comm]
  have h6 : 2 ^ (j' + 1) = 2 * 2 ^ j' := by rw [pow_succ, mul_comm]
  omega

/-- Continuous frequency-domain bell function `b_j(x)` on `ℝ`. -/
noncomputable def bellReal (j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then
    smoothStep (((scaleStart 1 : ℝ) - 1 / 2 - x) / (scaleOverlap 1 : ℝ))
  else
    smoothStep ((x - ((scaleStart j : ℝ) - 1 / 2)) / (scaleOverlap j : ℝ)) *
      smoothStep (((scaleStart (j + 1) : ℝ) - 1 / 2 - x) / (scaleOverlap (j + 1) : ℝ))

/-- Discrete frequency-domain bell `bell j n = bellReal j n`. -/
noncomputable def bell (j n : ℕ) : ℝ :=
  bellReal j (n : ℝ)

theorem bellReal_nonneg (j : ℕ) (x : ℝ) : 0 ≤ bellReal j x := by
  unfold bellReal
  split_ifs
  · exact smoothStep_nonneg _
  · exact mul_nonneg (smoothStep_nonneg _) (smoothStep_nonneg _)

theorem bellReal_le_one (j : ℕ) (x : ℝ) : bellReal j x ≤ 1 := by
  unfold bellReal
  split_ifs
  · exact smoothStep_le_one _
  · calc
      _ ≤ 1 * 1 := mul_le_mul (smoothStep_le_one _) (smoothStep_le_one _)
          (smoothStep_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem bell_nonneg (j n : ℕ) : 0 ≤ bell j n := bellReal_nonneg j n

theorem bell_le_one (j n : ℕ) : bell j n ≤ 1 := bellReal_le_one j n

theorem bellReal_eq_zero_of_ge (j : ℕ) {x : ℝ}
    (hx : (scaleStart (j + 1) : ℝ) - 1 / 2 + (scaleOverlap (j + 1) : ℝ) ≤ x) :
    bellReal j x = 0 := by
  have hpos : (0 : ℝ) < (scaleOverlap (j + 1) : ℝ) := Nat.cast_pos.mpr (scaleOverlap_pos _)
  have hle : ((scaleStart (j + 1) : ℝ) - 1 / 2 - x) / (scaleOverlap (j + 1) : ℝ) ≤ -1 := by
    rw [div_le_iff₀ hpos]; linarith
  unfold bellReal
  split_ifs with hj
  · subst hj; exact smoothStep_eq_zero_of_le hle
  · rw [smoothStep_eq_zero_of_le hle, mul_zero]

theorem bellReal_succ_eq_zero_of_le (j : ℕ) {x : ℝ}
    (hx : x ≤ (scaleStart (j + 1) : ℝ) - 1 / 2 - (scaleOverlap (j + 1) : ℝ)) :
    bellReal (j + 1) x = 0 := by
  have hpos : (0 : ℝ) < (scaleOverlap (j + 1) : ℝ) := Nat.cast_pos.mpr (scaleOverlap_pos _)
  have hle : (x - ((scaleStart (j + 1) : ℝ) - 1 / 2)) / (scaleOverlap (j + 1) : ℝ) ≤ -1 := by
    rw [div_le_iff₀ hpos]; linarith
  simp only [bellReal, Nat.succ_ne_zero, ↓reduceIte]
  rw [smoothStep_eq_zero_of_le hle, zero_mul]

theorem bell_eq_zero_of_notMem {j n : ℕ} (hn : n ∉ wavSupp j) : bell j n = 0 := by
  unfold bell
  simp only [wavSupp, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
  rcases hn with hlt | hge
  · cases j with
    | zero => simp at hlt
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hlt
      apply bellReal_succ_eq_zero_of_le
      have hle := scaleOverlap_succ_le_scaleStart j
      have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((scaleStart (j + 1) - scaleOverlap (j + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hlt
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle] at hcast
      linarith
  · apply bellReal_eq_zero_of_ge
    have hcast : ((scaleStart (j + 1) + scaleOverlap (j + 1) : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr hge
    rw [Nat.cast_add] at hcast
    linarith

/-- On the right-hand transition zone around `scaleStart (j + 1) - 1/2`, `bellReal j` reduces to
its single falling smooth step. -/
theorem bellReal_eq_falling (j : ℕ) {x : ℝ}
    (hx : (scaleStart (j + 1) : ℝ) - 1 / 2 - (scaleOverlap (j + 1) : ℝ) ≤ x) :
    bellReal j x =
      smoothStep (((scaleStart (j + 1) : ℝ) - 1 / 2 - x) / (scaleOverlap (j + 1) : ℝ)) := by
  cases j with
  | zero => simp [bellReal]
  | succ j =>
    simp only [bellReal, Nat.succ_ne_zero, ↓reduceIte]
    have h1 := scaleStart_succ_eq_four_mul_overlap j
    have h3 := scaleOverlap_succ_succ j
    have h4 := scaleStart_succ_succ j
    have hpos : (0 : ℝ) < (scaleOverlap (j + 1) : ℝ) := Nat.cast_pos.mpr (scaleOverlap_pos _)
    have hge : (1 : ℝ) ≤
        (x - ((scaleStart (j + 1) : ℝ) - 1 / 2)) / (scaleOverlap (j + 1) : ℝ) := by
      rw [le_div_iff₀ hpos]
      have hcast : (scaleStart (j + 2) : ℝ) =
          (scaleStart (j + 1) : ℝ) + 4 * (scaleOverlap (j + 1) : ℝ) := by
        exact_mod_cast (show scaleStart (j + 2) = scaleStart (j + 1) + 4 * scaleOverlap (j + 1)
          by omega)
      have hcast2 : (scaleOverlap (j + 2) : ℝ) = 2 * (scaleOverlap (j + 1) : ℝ) := by
        exact_mod_cast h3
      linarith
    rw [smoothStep_eq_one_of_ge hge, one_mul]

/-- On the left-hand transition zone around `scaleStart (j + 1) - 1/2`, `bellReal (j + 1)` reduces
to its single rising smooth step. -/
theorem bellReal_succ_eq_rising (j : ℕ) {x : ℝ}
    (hx : x ≤ (scaleStart (j + 1) : ℝ) - 1 / 2 + (scaleOverlap (j + 1) : ℝ)) :
    bellReal (j + 1) x =
      smoothStep ((x - ((scaleStart (j + 1) : ℝ) - 1 / 2)) / (scaleOverlap (j + 1) : ℝ)) := by
  simp only [bellReal, Nat.succ_ne_zero, ↓reduceIte]
  have h1 := scaleStart_succ_eq_four_mul_overlap j
  have h3 := scaleOverlap_succ_succ j
  have h4 := scaleStart_succ_succ j
  have hpos : (0 : ℝ) < (scaleOverlap (j + 2) : ℝ) := Nat.cast_pos.mpr (scaleOverlap_pos _)
  have hge : (1 : ℝ) ≤
      ((scaleStart (j + 2) : ℝ) - 1 / 2 - x) / (scaleOverlap (j + 2) : ℝ) := by
    rw [le_div_iff₀ hpos]
    have hcast : (scaleStart (j + 2) : ℝ) =
        (scaleStart (j + 1) : ℝ) + 4 * (scaleOverlap (j + 1) : ℝ) := by
      exact_mod_cast (show scaleStart (j + 2) = scaleStart (j + 1) + 4 * scaleOverlap (j + 1)
        by omega)
    have hcast2 : (scaleOverlap (j + 2) : ℝ) = 2 * (scaleOverlap (j + 1) : ℝ) := by
      exact_mod_cast h3
    linarith
  rw [smoothStep_eq_one_of_ge hge, mul_one]

/-- On the interior of block `j` away from both transition zones, `bellReal j x = 1`. -/
theorem bellReal_eq_one_of_interior (j : ℕ) {x : ℝ}
    (hlo : j = 0 ∨ (scaleStart j : ℝ) - 1 / 2 + (scaleOverlap j : ℝ) ≤ x)
    (hhi : x ≤ (scaleStart (j + 1) : ℝ) - 1 / 2 - (scaleOverlap (j + 1) : ℝ)) :
    bellReal j x = 1 := by
  have hpos2 : (0 : ℝ) < (scaleOverlap (j + 1) : ℝ) := Nat.cast_pos.mpr (scaleOverlap_pos _)
  have hge2 : (1 : ℝ) ≤
      ((scaleStart (j + 1) : ℝ) - 1 / 2 - x) / (scaleOverlap (j + 1) : ℝ) := by
    rw [le_div_iff₀ hpos2]; linarith
  unfold bellReal
  split_ifs with hj
  · subst hj; exact smoothStep_eq_one_of_ge hge2
  · have hlo' : (scaleStart j : ℝ) - 1 / 2 + (scaleOverlap j : ℝ) ≤ x :=
      hlo.resolve_left hj
    have hpos1 : (0 : ℝ) < (scaleOverlap j : ℝ) := Nat.cast_pos.mpr (scaleOverlap_pos _)
    have hge1 : (1 : ℝ) ≤ (x - ((scaleStart j : ℝ) - 1 / 2)) / (scaleOverlap j : ℝ) := by
      rw [le_div_iff₀ hpos1]; linarith
    rw [smoothStep_eq_one_of_ge hge1, smoothStep_eq_one_of_ge hge2, mul_one]

/-- Exact quadratic partition of unity across the transition zone around
`scaleStart (j + 1) - 1/2`. -/
theorem bellReal_sq_add_succ (j : ℕ) {x : ℝ}
    (hlo : (scaleStart (j + 1) : ℝ) - 1 / 2 - (scaleOverlap (j + 1) : ℝ) ≤ x)
    (hhi : x ≤ (scaleStart (j + 1) : ℝ) - 1 / 2 + (scaleOverlap (j + 1) : ℝ)) :
    bellReal j x ^ 2 + bellReal (j + 1) x ^ 2 = 1 := by
  rw [bellReal_eq_falling j hlo, bellReal_succ_eq_rising j hhi]
  have hneg : (((scaleStart (j + 1) : ℝ) - 1 / 2 - x) / (scaleOverlap (j + 1) : ℝ)) =
      -((x - ((scaleStart (j + 1) : ℝ) - 1 / 2)) / (scaleOverlap (j + 1) : ℝ)) := by ring
  rw [hneg, add_comm]
  exact smoothStep_sq_add_neg _

/-- Reflection symmetry of adjacent bells across the boundary `scaleStart (j + 1) - 1/2`. -/
theorem bell_reflect_eq_succ (j n : ℕ)
    (hlo : scaleStart (j + 1) - scaleOverlap (j + 1) ≤ n)
    (hhi : n < scaleStart (j + 1) + scaleOverlap (j + 1)) :
    bell j (2 * scaleStart (j + 1) - 1 - n) = bell (j + 1) n := by
  have h1 := scaleStart_succ_eq_four_mul_overlap j
  have hle_sub : scaleOverlap (j + 1) ≤ scaleStart (j + 1) := by omega
  have href_cast : ((2 * scaleStart (j + 1) - 1 - n : ℕ) : ℝ) =
      2 * (scaleStart (j + 1) : ℝ) - 1 - (n : ℝ) := by
    have h1' : 1 + n ≤ 2 * scaleStart (j + 1) := by omega
    rw [show 2 * scaleStart (j + 1) - 1 - n = 2 * scaleStart (j + 1) - (1 + n) by omega,
      Nat.cast_sub h1']
    push_cast; ring
  have hn_lo : (scaleStart (j + 1) : ℝ) - 1 / 2 - (scaleOverlap (j + 1) : ℝ) ≤ (n : ℝ) := by
    have : ((scaleStart (j + 1) - scaleOverlap (j + 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hlo
    rw [Nat.cast_sub hle_sub] at this; linarith
  have hn_hi : (n : ℝ) ≤ (scaleStart (j + 1) : ℝ) - 1 / 2 + (scaleOverlap (j + 1) : ℝ) := by
    have : ((n + 1 : ℕ) : ℝ) ≤ ((scaleStart (j + 1) + scaleOverlap (j + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hhi
    push_cast at this; linarith
  have href_lo : (scaleStart (j + 1) : ℝ) - 1 / 2 - (scaleOverlap (j + 1) : ℝ) ≤
      ((2 * scaleStart (j + 1) - 1 - n : ℕ) : ℝ) := by
    rw [href_cast]; linarith
  unfold bell
  rw [bellReal_eq_falling j href_lo, bellReal_succ_eq_rising j hn_hi, href_cast]
  congr 1; ring

theorem bell_succ_reflect_eq (j n : ℕ)
    (hlo : scaleStart (j + 1) - scaleOverlap (j + 1) ≤ n)
    (hhi : n < scaleStart (j + 1) + scaleOverlap (j + 1)) :
    bell (j + 1) (2 * scaleStart (j + 1) - 1 - n) = bell j n := by
  have h1 := scaleStart_succ_eq_four_mul_overlap j
  have hlo' : scaleStart (j + 1) - scaleOverlap (j + 1) ≤ 2 * scaleStart (j + 1) - 1 - n := by
    omega
  have hhi' : 2 * scaleStart (j + 1) - 1 - n < scaleStart (j + 1) + scaleOverlap (j + 1) := by
    omega
  have hinv : 2 * scaleStart (j + 1) - 1 - (2 * scaleStart (j + 1) - 1 - n) = n := by omega
  simpa only [hinv] using (bell_reflect_eq_succ j (2 * scaleStart (j + 1) - 1 - n) hlo' hhi').symm

theorem bell_mul_eq_zero_of_two_le {j j' : ℕ} (h : j + 2 ≤ j') (n : ℕ) :
    bell j n * bell j' n = 0 := by
  by_cases hn : n < scaleStart (j + 1) + scaleOverlap (j + 1)
  · have hnot : n ∉ wavSupp j' := by
      simp only [wavSupp, Finset.mem_Ico, not_and_or, not_le]
      left
      have hj'0 : j' ≠ 0 := by omega
      simp only [hj'0, ↓reduceIte]
      rcases (⟨j' - 1, by omega⟩ : ∃ m, j' = m + 1) with ⟨m, rfl⟩
      have hm := scaleStart_succ_eq_four_mul_overlap m
      have hmo := scaleOverlap_succ m
      have hjo := scaleOverlap_succ j
      have hjs := scaleStart_succ j
      have hpow : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
      have h3 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
      omega
    rw [bell_eq_zero_of_notMem hnot, mul_zero]
  · have hnot : n ∉ wavSupp j := by
      simp only [wavSupp, Finset.mem_Ico, not_and_or, not_lt]
      right; exact not_lt.mp hn
    rw [bell_eq_zero_of_notMem hnot, zero_mul]

end FrequencyBells

/-! ### Section 3: DCT-IV Orthonormal Cosine Matrix -/

section DctIV

/-- Type-IV discrete cosine transform entry on block `j` for spatial index `k` and integer
frequency `n`. -/
noncomputable def dctCos (j k : ℕ) (n : ℤ) : ℝ :=
  Real.sqrt (2 / (scaleLen j : ℝ)) *
    Real.cos (Real.pi * ((k : ℝ) + 1 / 2) * ((n : ℝ) - (scaleStart j : ℝ) + 1 / 2) /
      (scaleLen j : ℝ))

theorem dctCos_def (j k : ℕ) (n : ℤ) :
    dctCos j k n = Real.sqrt (2 / (scaleLen j : ℝ)) *
      Real.cos (Real.pi * ((k : ℝ) + 1 / 2) * ((n : ℝ) - (scaleStart j : ℝ) + 1 / 2) /
        (scaleLen j : ℝ)) := rfl

/-- Symmetry of the DCT-IV matrix on block `j`. -/
theorem dctCos_symm (j k m : ℕ) :
    dctCos j k ((scaleStart j : ℤ) + m) = dctCos j m ((scaleStart j : ℤ) + k) := by
  unfold dctCos
  congr 2
  push_cast; ring

/-- `dctCos j k` is EVEN under reflection `n ↦ 2 * scaleStart j - 1 - n`. -/
theorem dctCos_reflect_left (j k : ℕ) (n : ℤ) :
    dctCos j k (2 * (scaleStart j : ℤ) - 1 - n) = dctCos j k n := by
  unfold dctCos
  congr 1
  rw [show Real.pi * ((k : ℝ) + 1 / 2) *
      (((2 * (scaleStart j : ℤ) - 1 - n : ℤ) : ℝ) - (scaleStart j : ℝ) + 1 / 2) /
      (scaleLen j : ℝ) =
      -(Real.pi * ((k : ℝ) + 1 / 2) * ((n : ℝ) - (scaleStart j : ℝ) + 1 / 2) /
      (scaleLen j : ℝ)) by push_cast; ring]
  exact Real.cos_neg _

/-- `dctCos j k` is ODD under reflection `n ↦ 2 * scaleStart (j + 1) - 1 - n`. -/
theorem dctCos_reflect_right (j k : ℕ) (n : ℤ) :
    dctCos j k (2 * (scaleStart (j + 1) : ℤ) - 1 - n) = -dctCos j k n := by
  unfold dctCos
  rw [← mul_neg]
  congr 1
  have hadd : (scaleStart (j + 1) : ℝ) = (scaleStart j : ℝ) + (scaleLen j : ℝ) := by
    exact_mod_cast (scaleStart_add_scaleLen j).symm
  have hL : (scaleLen j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (scaleLen_pos j).ne'
  set θ : ℝ :=
    Real.pi * ((k : ℝ) + 1 / 2) * ((n : ℝ) - (scaleStart j : ℝ) + 1 / 2) / (scaleLen j : ℝ)
  have harg : Real.pi * ((k : ℝ) + 1 / 2) *
      (((2 * (scaleStart (j + 1) : ℤ) - 1 - n : ℤ) : ℝ) - (scaleStart j : ℝ) + 1 / 2) /
      (scaleLen j : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * Real.pi - θ := by
    push_cast
    rw [hadd]
    dsimp [θ]
    field_simp [hL]
    ring
  have hcos_odd : Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
    rw [Real.cos_nat_mul_pi]
    simp [pow_succ]
  rw [harg, Real.cos_sub, hcos_odd, Real.sin_nat_mul_pi (2 * k + 1)]
  ring

private lemma sum_cos_half_int_eq_zero {L : ℕ} (hL : 0 < L) {q : ℤ}
    (hq0 : q ≠ 0) (hq : |q| < 2 * (L : ℤ)) :
    ∑ m ∈ Finset.range L, Real.cos (Real.pi * (q : ℝ) * ((m : ℝ) + 1 / 2) / (L : ℝ)) = 0 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  set α : ℝ := Real.pi * (q : ℝ) / (L : ℝ)
  set β : ℝ := Real.pi * (q : ℝ) / (2 * (L : ℝ))
  set u : ℂ := Complex.exp ((β : ℂ) * Complex.I)
  set w : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu2 : u * u = w := by
    dsimp [u, w]
    rw [← Complex.exp_add]
    congr 1
    dsimp [α, β]
    push_cast
    field_simp [hL0]
    ring
  have hw_ne : w ≠ 1 := by
    intro hw1
    rw [Complex.exp_eq_one_iff] at hw1
    obtain ⟨t, ht⟩ := hw1
    have hre : α = (t : ℝ) * (2 * Real.pi) := by
      have ht' : ((α : ℂ) - ((t : ℝ) * (2 * Real.pi) : ℝ)) * Complex.I = 0 := by
        push_cast; linear_combination ht
      have hsub := mul_eq_zero.mp ht'
      have h0 : ((α - (t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = 0 := by
        simpa [Complex.ofReal_sub] using hsub.resolve_right Complex.I_ne_zero
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
    have hq_real : (q : ℝ) = (t : ℝ) * (2 * (L : ℝ)) := by
      dsimp [α] at hre
      have hmul : Real.pi * (q : ℝ) = (t : ℝ) * (2 * Real.pi) * (L : ℝ) := by
        rwa [div_eq_iff hL0] at hre
      have hmul' : Real.pi * (q : ℝ) = Real.pi * ((t : ℝ) * (2 * (L : ℝ))) := by linarith
      exact mul_left_cancel₀ Real.pi_ne_zero hmul'
    have hq_int : q = t * (2 * (L : ℤ)) := by
      exact_mod_cast hq_real
    have habs : |q| = |t| * (2 * (L : ℤ)) := by
      rw [hq_int, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * (L : ℤ))]
    have ht0 : t = 0 := by
      by_contra ht_ne
      have h1 : 1 ≤ |t| := Int.one_le_abs ht_ne
      have : 2 * (L : ℤ) ≤ |t| * (2 * (L : ℤ)) := by nlinarith
      omega
    rw [ht0, zero_mul] at hq_int
    exact hq0 hq_int
  have hsum_re :
      ∑ m ∈ Finset.range L, Real.cos (Real.pi * (q : ℝ) * ((m : ℝ) + 1 / 2) / (L : ℝ)) =
        (u * ∑ m ∈ Finset.range L, w ^ m).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have harg : u * w ^ m =
        Complex.exp (((Real.pi * (q : ℝ) * ((m : ℝ) + 1 / 2) / (L : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp [u, w]
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      dsimp [α, β]
      push_cast
      field_simp [hL0]
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [hsum_re, geom_sum_eq hw_ne]
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hsub_ne : u - u⁻¹ ≠ 0 := by
    intro h0
    have hmul : u * (u - u⁻¹) = w - 1 := by
      rw [mul_sub, hu2, mul_inv_cancel₀ hu_ne]
    rw [h0, mul_zero] at hmul
    exact hw_ne (sub_eq_zero.mp hmul.symm)
  have hrew : u * ((w ^ L - 1) / (w - 1)) = (w ^ L - 1) / (u - u⁻¹) := by
    have hden : w - 1 = u * (u - u⁻¹) := by
      rw [mul_sub, hu2, mul_inv_cancel₀ hu_ne]
    rw [hden, ← mul_div_assoc, mul_div_mul_left _ _ hu_ne]
  rw [hrew]
  have hwL : w ^ L = ((Real.cos ((q : ℝ) * Real.pi) : ℝ) : ℂ) := by
    dsimp [w]
    rw [← Complex.exp_natCast_mul]
    have hL0c : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have harg : (L : ℂ) * ((α : ℂ) * Complex.I) = (((q : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      dsimp [α]; push_cast; field_simp [hL0c]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.sin_int_mul_pi, Complex.ofReal_zero, zero_mul, add_zero]
  have hu_diff : u - u⁻¹ = (((2 * Real.sin β : ℝ) : ℂ) * Complex.I) := by
    have hinv : u⁻¹ = Complex.exp ((-(β : ℝ) : ℂ) * Complex.I) := by
      dsimp [u]; rw [← Complex.exp_neg]; congr 1; ring
    rw [hinv]
    dsimp [u]
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]
    push_cast; ring
  rw [hwL, hu_diff]
  have hdiv : (((Real.cos ((q : ℝ) * Real.pi) - 1 : ℝ) : ℂ) /
      (((2 * Real.sin β : ℝ) : ℂ) * Complex.I)) =
      (((-((Real.cos ((q : ℝ) * Real.pi) - 1) / (2 * Real.sin β)) : ℝ) : ℂ) * Complex.I) := by
    rw [div_mul_eq_div_div, Complex.div_I]
    push_cast; ring
  rw [show ((Real.cos ((q : ℝ) * Real.pi) : ℂ) - 1) =
      ((Real.cos ((q : ℝ) * Real.pi) - 1 : ℝ) : ℂ) by push_cast; rfl, hdiv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Column orthonormality of the DCT-IV matrix on block `j`. -/
theorem sum_dctCos_mul_col (j : ℕ) {k k' : ℕ} (hk : k < scaleLen j) (hk' : k' < scaleLen j) :
    ∑ m ∈ Finset.range (scaleLen j),
      dctCos j k ((scaleStart j : ℤ) + m) * dctCos j k' ((scaleStart j : ℤ) + m) =
        if k = k' then 1 else 0 := by
  have hL : 0 < scaleLen j := scaleLen_pos j
  have hL_pos : (0 : ℝ) < (scaleLen j : ℝ) := Nat.cast_pos.mpr hL
  have hsqrt : Real.sqrt (2 / (scaleLen j : ℝ)) * Real.sqrt (2 / (scaleLen j : ℝ)) =
      2 / (scaleLen j : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hcos_prod : ∀ a b : ℝ, Real.cos a * Real.cos b = (Real.cos (a - b) + Real.cos (a + b)) / 2 :=
    fun a b ↦ by rw [Real.cos_sub, Real.cos_add]; ring
  have hterm : ∀ m : ℕ,
      dctCos j k ((scaleStart j : ℤ) + m) * dctCos j k' ((scaleStart j : ℤ) + m) =
        (1 / (scaleLen j : ℝ)) *
          (Real.cos (Real.pi * (((k : ℤ) - (k' : ℤ) : ℤ) : ℝ) * ((m : ℝ) + 1 / 2) /
              (scaleLen j : ℝ)) +
           Real.cos (Real.pi * (((k : ℤ) + (k' : ℤ) + 1 : ℤ) : ℝ) * ((m : ℝ) + 1 / 2) /
              (scaleLen j : ℝ))) := by
    intro m
    unfold dctCos
    have hs1 : (((scaleStart j : ℤ) + m : ℤ) : ℝ) - (scaleStart j : ℝ) + 1 / 2 =
        (m : ℝ) + 1 / 2 := by push_cast; ring
    rw [hs1, mul_mul_mul_comm, hsqrt, hcos_prod]
    have hsub : Real.pi * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) / (scaleLen j : ℝ) -
        Real.pi * ((k' : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) / (scaleLen j : ℝ) =
        Real.pi * (((k : ℤ) - (k' : ℤ) : ℤ) : ℝ) * ((m : ℝ) + 1 / 2) / (scaleLen j : ℝ) := by
      push_cast; ring
    have hadd : Real.pi * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) / (scaleLen j : ℝ) +
        Real.pi * ((k' : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) / (scaleLen j : ℝ) =
        Real.pi * (((k : ℤ) + (k' : ℤ) + 1 : ℤ) : ℝ) * ((m : ℝ) + 1 / 2) / (scaleLen j : ℝ) := by
      push_cast; ring
    rw [hsub, hadd]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum2 : ∑ m ∈ Finset.range (scaleLen j),
      Real.cos (Real.pi * (((k : ℤ) + (k' : ℤ) + 1 : ℤ) : ℝ) * ((m : ℝ) + 1 / 2) /
        (scaleLen j : ℝ)) = 0 :=
    sum_cos_half_int_eq_zero hL (by omega) (by rw [abs_of_nonneg (by omega)]; omega)
  rw [hsum2, add_zero]
  by_cases hkk : k = k'
  · subst hkk
    simp [hL_pos.ne']
  · have hsum1 : ∑ m ∈ Finset.range (scaleLen j),
        Real.cos (Real.pi * (((k : ℤ) - (k' : ℤ) : ℤ) : ℝ) * ((m : ℝ) + 1 / 2) /
          (scaleLen j : ℝ)) = 0 :=
      sum_cos_half_int_eq_zero hL (by omega) (by rw [abs_lt]; omega)
    simp only [hkk, ↓reduceIte, hsum1, mul_zero]

/-- Row orthonormality of the DCT-IV matrix on block `j`. -/
theorem sum_dctCos_mul_row (j : ℕ) {m m' : ℕ} (hm : m < scaleLen j) (hm' : m' < scaleLen j) :
    ∑ k ∈ Finset.range (scaleLen j),
      dctCos j k ((scaleStart j : ℤ) + m) * dctCos j k ((scaleStart j : ℤ) + m') =
        if m = m' then 1 else 0 := by
  have hsymm : ∀ k : ℕ,
      dctCos j k ((scaleStart j : ℤ) + m) * dctCos j k ((scaleStart j : ℤ) + m') =
        dctCos j m ((scaleStart j : ℤ) + k) * dctCos j m' ((scaleStart j : ℤ) + k) := fun k ↦ by
    rw [dctCos_symm j k m, dctCos_symm j k m']
  simp_rw [hsymm]
  exact sum_dctCos_mul_col j hm hm'

theorem sum_dctCos_mul_Ico_col (j : ℕ) {k k' : ℕ} (hk : k < scaleLen j) (hk' : k' < scaleLen j) :
    ∑ n ∈ Finset.Ico (scaleStart j) (scaleStart (j + 1)),
      dctCos j k n * dctCos j k' n = if k = k' then 1 else 0 := by
  rw [← scaleStart_add_scaleLen j, Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]
  convert sum_dctCos_mul_col j hk hk' using 2 with m
  push_cast; rfl

end DctIV

/-! ### Section 4: Arbitrary-Order Spatial Decay of the Unmodulated Bell Sum -/

section BellDecay

/-- Forward difference operator on `ℝ → ℝ`. -/
private def fwdDiff (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + 1) - f x

private lemma contDiff_fwdDiff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fwdDiff f) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub hf

private lemma iteratedDeriv_comp_affine (M : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (a b x : ℝ) :
    iteratedDeriv M (fun t ↦ g (a * t + b)) x = a ^ M * iteratedDeriv M g (a * x + b) := by
  induction M generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t ↦ g (a * t + b)) =
        fun t ↦ a ^ m * iteratedDeriv m g (a * t + b) := funext fun t ↦ ih t
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv m g) (a * x + b) :=
      (hg.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).differentiableAt
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
      simpa using (hasDerivAt_id x).const_mul a |>.add_const b
    have hcomp : HasDerivAt (fun t : ℝ ↦ a ^ m * iteratedDeriv m g (a * t + b))
        (a ^ m * (deriv (iteratedDeriv m g) (a * x + b) * a)) x :=
      (hdiff.hasDerivAt.comp x hlin).const_mul (a ^ m)
    rw [hcomp.deriv, pow_succ]
    ring

private lemma iteratedDeriv_fwdDiff (M : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    iteratedDeriv M (fwdDiff f) x = iteratedDeriv M f (x + 1) - iteratedDeriv M f x := by
  have h1 : iteratedDeriv M (fun t ↦ f (1 * t + 1)) x = iteratedDeriv M f (x + 1) := by
    rw [iteratedDeriv_comp_affine M hf 1 1 x, one_pow, one_mul, one_mul]
  have hshift : ContDiffAt ℝ M (fun t ↦ f (t + 1)) x :=
    ((hf.comp (contDiff_id.add contDiff_const)).contDiffAt).of_le (by simp)
  have hself : ContDiffAt ℝ M f x := hf.contDiffAt.of_le (by simp)
  change iteratedDeriv M ((fun t ↦ f (t + 1)) - f) x = _
  rw [iteratedDeriv_sub hshift hself]
  simpa only [one_mul] using congrArg (· - iteratedDeriv M f x) h1

/-- Mean-value theorem for the `M`-th iterated forward difference of a smooth function. -/
private lemma exists_fwdDiff_iter_eq_iteratedDeriv (M : ℕ) :
    ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ∀ x : ℝ,
      ∃ ξ ∈ Set.Icc x (x + (M : ℝ)), (fwdDiff^[M] f) x = iteratedDeriv M f ξ := by
  induction M with
  | zero =>
    intro f _ x
    exact ⟨x, ⟨le_rfl, by simp⟩, by simp [iteratedDeriv_zero]⟩
  | succ m ih =>
    intro f hf x
    rw [Function.iterate_succ_apply]
    obtain ⟨η, hη, hval⟩ := ih (fwdDiff f) (contDiff_fwdDiff hf) x
    rw [iteratedDeriv_fwdDiff m hf η] at hval
    have hcont : ContinuousOn (iteratedDeriv m f) (Set.Icc η (η + 1)) :=
      (hf.continuous_iteratedDeriv m (by simp)).continuousOn
    have hdiff : ∀ t ∈ Set.Ioo η (η + 1), DifferentiableAt ℝ (iteratedDeriv m f) t := fun t _ ↦
      (hf.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).differentiableAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv m f) (by linarith : η < η + 1)
      hcont (fun t ht ↦ (hdiff t ht).differentiableWithinAt)
    refine ⟨ξ, ⟨hη.1.trans hξ.1.le, hξ.2.le.trans (by push_cast; linarith [hη.2])⟩, ?_⟩
    rw [hval, iteratedDeriv_succ, hslope]
    ring

/-- Product bound for `iteratedDeriv M (f * g)` avoiding binomial coefficients. -/
private lemma norm_iteratedDeriv_mul_le (M : ℕ) :
    ∀ (f g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ (A B r : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ r →
        (∀ k ≤ M, ∀ x, ‖iteratedDeriv k f x‖ ≤ A * r ^ k) →
        (∀ k ≤ M, ∀ x, ‖iteratedDeriv k g x‖ ≤ B * r ^ k) →
        ∀ x, ‖iteratedDeriv M (fun t ↦ f t * g t) x‖ ≤ (2 : ℝ) ^ M * (A * B) * r ^ M := by
  induction M with
  | zero =>
    intro f g _ _ A B r hA hB _ hfB hgB x
    simpa [iteratedDeriv_zero] using
      mul_le_mul (hfB 0 le_rfl x) (hgB 0 le_rfl x) (norm_nonneg _) (by positivity)
  | succ m ih =>
    intro f g hf hg A B r hA hB hr hfB hgB x
    have hderiv_mul : deriv (fun t ↦ f t * g t) =
        fun t ↦ deriv f t * g t + f t * deriv g t := by
      funext t
      exact deriv_mul (hf.differentiable (by simp)).differentiableAt
        (hg.differentiable (by simp)).differentiableAt
    rw [iteratedDeriv_succ', hderiv_mul]
    have hf' : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    have h1 : ContDiffAt ℝ m (fun t ↦ deriv f t * g t) x :=
      (hf'.mul hg).contDiffAt.of_le (by simp)
    have h2 : ContDiffAt ℝ m (fun t ↦ f t * deriv g t) x :=
      (hf.mul hg').contDiffAt.of_le (by simp)
    change ‖iteratedDeriv m ((fun t ↦ deriv f t * g t) + (fun t ↦ f t * deriv g t)) x‖ ≤ _
    rw [iteratedDeriv_add h1 h2]
    have hbound1 : ‖iteratedDeriv m (fun t ↦ deriv f t * g t) x‖ ≤
        (2 : ℝ) ^ m * (A * r * B) * r ^ m := by
      refine ih (deriv f) g hf' hg (A * r) B r (mul_nonneg hA hr) hB hr ?_ ?_ x
      · intro k hk t
        rw [← iteratedDeriv_succ']
        calc
          ‖iteratedDeriv (k + 1) f t‖ ≤ A * r ^ (k + 1) := hfB (k + 1) (by omega) t
          _ = A * r * r ^ k := by rw [pow_succ]; ring
      · intro k hk t; exact hgB k (by omega) t
    have hbound2 : ‖iteratedDeriv m (fun t ↦ f t * deriv g t) x‖ ≤
        (2 : ℝ) ^ m * (A * (B * r)) * r ^ m := by
      refine ih f (deriv g) hf hg' A (B * r) r hA (mul_nonneg hB hr) hr ?_ ?_ x
      · intro k hk t; exact hfB k (by omega) t
      · intro k hk t
        rw [← iteratedDeriv_succ']
        calc
          ‖iteratedDeriv (k + 1) g t‖ ≤ B * r ^ (k + 1) := hgB (k + 1) (by omega) t
          _ = B * r * r ^ k := by rw [pow_succ]; ring
    calc
      ‖iteratedDeriv m (fun t ↦ deriv f t * g t) x +
          iteratedDeriv m (fun t ↦ f t * deriv g t) x‖
          ≤ ‖iteratedDeriv m (fun t ↦ deriv f t * g t) x‖ +
              ‖iteratedDeriv m (fun t ↦ f t * deriv g t) x‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ m * (A * r * B) * r ^ m + (2 : ℝ) ^ m * (A * (B * r)) * r ^ m :=
            add_le_add hbound1 hbound2
      _ = (2 : ℝ) ^ (m + 1) * (A * B) * r ^ (m + 1) := by rw [pow_succ, pow_succ]; ring

/-- Uniform derivative bound `‖iteratedDeriv M (bellReal (j + 1)) x‖ ≤ C_M * L_{j+1}^{-M}`. -/
private lemma exists_bound_iteratedDeriv_bellReal (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x : ℝ),
      ‖iteratedDeriv M (bellReal (j + 1)) x‖ ≤ C / (scaleLen (j + 1) : ℝ) ^ M := by
  have hall : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv k smoothStep t‖ ≤ C :=
    exists_bound_iteratedDeriv_smoothStep
  choose Cstep hCstep_nn hCstep_le using hall
  set B : ℝ := ∑ k ∈ Finset.range (M + 1), Cstep k
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ hCstep_nn k
  have hB_ge : ∀ k ≤ M, Cstep k ≤ B := fun k hk ↦
    Finset.single_le_sum (fun i _ ↦ hCstep_nn i) (Finset.mem_range.mpr (by omega))
  refine ⟨(2 : ℝ) ^ M * (B * B) * (4 : ℝ) ^ M, by positivity, fun j x ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (scaleLen (j + 1) : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  set a1 : ℝ := (scaleOverlap (j + 1) : ℝ)⁻¹
  set b1 : ℝ := -((scaleStart (j + 1) : ℝ) - 1 / 2) / (scaleOverlap (j + 1) : ℝ)
  set a2 : ℝ := -(scaleOverlap (j + 2) : ℝ)⁻¹
  set b2 : ℝ := ((scaleStart (j + 2) : ℝ) - 1 / 2) / (scaleOverlap (j + 2) : ℝ)
  have hbell_eq : bellReal (j + 1) =
      fun t ↦ smoothStep (a1 * t + b1) * smoothStep (a2 * t + b2) := by
    funext t
    simp only [bellReal, Nat.succ_ne_zero, ↓reduceIte, a1, b1, a2, b2]
    congr 1 <;> [congr 1; congr 1] <;> ring
  rw [hbell_eq]
  have h4L : L = 4 * (scaleOverlap (j + 1) : ℝ) := by
    dsimp [L]; exact_mod_cast scaleLen_succ_eq_four_mul_overlap j
  have ha1_abs : |a1| = 4 / L := by
    have hε : (0 : ℝ) < (scaleOverlap (j + 1) : ℝ) := Nat.cast_pos.mpr (scaleOverlap_pos _)
    dsimp [a1]
    rw [abs_of_nonneg (inv_nonneg.mpr hε.le), h4L]
    field_simp [hε.ne']
  have ha2_abs : |a2| ≤ 4 / L := by
    have h2 : (scaleOverlap (j + 2) : ℝ) = 2 * (scaleOverlap (j + 1) : ℝ) := by
      exact_mod_cast scaleOverlap_succ_succ j
    have hε : (0 : ℝ) < (scaleOverlap (j + 1) : ℝ) := Nat.cast_pos.mpr (scaleOverlap_pos _)
    dsimp [a2]
    rw [abs_neg, abs_of_nonneg (by positivity), h2, h4L]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ smoothStep (a1 * t + b1)) :=
    (contDiff_smoothStep (n := ⊤)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ smoothStep (a2 * t + b2)) :=
    (contDiff_smoothStep (n := ⊤)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hmul := norm_iteratedDeriv_mul_le M
    (fun t ↦ smoothStep (a1 * t + b1)) (fun t ↦ smoothStep (a2 * t + b2))
    hcd1 hcd2 B B (4 / L) hB_nn hB_nn (by positivity)
    (fun k hk t ↦ by
      rw [iteratedDeriv_comp_affine k (contDiff_smoothStep (n := ⊤)) a1 b1 t, norm_mul, norm_pow,
        Real.norm_eq_abs, ha1_abs]
      calc
        (4 / L) ^ k * ‖iteratedDeriv k smoothStep (a1 * t + b1)‖
            ≤ (4 / L) ^ k * Cstep k :=
              mul_le_mul_of_nonneg_left (hCstep_le k _) (by positivity)
        _ ≤ (4 / L) ^ k * B := mul_le_mul_of_nonneg_left (hB_ge k hk) (by positivity)
        _ = B * (4 / L) ^ k := mul_comm _ _)
    (fun k hk t ↦ by
      rw [iteratedDeriv_comp_affine k (contDiff_smoothStep (n := ⊤)) a2 b2 t, norm_mul, norm_pow,
        Real.norm_eq_abs]
      calc
        |a2| ^ k * ‖iteratedDeriv k smoothStep (a2 * t + b2)‖
            ≤ (4 / L) ^ k * Cstep k :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha2_abs k) (hCstep_le k _)
                (norm_nonneg _) (by positivity)
        _ ≤ (4 / L) ^ k * B := mul_le_mul_of_nonneg_left (hB_ge k hk) (by positivity)
        _ = B * (4 / L) ^ k := mul_comm _ _)
    x
  calc
    ‖iteratedDeriv M (fun t ↦ smoothStep (a1 * t + b1) * smoothStep (a2 * t + b2)) x‖
        ≤ (2 : ℝ) ^ M * (B * B) * (4 / L) ^ M := hmul
    _ = (2 : ℝ) ^ M * (B * B) * (4 : ℝ) ^ M / L ^ M := by rw [div_pow]; ring

/-- Lower chord bound `4 * ‖ψ‖ ≤ ‖circleChar ψ - 1‖` on `AddCircle (1 : ℝ)`. -/
theorem four_mul_norm_le_norm_circleChar_sub_one (ψ : AddCircle (1 : ℝ)) :
    4 * ‖ψ‖ ≤ ‖circleChar ψ - 1‖ := by
  induction ψ using QuotientAddGroup.induction_on with
  | H x =>
    have hnorm : ‖(x : AddCircle (1 : ℝ))‖ = |x - round x| := by
      simpa using AddCircle.norm_eq' (p := (1 : ℝ)) zero_lt_one (x := x)
    set t : ℝ := x - round x
    have ht_abs : |t| ≤ 1 / 2 := abs_sub_round x
    have hchar : circleChar (x : AddCircle (1 : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
      have hquot : (x : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq]
        refine ⟨-round x, ?_⟩
        simp only [zsmul_eq_mul, Int.cast_neg, mul_one, t]
        ring
      rw [hquot, circleChar_coe_real]
    rw [hnorm, hchar]
    have hdiff : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
        Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ)) := by
      have he1 : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
          Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
            Complex.exp (Real.pi * Complex.I * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he2 : (1 : ℂ) = Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [he1, he2, ← mul_sub]
      congr 1
      have harg1 : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg1, show -(((Real.pi * t : ℝ) : ℂ) * Complex.I) =
            (-((Real.pi * t : ℝ) : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_sin]
      ring
    rw [hdiff, norm_mul,
      show ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 from by
        rw [show Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _,
      one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hsin : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
      have h1 : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
      have h2 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hmul := Real.mul_le_sin h1 h2
      have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
        field_simp [Real.pi_ne_zero]
      rw [hsimp] at hmul
      have habs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht, abs_of_nonneg
            (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
              (by nlinarith [Real.pi_pos, abs_of_nonneg ht]))]
        · have hsin_nn : 0 ≤ Real.sin (Real.pi * (-t)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
              (by nlinarith [Real.pi_pos, abs_of_nonpos ht])
          rw [abs_of_nonpos ht,
            show Real.sin (Real.pi * t) = -Real.sin (Real.pi * (-t)) by
              rw [mul_neg, Real.sin_neg, neg_neg],
            abs_neg, abs_of_nonneg hsin_nn]
      linarith
    linarith

/-- `M`-fold discrete summation by parts for a compactly supported sequence on `ℤ`. -/
private lemma norm_mul_sum_zpow_le_sum_fwdDiff (M : ℕ) :
    ∀ (A B : ℤ) (g : ℝ → ℝ) (w : ℂ),
      ‖w‖ = 1 →
      (∀ n : ℤ, n < A → g (n : ℝ) = 0) →
      (∀ n : ℤ, B ≤ n → g (n : ℝ) = 0) →
      ‖w - 1‖ ^ M * ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖ ≤
        ∑ n ∈ Finset.Ico (A - M) B, ‖(fwdDiff^[M] g) (n : ℝ)‖ := by
  induction M with
  | zero =>
    intro A B g w hw _ _
    simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, Function.iterate_zero, id_eq]
    calc
      ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖
          ≤ ∑ n ∈ Finset.Ico A B, ‖(g (n : ℝ) : ℂ) * w ^ n‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico A B, ‖g (n : ℝ)‖ := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul, Complex.norm_real, norm_zpow, hw, one_zpow, mul_one]
  | succ m ih =>
    intro A B g w hw hlo hhi
    by_cases hAB : B ≤ A
    · have hemp : Finset.Ico A B = ∅ := Finset.Ico_eq_empty_of_le hAB
      rw [hemp, Finset.sum_empty, norm_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    · have hstep : (w - 1) * ∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n =
          -∑ n ∈ Finset.Ico (A - 1) B, ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ (n + 1) := by
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
        rw [sub_mul, one_mul, Finset.mul_sum]
        have h1 : ∑ n ∈ Finset.Ico A B, w * ((g (n : ℝ) : ℂ) * w ^ n) =
            ∑ n ∈ Finset.Ico (A - 1) B, (g (n : ℝ) : ℂ) * w ^ (n + 1) := by
          have hsub : Finset.Ico A B ⊆ Finset.Ico (A - 1) B := by
            intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [zpow_add_one₀ hw0]; ring
          · intro n hn hnot
            simp only [Finset.mem_Ico] at hn hnot
            rw [hlo n (by omega), Complex.ofReal_zero, zero_mul]
        have h2 : ∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n =
            ∑ n ∈ Finset.Ico (A - 1) B, (g ((n + 1 : ℤ) : ℝ) : ℂ) * w ^ (n + 1) := by
          have hbij : ∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n =
              ∑ n ∈ Finset.Ico (A - 1) (B - 1), (g ((n + 1 : ℤ) : ℝ) : ℂ) * w ^ (n + 1) := by
            refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
            · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
            · intro n₁ _ n₂ _ h; omega
            · intro k hk
              simp only [Finset.mem_Ico] at hk
              exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n _; rw [sub_add_cancel]
          rw [hbij]
          have hsub : Finset.Ico (A - 1) (B - 1) ⊆ Finset.Ico (A - 1) B := by
            intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          rw [← Finset.sum_subset hsub]
          intro n hn hnot
          simp only [Finset.mem_Ico] at hn hnot
          rw [hhi (n + 1) (by omega), Complex.ofReal_zero, zero_mul]
        rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [fwdDiff, Int.cast_add, Int.cast_one, Complex.ofReal_sub]
        ring
      have hfactor : ∑ n ∈ Finset.Ico (A - 1) B,
          ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ (n + 1) =
          w * ∑ n ∈ Finset.Ico (A - 1) B, ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ n := by
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [zpow_add_one₀ hw0]; ring
      have hnorm_eq : ‖w - 1‖ * ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖ =
          ‖∑ n ∈ Finset.Ico (A - 1) B, ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ n‖ := by
        rw [← norm_mul, hstep, norm_neg, hfactor, norm_mul, hw, one_mul]
      have hlo' : ∀ n : ℤ, n < A - 1 → fwdDiff g (n : ℝ) = 0 := fun n hn ↦ by
        unfold fwdDiff
        have h1 : g ((n + 1 : ℤ) : ℝ) = 0 := hlo (n + 1) (by omega)
        have h2 : g (n : ℝ) = 0 := hlo n (by omega)
        simp only [Int.cast_add, Int.cast_one] at h1
        rw [h1, h2, sub_self]
      have hhi' : ∀ n : ℤ, B ≤ n → fwdDiff g (n : ℝ) = 0 := fun n hn ↦ by
        unfold fwdDiff
        have h1 : g ((n + 1 : ℤ) : ℝ) = 0 := hhi (n + 1) (by omega)
        have h2 : g (n : ℝ) = 0 := hhi n (by omega)
        simp only [Int.cast_add, Int.cast_one] at h1
        rw [h1, h2, sub_self]
      have hih := ih (A - 1) B (fwdDiff g) w hw hlo' hhi'
      rw [show A - 1 - (m : ℤ) = A - ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hih
      rw [← Function.iterate_succ_apply] at hih
      calc
        ‖w - 1‖ ^ (m + 1) * ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖
            = ‖w - 1‖ ^ m * (‖w - 1‖ * ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖) := by
              rw [pow_succ]; ring
        _ = ‖w - 1‖ ^ m * ‖∑ n ∈ Finset.Ico (A - 1) B,
              ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ n‖ := by rw [hnorm_eq]
        _ ≤ ∑ n ∈ Finset.Ico (A - ((m + 1 : ℕ) : ℤ)) B,
              ‖(fwdDiff^[m + 1] g) (n : ℝ)‖ := hih

/-- Rapid spatial decay of the unmodulated frequency bell sum at scale `j + 1`. -/
theorem exists_bell_sum_decay (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (ψ : AddCircle (1 : ℝ)),
      ‖∑ n ∈ wavSupp (j + 1), (bell (j + 1) n : ℂ) * circleChar ψ ^ n‖ ≤
        C * (scaleLen (j + 1) : ℝ) / (1 + (scaleLen (j + 1) : ℝ) * ‖ψ‖) ^ M := by
  obtain ⟨Cd, hCd_nn, hCd⟩ := exists_bound_iteratedDeriv_bellReal M
  set C0 : ℝ := (2 : ℝ) ^ M * (2 + ((2 : ℝ) + M) * Cd)
  refine ⟨C0, by positivity, fun j ψ ↦ ?_⟩
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  have hL_pos : 0 < L := Nat.cast_pos.mpr (scaleLen_pos (j + 1))
  have hL_ge1 : (1 : ℝ) ≤ L := by
    dsimp [L]; have := scaleLen_ge_four (j + 1); exact_mod_cast (by omega : 1 ≤ scaleLen (j + 1))
  have hden_pos : 0 < (1 + L * ‖ψ‖) ^ M := by positivity
  rw [le_div_iff₀ hden_pos]
  set S : ℂ := ∑ n ∈ wavSupp (j + 1), (bell (j + 1) n : ℂ) * circleChar ψ ^ n
  have hS0 : ‖S‖ ≤ 2 * L := by
    calc
      ‖S‖ ≤ ∑ n ∈ wavSupp (j + 1), ‖(bell (j + 1) n : ℂ) * circleChar ψ ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ wavSupp (j + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bell_nonneg _ _), norm_pow,
              norm_circleChar, one_pow, mul_one]
            exact bell_le_one _ _
      _ = ((wavSupp (j + 1)).card : ℝ) := by simp
      _ ≤ 2 * L := by dsimp [L]; exact_mod_cast card_wavSupp_le (j + 1)
  have hSM : (L * ‖ψ‖) ^ M * ‖S‖ ≤ ((2 : ℝ) + M) * Cd * L := by
    set A : ℤ := ((scaleStart (j + 1) - scaleOverlap (j + 1) : ℕ) : ℤ)
    set B : ℤ := ((scaleStart (j + 1 + 1) + scaleOverlap (j + 1 + 1) : ℕ) : ℤ)
    have hS_int : S = ∑ n ∈ Finset.Ico A B,
        (bellReal (j + 1) (n : ℝ) : ℂ) * circleChar ψ ^ n := by
      dsimp [S, wavSupp]
      refine Finset.sum_bij (fun n _ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro _ _ _ _ h; exact Int.ofNat.inj h
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨k.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _
        simp only [bell, Int.cast_natCast, zpow_natCast]
    have hcd_bell : ContDiff ℝ (⊤ : ℕ∞) (bellReal (j + 1)) := by
      have : bellReal (j + 1) = fun t ↦
          smoothStep ((t - ((scaleStart (j + 1) : ℝ) - 1 / 2)) / (scaleOverlap (j + 1) : ℝ)) *
          smoothStep (((scaleStart (j + 2) : ℝ) - 1 / 2 - t) / (scaleOverlap (j + 2) : ℝ)) := by
        funext t; simp [bellReal]
      rw [this]
      refine ((contDiff_smoothStep (n := ⊤)).comp
        ((contDiff_id.sub contDiff_const).div_const _)).mul
        ((contDiff_smoothStep (n := ⊤)).comp ((contDiff_const.sub contDiff_id).div_const _))
    have hlo : ∀ n : ℤ, n < A → bellReal (j + 1) (n : ℝ) = 0 := fun n hn ↦ by
      apply bellReal_succ_eq_zero_of_le j
      have hle := scaleOverlap_succ_le_scaleStart j
      have hcast : ((n + 1 : ℤ) : ℝ) ≤ ((scaleStart (j + 1) - scaleOverlap (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + 1 ≤ A)
      rw [Int.cast_add, Int.cast_one, Nat.cast_sub hle] at hcast
      linarith
    have hhi : ∀ n : ℤ, B ≤ n → bellReal (j + 1) (n : ℝ) = 0 := fun n hn ↦ by
      apply bellReal_eq_zero_of_ge (j + 1)
      have hcast : ((scaleStart (j + 2) + scaleOverlap (j + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hn
      rw [Nat.cast_add] at hcast
      linarith
    have hparts := norm_mul_sum_zpow_le_sum_fwdDiff M A B (bellReal (j + 1))
      (circleChar ψ) (norm_circleChar ψ) hlo hhi
    rw [← hS_int] at hparts
    have hsum_bd : ∑ n ∈ Finset.Ico (A - M) B, ‖(fwdDiff^[M] (bellReal (j + 1))) (n : ℝ)‖ ≤
        ((Finset.Ico (A - M) B).card : ℝ) * (Cd / L ^ M) := by
      calc
        ∑ n ∈ Finset.Ico (A - M) B, ‖(fwdDiff^[M] (bellReal (j + 1))) (n : ℝ)‖
            ≤ ∑ _ ∈ Finset.Ico (A - M) B, (Cd / L ^ M) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              obtain ⟨ξ, _, hξ⟩ := exists_fwdDiff_iter_eq_iteratedDeriv M
                (bellReal (j + 1)) hcd_bell (n : ℝ)
              rw [hξ]
              exact hCd j ξ
        _ = ((Finset.Ico (A - M) B).card : ℝ) * (Cd / L ^ M) := by simp
    have hcard_bd : ((Finset.Ico (A - M) B).card : ℝ) ≤ ((2 : ℝ) + M) * L := by
      have hcard_nat : (Finset.Ico (A - M) B).card ≤ 2 * scaleLen (j + 1) + M := by
        have hws := card_wavSupp_le (j + 1)
        simp only [wavSupp, Nat.succ_ne_zero, ↓reduceIte, Nat.card_Ico] at hws
        rw [Int.card_Ico]
        omega
      have hcast : ((Finset.Ico (A - M) B).card : ℝ) ≤ 2 * L + M := by
        dsimp [L]; exact_mod_cast hcard_nat
      nlinarith
    have h4 : (4 * ‖ψ‖) ^ M ≤ ‖circleChar ψ - 1‖ ^ M :=
      pow_le_pow_left₀ (by positivity) (four_mul_norm_le_norm_circleChar_sub_one ψ) M
    have hcomb : (4 * ‖ψ‖) ^ M * ‖S‖ ≤ ((2 : ℝ) + M) * L * (Cd / L ^ M) := by
      calc
        (4 * ‖ψ‖) ^ M * ‖S‖ ≤ ‖circleChar ψ - 1‖ ^ M * ‖S‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        _ ≤ ∑ n ∈ Finset.Ico (A - M) B, ‖(fwdDiff^[M] (bellReal (j + 1))) (n : ℝ)‖ := hparts
        _ ≤ ((Finset.Ico (A - M) B).card : ℝ) * (Cd / L ^ M) := hsum_bd
        _ ≤ ((2 : ℝ) + M) * L * (Cd / L ^ M) :=
              mul_le_mul_of_nonneg_right hcard_bd (by positivity)
    have h14 : (1 : ℝ) ≤ (4 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have hmulL : (4 : ℝ) ^ M * ((L * ‖ψ‖) ^ M * ‖S‖) ≤ ((2 : ℝ) + M) * Cd * L := by
      have heq1 : (4 : ℝ) ^ M * ((L * ‖ψ‖) ^ M * ‖S‖) = L ^ M * ((4 * ‖ψ‖) ^ M * ‖S‖) := by
        rw [mul_pow, mul_pow]; ring
      rw [heq1]
      calc
        L ^ M * ((4 * ‖ψ‖) ^ M * ‖S‖) ≤ L ^ M * (((2 : ℝ) + M) * L * (Cd / L ^ M)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = ((2 : ℝ) + M) * Cd * L := by field_simp [hL_pos.ne']
    calc
      (L * ‖ψ‖) ^ M * ‖S‖ = 1 * ((L * ‖ψ‖) ^ M * ‖S‖) := (one_mul _).symm
      _ ≤ (4 : ℝ) ^ M * ((L * ‖ψ‖) ^ M * ‖S‖) :=
            mul_le_mul_of_nonneg_right h14 (by positivity)
      _ ≤ ((2 : ℝ) + M) * Cd * L := hmulL
  have hpow_le : (1 + L * ‖ψ‖) ^ M ≤ (2 : ℝ) ^ M * (1 + (L * ‖ψ‖) ^ M) := by
    have hmax : 1 + L * ‖ψ‖ ≤ 2 * max 1 (L * ‖ψ‖) := by
      have h1 : (1 : ℝ) ≤ max 1 (L * ‖ψ‖) := le_max_left _ _
      have h2 : L * ‖ψ‖ ≤ max 1 (L * ‖ψ‖) := le_max_right _ _
      linarith
    calc
      (1 + L * ‖ψ‖) ^ M ≤ (2 * max 1 (L * ‖ψ‖)) ^ M :=
        pow_le_pow_left₀ (by positivity) hmax M
      _ = (2 : ℝ) ^ M * (max 1 (L * ‖ψ‖)) ^ M := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ M * (1 + (L * ‖ψ‖) ^ M) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 (L * ‖ψ‖) with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle, one_pow]
              linarith [show (0 : ℝ) ≤ (L * ‖ψ‖) ^ M by positivity]
  calc
    ‖S‖ * (1 + L * ‖ψ‖) ^ M
        ≤ ‖S‖ * ((2 : ℝ) ^ M * (1 + (L * ‖ψ‖) ^ M)) :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
    _ = (2 : ℝ) ^ M * (‖S‖ + (L * ‖ψ‖) ^ M * ‖S‖) := by ring
    _ ≤ (2 : ℝ) ^ M * (2 * L + ((2 : ℝ) + M) * Cd * L) :=
          mul_le_mul_of_nonneg_left (add_le_add hS0 hSM) (by positivity)
    _ = C0 * L := by dsimp [C0]; ring

end BellDecay

end PolydiscHardyWavelet
