/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MetricMeasure.MaximalFunction
public import PaperLib.Analysis.SemigroupMultiplier.Basic

/-!
# Heat Semigroup Maximal Operator Estimates

Pointwise domination, weak-type `(1, 1)`, and strong-type `(p, p)` (`1 < p ≤ ∞`) bounds for the
maximal operator associated with a heat kernel satisfying polynomial volume doubling `(D)` and
the upper Gaussian bound `(UG)`, deduced from `TauCeti.maximalFunction` and
`PaperLib.Analysis.MetricMeasure.MaximalFunction`.

## Main declarations

* `MeasureTheory.heatMaximalOp`: the extended-nonnegative maximal operator
  `x ↦ ⨆ t > 0, ‖∫ y, (P t x y : ℂ) * f y ∂μ‖ₑ`.
* `PaperLib.MeasureTheory.HasUpperGaussianBound.lintegral_abs_mul_enorm_le_maximalFunction`:
  uniform dyadic annuli domination of `∫⁻ y, |P t x y| * ‖f y‖ₑ ∂μ` by
  `C_m * TauCeti.maximalFunction μ f x`.
* `PaperLib.MeasureTheory.HasUpperGaussianBound.heatMaximalOp_le_maximalFunction`: pointwise
  domination `heatMaximalOp μ P f x ≤ ENNReal.ofReal C_m * TauCeti.maximalFunction μ f x`.
* `PaperLib.MeasureTheory.HasUpperGaussianBound.mul_measure_lt_heatMaximalOp_le`: weak-type `(1, 1)`
  inequality on separable opens-measurable spaces.
* `PaperLib.MeasureTheory.HasUpperGaussianBound.lintegral_rpow_heatMaximalOp_le`: strong-type
  `(p, p)` lower Lebesgue integral bound for `1 < p < ∞`.
* `PaperLib.MeasureTheory.HasUpperGaussianBound.heatMaximalOp_le_eLpNormEssSup`: `L^∞` endpoint
  bound.
* `PaperLib.MeasureTheory.HasUpperGaussianBound.eLpNorm_heatMaximalOp_le`: strong-type `(p, p)`
  `eLpNorm` bound for `1 < p ≤ ∞` under `AEStronglyMeasurable (heatMaximalOp μ P f) μ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter Metric Set PaperLib.MeasureTheory

namespace MeasureTheory

section Definition

variable {Y : Type*} [MeasurableSpace Y]

/-- The maximal operator associated with a real kernel family `P : ℝ → Y → Y → ℝ`:
`heatMaximalOp μ P f x = ⨆ t > 0, ‖∫ y, (P t x y : ℂ) * f y ∂μ‖ₑ`. -/
def heatMaximalOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) (x : Y) : ℝ≥0∞ :=
  ⨆ t : Ioi (0 : ℝ), ‖∫ y, (P t.val x y : ℂ) * f y ∂μ‖ₑ

/-- Definitional unfolding of `MeasureTheory.heatMaximalOp`. -/
theorem heatMaximalOp_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) (x : Y) :
    heatMaximalOp μ P f x = ⨆ t : Ioi (0 : ℝ), ‖∫ y, (P t.val x y : ℂ) * f y ∂μ‖ₑ :=
  rfl

theorem le_heatMaximalOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) (x : Y) {t : ℝ}
    (ht : 0 < t) :
    ‖∫ y, (P t x y : ℂ) * f y ∂μ‖ₑ ≤ heatMaximalOp μ P f x :=
  le_iSup (fun s : Ioi (0 : ℝ) ↦ ‖∫ y, (P s.val x y : ℂ) * f y ∂μ‖ₑ) ⟨t, ht⟩

theorem heatMaximalOp_le {μ : Measure Y} {P : ℝ → Y → Y → ℝ} {f : Y → ℂ} {x : Y} {b : ℝ≥0∞}
    (hb : ∀ t : ℝ, 0 < t → ‖∫ y, (P t x y : ℂ) * f y ∂μ‖ₑ ≤ b) :
    heatMaximalOp μ P f x ≤ b :=
  iSup_le fun s ↦ hb s.val s.property

@[simp]
theorem heatMaximalOp_zero (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (x : Y) :
    heatMaximalOp μ P 0 x = 0 := by
  refine le_antisymm (heatMaximalOp_le fun _ _ ↦ ?_) zero_le
  simp

end Definition

end MeasureTheory

open MeasureTheory

namespace PaperLib.MeasureTheory

section PointwiseDomination

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

private lemma exists_two_pow_le_lt' {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ γ ∧ γ < (2 : ℝ) ^ (k + 1) := by
  classical
  have hex : ∃ n : ℕ, γ < (2 : ℝ) ^ n := pow_unbounded_of_one_lt γ one_lt_two
  set m : ℕ := Nat.find hex
  have hm : γ < (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero] at hm
    linarith
  refine ⟨m - 1, ?_, by rwa [Nat.sub_add_cancel hm_pos]⟩
  exact not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))

/-- Under `(D)` and `(UG)`, the weighted `lintegral` `∫⁻ y, |P t x y| * ‖f y‖ₑ ∂μ` is dominated
uniformly in `t > 0`, `x : Y`, and `f : Y → ℂ` by a constant multiple of the centered
Hardy–Littlewood maximal function `TauCeti.maximalFunction μ f x`. -/
theorem HasUpperGaussianBound.lintegral_abs_mul_enorm_le_maximalFunction
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C_m > 0, ∀ (t : ℝ), 0 < t → ∀ (f : Y → ℂ) (x : Y),
      ∫⁻ y, ENNReal.ofReal |P t x y| * ‖f y‖ₑ ∂μ ≤
        ENNReal.ofReal C_m * TauCeti.maximalFunction μ f x := by
  obtain ⟨C', hC', hswap⟩ := hUG.swap_ball hD
  have hc := hUG.2.1
  have hsum := summable_dyadic_gaussian (β := d) (a := (2 * c)⁻¹) hD.dim_pos.le (by positivity)
  set S : ℝ := ∑' k : ℕ, (2 : ℝ) ^ (((k : ℝ) + 1) * d) *
    Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2))
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  set C_m : ℝ := C' * (1 + C_d * S)
  have hCm_pos : 0 < C_m := by
    have := hD.const_pos.le
    have : 0 < 1 + C_d * S := by nlinarith
    positivity
  refine ⟨C_m, hCm_pos, fun t ht f x ↦ ?_⟩
  set r : ℝ := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [Measure.measure_univ_eq_zero.mp (hD.measure_univ_eq_zero_of_ball_eq_zero x hr h0)]
  rcases eq_or_ne (μ (ball x r)) ⊤ with htop | htop
  · have hP0 : ∀ y, P t x y = 0 := fun y ↦ by
      have h1 := hswap t ht x y
      rw [htop, ENNReal.toReal_top, inv_zero, mul_zero, zero_mul] at h1
      exact abs_nonpos_iff.mp h1
    simp [hP0]
  have hvol_pos : 0 < (μ (ball x r)).toReal := ENNReal.toReal_pos h0 htop
  have hinv_eq : ENNReal.ofReal (μ (ball x r)).toReal⁻¹ = (μ (ball x r))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hvol_pos, ENNReal.ofReal_toReal htop]
  let g : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |P t x y| * ‖f y‖ₑ
  let A : ℕ → Set Y := fun k ↦ ball x ((2 : ℝ) ^ (k + 1) * r) \ ball x ((2 : ℝ) ^ k * r)
  have hcover : (univ : Set Y) ⊆ ball x r ∪ ⋃ k : ℕ, A k := fun y _ ↦ by
    by_cases hy : dist y x < r
    · exact Or.inl hy
    · obtain ⟨k, hk1, hk2⟩ := exists_two_pow_le_lt' ((one_le_div hr).mpr (not_lt.mp hy))
      exact Or.inr <| mem_iUnion.mpr
        ⟨k, (div_lt_iff₀ hr).mp hk2, by rw [mem_ball, not_lt]; exact (le_div_iff₀ hr).mp hk1⟩
  have hB0 : ∫⁻ y in ball x r, g y ∂μ ≤
      ENNReal.ofReal C' * TauCeti.maximalFunction μ f x := by
    have hpt : ∀ y ∈ ball x r, g y ≤ ENNReal.ofReal C' * (μ (ball x r))⁻¹ * ‖f y‖ₑ := fun y _ ↦ by
      dsimp [g]
      have hexp : Real.exp (-(dist x y) ^ 2 / (2 * c * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have h1 : |P t x y| ≤ C' * (μ (ball x r)).toReal⁻¹ := by
        have := hswap t ht x y
        have hnn : 0 ≤ C' * (μ (ball x r)).toReal⁻¹ := by positivity
        nlinarith
      refine mul_le_mul_left ?_ _
      calc ENNReal.ofReal |P t x y|
        _ ≤ ENNReal.ofReal (C' * (μ (ball x r)).toReal⁻¹) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal C' * (μ (ball x r))⁻¹ := by
          rw [ENNReal.ofReal_mul hC'.le, hinv_eq]
    calc ∫⁻ y in ball x r, g y ∂μ
      _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal C' * (μ (ball x r))⁻¹ * ‖f y‖ₑ ∂μ :=
        setLIntegral_mono' measurableSet_ball hpt
      _ = ENNReal.ofReal C' * (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.inv_ne_top.mpr h0))]
      _ = ENNReal.ofReal C' * ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
        rw [setLAverage_eq, div_eq_mul_inv, mul_assoc, mul_comm (μ (ball x r))⁻¹]
      _ ≤ ENNReal.ofReal C' * TauCeti.maximalFunction μ f x :=
        mul_le_mul_right (TauCeti.setLAverage_le_maximalFunction μ f x hr) _
  have hAk : ∀ k : ℕ, ∫⁻ y in A k, g y ∂μ ≤
      ENNReal.ofReal (C' * C_d * ((2 : ℝ) ^ (((k : ℝ) + 1) * d) *
        Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2)))) *
        TauCeti.maximalFunction μ f x := fun k ↦ by
    set rk : ℝ := (2 : ℝ) ^ (k + 1) * r
    have hrk : 0 < rk := by positivity
    have hvol_k : μ (ball x rk) ≤
        ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) * μ (ball x r) :=
      hD.measure_ball_mul_le x hr (one_le_pow₀ one_le_two)
    have hbk_0 : μ (ball x rk) ≠ 0 := fun hz ↦ h0 <| le_antisymm
      ((measure_mono (ball_subset_ball (by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
        dsimp [rk]; nlinarith))).trans hz.le) zero_le
    have hbk_top : μ (ball x rk) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hvol_k
    have hpt : ∀ y ∈ A k, g y ≤
        ENNReal.ofReal (C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2))) *
          (μ (ball x r))⁻¹ * ‖f y‖ₑ := fun y hy ↦ by
      dsimp [g]
      have hge : (2 : ℝ) ^ k * r ≤ dist x y := by
        rw [dist_comm]; exact not_lt.mp (by simpa [mem_ball] using hy.2)
      have hsq : ((2 : ℝ) ^ k * r) ^ 2 ≤ (dist x y) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
      have hexp_le : Real.exp (-(dist x y) ^ 2 / (2 * c * t)) ≤
          Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hrt2 : r ^ 2 = t := Real.sq_sqrt ht.le
        rw [show -(dist x y) ^ 2 / (2 * c * t) = -((2 * c)⁻¹ * ((dist x y) ^ 2 / r ^ 2)) by
          rw [hrt2]; field_simp [hc.ne', ht.ne']]
        have hdiv : ((2 : ℝ) ^ k) ^ 2 ≤ (dist x y) ^ 2 / r ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hr)]; rw [mul_pow] at hsq; exact hsq
        nlinarith [inv_pos.mpr (show 0 < 2 * c by positivity)]
      have h1 : |P t x y| ≤
          C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2)) * (μ (ball x r)).toReal⁻¹ := by
        calc |P t x y|
          _ ≤ C' * (μ (ball x r)).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (2 * c * t)) :=
            hswap t ht x y
          _ ≤ C' * (μ (ball x r)).toReal⁻¹ * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2)) * (μ (ball x r)).toReal⁻¹ := by
            ring
      refine mul_le_mul_left ?_ _
      calc ENNReal.ofReal |P t x y|
        _ ≤ ENNReal.ofReal (C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2)) *
              (μ (ball x r)).toReal⁻¹) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal (C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2))) *
              (μ (ball x r))⁻¹ := by
          rw [ENNReal.ofReal_mul (by positivity), hinv_eq]
    have hint_eq : ∫⁻ y in ball x rk, ‖f y‖ₑ ∂μ =
        μ (ball x rk) * ⨍⁻ y in ball x rk, ‖f y‖ₑ ∂μ := by
      rw [setLAverage_eq, mul_comm, ENNReal.div_mul_cancel hbk_0 hbk_top]
    have hratio : (μ (ball x r))⁻¹ * μ (ball x rk) ≤
        ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) := by
      calc (μ (ball x r))⁻¹ * μ (ball x rk)
        _ ≤ (μ (ball x r))⁻¹ * (ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) *
              μ (ball x r)) := mul_le_mul_right hvol_k _
        _ = ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) *
              ((μ (ball x r))⁻¹ * μ (ball x r)) := by ring
        _ = ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) := by
          rw [ENNReal.inv_mul_cancel h0 htop, mul_one]
    have hpow_d : ((2 : ℝ) ^ (k + 1)) ^ d = (2 : ℝ) ^ (((k : ℝ) + 1) * d) := by
      rw [← Real.rpow_natCast 2 (k + 1), ← Real.rpow_mul two_pos.le, Nat.cast_add, Nat.cast_one]
    calc ∫⁻ y in A k, g y ∂μ
      _ ≤ ∫⁻ y in A k, ENNReal.ofReal (C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2))) *
            (μ (ball x r))⁻¹ * ‖f y‖ₑ ∂μ :=
        setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
      _ ≤ ∫⁻ y in ball x rk, ENNReal.ofReal (C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2))) *
            (μ (ball x r))⁻¹ * ‖f y‖ₑ ∂μ :=
        lintegral_mono_set sdiff_subset
      _ = ENNReal.ofReal (C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2))) *
            (μ (ball x r))⁻¹ * ∫⁻ y in ball x rk, ‖f y‖ₑ ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.inv_ne_top.mpr h0))]
      _ = ENNReal.ofReal (C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2))) *
            ((μ (ball x r))⁻¹ * μ (ball x rk)) * ⨍⁻ y in ball x rk, ‖f y‖ₑ ∂μ := by
        rw [hint_eq]; ring
      _ ≤ ENNReal.ofReal (C' * Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2))) *
            ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) *
            TauCeti.maximalFunction μ f x := by
        have havg := TauCeti.setLAverage_le_maximalFunction μ f x hrk
        exact mul_le_mul (mul_le_mul_right hratio _) havg zero_le zero_le
      _ = ENNReal.ofReal (C' * C_d * ((2 : ℝ) ^ (((k : ℝ) + 1) * d) *
            Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2)))) *
            TauCeti.maximalFunction μ f x := by
        rw [← ENNReal.ofReal_mul (by positivity), hpow_d]
        congr 2; ring
  calc ∫⁻ y, g y ∂μ
    _ = ∫⁻ y in univ, g y ∂μ := (setLIntegral_univ g).symm
    _ ≤ ∫⁻ y in ball x r ∪ ⋃ k : ℕ, A k, g y ∂μ := lintegral_mono_set hcover
    _ ≤ ∫⁻ y in ball x r, g y ∂μ + ∑' k : ℕ, ∫⁻ y in A k, g y ∂μ :=
      (lintegral_union_le g _ _).trans (add_le_add_right (lintegral_iUnion_le A g) _)
    _ ≤ ENNReal.ofReal C' * TauCeti.maximalFunction μ f x +
        ∑' k : ℕ, ENNReal.ofReal (C' * C_d * ((2 : ℝ) ^ (((k : ℝ) + 1) * d) *
          Real.exp (-((2 * c)⁻¹ * ((2 : ℝ) ^ k) ^ 2)))) *
          TauCeti.maximalFunction μ f x := add_le_add hB0 (tsum_le_tsum hAk)
    _ = ENNReal.ofReal C_m * TauCeti.maximalFunction μ f x := by
      rw [ENNReal.tsum_mul_right, ← add_mul]
      congr 1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by have := hD.const_pos.le; positivity)
        (hsum.mul_left _), tsum_mul_left, ← ENNReal.ofReal_add hC'.le
          (by have := hD.const_pos.le; positivity)]
      congr 1; dsimp [C_m, S]; ring

/-- Pointwise domination of the heat maximal operator `heatMaximalOp μ P f` by the centered
Hardy–Littlewood maximal function `TauCeti.maximalFunction μ f`. -/
theorem HasUpperGaussianBound.heatMaximalOp_le_maximalFunction
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C_m > 0, ∀ (f : Y → ℂ) (x : Y),
      heatMaximalOp μ P f x ≤ ENNReal.ofReal C_m * TauCeti.maximalFunction μ f x := by
  obtain ⟨C_m, hCm, hdom⟩ := hUG.lintegral_abs_mul_enorm_le_maximalFunction hD
  refine ⟨C_m, hCm, fun f x ↦ heatMaximalOp_le fun t ht ↦ ?_⟩
  calc ‖∫ y, (P t x y : ℂ) * f y ∂μ‖ₑ
    _ ≤ ∫⁻ y, ‖(P t x y : ℂ) * f y‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y, ENNReal.ofReal |P t x y| * ‖f y‖ₑ ∂μ := lintegral_congr fun y ↦ by
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal C_m * TauCeti.maximalFunction μ f x := hdom t ht f x

/-- `L^∞` endpoint bound for `heatMaximalOp`:
`heatMaximalOp μ P f x ≤ ENNReal.ofReal C_m * eLpNormEssSup f μ`. -/
theorem HasUpperGaussianBound.heatMaximalOp_le_eLpNormEssSup
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C_m > 0, ∀ (f : Y → ℂ) (x : Y),
      heatMaximalOp μ P f x ≤ ENNReal.ofReal C_m * eLpNormEssSup f μ := by
  obtain ⟨C_m, hCm, hdom⟩ := hUG.heatMaximalOp_le_maximalFunction hD
  refine ⟨C_m, hCm, fun f x ↦ (hdom f x).trans (mul_le_mul_right ?_ _)⟩
  exact (TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x).trans
    (TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup μ f x)

end PointwiseDomination

section WeakAndStrongLp

variable {Y : Type*} [PseudoMetricSpace Y] [TopologicalSpace.SeparableSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}

private lemma polyDoubling_nnreal_pos {d C_d : ℝ} (hC_d : 0 < C_d) :
    0 < (((Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2 : ℝ≥0) : ℝ) := by
  have h1 : 0 < C_d * (2 : ℝ) ^ d := by positivity
  change 0 < (max (C_d * (2 : ℝ) ^ d) 0) ^ 2
  rw [max_eq_left h1.le]
  positivity

/-- Weak-type `(1, 1)` inequality for `heatMaximalOp` on a separable opens-measurable space
under `(D)` and `(UG)`. -/
theorem HasUpperGaussianBound.mul_measure_lt_heatMaximalOp_le
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ K > 0, ∀ (f : Y → ℂ) (s : ℝ≥0∞),
      s * μ {x | s < heatMaximalOp μ P f x} ≤ ENNReal.ofReal K * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  obtain ⟨C_m, hCm, hdom⟩ := hUG.heatMaximalOp_le_maximalFunction hD
  set D₀ : ℝ≥0 := (Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2
  have hD₀_pos : 0 < (D₀ : ℝ) := polyDoubling_nnreal_pos hD.const_pos
  refine ⟨C_m * (D₀ : ℝ) ^ 3, by positivity, fun f s ↦ ?_⟩
  have hcm0 : ENNReal.ofReal C_m ≠ 0 := (ENNReal.ofReal_pos.mpr hCm).ne'
  have hcm_top : ENNReal.ofReal C_m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {x | s < heatMaximalOp μ P f x} ⊆
      {x | (ENNReal.ofReal C_m)⁻¹ * s < TauCeti.maximalFunction μ f x} := fun x hx ↦ by
    simp only [mem_ofPred_eq] at hx ⊢
    have hlt : s < ENNReal.ofReal C_m * TauCeti.maximalFunction μ f x := hx.trans_le (hdom f x)
    by_contra! hge
    refine hlt.not_ge ?_
    calc ENNReal.ofReal C_m * TauCeti.maximalFunction μ f x
      _ ≤ ENNReal.ofReal C_m * ((ENNReal.ofReal C_m)⁻¹ * s) := mul_le_mul_right hge _
      _ = s := by rw [← mul_assoc, ENNReal.mul_inv_cancel hcm0 hcm_top, one_mul]
  calc s * μ {x | s < heatMaximalOp μ P f x}
    _ = ENNReal.ofReal C_m *
          (((ENNReal.ofReal C_m)⁻¹ * s) * μ {x | s < heatMaximalOp μ P f x}) := by
      rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hcm0 hcm_top, one_mul]
    _ ≤ ENNReal.ofReal C_m *
          (((ENNReal.ofReal C_m)⁻¹ * s) *
            μ {x | (ENNReal.ofReal C_m)⁻¹ * s < TauCeti.maximalFunction μ f x}) :=
      mul_le_mul_right (mul_le_mul_right (measure_mono hsub) _) _
    _ ≤ ENNReal.ofReal C_m * ((D₀ : ℝ≥0∞) ^ 3 * ∫⁻ y, ‖f y‖ₑ ∂μ) :=
      mul_le_mul_right (hD.isDoublingMeasureWith.mul_measure_lt_maximalFunction_le f _) _
    _ = ENNReal.ofReal (C_m * (D₀ : ℝ) ^ 3) * ∫⁻ y, ‖f y‖ₑ ∂μ := by
      rw [← mul_assoc, ENNReal.ofReal_mul hCm.le]
      congr 2
      rw [ENNReal.ofReal_pow D₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Strong-type `(p, p)` lower Lebesgue integral inequality (`1 < p < ∞`) for `heatMaximalOp`
on a separable opens-measurable space under `(D)` and `(UG)`. -/
theorem HasUpperGaussianBound.lintegral_rpow_heatMaximalOp_le
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {p : ℝ} (hp : 1 < p) :
    ∃ K > 0, ∀ {f : Y → ℂ}, AEMeasurable f μ →
      ∫⁻ x, heatMaximalOp μ P f x ^ p ∂μ ≤ ENNReal.ofReal K * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  obtain ⟨C_m, hCm, hdom⟩ := hUG.heatMaximalOp_le_maximalFunction hD
  set D₀ : ℝ≥0 := (Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2
  have hD₀_pos : 0 < (D₀ : ℝ) := polyDoubling_nnreal_pos hD.const_pos
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  set K : ℝ := C_m ^ p * (p * (2 : ℝ) ^ p / (p - 1)) * (D₀ : ℝ) ^ 3
  have hK_pos : 0 < K := by
    have : 0 < C_m ^ p := Real.rpow_pos_of_pos hCm p
    have : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
    positivity
  refine ⟨K, hK_pos, fun {f} hf ↦ ?_⟩
  have hfac : ENNReal.ofReal C_m ^ p *
      (ENNReal.ofReal (p * (2 : ℝ) ^ p / (p - 1)) * (D₀ : ℝ≥0∞) ^ 3) = ENNReal.ofReal K := by
    rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hCm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hCm.le _),
      show (D₀ : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((D₀ : ℝ) ^ 3) by
        rw [ENNReal.ofReal_pow D₀.coe_nonneg, ENNReal.ofReal_coe_nnreal],
      ← ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ x, heatMaximalOp μ P f x ^ p ∂μ
    _ ≤ ∫⁻ x, (ENNReal.ofReal C_m * TauCeti.maximalFunction μ f x) ^ p ∂μ :=
      lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hdom f x) hp_pos.le
    _ = ∫⁻ x, ENNReal.ofReal C_m ^ p * TauCeti.maximalFunction μ f x ^ p ∂μ :=
      lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
    _ = ENNReal.ofReal C_m ^ p * ∫⁻ x, TauCeti.maximalFunction μ f x ^ p ∂μ :=
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal C_m ^ p *
          (ENNReal.ofReal (p * (2 : ℝ) ^ p / (p - 1)) * (D₀ : ℝ≥0∞) ^ 3 *
            ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) :=
      mul_le_mul_right (hD.isDoublingMeasureWith.lintegral_rpow_maximalFunction_le hf hp) _
    _ = ENNReal.ofReal K * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by rw [← mul_assoc, hfac]

/-- Strong-type `(p, p)` `eLpNorm` inequality (`1 < p ≤ ∞`) for `heatMaximalOp` on a separable
opens-measurable space under `(D)`, `(UG)`, and `AEStronglyMeasurable (heatMaximalOp μ P f) μ`. -/
theorem HasUpperGaussianBound.eLpNorm_heatMaximalOp_le
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ K > 0, ∀ {f : Y → ℂ},
      AEStronglyMeasurable (heatMaximalOp μ P f) μ →
      AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eLpNorm (heatMaximalOp μ P f) p μ ≤ ENNReal.ofReal K * eLpNorm f p μ := by
  obtain ⟨C_m, hCm, hdom⟩ := hUG.heatMaximalOp_le_maximalFunction hD
  have hdbl := hD.isDoublingMeasureWith
  set D₀ : ℝ≥0 := (Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2
  have hD₀_pos : 0 < (D₀ : ℝ) := polyDoubling_nnreal_pos hD.const_pos
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine ⟨C_m, hCm, fun {f} hmeas _ ↦ ?_⟩
    rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
    have hle : ∀ x, heatMaximalOp μ P f x ≤ ENNReal.ofReal C_m * eLpNorm f ⊤ μ := fun x ↦ by
      have h1 : heatMaximalOp μ P f x ≤ ENNReal.ofReal C_m * eLpNormEssSup f μ :=
        (hdom f x).trans (mul_le_mul_right
          ((TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x).trans
            (TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup μ f x)) _)
      refine h1.trans (mul_le_mul_right ?_ _)
      by_cases hfm : AEStronglyMeasurable f μ
      · rw [eLpNorm_exponent_top hfm]
      · rw [eLpNorm_of_not_aestronglyMeasurable hfm]; exact le_top
    exact essSup_le_of_ae_le _ (.of_forall fun x ↦ by simpa only [eNorm_eq_self] using hle x)
  · have hpr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
    have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpr
    have hbase_pos : 0 < p.toReal * (2 : ℝ) ^ p.toReal / (p.toReal - 1) * (D₀ : ℝ) ^ 3 := by
      have : 0 < p.toReal - 1 := sub_pos.mpr hpr
      have : 0 < (2 : ℝ) ^ p.toReal := Real.rpow_pos_of_pos two_pos _
      positivity
    set C_p : ℝ := (p.toReal * (2 : ℝ) ^ p.toReal / (p.toReal - 1) * (D₀ : ℝ) ^ 3) ^
      (1 / p.toReal)
    have hCp_pos : 0 < C_p := Real.rpow_pos_of_pos hbase_pos _
    refine ⟨C_m * C_p, by positivity, fun {f} hmeas hf ↦ ?_⟩
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hM_meas : AEStronglyMeasurable (TauCeti.maximalFunction μ f) μ :=
      (hdbl.measurable_maximalFunction hf).aestronglyMeasurable
    have h1 : eLpNorm (heatMaximalOp μ P f) p μ ≤
        ENNReal.ofReal C_m * eLpNorm (TauCeti.maximalFunction μ f) p μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hM_meas]
      simp only [eNorm_eq_self]
      calc (∫⁻ x, heatMaximalOp μ P f x ^ p.toReal ∂μ) ^ (1 / p.toReal)
        _ ≤ (∫⁻ x, (ENNReal.ofReal C_m * TauCeti.maximalFunction μ f x) ^ p.toReal ∂μ) ^
              (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x ↦
            ENNReal.rpow_le_rpow (hdom f x) hpr_pos.le) (by positivity)
        _ = (ENNReal.ofReal C_m ^ p.toReal *
              ∫⁻ x, TauCeti.maximalFunction μ f x ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
          congr 1
          rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le
            ENNReal.ofReal_ne_top)]
          exact lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le
        _ = ENNReal.ofReal C_m *
              (∫⁻ x, TauCeti.maximalFunction μ f x ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
    have h2 := hdbl.eLpNorm_maximalFunction_le hf hp hp_top
    have hCp_eq : (ENNReal.ofReal (p.toReal * (2 : ℝ) ^ p.toReal / (p.toReal - 1)) *
        (D₀ : ℝ≥0∞) ^ 3) ^ (1 / p.toReal) = ENNReal.ofReal C_p := by
      rw [show (D₀ : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((D₀ : ℝ) ^ 3) by
            rw [ENNReal.ofReal_pow D₀.coe_nonneg, ENNReal.ofReal_coe_nnreal],
        ← ENNReal.ofReal_mul (by
          have : 0 < p.toReal - 1 := sub_pos.mpr hpr
          have : 0 < (2 : ℝ) ^ p.toReal := Real.rpow_pos_of_pos two_pos _
          positivity),
        ENNReal.ofReal_rpow_of_pos hbase_pos]
    calc eLpNorm (heatMaximalOp μ P f) p μ
      _ ≤ ENNReal.ofReal C_m * eLpNorm (TauCeti.maximalFunction μ f) p μ := h1
      _ ≤ ENNReal.ofReal C_m * (ENNReal.ofReal C_p * eLpNorm f p μ) := by
        rw [← hCp_eq]; exact mul_le_mul_right h2 _
      _ = ENNReal.ofReal (C_m * C_p) * eLpNorm f p μ := by
        rw [← mul_assoc, ENNReal.ofReal_mul hCm.le]

end WeakAndStrongLp

end PaperLib.MeasureTheory
