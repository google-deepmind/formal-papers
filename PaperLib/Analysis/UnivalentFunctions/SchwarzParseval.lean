/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BiUnivalent.Basic
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent

import PaperLib.Analysis.Complex.DiskSpace.Basic
import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Schwarz Parseval Inequalities, Order-Four Composition, and Fifth Inverse Taylor Coefficients

Develops three analytical ingredients for higher-order geometric function theory on
`Metric.ball (0 : ℂ) 1`:

1. **Parseval coefficient inequalities on `Complex.IsSchwarzMap`**: every Schwarz map $\omega$
   admits an $H^2(\mathbb{D})$ realization of norm $\le 1$, yielding
   $\sum_{n=0}^\infty |c_n(\omega)|^2 \le 1$
   (`Complex.IsSchwarzMap.hasSum_norm_taylorCoeffZero_sq_le_one`),
   finite partial-sum bounds $\sum_{k=0}^N |c_k(\omega)|^2 \le 1$ and
   $\sum_{k=1}^N |c_k(\omega)|^2 \le 1$, together with strict-contraction and Blaschke-monomial
   sharpness examples;
2. **Third- and fourth-order composition Taylor formulas**: exact expressions for
   `Complex.taylorCoeffZero (G ∘ ω) 3` and `Complex.taylorCoeffZero (G ∘ ω) 4` when `G` is
   holomorphic on `Metric.ball (0 : ℂ) 1` and `ω` is a Schwarz map (extending
   `Complex.taylorCoeffZero_comp_zero_one_two`);
3. **Fifth-order inverse Taylor coefficient**: $b_5 = 14 a_2^4 - 21 a_2^2 a_3 + 3 a_3^2 + 6 a_2 a_4
   - a_5$ for local holomorphic inverses of `Complex.IsNormalizedAnalytic` maps,
   `PaperLib.Complex.IsBiUnivalentInverse` pairs, and `Complex.biUnivalentInv`.

## Main declarations

- `Complex.IsSchwarzMap.hasSum_norm_taylorCoeffZero_sq_le_one`,
  `Complex.IsSchwarzMap.sum_range_norm_taylorCoeffZero_sq_le_one`,
  `Complex.IsSchwarzMap.sum_Ico_norm_taylorCoeffZero_sq_le_one`: Parseval square-sum bounds for
  Taylor coefficients of Schwarz maps.
- `Complex.taylorCoeffZero_comp_three`, `Complex.taylorCoeffZero_comp_four`: third- and
  fourth-order Taylor coefficients of `G ∘ ω`.
- `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_five`,
  `Complex.IsBiUnivalentInverse.taylorCoeffZero_right_five`,
  `Complex.IsBiUnivalent.taylorCoeffZero_biUnivalentInv_five`: fifth-order inverse Taylor
  coefficient formulas.

## References

* Sahsene Altinkaya, Samaneh G. Hamidi, Jay M. Jahangiri, Sibel Yalcin, *Inclusion properties
  for bi-univalent functions of complex order defined by combining of Faber polynomial
  expansions and Fibonacci numbers*, arXiv:1901.07367 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Complex

/-! ### 1. Parseval square-sum inequalities on `Complex.IsSchwarzMap` -/

section SchwarzParseval

private lemma satisfiesHardyBound_two_of_isSchwarzMap {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DiskHardySpace.SatisfiesHardyBound 2 ω := by
  refine (DiskHardySpace.satisfiesHardyBound_iff 2 ω).mpr ⟨1, fun r hr ↦ ?_⟩
  rw [DiskHardySpace.radialMean_def]
  have hmem : ∀ θ : AddCircle (1 : ℝ),
      (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact hr.2
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      ‖ω ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ) :=
    ((hω.differentiableOn.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmem).norm).rpow_const
      fun _ ↦ Or.inr (by norm_num)
  calc
    ∫ θ, ‖ω ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ)
        ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫ _ : AddCircle (1 : ℝ), (1 : ℝ)
          ∂PolydiscHardyCore.unitCircleMeasure := by
        refine MeasureTheory.integral_mono
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (MeasureTheory.integrable_const _) fun θ ↦ ?_
        have hlt : ‖ω ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ < 1 :=
          mem_ball_zero_iff.mp (hω.mapsTo (hmem θ))
        rw [Real.rpow_two]
        nlinarith [norm_nonneg (ω ((r : ℂ) * PolydiscHardyCore.circleChar θ))]
    _ = 1 := by simp [MeasureTheory.probReal_univ]

private lemma taylorCoeffCLM_two_mk_isSchwarzMap {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hb : DiskHardySpace.SatisfiesHardyBound 2 ω) (n : ℕ) :
    DiskHardySpace.taylorCoeffCLM 2 n
        (DiskHardySpace.mkOfDifferentiableOn ω hω.differentiableOn hb) =
      taylorCoeffZero ω n := by
  let f := DiskHardySpace.mkOfDifferentiableOn ω hω.differentiableOn hb
  have hev : (⇑f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] ω := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hω.differentiableOn hb hz
  rw [DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, taylorCoeffZero_def, hev.iteratedDeriv_eq n]
  ring

/-- **Parseval series inequality on `Complex.IsSchwarzMap`.** For every Schwarz map `ω`, the
squares of the Taylor coefficients `‖taylorCoeffZero ω n‖ ^ 2` are summable with sum at most `1`.
-/
theorem IsSchwarzMap.hasSum_norm_taylorCoeffZero_sq_le_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ∃ S : ℝ, S ≤ 1 ∧ HasSum (fun n : ℕ ↦ ‖taylorCoeffZero ω n‖ ^ 2) S := by
  have hb := satisfiesHardyBound_two_of_isSchwarzMap hω
  let f := DiskHardySpace.mkOfDifferentiableOn ω hω.differentiableOn hb
  have hnorm_le : ‖f‖ ≤ 1 :=
    DiskHardySpace.norm_le_of_forall_apply_le f zero_le_one fun z hz ↦ by
      rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hω.differentiableOn hb hz]
      exact (mem_ball_zero_iff.mp (hω.mapsTo hz)).le
  have hsq_le : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
  have hp := DiskHardySpace.parseval_diskHardySpace_two f
  refine ⟨‖f‖ ^ 2, hsq_le, hp.congr_fun fun n ↦ ?_⟩
  rw [taylorCoeffCLM_two_mk_isSchwarzMap hω hb n]

/-- **Partial Parseval bound on `Complex.IsSchwarzMap`.** For every Schwarz map `ω` and every
`N : ℕ`, `∑ k ∈ Finset.range N, ‖taylorCoeffZero ω k‖ ^ 2 ≤ 1`. -/
theorem IsSchwarzMap.sum_range_norm_taylorCoeffZero_sq_le_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (N : ℕ) : ∑ k ∈ Finset.range N, ‖taylorCoeffZero ω k‖ ^ 2 ≤ 1 := by
  obtain ⟨S, hS_le, hsum⟩ := hω.hasSum_norm_taylorCoeffZero_sq_le_one
  exact (sum_le_hasSum (Finset.range N) (fun k _ ↦ sq_nonneg _) hsum).trans hS_le

/-- **Positive-index partial Parseval bound on `Complex.IsSchwarzMap`.** For every Schwarz map `ω`
and every `N : ℕ`, `∑ k ∈ Finset.Ico 1 N, ‖taylorCoeffZero ω k‖ ^ 2 ≤ 1`. -/
theorem IsSchwarzMap.sum_Ico_norm_taylorCoeffZero_sq_le_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (N : ℕ) : ∑ k ∈ Finset.Ico 1 N, ‖taylorCoeffZero ω k‖ ^ 2 ≤ 1 := by
  rcases le_or_gt N 1 with hN | hN
  · have hemp : Finset.Ico 1 N = ∅ := Finset.Ico_eq_empty_of_le hN
    rw [hemp, Finset.sum_empty]
    exact zero_le_one
  · have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
    have hsum := hω.sum_range_norm_taylorCoeffZero_sq_le_one N
    rw [hsplit, Finset.sum_insert h0_not, hω.taylorCoeffZero_zero, norm_zero,
      zero_pow two_ne_zero, zero_add] at hsum
    exact hsum

/-- Sharpness witness for Parseval on `Complex.IsSchwarzMap`: `ω(z) = z` attains equality `= 1`
for every `N ≥ 2`. -/
theorem sum_range_norm_taylorCoeffZero_sq_id {N : ℕ} (hN : 2 ≤ N) :
    IsSchwarzMap id ∧ ∑ k ∈ Finset.range N, ‖taylorCoeffZero id k‖ ^ 2 = 1 := by
  refine ⟨isSchwarzMap_id, ?_⟩
  have hid_k : ∀ k : ℕ, taylorCoeffZero (id : ℂ → ℂ) k = if k = 1 then 1 else 0 := by
    intro k
    match k with
    | 0 => simp [taylorCoeffZero_zero]
    | 1 => simp [taylorCoeffZero_one]
    | m + 2 =>
      have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
      simp [taylorCoeffZero_def, iteratedDeriv_succ', hd]
  have h1_mem : (1 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 1]
  · simp [hid_k 1]
  · intro k _ hk1
    simp [hid_k k, hk1]
  · intro h1; exact absurd h1_mem h1

/-- Strict-contraction witness: `ω(z) = z / 2` lies in `Complex.IsSchwarzMap` and has
`∑ k ∈ Finset.range N, ‖taylorCoeffZero ω k‖ ^ 2 ≤ 1 / 4` (strictly `< 1`). -/
theorem sum_range_norm_taylorCoeffZero_sq_half_id (N : ℕ) :
    IsSchwarzMap (fun z : ℂ ↦ z / 2) ∧
      ∑ k ∈ Finset.range N, ‖taylorCoeffZero (fun z : ℂ ↦ z / 2) k‖ ^ 2 ≤ 1 / 4 := by
  have hω : IsSchwarzMap (fun z : ℂ ↦ z / 2) := by
    rw [isSchwarzMap_iff]
    refine ⟨differentiableOn_id.div_const 2, fun z hz ↦ ?_, by simp⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
    linarith [mem_ball_zero_iff.mp hz]
  refine ⟨hω, ?_⟩
  have hcoeff : ∀ k : ℕ,
      taylorCoeffZero (fun z : ℂ ↦ z / 2) k = if k = 1 then (1 / 2 : ℂ) else 0 := by
    intro k
    match k with
    | 0 => simp [taylorCoeffZero_zero]
    | 1 =>
      rw [taylorCoeffZero_one]
      have hd : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
      exact hd.deriv
    | m + 2 =>
      have hd : deriv (fun z : ℂ ↦ z / 2) = fun _ ↦ (1 / 2 : ℂ) := funext fun z ↦ by
        simp
      simp [taylorCoeffZero_def, iteratedDeriv_succ']
  by_cases h1 : (1 : ℕ) ∈ Finset.range N
  · rw [Finset.sum_eq_single 1]
    · simp only [hcoeff 1, ↓reduceIte, one_div, norm_inv, Complex.norm_ofNat]
      norm_num
    · intro k _ hk1
      simp [hcoeff k, hk1]
    · intro hnot; exact absurd h1 hnot
  · have hsum0 : ∑ k ∈ Finset.range N, ‖taylorCoeffZero (fun z : ℂ ↦ z / 2) k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ 1 := fun heq ↦ h1 (heq ▸ hk)
        simp [hcoeff k, hk1]
    rw [hsum0]
    norm_num

end SchwarzParseval

/-! ### 2. Third- and fourth-order Taylor coefficients of compositions `G ∘ ω` -/

section CompositionTaylorFour

private lemma analyticAt_zero_of_diff {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    AnalyticAt ℂ F 0 :=
  hF.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private lemma iteratedDeriv_comp_up_to_four {G ω : ℂ → ℂ} (hG : AnalyticAt ℂ G (ω 0))
    (hω : AnalyticAt ℂ ω 0) :
    iteratedDeriv 3 (G ∘ ω) 0 =
        iteratedDeriv 3 G (ω 0) * deriv ω 0 ^ 3 +
          3 * iteratedDeriv 2 G (ω 0) * deriv ω 0 * iteratedDeriv 2 ω 0 +
          deriv G (ω 0) * iteratedDeriv 3 ω 0 ∧
      iteratedDeriv 4 (G ∘ ω) 0 =
        iteratedDeriv 4 G (ω 0) * deriv ω 0 ^ 4 +
          6 * iteratedDeriv 3 G (ω 0) * deriv ω 0 ^ 2 * iteratedDeriv 2 ω 0 +
          3 * iteratedDeriv 2 G (ω 0) * iteratedDeriv 2 ω 0 ^ 2 +
          4 * iteratedDeriv 2 G (ω 0) * deriv ω 0 * iteratedDeriv 3 ω 0 +
          deriv G (ω 0) * iteratedDeriv 4 ω 0 := by
  let G₁ := deriv G; let G₂ := deriv G₁; let G₃ := deriv G₂; let G₄ := deriv G₃
  let ω₁ := deriv ω; let ω₂ := deriv ω₁; let ω₃ := deriv ω₂; let ω₄ := deriv ω₃
  have hG1 := hG.deriv; have hG2 := hG1.deriv; have hG3 := hG2.deriv
  have hω1 := hω.deriv; have hω2 := hω1.deriv; have hω3 := hω2.deriv
  have hG_ev : ∀ᶠ z in 𝓝 (ω 0),
      AnalyticAt ℂ G z ∧ AnalyticAt ℂ G₁ z ∧ AnalyticAt ℂ G₂ z ∧ AnalyticAt ℂ G₃ z :=
    hG.eventually_analyticAt.and (hG1.eventually_analyticAt.and
      (hG2.eventually_analyticAt.and hG3.eventually_analyticAt))
  have hω_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      AnalyticAt ℂ ω z ∧ AnalyticAt ℂ ω₁ z ∧ AnalyticAt ℂ ω₂ z ∧ AnalyticAt ℂ ω₃ z :=
    hω.eventually_analyticAt.and (hω1.eventually_analyticAt.and
      (hω2.eventually_analyticAt.and hω3.eventually_analyticAt))
  have hGω_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      AnalyticAt ℂ G (ω z) ∧ AnalyticAt ℂ G₁ (ω z) ∧ AnalyticAt ℂ G₂ (ω z) ∧
        AnalyticAt ℂ G₃ (ω z) :=
    hω.continuousAt.tendsto.eventually hG_ev
  have hd1 : deriv (G ∘ ω) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ G₁ (ω z) * ω₁ z := by
    filter_upwards [hGω_ev, hω_ev] with z hGz hωz
    exact (hGz.1.differentiableAt.hasDerivAt.comp z
      hωz.1.differentiableAt.hasDerivAt).deriv
  have hd2 : deriv (deriv (G ∘ ω)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ G₂ (ω z) * ω₁ z ^ 2 + G₁ (ω z) * ω₂ z := by
    filter_upwards [hGω_ev, hω_ev, hd1.eventuallyEq_nhds] with z hGz hωz hev
    have hL : HasDerivAt (fun x ↦ G₁ (ω x) * ω₁ x)
        (G₂ (ω z) * ω₁ z ^ 2 + G₁ (ω z) * ω₂ z) z :=
      ((hGz.2.1.differentiableAt.hasDerivAt.comp z
        hωz.1.differentiableAt.hasDerivAt).fun_mul
        hωz.2.1.differentiableAt.hasDerivAt).congr_deriv
        (by dsimp only [Function.comp_apply, G₂, ω₁, ω₂]; ring)
    exact hev.deriv_eq.trans hL.deriv
  have hd3 : deriv (deriv (deriv (G ∘ ω))) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ G₃ (ω z) * ω₁ z ^ 3 + 3 * G₂ (ω z) * ω₁ z * ω₂ z + G₁ (ω z) * ω₃ z := by
    filter_upwards [hGω_ev, hω_ev, hd2.eventuallyEq_nhds] with z hGz hωz hev
    have ht1 := (hGz.2.2.1.differentiableAt.hasDerivAt.comp z
      hωz.1.differentiableAt.hasDerivAt).fun_mul
      (hωz.2.1.differentiableAt.hasDerivAt.fun_pow 2)
    have ht2 := (hGz.2.1.differentiableAt.hasDerivAt.comp z
      hωz.1.differentiableAt.hasDerivAt).fun_mul hωz.2.2.1.differentiableAt.hasDerivAt
    have hL : HasDerivAt (fun x ↦ G₂ (ω x) * ω₁ x ^ 2 + G₁ (ω x) * ω₂ x)
        (G₃ (ω z) * ω₁ z ^ 3 + 3 * G₂ (ω z) * ω₁ z * ω₂ z + G₁ (ω z) * ω₃ z) z :=
      (ht1.fun_add ht2).congr_deriv
        (by dsimp only [Function.comp_apply, G₂, G₃, ω₁, ω₂, ω₃]; simp only [Nat.cast_ofNat]; ring)
    exact hev.deriv_eq.trans hL.deriv
  have hd4 : iteratedDeriv 4 (G ∘ ω) 0 =
      G₄ (ω 0) * ω₁ 0 ^ 4 + 6 * G₃ (ω 0) * ω₁ 0 ^ 2 * ω₂ 0 + 3 * G₂ (ω 0) * ω₂ 0 ^ 2 +
        4 * G₂ (ω 0) * ω₁ 0 * ω₃ 0 + G₁ (ω 0) * ω₄ 0 := by
    have ht1 := (hG3.differentiableAt.hasDerivAt.comp 0
      hω.differentiableAt.hasDerivAt).fun_mul (hω1.differentiableAt.hasDerivAt.fun_pow 3)
    have ht2 := (((hG2.differentiableAt.hasDerivAt.comp 0
      hω.differentiableAt.hasDerivAt).const_mul (3 : ℂ)).fun_mul
      hω1.differentiableAt.hasDerivAt).fun_mul hω2.differentiableAt.hasDerivAt
    have ht3 := (hG1.differentiableAt.hasDerivAt.comp 0
      hω.differentiableAt.hasDerivAt).fun_mul hω3.differentiableAt.hasDerivAt
    have hL : HasDerivAt
        (fun x ↦ G₃ (ω x) * ω₁ x ^ 3 + 3 * G₂ (ω x) * ω₁ x * ω₂ x + G₁ (ω x) * ω₃ x)
        (G₄ (ω 0) * ω₁ 0 ^ 4 + 6 * G₃ (ω 0) * ω₁ 0 ^ 2 * ω₂ 0 + 3 * G₂ (ω 0) * ω₂ 0 ^ 2 +
          4 * G₂ (ω 0) * ω₁ 0 * ω₃ 0 + G₁ (ω 0) * ω₄ 0) 0 :=
      ((ht1.fun_add ht2).fun_add ht3).congr_deriv (by
        dsimp only [Function.comp_apply, G₂, G₃, G₄, ω₁, ω₂, ω₃, ω₄]
        simp only [Nat.cast_ofNat]; ring)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact hd3.deriv_eq.trans hL.deriv
  have hG2 : G₂ (ω 0) = iteratedDeriv 2 G (ω 0) := by
    simp only [G₂, G₁, iteratedDeriv_succ, iteratedDeriv_zero]
  have hG3 : G₃ (ω 0) = iteratedDeriv 3 G (ω 0) := by
    simp only [G₃, G₂, G₁, iteratedDeriv_succ, iteratedDeriv_zero]
  have hG4 : G₄ (ω 0) = iteratedDeriv 4 G (ω 0) := by
    simp only [G₄, G₃, G₂, G₁, iteratedDeriv_succ, iteratedDeriv_zero]
  have hω2 : ω₂ 0 = iteratedDeriv 2 ω 0 := by
    simp only [ω₂, ω₁, iteratedDeriv_succ, iteratedDeriv_zero]
  have hω3 : ω₃ 0 = iteratedDeriv 3 ω 0 := by
    simp only [ω₃, ω₂, ω₁, iteratedDeriv_succ, iteratedDeriv_zero]
  have hω4 : ω₄ 0 = iteratedDeriv 4 ω 0 := by
    simp only [ω₄, ω₃, ω₂, ω₁, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd3_0 : iteratedDeriv 3 (G ∘ ω) 0 =
      G₃ (ω 0) * ω₁ 0 ^ 3 + 3 * G₂ (ω 0) * ω₁ 0 * ω₂ 0 + G₁ (ω 0) * ω₃ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact hd3.self_of_nhds
  refine ⟨?_, ?_⟩
  · rw [hG2, hG3, hω2, hω3] at hd3_0; exact hd3_0
  · rw [hG2, hG3, hG4, hω2, hω3, hω4] at hd4; exact hd4

/-- **Third-order Taylor coefficient of `G ∘ ω`.** For `G` holomorphic on `Metric.ball (0 : ℂ) 1`
and `ω ∈ Complex.IsSchwarzMap`, expresses `taylorCoeffZero (G ∘ ω) 3` in terms of the Taylor
coefficients of `G` and `ω` at `0`. -/
theorem taylorCoeffZero_comp_three {G ω : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) (hω : IsSchwarzMap ω) :
    taylorCoeffZero (G ∘ ω) 3 =
      taylorCoeffZero G 1 * taylorCoeffZero ω 3 +
        2 * taylorCoeffZero G 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
        taylorCoeffZero G 3 * taylorCoeffZero ω 1 ^ 3 := by
  have hG0 : AnalyticAt ℂ G (ω 0) := by
    rw [hω.map_zero]; exact analyticAt_zero_of_diff hG
  have hω0 : AnalyticAt ℂ ω 0 := analyticAt_zero_of_diff hω.differentiableOn
  obtain ⟨h3, -⟩ := iteratedDeriv_comp_up_to_four hG0 hω0
  rw [hω.map_zero] at h3
  rw [taylorCoeffZero_def, h3]
  simp only [taylorCoeffZero_def, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    mul_one, iteratedDeriv_one]
  ring

/-- **Fourth-order Taylor coefficient of `G ∘ ω`.** For `G` holomorphic on `Metric.ball (0 : ℂ) 1`
and `ω ∈ Complex.IsSchwarzMap`, expresses `taylorCoeffZero (G ∘ ω) 4` in terms of the Taylor
coefficients of `G` and `ω` at `0`. -/
theorem taylorCoeffZero_comp_four {G ω : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) (hω : IsSchwarzMap ω) :
    taylorCoeffZero (G ∘ ω) 4 =
      taylorCoeffZero G 1 * taylorCoeffZero ω 4 +
        taylorCoeffZero G 2 * (taylorCoeffZero ω 2 ^ 2 +
          2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 3) +
        3 * taylorCoeffZero G 3 * taylorCoeffZero ω 1 ^ 2 * taylorCoeffZero ω 2 +
        taylorCoeffZero G 4 * taylorCoeffZero ω 1 ^ 4 := by
  have hG0 : AnalyticAt ℂ G (ω 0) := by
    rw [hω.map_zero]; exact analyticAt_zero_of_diff hG
  have hω0 : AnalyticAt ℂ ω 0 := analyticAt_zero_of_diff hω.differentiableOn
  obtain ⟨-, h4⟩ := iteratedDeriv_comp_up_to_four hG0 hω0
  rw [hω.map_zero] at h4
  rw [taylorCoeffZero_def, h4]
  simp only [taylorCoeffZero_def, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    mul_one, iteratedDeriv_one]
  ring

end CompositionTaylorFour

/-! ### 3. Fifth-order inverse Taylor coefficient formula -/

section LocalInverseFive

private lemma analyticAt_zero_of_localInv {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) : AnalyticAt ℂ g 0 := by
  have hf_an : AnalyticAt ℂ f 0 := analyticAt_zero_of_diff hf.differentiableOn
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  let g₀ := hf_an.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd
  have hg₀_an : AnalyticAt ℂ g₀ 0 := by
    have h := hf_an.analyticAt_localInverse hd
    rwa [hf.map_zero] at h
  have hg₀_inv : IsLocalInverseAtZero f g₀ := by
    refine isLocalInverseAtZero_iff.mpr ⟨hg₀_an.differentiableAt, ?_, ?_⟩
    · simpa [g₀, HasStrictDerivAt.localInverse, hf.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image
          (hf_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hd)
    · have h := hf_an.hasStrictDerivAt.eventually_right_inverse hd
      rwa [hf.map_zero] at h
  exact hg₀_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg₀_inv hg)

/-- **Fifth-order inverse Taylor coefficient formula.** For every `f ∈ Complex.IsNormalizedAnalytic`
and every local holomorphic inverse `g` of `f` at `0`,
`b₅ = 14 a₂⁴ - 21 a₂² a₃ + 3 a₃² + 6 a₂ a₄ - a₅`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_localInv_five {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 5 =
      14 * taylorCoeffZero f 2 ^ 4 - 21 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 +
        3 * taylorCoeffZero f 3 ^ 2 + 6 * taylorCoeffZero f 2 * taylorCoeffZero f 4 -
        taylorCoeffZero f 5 := by
  have hf_an : AnalyticAt ℂ f 0 := analyticAt_zero_of_diff hf.differentiableOn
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_zero_of_localInv hf hg
  have hg0 : g 0 = 0 := (isLocalInverseAtZero_iff.mp hg).2.1
  have hcomp_ev : (f ∘ g) =ᶠ[𝓝 (0 : ℂ)] id := (isLocalInverseAtZero_iff.mp hg).2.2
  let f₁ := deriv f; let f₂ := deriv f₁; let f₃ := deriv f₂; let f₄ := deriv f₃; let f₅ := deriv f₄
  let g₁ := deriv g; let g₂ := deriv g₁; let g₃ := deriv g₂; let g₄ := deriv g₃; let g₅ := deriv g₄
  have hf1_an := hf_an.deriv; have hf2_an := hf1_an.deriv; have hf3_an := hf2_an.deriv
  have hf4_an := hf3_an.deriv
  have hg1_an := hg_an.deriv; have hg2_an := hg1_an.deriv; have hg3_an := hg2_an.deriv
  have hg4_an := hg3_an.deriv
  have hf_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      AnalyticAt ℂ f z ∧ AnalyticAt ℂ f₁ z ∧ AnalyticAt ℂ f₂ z ∧
        AnalyticAt ℂ f₃ z ∧ AnalyticAt ℂ f₄ z :=
    hf_an.eventually_analyticAt.and (hf1_an.eventually_analyticAt.and
      (hf2_an.eventually_analyticAt.and (hf3_an.eventually_analyticAt.and
        hf4_an.eventually_analyticAt)))
  have hg_ev : ∀ᶠ w in 𝓝 (0 : ℂ),
      AnalyticAt ℂ g w ∧ AnalyticAt ℂ g₁ w ∧ AnalyticAt ℂ g₂ w ∧
        AnalyticAt ℂ g₃ w ∧ AnalyticAt ℂ g₄ w :=
    hg_an.eventually_analyticAt.and (hg1_an.eventually_analyticAt.and
      (hg2_an.eventually_analyticAt.and (hg3_an.eventually_analyticAt.and
        hg4_an.eventually_analyticAt)))
  have hgt : Tendsto g (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [hg0] using hg_an.continuousAt.tendsto
  have hfg_ev : ∀ᶠ w in 𝓝 (0 : ℂ),
      AnalyticAt ℂ f (g w) ∧ AnalyticAt ℂ f₁ (g w) ∧ AnalyticAt ℂ f₂ (g w) ∧
        AnalyticAt ℂ f₃ (g w) ∧ AnalyticAt ℂ f₄ (g w) :=
    hgt.eventually hf_ev
  have hd1_ev : (fun w ↦ f₁ (g w) * g₁ w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [hfg_ev, hg_ev, hcomp_ev.eventuallyEq_nhds] with w hfw hgw hev
    exact ((hfw.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).deriv.symm).trans (hev.deriv_eq.trans (deriv_id w))
  have hd2_ev : (fun w ↦ f₂ (g w) * g₁ w ^ 2 + f₁ (g w) * g₂ w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hfg_ev, hg_ev, hd1_ev.eventuallyEq_nhds] with w hfw hgw hev
    have hL := (hfw.2.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).fun_mul hgw.2.1.differentiableAt.hasDerivAt
    exact (hL.congr_deriv (by dsimp only [Function.comp_apply, f₂, g₁, g₂]; ring)).deriv.symm.trans
      (hev.deriv_eq.trans (deriv_const w (1 : ℂ)))
  have hd3_ev : (fun w ↦ f₃ (g w) * g₁ w ^ 3 + 3 * f₂ (g w) * g₁ w * g₂ w + f₁ (g w) * g₃ w)
      =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hfg_ev, hg_ev, hd2_ev.eventuallyEq_nhds] with w hfw hgw hev
    have ht1 := (hfw.2.2.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).fun_mul (hgw.2.1.differentiableAt.hasDerivAt.fun_pow 2)
    have ht2 := (hfw.2.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).fun_mul hgw.2.2.1.differentiableAt.hasDerivAt
    have hL : HasDerivAt (fun x ↦ f₂ (g x) * g₁ x ^ 2 + f₁ (g x) * g₂ x)
        (f₃ (g w) * g₁ w ^ 3 + 3 * f₂ (g w) * g₁ w * g₂ w + f₁ (g w) * g₃ w) w :=
      (ht1.fun_add ht2).congr_deriv (by
        change deriv f₂ (g w) * deriv g w * g₁ w ^ 2 +
            f₂ (g w) * (↑2 * g₁ w ^ (2 - 1) * deriv g₁ w) +
            (deriv f₁ (g w) * deriv g w * g₂ w + f₁ (g w) * deriv g₂ w) = _
        change f₃ (g w) * g₁ w * g₁ w ^ 2 +
            f₂ (g w) * (↑2 * g₁ w ^ (2 - 1) * g₂ w) +
            (f₂ (g w) * g₁ w * g₂ w + f₁ (g w) * g₃ w) = _
        simp only [Nat.add_one_sub_one, pow_one]; ring)
    exact hL.deriv.symm.trans (hev.deriv_eq.trans (deriv_const w (0 : ℂ)))
  have hd4_ev : (fun w ↦
        f₄ (g w) * g₁ w ^ 4 + 6 * f₃ (g w) * g₁ w ^ 2 * g₂ w + 3 * f₂ (g w) * g₂ w ^ 2 +
          4 * f₂ (g w) * g₁ w * g₃ w + f₁ (g w) * g₄ w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hfg_ev, hg_ev, hd3_ev.eventuallyEq_nhds] with w hfw hgw hev
    have ht1 := (hfw.2.2.2.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).fun_mul (hgw.2.1.differentiableAt.hasDerivAt.fun_pow 3)
    have ht2 := (((hfw.2.2.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).const_mul (3 : ℂ)).fun_mul
      hgw.2.1.differentiableAt.hasDerivAt).fun_mul hgw.2.2.1.differentiableAt.hasDerivAt
    have ht3 := (hfw.2.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).fun_mul hgw.2.2.2.1.differentiableAt.hasDerivAt
    have hL : HasDerivAt
        (fun x ↦ f₃ (g x) * g₁ x ^ 3 + 3 * f₂ (g x) * g₁ x * g₂ x + f₁ (g x) * g₃ x)
        (f₄ (g w) * g₁ w ^ 4 + 6 * f₃ (g w) * g₁ w ^ 2 * g₂ w + 3 * f₂ (g w) * g₂ w ^ 2 +
          4 * f₂ (g w) * g₁ w * g₃ w + f₁ (g w) * g₄ w) w :=
      ((ht1.fun_add ht2).fun_add ht3).congr_deriv (by
        change f₄ (g w) * g₁ w * g₁ w ^ 3 + f₃ (g w) * (↑3 * g₁ w ^ (3 - 1) * g₂ w) +
            ((3 * (f₃ (g w) * g₁ w) * g₁ w + 3 * f₂ (g w) * g₂ w) * g₂ w +
              3 * f₂ (g w) * g₁ w * g₃ w) +
            (f₂ (g w) * g₁ w * g₃ w + f₁ (g w) * g₄ w) = _
        norm_num; ring)
    exact hL.deriv.symm.trans (hev.deriv_eq.trans (deriv_const w (0 : ℂ)))
  have hd5 : f₅ 0 * g₁ 0 ^ 5 + 10 * f₄ 0 * g₁ 0 ^ 3 * g₂ 0 +
      15 * f₃ 0 * g₁ 0 * g₂ 0 ^ 2 + 10 * f₃ 0 * g₁ 0 ^ 2 * g₃ 0 +
      10 * f₂ 0 * g₂ 0 * g₃ 0 + 5 * f₂ 0 * g₁ 0 * g₄ 0 + f₁ 0 * g₅ 0 = 0 := by
    have ht1 := ((hg0.symm ▸ hf4_an.differentiableAt.hasDerivAt).comp 0
      hg_an.differentiableAt.hasDerivAt).fun_mul (hg1_an.differentiableAt.hasDerivAt.fun_pow 4)
    have ht2 := ((((hg0.symm ▸ hf3_an.differentiableAt.hasDerivAt).comp 0
      hg_an.differentiableAt.hasDerivAt).const_mul (6 : ℂ)).fun_mul
      (hg1_an.differentiableAt.hasDerivAt.fun_pow 2)).fun_mul hg2_an.differentiableAt.hasDerivAt
    have ht3 := (((hg0.symm ▸ hf2_an.differentiableAt.hasDerivAt).comp 0
      hg_an.differentiableAt.hasDerivAt).const_mul (3 : ℂ)).fun_mul
      (hg2_an.differentiableAt.hasDerivAt.fun_pow 2)
    have ht4 := ((((hg0.symm ▸ hf2_an.differentiableAt.hasDerivAt).comp 0
      hg_an.differentiableAt.hasDerivAt).const_mul (4 : ℂ)).fun_mul
      hg1_an.differentiableAt.hasDerivAt).fun_mul hg3_an.differentiableAt.hasDerivAt
    have ht5 := ((hg0.symm ▸ hf1_an.differentiableAt.hasDerivAt).comp 0
      hg_an.differentiableAt.hasDerivAt).fun_mul hg4_an.differentiableAt.hasDerivAt
    have hL : HasDerivAt
        (fun x ↦ f₄ (g x) * g₁ x ^ 4 + 6 * f₃ (g x) * g₁ x ^ 2 * g₂ x + 3 * f₂ (g x) * g₂ x ^ 2 +
          4 * f₂ (g x) * g₁ x * g₃ x + f₁ (g x) * g₄ x)
        (f₅ 0 * g₁ 0 ^ 5 + 10 * f₄ 0 * g₁ 0 ^ 3 * g₂ 0 +
          15 * f₃ 0 * g₁ 0 * g₂ 0 ^ 2 + 10 * f₃ 0 * g₁ 0 ^ 2 * g₃ 0 +
          10 * f₂ 0 * g₂ 0 * g₃ 0 + 5 * f₂ 0 * g₁ 0 * g₄ 0 + f₁ 0 * g₅ 0) 0 :=
      ((((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_add ht5).congr_deriv (by
        simp only [Function.comp_apply, hg0]
        change f₅ 0 * g₁ 0 * g₁ 0 ^ 4 + f₄ 0 * (↑4 * g₁ 0 ^ (4 - 1) * g₂ 0) +
            ((6 * (f₄ 0 * g₁ 0) * g₁ 0 ^ 2 + 6 * f₃ 0 * (↑2 * g₁ 0 ^ (2 - 1) * g₂ 0)) * g₂ 0 +
              6 * f₃ 0 * g₁ 0 ^ 2 * g₃ 0) +
            (3 * (f₃ 0 * g₁ 0) * g₂ 0 ^ 2 + 3 * f₂ 0 * (↑2 * g₂ 0 ^ (2 - 1) * g₃ 0)) +
            ((4 * (f₃ 0 * g₁ 0) * g₁ 0 + 4 * f₂ 0 * g₂ 0) * g₃ 0 +
              4 * f₂ 0 * g₁ 0 * g₄ 0) +
            (f₂ 0 * g₁ 0 * g₄ 0 + f₁ 0 * g₅ 0) = _
        simp only [Nat.add_one_sub_one, pow_one]; ring)
    exact hL.deriv.symm.trans (hd4_ev.deriv_eq.trans (deriv_const 0 0))
  have hf1_val : f₁ 0 = 1 := hf.deriv_zero
  have hg1_val : g₁ 0 = 1 := hf.deriv_localInv_zero hg
  have hf2_eq : f₂ 0 = 2 * taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hf3_eq : f₃ 0 = 6 * taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hf4_eq : f₄ 0 = 24 * taylorCoeffZero f 4 := by
    rw [taylorCoeffZero_four, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]; ring
  have hf5_eq : f₅ 0 = 120 * taylorCoeffZero f 5 := by
    rw [taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_succ, iteratedDeriv_one]
    norm_num [Nat.factorial]
    change f₅ 0 = 120 * (f₅ 0 / 120); ring
  have hg2_eq : g₂ 0 = -2 * taylorCoeffZero f 2 := by
    have h := hf.taylorCoeffZero_localInv_two hg
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one] at h
    change g₂ 0 / 2 = -taylorCoeffZero f 2 at h; linear_combination 2 * h
  have hg3_eq : g₃ 0 = 12 * taylorCoeffZero f 2 ^ 2 - 6 * taylorCoeffZero f 3 := by
    have h := hf.taylorCoeffZero_localInv_three hg
    rw [taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h
    change g₃ 0 / 6 = _ at h; linear_combination 6 * h
  have hg4_eq : g₄ 0 =
      -(120 * taylorCoeffZero f 2 ^ 3 - 120 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        24 * taylorCoeffZero f 4) := by
    have h := hf.taylorCoeffZero_localInv_four hg
    rw [taylorCoeffZero_four, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one] at h
    change g₄ 0 / 24 = _ at h; linear_combination 24 * h
  rw [hf1_val, hg1_val, hf2_eq, hf3_eq, hf4_eq, hf5_eq, hg2_eq, hg3_eq, hg4_eq] at hd5
  rw [taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_one]
  norm_num [Nat.factorial]
  change g₅ 0 / 120 = _; linear_combination hd5 / 120

/-- Fifth inverse Taylor coefficient
$b_5 = 14 a_2^4 - 21 a_2^2 a_3 + 3 a_3^2 + 6 a_2 a_4 - a_5$ for a bi-univalent inverse pair
`(f, g)`. -/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_five {f g : ℂ → ℂ}
    (h : PaperLib.Complex.IsBiUnivalentInverse f g) :
    taylorCoeffZero g 5 =
      14 * taylorCoeffZero f 2 ^ 4 - 21 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 +
        3 * taylorCoeffZero f 3 ^ 2 + 6 * taylorCoeffZero f 2 * taylorCoeffZero f 4 -
        taylorCoeffZero f 5 :=
  h.isSchlicht_left.isNormalizedAnalytic.taylorCoeffZero_localInv_five h.isLocalInverseAtZero

/-- Fifth Taylor coefficient of `Complex.biUnivalentInv f` for `f ∈ Complex.IsBiUnivalent`:
$b_5 = 14 a_2^4 - 21 a_2^2 a_3 + 3 a_3^2 + 6 a_2 a_4 - a_5$. -/
theorem IsBiUnivalent.taylorCoeffZero_biUnivalentInv_five {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    taylorCoeffZero (Complex.biUnivalentInv f) 5 =
      14 * taylorCoeffZero f 2 ^ 4 - 21 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 +
        3 * taylorCoeffZero f 3 ^ 2 + 6 * taylorCoeffZero f 2 * taylorCoeffZero f 4 -
        taylorCoeffZero f 5 :=
  hf.isNormalizedAnalytic.taylorCoeffZero_localInv_five hf.isLocalInverseAtZero_biUnivalentInv

end LocalInverseFive

end Complex
