/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.DirichletExplicitFull
import PaperLib.NumberTheory.LFunctions.DirichletPerron
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.CoefficientBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ExceptionalPole
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Horizontal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.LeftContour
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PoleRemoved
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PowerLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Principal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Repulsion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ResidueClass
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.SafeHeight
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Truncation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion

/-!
# Smoothed Character-Sum Equivalence for the Generalized Riemann Hypothesis

This module formalizes the smooth Abel summation formula for sequences weighted by
$C_c^{\infty}(\mathbb{R}_{>0})$ test functions (`DirichletCharacter.smooth_abel_summation` and
`DirichletCharacter.exists_smooth_abel_summation`), the unconditional linear growth bound for
smoothed twisted von Mangoldt sums (`DirichletCharacter.isBigO_smoothed_vonMangoldt_twist`), the
smoothed twisted von Mangoldt equivalence for the Generalized Riemann Hypothesis
(`GeneralizedRiemannHypothesis.iff_smoothed`), and the explicit primitive odd quadratic character
modulo $3$ and positive smooth compactly supported test function witnesses.

## Main declarations

* `DirichletCharacter.smooth_abel_summation`: smooth Abel summation for a sequence `a : ℕ → ℂ`
  with `a 0 = 0` against `B ∈ C_c^∞(ℝ_{>0})` supported in `[u₁, u₂] ⊂ (0, ∞)`.
* `DirichletCharacter.exists_smooth_abel_summation`: extraction of `[u₁, u₂] ⊂ (0, ∞)` and smooth
  Abel summation from `HasCompactSupport B` and `tsupport B ⊆ Set.Ioi 0`.
* `DirichletCharacter.isBigO_smoothed_vonMangoldt_twist`: unconditional `O(X)` upper bound for
  smoothed twisted von Mangoldt sums `∑' n, Λ(n) χ(n) B(n / X)`.
* `GeneralizedRiemannHypothesis.iff_smoothed`: equivalence of `GeneralizedRiemannHypothesis` with
  `RiemannHypothesis` together with the `O_{q, B, ε}(X^{1/2 + ε})` smoothed twisted von Mangoldt
  bounds for all primitive Dirichlet characters modulo `q > 1`.
* `DirichletCharacter.exists_isPrimitive_odd_isQuadratic_mod_three`: explicit primitive odd
  quadratic character witness modulo `3`.
* `DirichletCharacter.exists_smooth_compactSupport_Ioi_integral_pos`: explicit nonnegative
  smooth compactly supported test function on `(0, ∞)` with strictly positive integral.

## References

* William Banks, *The Generalized Riemann Hypothesis from zeros of the zeta function*,
  arXiv:2303.09510 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric Asymptotics
open scoped Topology ArithmeticFunction ContDiff LSeries.notation

namespace DirichletCharacter

/-! ### Section 1: Smooth Abel summation -/

/-- **Smooth Abel summation**: for a sequence `a : ℕ → ℂ` with `a 0 = 0`, a smooth function
`B : ℝ → ℂ` vanishing outside `[u₁, u₂] ⊂ (0, ∞)`, and `X > 0`, the series
`∑' n, a n * B (n / X)` is finitely supported (hence summable) and equals
`-∫ u in u₁..u₂, deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, a n`. -/
theorem smooth_abel_summation {a : ℕ → ℂ} (ha0 : a 0 = 0)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂)
    (hsupp : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ ↦ a n * B ((n : ℝ) / X)) ∧
    ∑' n : ℕ, a n * B ((n : ℝ) / X) =
      - ∫ u in u₁..u₂, deriv B u * (∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, a n) := by
  have hu₂ : 0 < u₂ := hu₁.trans_le hu₁₂
  have hXu₁_pos : 0 < X * u₁ := mul_pos hX hu₁
  have hXu₂_pos : 0 < X * u₂ := mul_pos hX hu₂
  have hXu₁₂ : X * u₁ ≤ X * u₂ := mul_le_mul_of_nonneg_left hu₁₂ hX.le
  set N : ℕ := ⌊X * u₂⌋₊
  have hfin_zero : ∀ n ∉ Finset.Iic N, a n * B ((n : ℝ) / X) = 0 := fun n hn ↦ by
    have hlt : N < n := by simpa only [Finset.mem_Iic, not_le] using hn
    have hXlt : X * u₂ < (n : ℝ) := Nat.lt_of_floor_lt hlt
    have hdiv_gt : u₂ < (n : ℝ) / X := (lt_div_iff₀ hX).mpr (by linarith)
    rw [hsupp _ fun hmem ↦ not_lt.mpr hmem.2 hdiv_gt, mul_zero]
  refine ⟨summable_of_ne_finset_zero hfin_zero, ?_⟩
  rw [tsum_eq_sum hfin_zero]
  let f : ℝ → ℂ := fun t ↦ B (t / X)
  have hf_diff : Differentiable ℝ f :=
    (hB.comp (contDiff_id.div_const X)).differentiable (by simp)
  have hf_int : IntegrableOn (deriv f) (Set.Icc 0 (X * u₂)) :=
    ((hB.comp (contDiff_id.div_const X)).continuous_deriv (by simp)).integrableOn_Icc
  have hsum_Icc : ∀ m : ℕ, ∑ k ∈ Finset.Icc 0 m, a k = ∑ k ∈ Finset.Ioc 0 m, a k := fun m ↦ by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le m), ha0, zero_add]
  have habel := sum_mul_eq_sub_integral_mul a hXu₂_pos.le (fun t _ ↦ hf_diff t) hf_int
  have hBu₂ : B u₂ = 0 := by
    have htend : Tendsto B (𝓝[>] u₂) (𝓝 (B u₂)) :=
      hB.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : B =ᶠ[𝓝[>] u₂] 0 :=
      Eventually.mono self_mem_nhdsWithin fun u hu ↦ hsupp u fun hmem ↦ not_le.mpr hu hmem.2
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
  have hf_end : f (X * u₂) = 0 := by
    dsimp only [f]; rw [mul_div_cancel_left₀ u₂ hX.ne', hBu₂]
  have hderiv_f : ∀ t : ℝ, deriv f t = ((X⁻¹ : ℝ) : ℂ) * deriv B (t / X) := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s / X) X⁻¹ t := by
      simpa only [one_div] using (hasDerivAt_id' t).div_const X
    have hd2 : HasDerivAt B (deriv B (t / X)) (t / X) :=
      (hB.differentiable (by simp) (t / X)).hasDerivAt
    change deriv (B ∘ fun s : ℝ ↦ s / X) t = ((X⁻¹ : ℝ) : ℂ) * deriv B (t / X)
    rw [(hd2.scomp t hd1).deriv, Complex.real_smul]
  have hsum_eq : ∑ k ∈ Finset.Iic N, a k * B ((k : ℝ) / X) =
      ∑ k ∈ Finset.Icc 0 N, f k * a k := by
    rw [show Finset.Iic N = Finset.Icc 0 N by ext k; simp [Finset.mem_Iic, Finset.mem_Icc]]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
  rw [hsum_eq, habel, hf_end, zero_mul, zero_sub]
  congr 1
  have hint_full : IntegrableOn (fun t ↦ deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k)
      (Set.Icc 0 (X * u₂)) :=
    integrableOn_mul_sum_Icc a le_rfl hf_int
  have hI1 : IntervalIntegrable (fun t ↦ deriv f t * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k)
      volume 0 (X * u₁) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hXu₁_pos.le]
    exact (hint_full.mono_set (Set.Icc_subset_Icc_right hXu₁₂)).congr_fun
      (fun t _ ↦ by dsimp only; rw [hsum_Icc]) measurableSet_Icc
  have hI2 : IntervalIntegrable (fun t ↦ deriv f t * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k)
      volume (X * u₁) (X * u₂) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hXu₁₂]
    exact (hint_full.mono_set (Set.Icc_subset_Icc_left hXu₁_pos.le)).congr_fun
      (fun t _ ↦ by dsimp only; rw [hsum_Icc]) measurableSet_Icc
  have hzero_left : ∫ t in (0 : ℝ)..(X * u₁), deriv f t * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k = 0 := by
    rw [intervalIntegral.integral_of_le hXu₁_pos.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hlt : t / X < u₁ := (div_lt_iff₀ hX).mpr (by linarith [ht.2])
    have hB0 : B =ᶠ[𝓝 (t / X)] 0 :=
      Eventually.mono (isOpen_Iio.mem_nhds hlt) fun u hu ↦ hsupp u fun hmem ↦ not_le.mpr hu hmem.1
    have hder0 : deriv B (t / X) = 0 := by rw [hB0.deriv_eq]; simp
    rw [hderiv_f t, hder0, mul_zero, zero_mul]
  calc ∫ t in Set.Ioc 0 (X * u₂), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k
      = ∫ t in Set.Ioc 0 (X * u₂), deriv f t * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k :=
          setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [hsum_Icc]
    _ = ∫ t in (0 : ℝ)..(X * u₂), deriv f t * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k :=
          (intervalIntegral.integral_of_le hXu₂_pos.le).symm
    _ = (∫ t in (0 : ℝ)..(X * u₁), deriv f t * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k) +
          ∫ t in (X * u₁)..(X * u₂), deriv f t * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k :=
          (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
    _ = ∫ t in (X * u₁)..(X * u₂),
          ((X⁻¹ : ℝ) : ℂ) * (deriv B (t / X) * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k) := by
          rw [hzero_left, zero_add]
          exact intervalIntegral.integral_congr fun t _ ↦ by rw [hderiv_f t, mul_assoc]
    _ = X⁻¹ • ∫ t in (X * u₁)..(X * u₂), deriv B (t / X) * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k := by
          rw [intervalIntegral.integral_const_mul, Complex.real_smul]
    _ = ∫ u in u₁..u₂, deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, a n := by
          rw [← intervalIntegral.integral_comp_mul_left
            (fun t ↦ deriv B (t / X) * ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, a k) hX.ne']
          exact intervalIntegral.integral_congr fun u _ ↦ by rw [mul_div_cancel_left₀ u hX.ne']

/-- **Smooth Abel summation for compactly supported tests on `(0, ∞)`**: given `B` smooth and
compactly supported with `tsupport B ⊆ Set.Ioi 0`, extracts a compact subinterval `[u₁, u₂] ⊂
(0, ∞)` containing the support of `B` and yields smooth Abel summation for every `X > 0`. -/
theorem exists_smooth_abel_summation {a : ℕ → ℂ} (ha0 : a 0 = 0)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (hcomp : HasCompactSupport B)
    (hsupp : tsupport B ⊆ Set.Ioi 0) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ ≤ u₂ ∧
      (∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) ∧
      ∀ {X : ℝ}, 0 < X →
        Summable (fun n : ℕ ↦ a n * B ((n : ℝ) / X)) ∧
        ∑' n : ℕ, a n * B ((n : ℝ) / X) =
          - ∫ u in u₁..u₂, deriv B u * (∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, a n) := by
  by_cases hne : (tsupport B).Nonempty
  · have hsub_Icc : ∀ u : ℝ, u ∉ Set.Icc (sInf (tsupport B)) (sSup (tsupport B)) → B u = 0 :=
      fun u hu ↦ image_eq_zero_of_notMem_tsupport fun hum ↦
        hu ⟨csInf_le hcomp.bddBelow hum, le_csSup hcomp.bddAbove hum⟩
    exact ⟨sInf (tsupport B), sSup (tsupport B), hsupp (hcomp.sInf_mem hne),
      le_csSup hcomp.bddAbove (hcomp.sInf_mem hne), hsub_Icc, fun hX ↦
      smooth_abel_summation ha0 hB (hsupp (hcomp.sInf_mem hne))
        (le_csSup hcomp.bddAbove (hcomp.sInf_mem hne)) hsub_Icc hX⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ u : ℝ, B u = 0 := fun u ↦ image_eq_zero_of_notMem_tsupport (by simp [hne])
    exact ⟨1, 2, zero_lt_one, one_le_two, fun u _ ↦ hzero u, fun hX ↦
      smooth_abel_summation ha0 hB zero_lt_one one_le_two (fun u _ ↦ hzero u) hX⟩

/-! ### Section 2: Unconditional and conditional bounds on smoothed twisted sums -/

private lemma norm_vonMangoldt_mul_chi_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(Λ n : ℂ) * χ n‖ ≤ Λ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

private lemma intervalIntegrable_deriv_mul_psiTwist {q : ℕ} (χ : DirichletCharacter ℂ q)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) {u₁ u₂ X : ℝ} (hu₁₂ : u₁ ≤ u₂)
    {M : ℝ} (hbd : ∀ u ∈ Set.Icc u₁ u₂,
      ‖deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖ ≤ ‖deriv B u‖ * M) :
    IntervalIntegrable (fun u ↦ ‖deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖)
      volume u₁ u₂ := by
  have hint_deriv : IntervalIntegrable (fun u ↦ ‖deriv B u‖) volume u₁ u₂ :=
    ((hB.continuous_deriv (by simp)).norm).intervalIntegrable u₁ u₂
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu₁₂]
  refine Integrable.mono'
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hu₁₂).mp hint_deriv).mul_const M) ?_ ?_
  · have hfl : Measurable (fun u : ℝ ↦ ⌊X * u⌋₊) :=
      (measurable_id.const_mul X).nat_floor
    have hmeas_sum : Measurable (fun u : ℝ ↦ ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n) :=
      Measurable.comp (g := fun m : ℕ ↦ ∑ n ∈ Finset.Ioc 0 m, (Λ n : ℂ) * χ n)
        measurable_from_nat hfl
    exact (((hB.continuous_deriv (by simp)).measurable.mul hmeas_sum).norm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbd u hu

/-- **Unconditional `O(X)` bound for smoothed twisted von Mangoldt sums**: for every modulus
`q : ℕ`, every Dirichlet character `χ` modulo `q`, and every smooth compactly supported test
function `B` on `(0, ∞)`, `∑' n, Λ(n) * χ(n) * B(n / X) = O(X)` as `X → ∞`. -/
theorem isBigO_smoothed_vonMangoldt_twist {q : ℕ}
    (χ : DirichletCharacter ℂ q) {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    (hcomp : HasCompactSupport B) (hsupp : tsupport B ⊆ Set.Ioi 0) :
    (fun X : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X))
      =O[Filter.atTop] id := by
  have ha0 : (Λ 0 : ℂ) * χ ((0 : ℕ) : ZMod q) = 0 := by simp
  obtain ⟨u₁, u₂, hu₁, hu₁₂, _, habel⟩ :=
    exists_smooth_abel_summation (a := fun n : ℕ ↦ (Λ n : ℂ) * χ n) ha0 hB hcomp hsupp
  set I_B : ℝ := ∫ u in u₁..u₂, ‖deriv B u‖
  set C : ℝ := I_B * ((Real.log 4 + 4) * u₂)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  rw [(habel hX).2, norm_neg, id_eq, Real.norm_of_nonneg hX.le]
  have hint_deriv : IntervalIntegrable (fun u ↦ ‖deriv B u‖) volume u₁ u₂ :=
    ((hB.continuous_deriv (by simp)).norm).intervalIntegrable u₁ u₂
  have hbd_on : ∀ u ∈ Set.Icc u₁ u₂,
      ‖deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖ ≤
        ‖deriv B u‖ * ((Real.log 4 + 4) * u₂ * X) := fun u hu ↦ by
    have hu_pos : 0 < u := hu₁.trans_le hu.1
    have hsum_bd : ‖∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖ ≤
        (Real.log 4 + 4) * u₂ * X := calc
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, ‖(Λ n : ℂ) * χ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, Λ n :=
          Finset.sum_le_sum fun n _ ↦ norm_vonMangoldt_mul_chi_le χ n
      _ = Chebyshev.psi (X * u) := rfl
      _ ≤ (Real.log 4 + 4) * (X * u) := Chebyshev.psi_le_const_mul_self (mul_pos hX hu_pos).le
      _ ≤ (Real.log 4 + 4) * (X * u₂) := by gcongr; exact hu.2
      _ = (Real.log 4 + 4) * u₂ * X := by ring
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)
  calc ‖∫ u in u₁..u₂, deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖
      ≤ ∫ u in u₁..u₂, ‖deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu₁₂
    _ ≤ ∫ u in u₁..u₂, ‖deriv B u‖ * ((Real.log 4 + 4) * u₂ * X) :=
          intervalIntegral.integral_mono_on hu₁₂
            (intervalIntegrable_deriv_mul_psiTwist χ hB hu₁₂ hbd_on) (hint_deriv.mul_const _) hbd_on
    _ = C * X := by rw [intervalIntegral.integral_mul_const]; dsimp only [C, I_B]; ring

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f),
        Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ ↦ hf b]
    linarith

/-- Helper bounding a unit-height band sum `∑_{a ≤ Im ρ ≤ b} m_ρ * (x^(1/2) / ‖ρ‖)` inside
`[T - 1, T + 1]` where `n ≤ |Im ρ|` (`1 ≤ n`). -/
private lemma norm_dirichletZeroBand_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {x : ℝ} (hx_pos : 0 < x) {T C_cnt : ℝ}
    (hcnt : (dirichletZeroCount χ (T - 1) (T + 1) : ℝ) ≤
      C_cnt * Real.log ((q : ℝ) * (|T| + 4)))
    {a b : ℝ} (ha : T - 1 ≤ a) (hb : b ≤ T + 1) {n : ℕ} (hn1 : 1 ≤ n)
    (him : ∀ ρ ∈ dirichletZeroFinset χ a b, (n : ℝ) ≤ |ρ.im|) :
    ∑ ρ ∈ dirichletZeroFinset χ a b,
        (dirichletZeroOrder χ ρ : ℝ) * (x ^ (1 / 2 : ℝ) / ‖ρ‖) ≤
      C_cnt * Real.log ((q : ℝ) * (|T| + 4)) * (x ^ (1 / 2 : ℝ) / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsub : dirichletZeroFinset χ a b ⊆ dirichletZeroFinset χ (T - 1) (T + 1) := fun ρ hρ ↦ by
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
    exact (mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, ha.trans hlo, hhi.trans hb⟩
  have hsum1 : ∑ ρ ∈ dirichletZeroFinset χ a b,
        (dirichletZeroOrder χ ρ : ℝ) * (x ^ (1 / 2 : ℝ) / ‖ρ‖) ≤
      (dirichletZeroCount χ (T - 1) (T + 1) : ℝ) * (x ^ (1 / 2 : ℝ) / (n : ℝ)) := by
    calc _ ≤ ∑ ρ ∈ dirichletZeroFinset χ a b,
            (dirichletZeroOrder χ ρ : ℝ) * (x ^ (1 / 2 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hnorm_ge : (n : ℝ) ≤ ‖ρ‖ := (him ρ hρ).trans (Complex.abs_im_le_norm ρ)
          gcongr
      _ = ((∑ ρ ∈ dirichletZeroFinset χ a b, dirichletZeroOrder χ ρ : ℕ) : ℝ) *
            (x ^ (1 / 2 : ℝ) / (n : ℝ)) := by
          rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ (dirichletZeroCount χ (T - 1) (T + 1) : ℝ) * (x ^ (1 / 2 : ℝ) / (n : ℝ)) := by
          gcongr; rw [dirichletZeroCount_def]; exact Finset.sum_le_sum_of_subset hsub
  exact hsum1.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))

private lemma sum_Icc_log_div_le {q : ℕ} (hq3 : (3 : ℝ) ≤ (q : ℝ)) {x : ℝ} (hx2 : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log ((q : ℝ) * ((n : ℝ) + 4)) / (n : ℝ) ≤
      (Real.log (3 * (q : ℝ)) / Real.log 2 + 1) * (1 / Real.log 2 + 1) * (Real.log x) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hlog_ge_one : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
  have hlog3q_nn : 0 ≤ Real.log (3 * (q : ℝ)) := Real.log_nonneg (by linarith)
  set K3q : ℝ := Real.log (3 * (q : ℝ)) / Real.log 2 + 1
  set K1 : ℝ := 1 / Real.log 2 + 1
  have hK3q_pos : 0 < K3q := by dsimp only [K3q]; positivity
  have hlog3qx : Real.log (3 * (q : ℝ) * x) ≤ K3q * Real.log x := by
    rw [Real.log_mul (by positivity) hx_pos.ne']
    have h1 : Real.log (3 * (q : ℝ)) ≤ (Real.log (3 * (q : ℝ)) / Real.log 2) * Real.log x := by
      calc Real.log (3 * (q : ℝ)) = Real.log (3 * (q : ℝ)) * 1 := (mul_one _).symm
        _ ≤ Real.log (3 * (q : ℝ)) * (Real.log x / Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_ge_one hlog3q_nn
        _ = (Real.log (3 * (q : ℝ)) / Real.log 2) * Real.log x := by ring
    dsimp only [K3q]; linarith
  have hharm : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ ≤ K1 * Real.log x := by
    rw [show ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ = ((harmonic ⌊x⌋₊ : ℚ) : ℝ) by
      simp [harmonic_eq_sum_Icc]]
    calc ((harmonic ⌊x⌋₊ : ℚ) : ℝ) ≤ 1 + Real.log x := harmonic_floor_le_one_add_log x (by linarith)
      _ ≤ Real.log x / Real.log 2 + Real.log x := by gcongr
      _ = K1 * Real.log x := by dsimp only [K1]; ring
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log ((q : ℝ) * ((n : ℝ) + 4)) / (n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (K3q * Real.log x) * (n : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnx : (n : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx_pos.le)
        have hqn : (q : ℝ) * ((n : ℝ) + 4) ≤ 3 * (q : ℝ) * x := by
          have h4 : (n : ℝ) + 4 ≤ 3 * x := by linarith
          calc (q : ℝ) * ((n : ℝ) + 4) ≤ (q : ℝ) * (3 * x) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = 3 * (q : ℝ) * x := by ring
        have hlog_n : Real.log ((q : ℝ) * ((n : ℝ) + 4)) ≤ K3q * Real.log x :=
          (Real.log_le_log (by positivity) hqn).trans hlog3qx
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hlog_n (by positivity)
    _ = (K3q * Real.log x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ (K3q * Real.log x) * (K1 * Real.log x) := by gcongr
    _ = K3q * K1 * (Real.log x) ^ 2 := by ring

/-- Conditional zero-sum bound under `χ.RiemannHypothesis`:
`‖∑_{|Im ρ| ≤ x} m_ρ * (x^ρ / ρ)‖ ≤ C * x^(1/2) * (log x)^2` for `x ≥ 2`. -/
private lemma norm_dirichletZeroFinset_sum_le_of_rh {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (hRH : χ.RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖∑ ρ ∈ dirichletZeroFinset χ (-x) x,
          (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
  classical
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := exists_dirichletZeroCount_unit_band_le
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3q_nn : 0 ≤ Real.log (3 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hlog4q_nn : 0 ≤ Real.log ((q : ℝ) * 4) := Real.log_nonneg (by linarith)
  set K3q : ℝ := Real.log (3 * (q : ℝ)) / Real.log 2 + 1
  have hK3q_pos : 0 < K3q := by dsimp only [K3q]; positivity
  set K1 : ℝ := 1 / Real.log 2 + 1
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  set C_band : ℝ := 2 * C_cnt * Real.log ((q : ℝ) * 4) / (Real.log 2) ^ 2
  set C_sum : ℝ := 2 * C_cnt * K3q * K1
  refine ⟨C_band + C_sum + 1, by positivity, fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hlog_ge_one : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
  have hlogx_sq : 1 ≤ (Real.log x) ^ 2 / (Real.log 2) ^ 2 := by
    rw [← div_pow]; exact one_le_pow₀ hlog_ge_one
  have hx_sqrt_ge1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  let f : ℂ → ℝ := fun ρ ↦ (dirichletZeroOrder χ ρ : ℝ) * (x ^ (1 / 2 : ℝ) / ‖ρ‖)
  have hf_nn : ∀ ρ : ℂ, 0 ≤ f ρ := fun ρ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hZ_sum_le :
      ‖∑ ρ ∈ dirichletZeroFinset χ (-x) x,
          (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        ∑ ρ ∈ dirichletZeroFinset χ (-x) x, f ρ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hρ
    rw [norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hRH ρ h0 h1 hL]
  set S₀ : Finset ℂ := dirichletZeroFinset χ (-1) 1
  set S_pos : ℕ → Finset ℂ := fun n ↦ dirichletZeroFinset χ (n : ℝ) ((n : ℝ) + 1)
  set S_neg : ℕ → Finset ℂ := fun n ↦ dirichletZeroFinset χ (-((n : ℝ) + 1)) (-(n : ℝ))
  have hcov : dirichletZeroFinset χ (-x) x ⊆
      S₀ ∪ ((Finset.Icc 1 ⌊x⌋₊).biUnion S_pos) ∪ ((Finset.Icc 1 ⌊x⌋₊).biUnion S_neg) := by
    intro ρ hρ
    obtain ⟨hL, h0, h1, him_lo, him_hi⟩ := (mem_dirichletZeroFinset hne).mp hρ
    rw [Finset.mem_union, Finset.mem_union]
    rcases le_or_gt |ρ.im| 1 with habs | habs
    · left; left
      exact (mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, (abs_le.mp habs).1, (abs_le.mp habs).2⟩
    · rcases le_or_gt 0 ρ.im with him0 | him0
      · left; right
        have him1 : 1 < ρ.im := by rwa [abs_of_nonneg him0] at habs
        refine Finset.mem_biUnion.mpr ⟨⌊ρ.im⌋₊, Finset.mem_Icc.mpr
          ⟨Nat.le_floor (by norm_num; linarith), Nat.floor_mono him_hi⟩, ?_⟩
        exact (mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, Nat.floor_le him0,
          (Nat.lt_floor_add_one ρ.im).le⟩
      · right
        have him1 : 1 < -ρ.im := by rwa [abs_of_neg him0] at habs
        refine Finset.mem_biUnion.mpr ⟨⌊-ρ.im⌋₊, Finset.mem_Icc.mpr
          ⟨Nat.le_floor (by norm_num; linarith), Nat.floor_mono (by linarith)⟩, ?_⟩
        exact (mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1,
          by linarith [(Nat.lt_floor_add_one (-ρ.im)).le],
          by linarith [Nat.floor_le (by linarith : 0 ≤ -ρ.im)]⟩
  have hS0_le : ∑ ρ ∈ S₀, f ρ ≤ C_band * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
    have hterm : ∑ ρ ∈ S₀, f ρ ≤ (dirichletZeroCount χ (-1) 1 : ℝ) * (2 * x ^ (1 / 2 : ℝ)) := by
      calc ∑ ρ ∈ S₀, f ρ
          ≤ ∑ ρ ∈ S₀, (dirichletZeroOrder χ ρ : ℝ) * (2 * x ^ (1 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hρ
            have hnorm_ge : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
              calc (1 / 2 : ℝ) = |ρ.re| := by rw [hRH ρ h0 h1 hL]; norm_num
                _ ≤ ‖ρ‖ := Complex.abs_re_le_norm ρ
            have hdiv : x ^ (1 / 2 : ℝ) / ‖ρ‖ ≤ 2 * x ^ (1 / 2 : ℝ) := by
              rw [div_le_iff₀ (by linarith)]; nlinarith [hx_sqrt_ge1]
            dsimp only [f]; exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
        _ = (dirichletZeroCount χ (-1) 1 : ℝ) * (2 * x ^ (1 / 2 : ℝ)) := by
            rw [← Finset.sum_mul, dirichletZeroCount_def]; push_cast; rfl
    have hcnt0 := hcnt χ hχ hne 0
    simp only [zero_sub, zero_add, abs_zero] at hcnt0
    calc ∑ ρ ∈ S₀, f ρ
        ≤ (C_cnt * Real.log ((q : ℝ) * 4)) * (2 * x ^ (1 / 2 : ℝ)) :=
          hterm.trans (mul_le_mul_of_nonneg_right hcnt0 (by positivity))
      _ = (2 * C_cnt * Real.log ((q : ℝ) * 4)) * x ^ (1 / 2 : ℝ) * 1 := by ring
      _ ≤ (2 * C_cnt * Real.log ((q : ℝ) * 4)) * x ^ (1 / 2 : ℝ) *
            ((Real.log x) ^ 2 / (Real.log 2) ^ 2) := by gcongr
      _ = C_band * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by dsimp only [C_band]; ring
  have hSpos_le : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ∑ ρ ∈ S_pos n, f ρ ≤
        (C_cnt * x ^ (1 / 2 : ℝ)) * (Real.log ((q : ℝ) * ((n : ℝ) + 4)) / (n : ℝ)) :=
    fun n hn ↦ by
      have hcnt_n := hcnt χ hχ hne (n : ℝ)
      have hband := norm_dirichletZeroBand_le hne hx_pos hcnt_n (by linarith) le_rfl
        (Finset.mem_Icc.mp hn).1 fun ρ hρ ↦
          ((mem_dirichletZeroFinset hne).mp hρ).2.2.2.1.trans (le_abs_self ρ.im)
      rw [abs_of_nonneg (Nat.cast_nonneg n)] at hband
      exact hband.trans_eq (by ring)
  have hSneg_le : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ∑ ρ ∈ S_neg n, f ρ ≤
        (C_cnt * x ^ (1 / 2 : ℝ)) * (Real.log ((q : ℝ) * ((n : ℝ) + 4)) / (n : ℝ)) :=
    fun n hn ↦ by
      have hcnt_n := hcnt χ hχ hne (-(n : ℝ))
      have hband := norm_dirichletZeroBand_le hne hx_pos hcnt_n
        (a := -((n : ℝ) + 1)) (b := -(n : ℝ)) (by linarith) (by linarith)
        (Finset.mem_Icc.mp hn).1 fun ρ hρ ↦
          (by linarith [((mem_dirichletZeroFinset hne).mp hρ).2.2.2.2] :
            (n : ℝ) ≤ -ρ.im).trans (neg_le_abs ρ.im)
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at hband
      exact hband.trans_eq (by ring)
  have hharm_sum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (C_cnt * x ^ (1 / 2 : ℝ)) * (Real.log ((q : ℝ) * ((n : ℝ) + 4)) / (n : ℝ)) ≤
      (C_cnt * K3q * K1) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
    rw [← Finset.mul_sum]
    calc (C_cnt * x ^ (1 / 2 : ℝ)) *
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log ((q : ℝ) * ((n : ℝ) + 4)) / (n : ℝ)
        ≤ (C_cnt * x ^ (1 / 2 : ℝ)) * (K3q * K1 * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_Icc_log_div_le hq3 hx2) (by positivity)
      _ = (C_cnt * K3q * K1) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by ring
  have u1 : ∀ A B : Finset ℂ, ∑ ρ ∈ A ∪ B, f ρ ≤ (∑ ρ ∈ A, f ρ) + ∑ ρ ∈ B, f ρ := fun A B ↦ by
    linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f),
      Finset.sum_nonneg (s := A ∩ B) fun ρ _ ↦ hf_nn ρ]
  have hsplit : ∑ ρ ∈ S₀ ∪ (Finset.Icc 1 ⌊x⌋₊).biUnion S_pos ∪ (Finset.Icc 1 ⌊x⌋₊).biUnion S_neg,
      f ρ ≤ (∑ ρ ∈ S₀, f ρ) + (∑ ρ ∈ (Finset.Icc 1 ⌊x⌋₊).biUnion S_pos, f ρ) +
        ∑ ρ ∈ (Finset.Icc 1 ⌊x⌋₊).biUnion S_neg, f ρ :=
    (u1 _ _).trans (add_le_add (u1 _ _) le_rfl)
  have hpos_tot :=
    (sum_biUnion_le_of_nonneg _ _ hf_nn).trans ((Finset.sum_le_sum hSpos_le).trans hharm_sum)
  have hneg_tot :=
    (sum_biUnion_le_of_nonneg _ _ hf_nn).trans ((Finset.sum_le_sum hSneg_le).trans hharm_sum)
  calc ‖∑ ρ ∈ dirichletZeroFinset χ (-x) x, (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
      ≤ ∑ ρ ∈ dirichletZeroFinset χ (-x) x, f ρ := hZ_sum_le
    _ ≤ ∑ ρ ∈ S₀ ∪ (Finset.Icc 1 ⌊x⌋₊).biUnion S_pos ∪ (Finset.Icc 1 ⌊x⌋₊).biUnion S_neg, f ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun ρ _ _ ↦ hf_nn ρ
    _ ≤ (C_band + C_sum) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
        have htot : (∑ ρ ∈ S₀, f ρ) + (∑ ρ ∈ (Finset.Icc 1 ⌊x⌋₊).biUnion S_pos, f ρ) +
            ∑ ρ ∈ (Finset.Icc 1 ⌊x⌋₊).biUnion S_neg, f ρ ≤
            (C_band + C_sum) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
          dsimp only [C_sum]; linarith
        exact hsplit.trans htot
    _ ≤ (C_band + C_sum + 1) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
        have hxsq_nn : 0 ≤ x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by positivity
        nlinarith

/-- Conditional explicit-formula bound under `χ.RiemannHypothesis`:
`‖Chebyshev.psiTwist χ x‖ ≤ C * x^(1/2) * (log x)^2` for all `x ≥ 2`. -/
private lemma exists_norm_psiTwist_le_of_rh {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (hRH : χ.RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖Chebyshev.psiTwist χ x‖ ≤ C * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
  obtain ⟨C_exp, hC_exp, hexp⟩ := exists_psiZero_explicit_formula_all_T
  obtain ⟨C_Z, hC_Z, hZ_bd⟩ := norm_dirichletZeroFinset_sum_le_of_rh hχ hne hRH
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  set Kq : ℝ := Real.log (q : ℝ) / Real.log 2 + 2
  have hKq_pos : 0 < Kq := by dsimp only [Kq]; positivity
  set C_const : ℝ :=
    C_exp * (1 / Real.log 2 + Kq ^ 2) + 2 / Real.log 2 +
      ‖dirichletExplicitConst χ‖ / (Real.log 2) ^ 2
  refine ⟨C_Z + C_const + 1, by positivity, fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hlog_ge_one : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
  have hlogx_sq : 1 ≤ (Real.log x) ^ 2 / (Real.log 2) ^ 2 := by
    rw [← div_pow]; exact one_le_pow₀ hlog_ge_one
  have hx_sqrt_ge1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog_le_sq : Real.log x ≤ (Real.log x) ^ 2 / Real.log 2 := by
    calc Real.log x = Real.log x * 1 := (mul_one _).symm
      _ ≤ Real.log x * (Real.log x / Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_ge_one hlogx_pos.le
      _ = (Real.log x) ^ 2 / Real.log 2 := by ring
  have hpsi_diff := norm_psiTwist_sub_psiZero_le (by linarith : 1 ≤ x) χ
  have hexp_x := hexp χ hχ hne x x hx2 hx2
  have hlog_qxx : Real.log ((q : ℝ) * x * x) ≤ Kq * Real.log x := by
    have h1 : Real.log ((q : ℝ) * x * x) = Real.log (q : ℝ) + 2 * Real.log x := by
      rw [mul_assoc, Real.log_mul (by positivity) (by positivity),
        Real.log_mul hx_pos.ne' hx_pos.ne']; ring
    have h2 : Real.log (q : ℝ) ≤ (Real.log (q : ℝ) / Real.log 2) * Real.log x := by
      calc Real.log (q : ℝ) = Real.log (q : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.log (q : ℝ) * (Real.log x / Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_ge_one hlogq_nn
        _ = (Real.log (q : ℝ) / Real.log 2) * Real.log x := by ring
    dsimp only [Kq]; linarith
  have herr_le : C_exp * (Real.log x * min 1 (x / (x * Real.distOtherPrimePow x)) +
      x / x * (Real.log ((q : ℝ) * x * x)) ^ 2) ≤
      C_exp * (1 / Real.log 2 + Kq ^ 2) * (Real.log x) ^ 2 := by
    have hmin1 : Real.log x * min 1 (x / (x * Real.distOtherPrimePow x)) ≤ Real.log x :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hlogx_pos.le).trans_eq (mul_one _)
    have hqxx1 : 1 ≤ (q : ℝ) * x * x := by
      have hqx : 6 ≤ (q : ℝ) * x := by nlinarith
      nlinarith
    have hqxx_sq : x / x * (Real.log ((q : ℝ) * x * x)) ^ 2 ≤ Kq ^ 2 * (Real.log x) ^ 2 := by
      rw [div_self hx_pos.ne', one_mul]
      calc (Real.log ((q : ℝ) * x * x)) ^ 2 ≤ (Kq * Real.log x) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg hqxx1) hlog_qxx 2
        _ = Kq ^ 2 * (Real.log x) ^ 2 := by ring
    calc C_exp * (Real.log x * min 1 (x / (x * Real.distOtherPrimePow x)) +
          x / x * (Real.log ((q : ℝ) * x * x)) ^ 2)
        ≤ C_exp * (Real.log x + Kq ^ 2 * (Real.log x) ^ 2) := by gcongr
      _ ≤ C_exp * ((Real.log x) ^ 2 / Real.log 2 + Kq ^ 2 * (Real.log x) ^ 2) := by gcongr
      _ = C_exp * (1 / Real.log 2 + Kq ^ 2) * (Real.log x) ^ 2 := by ring
  have hlog_xm1 : ‖(1 / 2 : ℂ) * (Real.log (x - 1) : ℂ)‖ ≤ Real.log x / 2 := by
    have hnn : 0 ≤ Real.log (x - 1) := Real.log_nonneg (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    norm_num
    linarith [Real.log_le_log (by linarith : 0 < x - 1) (by linarith : x - 1 ≤ x)]
  have hlog_xp1 : ‖(1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ)‖ ≤ Real.log x := by
    have hnn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    have hxp1_le : Real.log (x + 1) ≤ 2 * Real.log x := by
      calc Real.log (x + 1) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log x := by rw [Real.log_pow]; ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    calc (1 / 2 : ℝ) * ‖χ (-1)‖ * Real.log (x + 1)
        ≤ (1 / 2 : ℝ) * 1 * (2 * Real.log x) := by gcongr; exact χ.norm_le_one _
      _ = Real.log x := by ring
  set Z_sum : ℂ :=
    ∑ ρ ∈ dirichletZeroFinset χ (-x) x, (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  set Z_main : ℂ :=
    -Z_sum - (1 / 2 : ℂ) * (Real.log (x - 1) : ℂ) -
      (1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ) + dirichletExplicitConst χ
  have htri : ‖Chebyshev.psiTwist χ x‖ ≤
      ‖Chebyshev.psiTwist χ x - psiZero x χ‖ + ‖psiZero x χ - Z_main‖ + ‖Z_sum‖ +
        ‖(1 / 2 : ℂ) * (Real.log (x - 1) : ℂ)‖ +
        ‖(1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ)‖ +
        ‖dirichletExplicitConst χ‖ := by
    set t1 := Chebyshev.psiTwist χ x - psiZero x χ
    set t2 := psiZero x χ - Z_main
    set t3 := -Z_sum
    set t4 := -(1 / 2 : ℂ) * (Real.log (x - 1) : ℂ)
    set t5 := -(1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ)
    set t6 := dirichletExplicitConst χ
    have hid : Chebyshev.psiTwist χ x = t1 + t2 + t3 + t4 + t5 + t6 := by
      dsimp only [t1, t2, t3, t4, t5, t6, Z_main]; ring
    have h6 : ‖t1 + t2 + t3 + t4 + t5 + t6‖ ≤
        ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ + ‖t6‖ := by
      linarith [norm_add_le (t1 + t2 + t3 + t4 + t5) t6, norm_add_le (t1 + t2 + t3 + t4) t5,
        norm_add_le (t1 + t2 + t3) t4, norm_add_le (t1 + t2) t3, norm_add_le t1 t2]
    rw [hid]; simpa [t3, t4, t5] using h6
  have hdc : ‖dirichletExplicitConst χ‖ ≤
      (‖dirichletExplicitConst χ‖ / (Real.log 2) ^ 2) * (Real.log x) ^ 2 := by
    calc ‖dirichletExplicitConst χ‖ = ‖dirichletExplicitConst χ‖ * 1 := (mul_one _).symm
      _ ≤ ‖dirichletExplicitConst χ‖ * ((Real.log x) ^ 2 / (Real.log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hlogx_sq (norm_nonneg _)
      _ = (‖dirichletExplicitConst χ‖ / (Real.log 2) ^ 2) * (Real.log x) ^ 2 := by ring
  have hexp_bd : ‖psiZero x χ - Z_main‖ ≤
      C_exp * (1 / Real.log 2 + Kq ^ 2) * (Real.log x) ^ 2 := hexp_x.trans herr_le
  have h2log : Real.log x / 2 + Real.log x / 2 + Real.log x ≤
      (2 / Real.log 2) * (Real.log x) ^ 2 := by
    have hring : 2 * ((Real.log x) ^ 2 / Real.log 2) = (2 / Real.log 2) * (Real.log x) ^ 2 := by
      ring
    linarith [hlog_le_sq]
  have hconst_bd : ‖Chebyshev.psiTwist χ x - psiZero x χ‖ + ‖psiZero x χ - Z_main‖ +
      ‖(1 / 2 : ℂ) * (Real.log (x - 1) : ℂ)‖ +
      ‖(1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ)‖ + ‖dirichletExplicitConst χ‖ ≤
      C_const * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
    have hrest : ‖Chebyshev.psiTwist χ x - psiZero x χ‖ + ‖psiZero x χ - Z_main‖ +
        ‖(1 / 2 : ℂ) * (Real.log (x - 1) : ℂ)‖ +
        ‖(1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ)‖ + ‖dirichletExplicitConst χ‖ ≤
        C_const * (Real.log x) ^ 2 := by
      dsimp only [C_const]; linarith
    calc _ ≤ C_const * (Real.log x) ^ 2 := hrest
      _ = C_const * 1 * (Real.log x) ^ 2 := by ring
      _ ≤ C_const * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by gcongr
  have hZ := hZ_bd x hx2
  have hxsq_nn : 0 ≤ x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by positivity
  calc ‖Chebyshev.psiTwist χ x‖
      ≤ (C_Z + C_const) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by linarith
    _ ≤ (C_Z + C_const + 1) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by nlinarith

/-- Forward implication from `GeneralizedRiemannHypothesis` to the smoothed twisted von Mangoldt
bound `O_{q, B, ε}(X^{1/2 + ε})`. -/
private lemma isBigO_smoothed_vonMangoldt_twist_of_grh (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (B : ℝ → ℂ) (hB : ContDiff ℝ ∞ B) (hcomp : HasCompactSupport B)
    (hsupp : tsupport B ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  have hne : χ ≠ 1 := mt hχ.eq_one_iff.mp (Nat.ne_of_gt hq)
  obtain ⟨C, hC, hpsi⟩ := exists_norm_psiTwist_le_of_rh hχ hne (hGRH q χ)
  set K : ℝ := C * (4 / ε ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  have hpsi_all : ∀ u : ℝ, 0 ≤ u → ‖Chebyshev.psiTwist χ u‖ ≤ K * u ^ ((1 / 2 : ℝ) + ε) := by
    intro u hu
    rcases lt_or_ge u 2 with hu2 | hu2
    · have hzero : Chebyshev.psiTwist χ u = 0 := by
        rw [Chebyshev.psiTwist_def]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
        have hlt2 : n < 2 := lt_of_le_of_lt (Finset.mem_Ioc.mp hn).2
          ((Nat.floor_lt' (by norm_num)).mpr (by exact_mod_cast hu2))
        have hn_eq : n = 1 := by omega
        subst hn_eq; simp
      rw [hzero, norm_zero]
      exact mul_nonneg hK_nn (Real.rpow_nonneg hu _)
    · have hlog_bd : Real.log u ≤ u ^ (ε / 2) / (ε / 2) :=
        Real.log_le_rpow_div (by linarith) (half_pos hε)
      have hlog_sq : (Real.log u) ^ 2 ≤ (4 / ε ^ 2) * u ^ ε := by
        calc (Real.log u) ^ 2 ≤ (u ^ (ε / 2) / (ε / 2)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_bd 2
          _ = (4 / ε ^ 2) * (u ^ (ε / 2)) ^ (2 : ℕ) := by ring
          _ = (4 / ε ^ 2) * u ^ ε := by
              rw [← Real.rpow_natCast (u ^ (ε / 2)) 2, ← Real.rpow_mul (by linarith)]
              ring_nf
      calc ‖Chebyshev.psiTwist χ u‖
          ≤ C * u ^ (1 / 2 : ℝ) * (Real.log u) ^ 2 := hpsi u hu2
        _ ≤ C * u ^ (1 / 2 : ℝ) * ((4 / ε ^ 2) * u ^ ε) := by gcongr
        _ = K * (u ^ (1 / 2 : ℝ) * u ^ ε) := by dsimp only [K]; ring
        _ = K * u ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add (by linarith)]
  have ha0 : (Λ 0 : ℂ) * χ ((0 : ℕ) : ZMod q) = 0 := by simp
  obtain ⟨u₁, u₂, hu₁, hu₁₂, _, habel⟩ :=
    exists_smooth_abel_summation (a := fun n : ℕ ↦ (Λ n : ℂ) * χ n) ha0 hB hcomp hsupp
  set I_B : ℝ := ∫ u in u₁..u₂, ‖deriv B u‖
  set M : ℝ := I_B * (K * u₂ ^ ((1 / 2 : ℝ) + ε))
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  rw [(habel hX).2, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hX.le _)]
  have hint_deriv : IntervalIntegrable (fun u ↦ ‖deriv B u‖) volume u₁ u₂ :=
    ((hB.continuous_deriv (by simp)).norm).intervalIntegrable u₁ u₂
  have hbd_on : ∀ u ∈ Set.Icc u₁ u₂,
      ‖deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖ ≤
        ‖deriv B u‖ * (K * u₂ ^ ((1 / 2 : ℝ) + ε) * X ^ ((1 / 2 : ℝ) + ε)) := fun u hu ↦ by
    have hu_pos : 0 < u := hu₁.trans_le hu.1
    have hsum_bd : ‖∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖ ≤
        K * u₂ ^ ((1 / 2 : ℝ) + ε) * X ^ ((1 / 2 : ℝ) + ε) := by
      rw [← Chebyshev.psiTwist_def]
      calc ‖Chebyshev.psiTwist χ (X * u)‖
          ≤ K * (X * u) ^ ((1 / 2 : ℝ) + ε) := hpsi_all (X * u) (mul_pos hX hu_pos).le
        _ = K * u ^ ((1 / 2 : ℝ) + ε) * X ^ ((1 / 2 : ℝ) + ε) := by
            rw [Real.mul_rpow hX.le hu_pos.le]; ring
        _ ≤ K * u₂ ^ ((1 / 2 : ℝ) + ε) * X ^ ((1 / 2 : ℝ) + ε) := by gcongr; exact hu.2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)
  calc ‖∫ u in u₁..u₂, deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖
      ≤ ∫ u in u₁..u₂, ‖deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ) * χ n‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu₁₂
    _ ≤ ∫ u in u₁..u₂, ‖deriv B u‖ * (K * u₂ ^ ((1 / 2 : ℝ) + ε) * X ^ ((1 / 2 : ℝ) + ε)) :=
          intervalIntegral.integral_mono_on hu₁₂
            (intervalIntegrable_deriv_mul_psiTwist χ hB hu₁₂ hbd_on) (hint_deriv.mul_const _) hbd_on
    _ = M * X ^ ((1 / 2 : ℝ) + ε) := by
          rw [intervalIntegral.integral_mul_const]; dsimp only [M, I_B]; ring

/-! ### Section 3: Bump construction and Mellin-analytic converse -/

private lemma bump_eq_zero_of_notMem_Icc {B : ℝ → ℂ} {r : ℝ} (hr₁ : r ≤ 1 / 4)
    (hclosed : tsupport B ⊆ Metric.closedBall 1 r) {v : ℝ} (hv : v < 3 / 4 ∨ 5 / 4 < v) :
    B v = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hvm
  have hmem := hclosed hvm
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hmem
  rcases hv with hlt | hgt <;> linarith

/-- Smooth nonnegative real-valued bump centered at `1` with support in `closedBall 1 r ⊂ (0, ∞)`
and strictly positive integral. -/
private lemma exists_bump_centered_one_aux (r : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 4) :
    ∃ B : ℝ → ℂ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ tsupport B ⊆ Set.Ioi 0 ∧
      tsupport B ⊆ Metric.closedBall 1 r ∧ (∀ u : ℝ, 0 ≤ (B u).re ∧ (B u).im = 0) ∧
      0 < (∫ u in Set.Ioi 0, B u).re := by
  let φ : ContDiffBump (1 : ℝ) := ⟨r / 2, r, half_pos hr₀, half_lt_self hr₀⟩
  let B : ℝ → ℂ := fun u ↦ (φ u : ℂ)
  have hB : ContDiff ℝ ∞ B := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hcomp : HasCompactSupport B := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hclosed : tsupport B ⊆ Metric.closedBall 1 r :=
    (tsupport_comp_subset Complex.ofReal_zero φ).trans_eq φ.tsupport_eq
  have hsupp : tsupport B ⊆ Set.Ioi 0 := fun u hu ↦ by
    have hmem := hclosed hu
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hmem
    change 0 < u; linarith
  have hreal : ∀ u : ℝ, 0 ≤ (B u).re ∧ (B u).im = 0 := fun u ↦
    ⟨by simpa [B] using φ.nonneg' u, by simp [B]⟩
  have hint_pos : 0 < (∫ u in Set.Ioi 0, B u).re := by
    have heq : ∫ u in Set.Ioi 0, B u = ((∫ u in Set.Ioi 0, φ u : ℝ) : ℂ) := by
      change ∫ u in Set.Ioi 0, ((φ u : ℝ) : ℂ) = _
      exact integral_ofReal
    rw [heq, Complex.ofReal_re]
    have hInt_Ioi : IntegrableOn (φ : ℝ → ℝ) (Set.Ioi 0) :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
    let S : Set ℝ := Set.Ioc (1 - r / 2) (1 + r / 2)
    have hS_sub_Ioi : S ⊆ Set.Ioi 0 := fun u hu ↦ by change 0 < u; linarith [hu.1]
    have hS_sub_ball : S ⊆ Metric.closedBall (1 : ℝ) (r / 2) := fun u hu ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hS_int : ∫ u in S, φ u = r := by
      calc ∫ u in S, φ u = ∫ u in S, (1 : ℝ) :=
            setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
              φ.one_of_mem_closedBall (hS_sub_ball hu)
        _ = ∫ u in (1 - r / 2)..(1 + r / 2), (1 : ℝ) :=
            (intervalIntegral.integral_of_le (by linarith)).symm
        _ = r := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmono : ∫ u in S, φ u ≤ ∫ u in Set.Ioi 0, φ u :=
      setIntegral_mono_set hInt_Ioi (ae_of_all _ fun u ↦ φ.nonneg' u) hS_sub_Ioi.eventuallySubset
    linarith
  exact ⟨B, hB, hcomp, hsupp, hclosed, hreal, hint_pos⟩

/-- For a smooth function `B : ℝ → ℂ` with `tsupport B ⊆ Metric.closedBall 1 r` (`r ≤ 1/4`),
its Mellin transform converges everywhere and is entire on `ℂ`. -/
private lemma mellinConvergent_and_differentiable_bump {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    {r : ℝ} (hr₁ : r ≤ 1 / 4) (hclosed : tsupport B ⊆ Metric.closedBall 1 r) :
    (∀ s : ℂ, MellinConvergent B s) ∧ Differentiable ℂ (mellin B) := by
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) :=
    hB.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : ∀ a : ℝ, B =O[Filter.atTop] (· ^ (-a)) := fun a ↦ by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (5 / 4 : ℝ)] with u hu
    rw [bump_eq_zero_of_notMem_Icc hr₁ hclosed (.inr hu), norm_zero, zero_mul]
  have hbot : ∀ b : ℝ, B =O[𝓝[>] 0] (· ^ (-b)) := fun b ↦ by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 4)] with u hu
    rw [bump_eq_zero_of_notMem_Icc hr₁ hclosed (.inl hu.2), norm_zero, zero_mul]
  refine ⟨fun s ↦ mellinConvergent_of_isBigO_rpow hloc (htop (s.re + 1)) (by linarith)
      (hbot (s.re - 1)) (by linarith),
    fun s ↦ mellin_differentiableAt_of_isBigO_rpow hloc (htop (s.re + 1)) (by linarith)
      (hbot (s.re - 1)) (by linarith)⟩

/-- Positivity of `(mellin B s₀).re` (hence nonvanishing of `mellin B s₀`) for a bump supported
where `‖v^(s₀ - 1) - 1‖ < 1 / 2`. -/
private lemma mellin_bump_ne_zero_at {s₀ : ℂ} {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    (hcomp : HasCompactSupport B) {r r₀ : ℝ} (hr_lt : r < r₀)
    (hclosed : tsupport B ⊆ Metric.closedBall 1 r)
    (hreal : ∀ u : ℝ, 0 ≤ (B u).re ∧ (B u).im = 0)
    (hint_pos : 0 < (∫ u in Set.Ioi 0, B u).re)
    (hball : ∀ ⦃v : ℝ⦄, dist v 1 < r₀ → ‖(v : ℂ) ^ (s₀ - 1) - 1‖ < 1 / 2)
    (hMB : MellinConvergent B s₀) :
    mellin B s₀ ≠ 0 := by
  have hre_ge : ∀ v ∈ Set.Ioi (0 : ℝ),
      (1 / 2 : ℝ) * (B v).re ≤ ((v : ℂ) ^ (s₀ - 1) * B v).re := fun v _ ↦ by
    rw [Complex.mul_re, (hreal v).2, mul_zero, sub_zero]
    by_cases hvm : v ∈ Metric.closedBall (1 : ℝ) r
    · have hnorm := hball ((Metric.mem_closedBall.mp hvm).trans_lt hr_lt)
      have habs := Complex.abs_re_le_norm ((v : ℂ) ^ (s₀ - 1) - 1)
      rw [Complex.sub_re, Complex.one_re, abs_le] at habs
      exact mul_le_mul_of_nonneg_right (by linarith [habs.1]) (hreal v).1
    · have hB0 : B v = 0 := image_eq_zero_of_notMem_tsupport fun hum ↦ hvm (hclosed hum)
      simp [hB0]
  have hInt_m : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (s₀ - 1) * B v) (Set.Ioi 0) :=
    hMB.congr (ae_of_all _ fun v ↦ smul_eq_mul _ _)
  have hInt_B : IntegrableOn (fun v : ℝ ↦ (B v).re) (Set.Ioi 0) :=
    ((Complex.continuous_re.comp hB.continuous).integrable_of_hasCompactSupport (μ := volume)
      (hcomp.comp_left Complex.zero_re)).integrableOn
  have hInt_B_re : (∫ v : ℝ in Set.Ioi 0, B v).re = ∫ v : ℝ in Set.Ioi 0, (B v).re := by
    have h := integral_re
      ((hB.continuous.integrable_of_hasCompactSupport (μ := volume) hcomp).integrableOn
        (s := Set.Ioi (0 : ℝ)))
    simpa only [RCLike.re_to_complex] using h.symm
  have hm_re : (mellin B s₀).re = ∫ v : ℝ in Set.Ioi 0, ((v : ℂ) ^ (s₀ - 1) * B v).re := by
    rw [mellin]
    have h := integral_re hMB
    simpa only [RCLike.re_to_complex, smul_eq_mul] using h.symm
  have hle : (1 / 2 : ℝ) * (∫ v : ℝ in Set.Ioi 0, B v).re ≤ (mellin B s₀).re := by
    rw [hInt_B_re, hm_re, ← integral_const_mul]
    exact setIntegral_mono_on (hInt_B.const_mul _) hInt_m.re measurableSet_Ioi hre_ge
  intro h0
  rw [h0, Complex.zero_re] at hle
  linarith

/-- Continuity of `u ↦ ∑' n, Λ(n) χ(n) B(n / u⁻¹)` on `(0, ∞)`, hence local integrability. -/
private lemma locallyIntegrableOn_smoothed_inv {q : ℕ} (χ : DirichletCharacter ℂ q)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) {r : ℝ} (hr₁ : r ≤ 1 / 4)
    (hclosed : tsupport B ⊆ Metric.closedBall 1 r) :
    LocallyIntegrableOn
      (fun u : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / u⁻¹)) (Set.Ioi 0) := by
  let f : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / x)
  have hf_cont : ContinuousOn f (Set.Ioi 0) := fun x₀ hx₀ ↦ by
    have hx₀_pos : (0 : ℝ) < x₀ := hx₀
    have hnhds : Set.Icc (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
    let N : ℕ := ⌊(2 * x₀) * (5 / 4)⌋₊
    let f_fin : ℝ → ℂ := fun x ↦ ∑ n ∈ Finset.Iic N, (Λ n : ℂ) * χ n * B ((n : ℝ) / x)
    have hf_eq : ∀ x ∈ Set.Icc (x₀ / 2) (2 * x₀), f x = f_fin x := fun x hx ↦ by
      refine tsum_eq_sum fun n hn ↦ ?_
      have hlt : N < n := by simpa only [Finset.mem_Iic, not_le] using hn
      have hgt : (2 * x₀) * (5 / 4) < (n : ℝ) := Nat.lt_of_floor_lt hlt
      have hx_pos : 0 < x := by linarith [hx.1]
      have hdiv : 5 / 4 < (n : ℝ) / x := by rw [lt_div_iff₀ hx_pos]; nlinarith [hx.2]
      rw [bump_eq_zero_of_notMem_Icc hr₁ hclosed (.inr hdiv), mul_zero]
    have hsum_cont : ∀ s : Finset ℕ,
        ContinuousAt (fun x : ℝ ↦ ∑ n ∈ s, (Λ n : ℂ) * χ n * B ((n : ℝ) / x)) x₀ := by
      have hterm : ∀ n : ℕ,
          ContinuousAt (fun x : ℝ ↦ (Λ n : ℂ) * χ n * B ((n : ℝ) / x)) x₀ := fun n ↦
        ContinuousAt.mul continuousAt_const
          (hB.continuous.continuousAt.comp (continuousAt_const.div continuousAt_id hx₀_pos.ne'))
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    exact ((hsum_cont (Finset.Iic N)).congr
      (EventuallyEq.symm (mem_of_superset hnhds hf_eq))).continuousWithinAt
  have hinv_cont : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.Ioi 0) :=
    continuousOn_inv₀.mono fun _ hu ↦ ne_of_gt hu
  exact (hf_cont.comp hinv_cont fun _ hu ↦ inv_pos.mpr hu).locallyIntegrableOn measurableSet_Ioi

/-- Mellin transform identity on `Re s > 1`: for `g(u) = ∑' n, Λ(n) χ(n) B(n u)` (`u > 0`),
`mellin g s = -logDeriv χ.LFunction s * mellin B s`. -/
private lemma mellin_smoothed_inv_eq_neg_logDeriv_mul {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    {r : ℝ} (hr₁ : r ≤ 1 / 4) (hclosed : tsupport B ⊆ Metric.closedBall 1 r)
    {s : ℂ} (hs : 1 < s.re) :
    mellin (fun u : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / u⁻¹)) s =
      -logDeriv χ.LFunction s * mellin B s := by
  have hMB : MellinConvergent B s :=
    (mellinConvergent_and_differentiable_bump hB hr₁ hclosed).1 s
  let F : ℕ → ℝ → ℂ := fun n u ↦ (u : ℂ) ^ (s - 1) * ((Λ n : ℂ) * χ n * B ((n : ℝ) * u))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [F, Nat.cast_zero, zero_mul, ArithmeticFunction.map_zero, Complex.ofReal_zero,
        mul_zero]
      exact integrable_zero _ _ _
    · have hMc : MellinConvergent (fun u ↦ B ((n : ℝ) * u)) s :=
        (MellinConvergent.comp_mul_left (Nat.cast_pos.mpr hn)).mpr hMB
      refine (hMc.const_mul ((Λ n : ℂ) * χ n)).congr (ae_of_all _ fun u ↦ ?_)
      dsimp only [F]; simp only [smul_eq_mul]; ring
  set C_B : ℝ := ∫ u in Set.Ioi 0, u ^ (s.re - 1) * ‖B u‖
  have hCB_nn : 0 ≤ C_B := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Real.rpow_nonneg hu.le _) (norm_nonneg _)
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ u in Set.Ioi 0, ‖F n u‖ := by
    have hbd : ∀ n : ℕ, 0 ≤ ∫ u in Set.Ioi 0, ‖F n u‖ ∧
        ∫ u in Set.Ioi 0, ‖F n u‖ ≤ C_B * (Λ n / (n : ℝ) ^ s.re) := fun n ↦ by
      refine ⟨integral_nonneg fun _ ↦ norm_nonneg _, ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [F, ArithmeticFunction.map_zero]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hcomp_int : ∫ u in Set.Ioi 0, u ^ (s.re - 1) * ‖B ((n : ℝ) * u)‖ =
            C_B / (n : ℝ) ^ s.re := by
          have hcongr : ∫ u in Set.Ioi 0, u ^ (s.re - 1) * ‖B ((n : ℝ) * u)‖ =
              (n : ℝ) ^ (1 - s.re) *
                ∫ u in Set.Ioi 0, (((n : ℝ) * u) ^ (s.re - 1) * ‖B ((n : ℝ) * u)‖) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
            have hu_pos : 0 < u := hu
            rw [Real.mul_rpow hn_pos.le hu_pos.le, ← mul_assoc, ← mul_assoc,
              ← Real.rpow_add hn_pos]
            simp only [sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]
          rw [hcongr, integral_comp_mul_left_Ioi (fun u ↦ u ^ (s.re - 1) * ‖B u‖) 0 hn_pos,
            mul_zero, smul_eq_mul]
          calc (n : ℝ) ^ (1 - s.re) * ((n : ℝ)⁻¹ * C_B)
              = ((n : ℝ) ^ (1 - s.re) * (n : ℝ) ^ (-1 : ℝ)) * C_B := by
                rw [Real.rpow_neg_one]; ring
            _ = (n : ℝ) ^ (-s.re) * C_B := by rw [← Real.rpow_add hn_pos]; ring_nf
            _ = C_B / (n : ℝ) ^ s.re := by
                rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_comm]
        have hFn_eq : ∫ u in Set.Ioi 0, ‖F n u‖ =
            ‖(Λ n : ℂ) * χ n‖ * ∫ u in Set.Ioi 0, u ^ (s.re - 1) * ‖B ((n : ℝ) * u)‖ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          dsimp only [F]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re, norm_mul]
          ring
        rw [hFn_eq, hcomp_int]
        calc ‖(Λ n : ℂ) * χ n‖ * (C_B / (n : ℝ) ^ s.re)
            ≤ Λ n * (C_B / (n : ℝ) ^ s.re) :=
              mul_le_mul_of_nonneg_right (norm_vonMangoldt_mul_chi_le χ n)
                (div_nonneg hCB_nn (Real.rpow_nonneg hn_pos.le _))
          _ = C_B * (Λ n / (n : ℝ) ^ s.re) := by ring
    exact Summable.of_nonneg_of_le (fun n ↦ (hbd n).1) (fun n ↦ (hbd n).2)
      ((summable_vonMangoldt_div_rpow hs).mul_left C_B)
  have htsum_eq : mellin (fun u : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / u⁻¹)) s =
      ∑' n : ℕ, ∫ u in Set.Ioi 0, F n u := by
    have heq_Ioi : mellin (fun u : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / u⁻¹)) s =
        ∫ u in Set.Ioi 0, ∑' n : ℕ, F n u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have hsumm_u : Summable fun n : ℕ ↦ (Λ n : ℂ) * χ n * B ((n : ℝ) * u) := by
        refine summable_of_ne_finset_zero (s := Finset.Iic ⌊(5 / 4) / u⌋₊) fun n hn ↦ ?_
        have hlt : ⌊(5 / 4) / u⌋₊ < n := by simpa only [Finset.mem_Iic, not_le] using hn
        have hgt : (5 / 4) / u < (n : ℝ) := Nat.lt_of_floor_lt hlt
        rw [bump_eq_zero_of_notMem_Icc hr₁ hclosed (.inr ((div_lt_iff₀ hu_pos).mp hgt)), mul_zero]
      simp only [smul_eq_mul, div_inv_eq_mul]
      rw [← hsumm_u.tsum_mul_left]
    rw [heq_Ioi, ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  rw [htsum_eq]
  have hterm_int : ∀ n : ℕ, ∫ u in Set.Ioi 0, F n u = LSeries.term (↗χ * ↗Λ) s n * mellin B s :=
    fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [F, ArithmeticFunction.map_zero]
      · have h1 : ∫ u in Set.Ioi 0, F n u =
            ((Λ n : ℂ) * χ n) * mellin (fun u ↦ B ((n : ℝ) * u)) s := by
          rw [mellin, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          dsimp only [F]; rw [smul_eq_mul]; ring
        rw [h1, mellin_comp_mul_left B s (Nat.cast_pos.mpr hn), smul_eq_mul,
          LSeries.term_of_ne_zero hn.ne', Pi.mul_apply, Complex.cpow_neg,
          Complex.ofReal_natCast]
        ring
  simp_rw [hterm_int]
  rw [tsum_mul_right, ← LSeries, χ.logDeriv_LFunction_eq_neg_LSeries hs, neg_neg]

/-- Zero-order contradiction: if `F, M` are analytic at `s₀`, `M s₀ ≠ 0`, `χ.LFunction s₀ = 0`,
and `F * χ.LFunction + deriv χ.LFunction * M` vanishes near `s₀`, then `False`. -/
private lemma LFunction_zero_order_contradiction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) {s₀ : ℂ} (hL0 : χ.LFunction s₀ = 0)
    {F M : ℂ → ℂ} (hF_an : AnalyticAt ℂ F s₀) (hM_an : AnalyticAt ℂ M s₀) (hM_ne : M s₀ ≠ 0)
    (hG_ev0 : ∀ᶠ s in 𝓝 s₀, F s * χ.LFunction s + deriv χ.LFunction s * M s = 0) : False := by
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ := fun s _ ↦
    analyticAt_LFunction_of_ne_one hne s
  have hL_not_ev0 : ¬∀ᶠ s in 𝓝 s₀, χ.LFunction s = 0 := fun hev ↦ by
    have hL_eq0 : EqOn χ.LFunction 0 Set.univ :=
      hL_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ s₀) hev
    have h3 : χ.LFunction 3 = 0 := hL_eq0 (Set.mem_univ 3)
    have hge := half_le_norm_LFunction_of_three_le_re χ (s := (3 : ℂ)) (by norm_num)
    rw [h3, norm_zero] at hge
    norm_num at hge
  obtain ⟨m, h, hh_an, hh_ne, hL_fac⟩ :=
    ((hL_an s₀ (Set.mem_univ s₀)).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hL_not_ev0
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have h0 : χ.LFunction s₀ = h s₀ := by
        simpa using Filter.EventuallyEq.eq_of_nhds hL_fac
      exact hh_ne (h0.symm.trans hL0)
    · exact hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hL_fac' : χ.LFunction =ᶠ[𝓝 s₀] fun s ↦ (s - s₀) ^ (k + 1) * h s :=
    hL_fac.mono fun s hs ↦ by simpa [smul_eq_mul] using hs
  have hL_deriv : ∀ᶠ s in 𝓝 s₀,
      deriv χ.LFunction s =
        ((k + 1 : ℕ) : ℂ) * (s - s₀) ^ k * h s + (s - s₀) ^ (k + 1) * deriv h s := by
    have hdiff_h : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℂ h s :=
      hh_an.eventually_analyticAt.mono fun _ hs ↦ hs.differentiableAt
    filter_upwards [hL_fac'.deriv, hdiff_h] with s hds hdh
    rw [hds]
    have hd_pow : HasDerivAt (fun z : ℂ ↦ (z - s₀) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (s - s₀) ^ k) s := by
      have hd0 : HasDerivAt (fun z : ℂ ↦ (z - s₀) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (s - s₀) ^ (k + 1 - 1) * 1) s :=
        ((hasDerivAt_id' s).sub_const s₀).pow (k + 1)
      simpa using hd0
    exact (hd_pow.mul hdh.hasDerivAt).deriv
  have hvanish : ∀ᶠ s in 𝓝[≠] s₀,
      (s - s₀) * F s * h s +
        (((k + 1 : ℕ) : ℂ) * h s + (s - s₀) * deriv h s) * M s = 0 := by
    filter_upwards [self_mem_nhdsWithin, hG_ev0.filter_mono nhdsWithin_le_nhds,
      hL_fac'.filter_mono nhdsWithin_le_nhds, hL_deriv.filter_mono nhdsWithin_le_nhds] with
        s hs_ne hGs hLs hLds
    have hmul : (s - s₀) ^ k * ((s - s₀) * F s * h s +
        (((k + 1 : ℕ) : ℂ) * h s + (s - s₀) * deriv h s) * M s) = 0 := by
      calc (s - s₀) ^ k * ((s - s₀) * F s * h s +
            (((k + 1 : ℕ) : ℂ) * h s + (s - s₀) * deriv h s) * M s)
          = F s * ((s - s₀) ^ (k + 1) * h s) +
              (((k + 1 : ℕ) : ℂ) * (s - s₀) ^ k * h s + (s - s₀) ^ (k + 1) * deriv h s) *
                M s := by ring
        _ = F s * χ.LFunction s + deriv χ.LFunction s * M s := by rw [← hLs, ← hLds]
        _ = 0 := hGs
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k (sub_ne_zero.mpr hs_ne))
  have htend : Tendsto (fun s : ℂ ↦ (s - s₀) * F s * h s +
        (((k + 1 : ℕ) : ℂ) * h s + (s - s₀) * deriv h s) * M s)
      (𝓝[≠] s₀) (𝓝 (((k + 1 : ℕ) : ℂ) * h s₀ * M s₀)) := by
    have hcont_expr : ContinuousAt (fun s : ℂ ↦ (s - s₀) * F s * h s +
        (((k + 1 : ℕ) : ℂ) * h s + (s - s₀) * deriv h s) * M s) s₀ :=
      (((continuousAt_id.sub continuousAt_const).mul hF_an.continuousAt).mul
        hh_an.continuousAt).add (((continuousAt_const.mul hh_an.continuousAt).add
          ((continuousAt_id.sub continuousAt_const).mul hh_an.deriv.continuousAt)).mul
            hM_an.continuousAt)
    simpa only [sub_self, zero_mul, add_zero, zero_add] using
      hcont_expr.tendsto.mono_left (nhdsWithin_le_nhds (s := ({s₀} : Set ℂ)ᶜ))
  have hprod0 : ((k + 1 : ℕ) : ℂ) * h s₀ * M s₀ = 0 :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hvanish))
  rcases mul_eq_zero.mp hprod0 with hk_h | hM0
  · rcases mul_eq_zero.mp hk_h with hk0 | hh0
    · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) hk0
    · exact hh_ne hh0
  · exact hM_ne hM0

/-- Core Mellin-analytic converse: if `χ ≠ 1` modulo `q` satisfies the smoothed bound
`O(X^{1/2 + ε})` for every `ε > 0` and every `B ∈ C_c^∞(ℝ_{>0})`, then `χ.LFunction s₀ ≠ 0`
for every `s₀` with `1/2 < s₀.re`. -/
private lemma LFunction_ne_zero_of_isBigO_smoothed {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (hbound : ∀ (B : ℝ → ℂ), ContDiff ℝ ∞ B → HasCompactSupport B → tsupport B ⊆ Set.Ioi 0 →
      ∀ ε : ℝ, 0 < ε →
        (fun X : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X))
          =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)))
    {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) : χ.LFunction s₀ ≠ 0 := by
  intro hL0
  have hcont_pow : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ (s₀ - 1)) 1 :=
    continuousAt_ofReal_cpow_const 1 (s₀ - 1) (Or.inr one_ne_zero)
  have hev_pow : ∀ᶠ v : ℝ in 𝓝 (1 : ℝ), ‖(v : ℂ) ^ (s₀ - 1) - 1‖ < 1 / 2 := by
    have ht : Tendsto (fun v : ℝ ↦ (v : ℂ) ^ (s₀ - 1)) (𝓝 (1 : ℝ)) (𝓝 (1 : ℂ)) := by
      simpa using hcont_pow.tendsto
    have h := ht.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    refine h.mono fun v hv ↦ ?_
    simpa [dist_eq_norm] using hv
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev_pow
  set r : ℝ := min (r₀ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hr_le : r ≤ 1 / 4 := min_le_right _ _
  have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  obtain ⟨B, hB, hcomp, hsupp, hclosed, hreal, hint_pos⟩ :=
    exists_bump_centered_one_aux r hr_pos hr_le
  obtain ⟨hMB_all, hMB_diff⟩ := mellinConvergent_and_differentiable_bump hB hr_le hclosed
  have hMB_an : AnalyticOnNhd ℂ (mellin B) Set.univ :=
    hMB_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hMB_s₀_ne : mellin B s₀ ≠ 0 :=
    mellin_bump_ne_zero_at hB hcomp hr_lt hclosed hreal hint_pos hball (hMB_all s₀)
  let f : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / x)
  let g : ℝ → ℂ := fun u ↦ f (u⁻¹)
  set ε : ℝ := (s₀.re - 1 / 2) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hs₀_gt : 1 / 2 + ε < s₀.re := by dsimp only [ε]; linarith
  have hf_O : f =O[Filter.atTop] fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε) :=
    hbound B hB hcomp hsupp ε hε
  have hg_bot : g =O[𝓝[>] 0] (· ^ (-((1 / 2 : ℝ) + ε))) := by
    have h1 := hf_O.comp_tendsto tendsto_inv_nhdsGT_zero
    refine h1.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_pos : (0 : ℝ) < u := hu
    dsimp only [Function.comp_def]
    rw [Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le]
  have hg_top : ∀ a : ℝ, g =O[Filter.atTop] (· ^ (-a)) := fun a ↦ by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (5 / 4 : ℝ)] with u hu
    have hu_pos : 0 < u := by linarith
    have hg0 : g u = 0 := by
      dsimp only [g, f]
      refine (tsum_eq_sum (s := (∅ : Finset ℕ)) fun n _ ↦ ?_).trans Finset.sum_empty
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hgt : 5 / 4 < (n : ℝ) / u⁻¹ := by
          rw [div_inv_eq_mul]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        rw [bump_eq_zero_of_notMem_Icc hr_le hclosed (.inr hgt), mul_zero]
    rw [hg0, norm_zero, zero_mul]
  have hg_loc : LocallyIntegrableOn g (Set.Ioi 0) :=
    locallyIntegrableOn_smoothed_inv χ hB hr_le hclosed
  set Ω : Set ℂ := {s : ℂ | 1 / 2 + ε < s.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_conn : IsPreconnected Ω := (convex_halfSpace_re_gt (1 / 2 + ε)).isPreconnected
  have hF_diff : DifferentiableOn ℂ (mellin g) Ω := fun s hs ↦
    (mellin_differentiableAt_of_isBigO_rpow hg_loc (hg_top (s.re + 1)) (by linarith)
      hg_bot hs).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ (mellin g) Ω := hF_diff.analyticOnNhd hΩ_open
  let G : ℂ → ℂ := fun s ↦ mellin g s * χ.LFunction s + deriv χ.LFunction s * mellin B s
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ := fun s _ ↦
    analyticAt_LFunction_of_ne_one hne s
  have hG_an : AnalyticOnNhd ℂ G Ω := fun s hs ↦
    ((hF_an s hs).mul (hL_an s (Set.mem_univ s))).add
      (((hL_an s (Set.mem_univ s)).deriv).mul (hMB_an s (Set.mem_univ s)))
  set z₁ : ℂ := ((max 2 (1 / 2 + ε + 1) : ℝ) : ℂ)
  have hz₁_mem : z₁ ∈ Ω := by
    change 1 / 2 + ε < z₁.re; simp only [z₁, Complex.ofReal_re]
    linarith [le_max_right (2 : ℝ) (1 / 2 + ε + 1)]
  have hG_zero_near : G =ᶠ[𝓝 z₁] 0 := by
    have hU_open : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hz₁_in : z₁ ∈ {s : ℂ | 1 < s.re} := by
      change 1 < z₁.re; simp only [z₁, Complex.ofReal_re]
      linarith [le_max_left (2 : ℝ) (1 / 2 + ε + 1)]
    filter_upwards [hU_open.mem_nhds hz₁_in] with s hs
    have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) hs.le
    have hmel := mellin_smoothed_inv_eq_neg_logDeriv_mul χ hB hr_le hclosed hs
    dsimp only [G, Pi.zero_apply]
    change mellin g s * χ.LFunction s + deriv χ.LFunction s * mellin B s = 0
    rw [hmel, logDeriv_apply]; field_simp [hL_ne]; ring
  have hG_zero : EqOn G 0 Ω :=
    hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn hz₁_mem hG_zero_near
  have hG_ev0 : ∀ᶠ s in 𝓝 s₀, G s = 0 :=
    Filter.Eventually.mono (hΩ_open.mem_nhds hs₀_gt) fun _ hs ↦ hG_zero hs
  exact LFunction_zero_order_contradiction χ hne hL0 (hF_an s₀ hs₀_gt)
    (hMB_an s₀ (Set.mem_univ s₀)) hMB_s₀_ne hG_ev0

end DirichletCharacter

/-! ### Section 4: Smoothed equivalence for the Generalized Riemann Hypothesis -/

namespace GeneralizedRiemannHypothesis

/-- **Smoothed twisted von Mangoldt equivalence for GRH**: `GeneralizedRiemannHypothesis` holds
if and only if `RiemannHypothesis` holds and for every modulus `q > 1`, every primitive
Dirichlet character `χ` modulo `q`, every smooth compactly supported test function `B` on `(0, ∞)`,
and every `ε > 0`, `∑' n, Λ(n) * χ(n) * B(n / X) = O_{q, B, ε}(X^{1/2 + ε})` as `X → ∞`. -/
theorem iff_smoothed :
    GeneralizedRiemannHypothesis ↔
      RiemannHypothesis ∧
      ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ (B : ℝ → ℂ), ContDiff ℝ ∞ B → HasCompactSupport B → tsupport B ⊆ Set.Ioi 0 →
          ∀ ε : ℝ, 0 < ε →
            (fun X : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X))
              =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  refine ⟨fun hGRH ↦ ⟨hGRH.riemannHypothesis, fun q _ hq χ hχ B hB hcomp hsupp ε hε ↦
    DirichletCharacter.isBigO_smoothed_vonMangoldt_twist_of_grh
      hGRH hq χ hχ B hB hcomp hsupp hε⟩, ?_⟩
  rintro ⟨hRH, hbound⟩
  rw [generalizedRiemannHypothesis_iff_isPrimitive]
  intro q _ χ hχ
  rcases eq_or_ne q 1 with rfl | hq1
  · exact (DirichletCharacter.riemannHypothesis_modOne_iff χ).mpr hRH
  · have hq_gt1 : 1 < q := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne q, hq1⟩
    have hne : χ ≠ 1 := mt hχ.eq_one_iff.mp hq1
    rw [DirichletCharacter.riemannHypothesis_iff_ne_zero_of_half_lt_re_of_ne_one hne]
    intro s₀ hs₀
    exact DirichletCharacter.LFunction_ne_zero_of_isBigO_smoothed χ hne
      (hbound q hq_gt1 χ hχ) hs₀

end GeneralizedRiemannHypothesis

/-! ### Section 5: Explicit non-vacuity witnesses -/

namespace DirichletCharacter

/-- Explicit witness of a primitive odd quadratic complex Dirichlet character modulo `3`. -/
theorem exists_isPrimitive_odd_isQuadratic_mod_three :
    ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ.Odd := by
  let f : ZMod 3 → ℤ := fun x ↦ if x = 1 then 1 else if x = 2 then -1 else 0
  have hf1 : f 1 = 1 := by decide
  have hfmul : ∀ x y : ZMod 3, f (x * y) = f x * f y := by decide
  have hfn : ∀ x : ZMod 3, ¬IsUnit x → f x = 0 := by decide
  have hfquad : ∀ x : ZMod 3, f x = 0 ∨ f x = 1 ∨ f x = -1 := by decide
  have hfneg1 : f (-1) = -1 := by decide
  have hf2 : f 2 = -1 := by decide
  let χ : DirichletCharacter ℂ 3 :=
    { toFun := fun x ↦ (f x : ℂ)
      map_one' := by simp [hf1]
      map_mul' := fun x y ↦ by simp [hfmul]
      map_nonunit' := fun x hx ↦ by simp [hfn x hx] }
  refine ⟨χ, ?_, ?_, ?_⟩
  · rw [isPrimitive_def]
    rcases Nat.prime_three.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level with h1 | h3
    · exfalso
      have hχ1 : χ = 1 := eq_one_iff_conductor_eq_one.mpr h1
      have hval : χ (2 : ZMod 3) = 1 := by
        rw [hχ1, MulChar.one_apply (by decide : IsUnit (2 : ZMod 3))]
      have hval' : χ (2 : ZMod 3) = -1 := by
        change (f 2 : ℂ) = -1; rw [hf2]; norm_num
      rw [hval] at hval'; norm_num at hval'
    · exact h3
  · intro x
    rcases hfquad x with h | h | h
    · left; change (f x : ℂ) = 0; simp [h]
    · right; left; change (f x : ℂ) = 1; simp [h]
    · right; right; change (f x : ℂ) = -1; simp [h]
  · change (f (-1) : ℂ) = -1; simp [hfneg1]

/-- Explicit witness of a smooth compactly supported nonnegative real-valued test function on
`(0, ∞)` with strictly positive integral. -/
theorem exists_smooth_compactSupport_Ioi_integral_pos :
    ∃ B : ℝ → ℂ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ tsupport B ⊆ Set.Ioi 0 ∧
      (∀ u : ℝ, 0 ≤ (B u).re ∧ (B u).im = 0) ∧ 0 < (∫ u in Set.Ioi 0, B u).re := by
  obtain ⟨B, hB, hcomp, hsupp, _, hreal, hint_pos⟩ :=
    exists_bump_centered_one_aux (1 / 4) (by norm_num) le_rfl
  exact ⟨B, hB, hcomp, hsupp, hreal, hint_pos⟩

end DirichletCharacter
