/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Dyadic Annulus Cutoffs and Logarithmic Singularity Integral Extraction

This module formalizes dyadic radial/cylindrical smooth transition cutoffs `Real.dyadicCutoff` and
scale-invariant logarithmic singularity integral extraction along a shrinking dyadic cutoff
parameter `ε → 0⁺`.

## Mathematical summary

1. **Dyadic smooth transition cutoff `Real.dyadicCutoff`**:
   Defined for `r : ℝ` by `dyadicCutoff r := smoothTransition (2 - r)`. It takes values in `[0, 1]`,
   is `C^∞` on `ℝ`, equals `1` if and only if `r ≤ 1`, equals `0` if and only if `2 ≤ r`, and has
   open support `(-∞, 2)` and topological support `(-∞, 2]`. Its derivative equals
   `-deriv smoothTransition (2 - r)`, vanishes outside `(1, 2)`, and is uniformly bounded in
   absolute value by a positive constant (specifically `deriv smoothTransition` has compact support
   in `[0, 1]`). Rescaling by `ε⁻¹` for `0 < ε` yields `r ↦ dyadicCutoff (r / ε)` equal to `1` on
   `(-∞, ε]` and `0` on `[2 * ε, ∞)` with derivative bounded by `C / ε`, while the complementary
   excision cutoff `r ↦ 1 - dyadicCutoff (r / ε)` vanishes on `(-∞, ε]`, equals `1` on
   `[2 * ε, ∞)`, and converges pointwise to `1` on `(0, ∞)` as `ε → 0⁺`.

2. **Dominated excision and logarithmic singularity integral extraction**:
   * *Integrable excision (`tendsto_setIntegral_Ioi_excision`)*: for any `f : ℝ → ℝ` integrable on
     `Ioi 0`, `∫ r in Ioi 0, (1 - dyadicCutoff (r / ε)) ^ p * f r → ∫ r in Ioi 0, f r` as
     `ε → 0⁺` for every `0 < p`.
   * *Exact integral of `r⁻¹` (`setIntegral_Icc_inv`)*: for `0 < a ≤ b`,
     `∫ r in Icc a b, r⁻¹ = log (b / a)`; in particular, for `0 < ε` and `2 * ε ≤ 1`,
     `∫ r in Icc (2 * ε) 1, r⁻¹ = |log ε| - log 2`.
   * *Scale-invariant collar bound (`abs_setIntegral_Icc_collar_div_inv_le`)*: for `0 < ε` and any
     `φ : ℝ → ℝ` with `|φ t| ≤ M` on `[1, 2]`,
     `|∫ r in Icc ε (2 * ε), φ (r / ε) * r⁻¹| ≤ M * log 2`, and `∫ r in Ioi 0, φ (r / ε) * r⁻¹`
     equals `∫ t in Ioi 0, φ t * t⁻¹` independently of `ε > 0` by multiplicative Haar invariance.
   * *Logarithmic extraction on `(0, R]` (`isBigO_setIntegral_Ioc_excision_inv_sub_abs_log`,
     `tendsto_setIntegral_Ioc_excision_inv_div_abs_log`)*: if `w : ℝ → ℝ` is locally integrable on
     `[0, R]` (`0 < R`) with `w r - A = O(r ^ δ)` as `r → 0⁺` for some `0 < δ`, then as `ε → 0⁺`,
     `∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * w r * r⁻¹ - A * |log ε| = O(1)` and
     `(∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * w r * r⁻¹) / |log ε| → A`.
   * *Global logarithmic extraction on `(0, ∞)` with radial cutoff
     (`isBigO_setIntegral_Ioi_dyadicCutoff_excision_inv_sub_abs_log`,
     `tendsto_setIntegral_Ioi_dyadicCutoff_excision_inv_div_abs_log`)*: multiplying further by
     `dyadicCutoff r ^ q` (`0 < q`) localizes `(0, ∞)` to `(0, 2]` and yields the same
     `A * |log ε| + O(1)` asymptotic and limit `A`.
   * *Scale-invariant derivative collar energy
     (`setIntegral_Ioi_deriv_dyadicCutoff_rpow_mul_rpow_eq`)*: for `0 < p` and `0 < ε`, the
     rescaled cutoff derivative energy
     `∫ r in Ioi 0, |deriv (fun s ↦ dyadicCutoff (s / ε)) r| ^ p * r ^ (p - 1)` equals the
     `ε`-independent finite constant `∫ t in Icc 1 2, |deriv dyadicCutoff t| ^ p * t ^ (p - 1)`.

## Main declarations

* `Real.dyadicCutoff`, `Real.dyadicCutoff_def`, `Real.dyadicCutoff_apply`,
  `Real.dyadicCutoff_nonneg`, `Real.dyadicCutoff_le_one`, `Real.dyadicCutoff_mem_Icc`,
  `Real.dyadicCutoff_eq_one_iff`, `Real.dyadicCutoff_eq_one_of_le`,
  `Real.dyadicCutoff_eq_zero_iff`, `Real.dyadicCutoff_eq_zero_of_le`,
  `Real.dyadicCutoff_pos_iff`, `Real.support_dyadicCutoff`, `Real.tsupport_dyadicCutoff`,
  `Real.antitone_dyadicCutoff`, `Real.contDiff_dyadicCutoff`, `Real.continuous_dyadicCutoff`.
* `Real.deriv_dyadicCutoff`, `Real.deriv_dyadicCutoff_nonpos`,
  `Real.deriv_dyadicCutoff_eq_zero_of_le_one`, `Real.deriv_dyadicCutoff_eq_zero_of_two_le`,
  `Real.hasCompactSupport_deriv_dyadicCutoff`, `Real.exists_abs_deriv_dyadicCutoff_le`,
  `Real.deriv_dyadicCutoff_div_const`, `Real.eventually_one_sub_dyadicCutoff_div_eq_one`,
  `Real.tendsto_one_sub_dyadicCutoff_div_rpow_nhdsGT_zero`.
* `MeasureTheory.tendsto_setIntegral_Ioi_excision`,
  `MeasureTheory.setIntegral_Icc_inv`, `MeasureTheory.setIntegral_Ioc_inv`,
  `MeasureTheory.setIntegral_Ioi_comp_div_mul_inv`,
  `MeasureTheory.abs_setIntegral_Icc_collar_div_inv_le`.
* `MeasureTheory.integrableOn_Ioc_sub_mul_inv_of_isBigO_rpow`,
  `MeasureTheory.isBigO_setIntegral_Ioc_excision_inv_sub_abs_log`,
  `MeasureTheory.tendsto_setIntegral_Ioc_excision_inv_div_abs_log`,
  `MeasureTheory.isBigO_setIntegral_Ioi_dyadicCutoff_excision_inv_sub_abs_log`,
  `MeasureTheory.tendsto_setIntegral_Ioi_dyadicCutoff_excision_inv_div_abs_log`,
  `MeasureTheory.setIntegral_Ioi_deriv_dyadicCutoff_rpow_mul_rpow_eq`.
* `MeasureTheory.tendsto_setIntegral_Ioc_excision_inv_div_abs_log_const_witness`,
  `MeasureTheory.not_integrableOn_inv_Ioc_zero_one_witness`,
  `MeasureTheory.tendsto_setIntegral_Ioc_excision_abs_log_inv_div_abs_log_atTop_witness`.

## References

* Xia Huang, Dong Ye, *On Sharp Anisotropic Hardy Inequalities*, arXiv:2411.12322 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Real

/-! ### 1. Dyadic Smooth Transition Cutoff `Real.dyadicCutoff` -/

section DyadicCutoff

/-- Smooth dyadic cutoff `r ↦ smoothTransition (2 - r)` equal to `1` on `(-∞, 1]`, strictly
decreasing on `[1, 2]`, and equal to `0` on `[2, ∞)`. -/
def dyadicCutoff (r : ℝ) : ℝ :=
  smoothTransition (2 - r)

/-- Definitional unfolding of `Real.dyadicCutoff`. -/
theorem dyadicCutoff_def : dyadicCutoff = fun r : ℝ ↦ smoothTransition (2 - r) :=
  rfl

/-- Pointwise unfolding of `Real.dyadicCutoff`. -/
@[simp, grind =]
theorem dyadicCutoff_apply (r : ℝ) : dyadicCutoff r = smoothTransition (2 - r) :=
  rfl

/-- `Real.dyadicCutoff` is globally nonnegative. -/
theorem dyadicCutoff_nonneg (r : ℝ) : 0 ≤ dyadicCutoff r :=
  smoothTransition.nonneg (2 - r)

/-- `Real.dyadicCutoff` is bounded above by `1`. -/
theorem dyadicCutoff_le_one (r : ℝ) : dyadicCutoff r ≤ 1 :=
  smoothTransition.le_one (2 - r)

/-- `Real.dyadicCutoff` takes values in `[0, 1]`. -/
theorem dyadicCutoff_mem_Icc (r : ℝ) : dyadicCutoff r ∈ Icc (0 : ℝ) 1 :=
  ⟨dyadicCutoff_nonneg r, dyadicCutoff_le_one r⟩

/-- `1 - dyadicCutoff r` is globally nonnegative. -/
theorem one_sub_dyadicCutoff_nonneg (r : ℝ) : 0 ≤ 1 - dyadicCutoff r :=
  sub_nonneg.mpr (dyadicCutoff_le_one r)

/-- `1 - dyadicCutoff r` is bounded above by `1`. -/
theorem one_sub_dyadicCutoff_le_one (r : ℝ) : 1 - dyadicCutoff r ≤ 1 :=
  sub_le_self 1 (dyadicCutoff_nonneg r)

/-- Characterization of the unit plateau: `dyadicCutoff r = 1 ↔ r ≤ 1`. -/
theorem dyadicCutoff_eq_one_iff {r : ℝ} : dyadicCutoff r = 1 ↔ r ≤ 1 := by
  rw [dyadicCutoff_apply, smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

/-- On `(-∞, 1]`, `dyadicCutoff r = 1`. -/
theorem dyadicCutoff_eq_one_of_le {r : ℝ} (hr : r ≤ 1) : dyadicCutoff r = 1 :=
  dyadicCutoff_eq_one_iff.mpr hr

/-- Characterization of exterior vanishing: `dyadicCutoff r = 0 ↔ 2 ≤ r`. -/
theorem dyadicCutoff_eq_zero_iff {r : ℝ} : dyadicCutoff r = 0 ↔ 2 ≤ r := by
  rw [dyadicCutoff_apply, smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

/-- On `[2, ∞)`, `dyadicCutoff r = 0`. -/
theorem dyadicCutoff_eq_zero_of_le {r : ℝ} (hr : 2 ≤ r) : dyadicCutoff r = 0 :=
  dyadicCutoff_eq_zero_iff.mpr hr

/-- Characterization of strict positivity: `0 < dyadicCutoff r ↔ r < 2`. -/
theorem dyadicCutoff_pos_iff {r : ℝ} : 0 < dyadicCutoff r ↔ r < 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ smoothTransition.pos_of_pos (by linarith)⟩
  by_contra hge
  exact h.ne' (dyadicCutoff_eq_zero_of_le (not_lt.mp hge))

/-- Evaluation at `0`: `dyadicCutoff 0 = 1`. -/
theorem dyadicCutoff_zero : dyadicCutoff 0 = 1 :=
  dyadicCutoff_eq_one_of_le zero_le_one

/-- Evaluation at `1`: `dyadicCutoff 1 = 1`. -/
theorem dyadicCutoff_one : dyadicCutoff 1 = 1 :=
  dyadicCutoff_eq_one_of_le le_rfl

/-- Evaluation at `2`: `dyadicCutoff 2 = 0`. -/
theorem dyadicCutoff_two : dyadicCutoff 2 = 0 :=
  dyadicCutoff_eq_zero_of_le le_rfl

/-- Exact open support of `Real.dyadicCutoff`: `support dyadicCutoff = Iio 2`. -/
theorem support_dyadicCutoff : support dyadicCutoff = Iio 2 := by
  ext r
  rw [mem_support, ne_eq, dyadicCutoff_eq_zero_iff, not_le, mem_Iio]

/-- Exact topological support of `Real.dyadicCutoff`: `tsupport dyadicCutoff = Iic 2`. -/
theorem tsupport_dyadicCutoff : tsupport dyadicCutoff = Iic 2 := by
  rw [tsupport, support_dyadicCutoff, closure_Iio]

/-- `Real.dyadicCutoff` is globally antitone on `ℝ`. -/
theorem antitone_dyadicCutoff : Antitone dyadicCutoff := fun _ _ hxy ↦
  smoothTransition.monotone (by linarith)

/-- `Real.dyadicCutoff` is `C^n` for every `n : ℕ∞` (in particular `C^∞`). -/
@[fun_prop]
theorem contDiff_dyadicCutoff {n : ℕ∞} : ContDiff ℝ n dyadicCutoff :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- `Real.dyadicCutoff` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_dyadicCutoff : Continuous dyadicCutoff :=
  (contDiff_dyadicCutoff (n := (0 : ℕ∞))).continuous

/-- Explicit derivative of `Real.dyadicCutoff`:
`deriv dyadicCutoff r = -deriv smoothTransition (2 - r)`. -/
theorem deriv_dyadicCutoff (r : ℝ) :
    deriv dyadicCutoff r = -deriv smoothTransition (2 - r) := by
  have hd : HasDerivAt smoothTransition (deriv smoothTransition (2 - r)) (2 - r) :=
    ((smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero (2 - r)).hasDerivAt
  have hcomp : HasDerivAt dyadicCutoff (deriv smoothTransition (2 - r) * (-1)) r :=
    hd.comp r ((hasDerivAt_id r).const_sub 2)
  simpa using hcomp.deriv

/-- `deriv dyadicCutoff` vanishes on `(-∞, 1]`. -/
theorem deriv_dyadicCutoff_eq_zero_of_le_one {r : ℝ} (hr : r ≤ 1) :
    deriv dyadicCutoff r = 0 := by
  have hcont : Continuous (deriv dyadicCutoff) :=
    (contDiff_dyadicCutoff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hlt : ∀ s : ℝ, s < 1 → deriv dyadicCutoff s = 0 := fun s hs ↦ by
    have hev : dyadicCutoff =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [gt_mem_nhds hs] with u hu
      exact dyadicCutoff_eq_one_of_le hu.le
    simpa using hev.deriv_eq
  rcases lt_or_eq_of_le hr with h | rfl
  · exact hlt r h
  · have hlim1 : Tendsto (deriv dyadicCutoff) (𝓝[<] 1) (𝓝 (deriv dyadicCutoff 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (deriv dyadicCutoff) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).symm
    exact tendsto_nhds_unique hlim1 hlim2

/-- `deriv dyadicCutoff` vanishes on `[2, ∞)`. -/
theorem deriv_dyadicCutoff_eq_zero_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    deriv dyadicCutoff r = 0 := by
  have hcont : Continuous (deriv dyadicCutoff) :=
    (contDiff_dyadicCutoff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hgt : ∀ s : ℝ, 2 < s → deriv dyadicCutoff s = 0 := fun s hs ↦ by
    have hev : dyadicCutoff =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hs] with u hu
      exact dyadicCutoff_eq_zero_of_le hu.le
    simpa using hev.deriv_eq
  rcases lt_or_eq_of_le hr with h | rfl
  · exact hgt r h
  · have hlim1 : Tendsto (deriv dyadicCutoff) (𝓝[>] 2) (𝓝 (deriv dyadicCutoff 2)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (deriv dyadicCutoff) (𝓝[>] 2) (𝓝 0) :=
      tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).symm
    exact tendsto_nhds_unique hlim1 hlim2

/-- `deriv dyadicCutoff` is globally nonpositive on `ℝ`. -/
theorem deriv_dyadicCutoff_nonpos (r : ℝ) : deriv dyadicCutoff r ≤ 0 :=
  antitone_dyadicCutoff.deriv_nonpos

/-- The topological support of `deriv dyadicCutoff` is contained in `[1, 2]`. -/
theorem tsupport_deriv_dyadicCutoff_subset : tsupport (deriv dyadicCutoff) ⊆ Icc 1 2 := by
  refine closure_minimal (fun r hr ↦ ?_) isClosed_Icc
  rw [mem_support] at hr
  refine ⟨?_, ?_⟩
  · by_contra h1
    exact hr (deriv_dyadicCutoff_eq_zero_of_le_one (not_le.mp h1).le)
  · by_contra h2
    exact hr (deriv_dyadicCutoff_eq_zero_of_two_le (not_le.mp h2).le)

/-- `deriv dyadicCutoff` has compact support (contained in `[1, 2]`). -/
theorem hasCompactSupport_deriv_dyadicCutoff : HasCompactSupport (deriv dyadicCutoff) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc <|
    (subset_tsupport _).trans tsupport_deriv_dyadicCutoff_subset

/-- `deriv dyadicCutoff` is uniformly bounded in absolute value on `ℝ`. -/
theorem exists_abs_deriv_dyadicCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |deriv dyadicCutoff r| ≤ C := by
  have hcont : Continuous (deriv dyadicCutoff) :=
    (contDiff_dyadicCutoff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hasCompactSupport_deriv_dyadicCutoff.exists_bound_of_continuous hcont
  refine ⟨max 0 C, le_max_left _ _, fun r ↦ ?_⟩
  exact (Real.norm_eq_abs _).symm.trans_le ((hC r).trans (le_max_right _ _))

/-- Chain-rule formula for the rescaled dyadic cutoff `r ↦ dyadicCutoff (r / ε)`. -/
theorem deriv_dyadicCutoff_div_const (ε r : ℝ) :
    deriv (fun s : ℝ ↦ dyadicCutoff (s / ε)) r = deriv dyadicCutoff (r / ε) / ε := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  · have hd : HasDerivAt dyadicCutoff (deriv dyadicCutoff (r / ε)) (r / ε) :=
      ((contDiff_dyadicCutoff (n := (1 : ℕ∞))).differentiable one_ne_zero (r / ε)).hasDerivAt
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / ε) (1 / ε) r := (hasDerivAt_id r).div_const ε
    have hcomp : HasDerivAt (dyadicCutoff ∘ fun s : ℝ ↦ s / ε)
        (deriv dyadicCutoff (r / ε) * (1 / ε)) r := hd.comp r hdiv
    rw [show (fun s : ℝ ↦ dyadicCutoff (s / ε)) = (dyadicCutoff ∘ fun s : ℝ ↦ s / ε) from rfl,
      hcomp.deriv, mul_one_div]

/-- Pointwise stabilization of the excision factor: for every `r > 0`,
`1 - dyadicCutoff (r / ε) = 1` eventually as `ε → 0⁺`. -/
theorem eventually_one_sub_dyadicCutoff_div_eq_one {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 - dyadicCutoff (r / ε) = 1 := by
  have hmem : Ioo (0 : ℝ) (r / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (half_pos hr)
  filter_upwards [hmem] with ε hε
  have h2 : 2 ≤ r / ε := (le_div_iff₀ hε.1).mpr (by linarith [hε.2])
  rw [dyadicCutoff_eq_zero_of_le h2, sub_zero]

/-- Pointwise limit `(1 - dyadicCutoff (r / ε)) ^ p → 1` as `ε → 0⁺` for `r > 0` and `p : ℝ`. -/
theorem tendsto_one_sub_dyadicCutoff_div_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) (p : ℝ) :
    Tendsto (fun ε : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_one_sub_dyadicCutoff_div_eq_one hr] with ε hε
  rw [hε, one_rpow]

end DyadicCutoff

end Real

namespace MeasureTheory

/-! ### 2. Dominated Excision and Multiplicative Collar Scale-Invariance -/

section CollarAndExcision

open Real

/-- **Dominated excision convergence on `(0, ∞)`**: for any `f : ℝ → ℝ` integrable on `Ioi 0`
and any `0 < p`, `∫ r in Ioi 0, (1 - dyadicCutoff (r / ε)) ^ p * f r → ∫ r in Ioi 0, f r`
as `ε → 0⁺`. -/
theorem tendsto_setIntegral_Ioi_excision {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ∫ r in Ioi (0 : ℝ), (1 - dyadicCutoff (r / ε)) ^ p * f r)
      (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), f r)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖f r‖) ?_ ?_ hf.norm ?_
  · refine Eventually.of_forall fun ε ↦ ?_
    have hc : Continuous (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p) := by
      refine Continuous.rpow_const ?_ (fun r ↦ Or.inr hp.le)
      exact continuous_const.sub (continuous_dyadicCutoff.comp (continuous_id.div_const ε))
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · refine Eventually.of_forall fun ε ↦ ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r _ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (rpow_nonneg (one_sub_dyadicCutoff_nonneg _) p)]
    have hle1 : (1 - dyadicCutoff (r / ε)) ^ p ≤ 1 :=
      rpow_le_one (one_sub_dyadicCutoff_nonneg _) (one_sub_dyadicCutoff_le_one _) hp.le
    exact mul_le_of_le_one_left (norm_nonneg _) hle1
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦ ?_)
    simpa only [one_mul] using
      (tendsto_one_sub_dyadicCutoff_div_rpow_nhdsGT_zero hr p).mul_const (f r)

/-- Exact set integral of `r⁻¹` over `Icc a b` for `0 < a ≤ b`:
`∫ r in Icc a b, r⁻¹ = log (b / a)`. -/
theorem setIntegral_Icc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Icc a b, r⁻¹ = log (b / a) := by
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

/-- Exact set integral of `r⁻¹` over `Ioc a b` for `0 < a ≤ b`:
`∫ r in Ioc a b, r⁻¹ = log (b / a)`. -/
theorem setIntegral_Ioc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Ioc a b, r⁻¹ = log (b / a) := by
  rw [← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- Multiplicative Haar scale-invariance on `(0, ∞)`: for any `φ : ℝ → ℝ` and `0 < ε`,
`∫ r in Ioi 0, φ (r / ε) * r⁻¹ = ∫ t in Ioi 0, φ t * t⁻¹`. -/
theorem setIntegral_Ioi_comp_div_mul_inv (φ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ r in Ioi (0 : ℝ), φ (r / ε) * r⁻¹ = ∫ t in Ioi (0 : ℝ), φ t * t⁻¹ := by
  have hchg := integral_comp_mul_left_Ioi' (fun t : ℝ ↦ φ t * t⁻¹) 0 (inv_pos.mpr hε)
  simp only [mul_zero, smul_eq_mul] at hchg
  rw [← hchg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [div_eq_inv_mul, mul_inv, inv_inv]
  field_simp [hε.ne']

/-- **Uniform dyadic collar bound**: for `0 < ε`, `0 ≤ M`, and any `φ : ℝ → ℝ` satisfying
`|φ t| ≤ M` on `[1, 2]`, the collar integral `|∫ r in Icc ε (2 * ε), φ (r / ε) * r⁻¹|` is at most
`M * log 2`, independent of `ε`. -/
theorem abs_setIntegral_Icc_collar_div_inv_le {φ : ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc (1 : ℝ) 2, |φ t| ≤ M) :
    |∫ r in Icc ε (2 * ε), φ (r / ε) * r⁻¹| ≤ M * log 2 := by
  have hε2 : ε ≤ 2 * ε := by linarith
  have hinv_int : IntegrableOn (fun r : ℝ ↦ M * r⁻¹) (Icc ε (2 * ε)) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc (continuousOn_const.mul ?_)
    exact continuousOn_inv₀.mono fun r hr ↦ (lt_of_lt_of_le hε hr.1).ne'
  calc |∫ r in Icc ε (2 * ε), φ (r / ε) * r⁻¹|
      = ‖∫ r in Icc ε (2 * ε), φ (r / ε) * r⁻¹‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ r in Icc ε (2 * ε), ‖φ (r / ε) * r⁻¹‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Icc ε (2 * ε), M * r⁻¹ := by
        by_cases hint : IntegrableOn (fun r : ℝ ↦ ‖φ (r / ε) * r⁻¹‖) (Icc ε (2 * ε))
        · refine setIntegral_mono_on hint hinv_int measurableSet_Icc fun r hr ↦ ?_
          have hr_pos : 0 < r := lt_of_lt_of_le hε hr.1
          have ht : r / ε ∈ Icc (1 : ℝ) 2 :=
            ⟨(one_le_div hε).mpr hr.1, (div_le_iff₀ hε).mpr (by linarith [hr.2])⟩
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
          exact mul_le_mul_of_nonneg_right (hbound _ ht) (inv_pos.mpr hr_pos).le
        · rw [integral_undef hint]
          exact integral_nonneg_of_ae <| (ae_restrict_iff' measurableSet_Icc).mpr <|
            Eventually.of_forall fun r hr ↦
              mul_nonneg hM (inv_pos.mpr (lt_of_lt_of_le hε hr.1)).le
    _ = M * ∫ r in Icc ε (2 * ε), r⁻¹ := integral_const_mul M _
    _ = M * log 2 := by
        rw [setIntegral_Icc_inv hε hε2, mul_div_cancel_right₀ 2 hε.ne']

/-- Scale-invariant derivative collar identity: for `0 < p` and `0 < ε`,
`∫ r in Ioi 0, |deriv (fun s ↦ dyadicCutoff (s / ε)) r| ^ p * r ^ (p - 1)` equals the
`ε`-independent constant `∫ t in Icc 1 2, |deriv dyadicCutoff t| ^ p * t ^ (p - 1)`. -/
theorem setIntegral_Ioi_deriv_dyadicCutoff_rpow_mul_rpow_eq {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∫ r in Ioi (0 : ℝ), |deriv (fun s : ℝ ↦ dyadicCutoff (s / ε)) r| ^ p * r ^ (p - 1) =
      ∫ t in Icc (1 : ℝ) 2, |deriv dyadicCutoff t| ^ p * t ^ (p - 1) := by
  let φ : ℝ → ℝ := fun t ↦ |deriv dyadicCutoff t| ^ p * t ^ p
  have hrewrite :
      ∫ r in Ioi (0 : ℝ), |deriv (fun s : ℝ ↦ dyadicCutoff (s / ε)) r| ^ p * r ^ (p - 1) =
        ∫ r in Ioi (0 : ℝ), φ (r / ε) * r⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    rw [deriv_dyadicCutoff_div_const, abs_div, abs_of_pos hε, div_rpow (abs_nonneg _) hε.le]
    dsimp only [φ]
    rw [div_rpow hr_pos.le hε.le]
    have hεp : ε ^ p ≠ 0 := (rpow_pos_of_pos hε p).ne'
    have hr_pow : r ^ (p - 1) = r ^ p * r⁻¹ := by
      rw [sub_eq_add_neg, rpow_add hr_pos, rpow_neg_one]
    rw [hr_pow]
    field_simp [hεp]
  rw [hrewrite, setIntegral_Ioi_comp_div_mul_inv φ hε]
  have hsupp : ∀ t ∈ Ioi (0 : ℝ), t ∉ Icc (1 : ℝ) 2 → φ t * t⁻¹ = 0 := by
    intro t _ ht
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    have hd0 : deriv dyadicCutoff t = 0 := by
      rcases ht with h1 | h2
      · exact deriv_dyadicCutoff_eq_zero_of_le_one h1.le
      · exact deriv_dyadicCutoff_eq_zero_of_two_le h2.le
    simp [φ, hd0, zero_rpow hp.ne']
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le zero_lt_one ht.1
  have hcont : ContinuousOn (fun t : ℝ ↦ φ t * t⁻¹) (Icc 1 2) := by
    have hdc : Continuous (deriv dyadicCutoff) :=
      (contDiff_dyadicCutoff (n := (1 : ℕ∞))).continuous_deriv le_rfl
    have hφc : ContinuousOn φ (Icc 1 2) := by
      refine (hdc.abs.rpow_const fun _ ↦ Or.inr hp.le).continuousOn.mul ?_
      exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne'
    exact hφc.mul (continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le zero_lt_one ht.1).ne')
  have hint_Icc : IntegrableOn (fun t : ℝ ↦ φ t * t⁻¹) (Icc 1 2) :=
    hcont.integrableOn_compact isCompact_Icc
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ φ t * t⁻¹) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (hint_Icc.integrable_indicator measurableSet_Icc).congr ?_
    refine Eventually.of_forall fun t ↦ ?_
    by_cases ht_cc : t ∈ Icc (1 : ℝ) 2
    · simp [ht_cc, hsub ht_cc]
    · by_cases ht_ioi : t ∈ Ioi (0 : ℝ)
      · simp [ht_cc, ht_ioi, hsupp t ht_ioi ht_cc]
      · simp [ht_cc, ht_ioi]
  have hsdiff_zero : ∫ t in Ioi (0 : ℝ) \ Icc 1 2, φ t * t⁻¹ = 0 := by
    refine (setIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Icc) fun t ht ↦ ?_).trans
      (integral_zero _ _)
    exact hsupp t ht.1 ht.2
  have hunion := integral_inter_add_sdiff (s := Ioi (0 : ℝ)) (t := Icc (1 : ℝ) 2)
    measurableSet_Icc hint_Ioi
  rw [inter_eq_self_of_subset_right hsub, hsdiff_zero, add_zero] at hunion
  rw [← hunion]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  dsimp only [φ]
  rw [mul_assoc, ← rpow_neg_one t, ← rpow_add ht_pos, ← sub_eq_add_neg]

end CollarAndExcision

/-! ### 3. Logarithmic Singularity Integral Extraction as `ε → 0⁺` -/

section LogSingularityExtraction

open Real

/-- Helper: if `w` is locally integrable on `[0, R]` (`0 < R`) and `w r - A = O(r ^ δ)` as
`r → 0⁺` for some `0 < δ`, then `(w r - A) * r⁻¹` is integrable on `Ioc 0 R`. -/
theorem integrableOn_Ioc_sub_mul_inv_of_isBigO_rpow {w : ℝ → ℝ} {R A δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hw_loc : LocallyIntegrableOn w (Icc 0 R))
    (hw_asy : (fun r : ℝ ↦ w r - A) =O[𝓝[>] 0] fun r ↦ r ^ δ) :
    IntegrableOn (fun r : ℝ ↦ (w r - A) * r⁻¹) (Ioc 0 R) := by
  obtain ⟨C, hC_ev⟩ := hw_asy.bound
  rw [eventually_nhdsWithin_iff] at hC_ev
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hC_ev
  set η := min (r₀ / 2) R
  have hη_pos : 0 < η := lt_min (half_pos hr₀_pos) hR
  have hη_le_R : η ≤ R := min_le_right _ _
  have hsplit : Ioc (0 : ℝ) R = Ioc 0 η ∪ Ioc η R := (Ioc_union_Ioc_eq_Ioc hη_pos.le hη_le_R).symm
  rw [hsplit]
  refine integrableOn_union.mpr ⟨?_, ?_⟩
  · have hmaj : IntegrableOn (fun r : ℝ ↦ max C 0 * r ^ (δ - 1)) (Ioc 0 η) := by
      have hint_iv : IntervalIntegrable (fun r : ℝ ↦ r ^ (δ - 1)) volume 0 η :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < δ - 1)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hη_pos.le).mp hint_iv).const_mul _
    have hmeas_w : AEStronglyMeasurable w (volume.restrict (Ioc 0 η)) :=
      ((hw_loc.integrableOn_isCompact isCompact_Icc).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hη_le_R))).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ (w r - A) * r⁻¹) (volume.restrict (Ioc 0 η)) :=
      (hmeas_w.sub aestronglyMeasurable_const).mul
        (continuousOn_inv₀.mono (fun r (hr : r ∈ Ioc 0 η) ↦ hr.1.ne') |>.aestronglyMeasurable
          measurableSet_Ioc)
    refine hmaj.mono' hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr ↦ ?_)
    have hr_dist : dist r 0 < r₀ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hr.1]
      exact lt_of_le_of_lt (hr.2.trans (min_le_left _ _)) (half_lt_self hr₀_pos)
    have hCr := hr₀ hr_dist hr.1
    simp only [Real.norm_eq_abs] at hCr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr.1)]
    rw [abs_of_pos (rpow_pos_of_pos hr.1 δ)] at hCr
    calc |w r - A| * r⁻¹
        ≤ (C * r ^ δ) * r⁻¹ := mul_le_mul_of_nonneg_right hCr (inv_pos.mpr hr.1).le
      _ ≤ (max C 0 * r ^ δ) * r⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (rpow_nonneg hr.1.le δ))
            (inv_pos.mpr hr.1).le
      _ = max C 0 * r ^ (δ - 1) := by
          rw [mul_assoc, ← rpow_neg_one r, ← rpow_add hr.1, ← sub_eq_add_neg]
  · have hw_int : IntegrableOn (fun r : ℝ ↦ w r - A) (Icc η R) :=
      ((hw_loc.integrableOn_isCompact isCompact_Icc).mono_set
        (Icc_subset_Icc_left hη_pos.le)).sub (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    have hinv_cont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc η R) :=
      continuousOn_inv₀.mono fun r hr ↦ (lt_of_lt_of_le hη_pos hr.1).ne'
    exact (hw_int.mul_continuousOn hinv_cont isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- **Quantitative logarithmic singularity extraction on `(0, R]`**:
Let `0 < R`, `0 < p`, `0 < δ`, and `w : ℝ → ℝ` be locally integrable on `[0, R]` with
`w r - A = O(r ^ δ)` as `r → 0⁺`. Then as `ε → 0⁺`,
`∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * w r * r⁻¹ = A * |log ε| + O(1)`. -/
theorem isBigO_setIntegral_Ioc_excision_inv_sub_abs_log {w : ℝ → ℝ} {R A δ p : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hδ : 0 < δ) (hw_loc : LocallyIntegrableOn w (Icc 0 R))
    (hw_asy : (fun r : ℝ ↦ w r - A) =O[𝓝[>] 0] fun r ↦ r ^ δ) :
    (fun ε : ℝ ↦
      (∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * w r * r⁻¹) - A * |log ε|)
      =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have herr_int : IntegrableOn (fun r : ℝ ↦ (w r - A) * r⁻¹) (Ioc 0 R) :=
    integrableOn_Ioc_sub_mul_inv_of_isBigO_rpow hR hδ hw_loc hw_asy
  set C_err : ℝ := ∫ r in Ioc 0 R, ‖(w r - A) * r⁻¹‖
  set C_main : ℝ := |A| * (log 2 + |log R| + log 2)
  rw [isBigO_iff]
  refine ⟨C_err + C_main, ?_⟩
  have hmem : Ioo (0 : ℝ) (min (1 / 2) (R / 2)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (by norm_num) (half_pos hR))
  filter_upwards [hmem] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt_one : ε < 1 := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (by norm_num))
  have h2ε_le_R : 2 * ε ≤ R := by
    have : ε < R / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    linarith
  have hc_cut : Continuous (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p) :=
    (continuous_const.sub (continuous_dyadicCutoff.comp (continuous_id.div_const ε))).rpow_const
      fun _ ↦ Or.inr hp.le
  have hcut_le_one : ∀ r : ℝ, 0 ≤ (1 - dyadicCutoff (r / ε)) ^ p ∧
      (1 - dyadicCutoff (r / ε)) ^ p ≤ 1 := fun r ↦
    ⟨rpow_nonneg (one_sub_dyadicCutoff_nonneg _) p,
     rpow_le_one (one_sub_dyadicCutoff_nonneg _) (one_sub_dyadicCutoff_le_one _) hp.le⟩
  -- Integrability on `Ioc 0 R` of both pieces because `1 - dyadicCutoff (r / ε) = 0` for `r ≤ ε`
  have hvanish_le : ∀ r ≤ ε, (1 - dyadicCutoff (r / ε)) ^ p = 0 := fun r hr ↦ by
    have h1 : r / ε ≤ 1 := (div_le_one hε_pos).mpr hr
    rw [dyadicCutoff_eq_one_of_le h1, sub_self, zero_rpow hp.ne']
  have hint_const : IntegrableOn
      (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p * A * r⁻¹) (Ioc 0 R) := by
    rw [show Ioc (0 : ℝ) R = Ioc 0 ε ∪ Ioc ε R from
      (Ioc_union_Ioc_eq_Ioc hε_pos.le (by linarith)).symm]
    refine integrableOn_union.mpr ⟨?_, ?_⟩
    · refine (integrableOn_zero (s := Ioc 0 ε)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
      dsimp only
      rw [hvanish_le r hr.2, zero_mul, zero_mul]
    · refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
      exact (hc_cut.continuousOn.mul continuousOn_const).mul
        (continuousOn_inv₀.mono fun r hr ↦ (lt_of_lt_of_le hε_pos hr.1).ne')
  have hint_err_cut : IntegrableOn
      (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p * ((w r - A) * r⁻¹)) (Ioc 0 R) := by
    refine herr_int.norm.mono' ?_ ?_
    · exact hc_cut.aestronglyMeasurable.mul herr_int.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r _ ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hcut_le_one r).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hcut_le_one r).2
  have hint_w_cut : IntegrableOn
      (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p * w r * r⁻¹) (Ioc 0 R) := by
    refine (hint_err_cut.add hint_const).congr_fun (fun r _ ↦ ?_) measurableSet_Ioc
    rw [Pi.add_apply]
    ring
  have hsplit_int :
      ∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * w r * r⁻¹ =
        (∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * ((w r - A) * r⁻¹)) +
          ∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * A * r⁻¹ := by
    rw [← integral_add hint_err_cut hint_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    ring
  -- Bound the error integral by `C_err`
  have hbound_err :
      |∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * ((w r - A) * r⁻¹)| ≤ C_err := by
    calc |∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * ((w r - A) * r⁻¹)|
        = ‖∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * ((w r - A) * r⁻¹)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ r in Ioc 0 R, ‖(1 - dyadicCutoff (r / ε)) ^ p * ((w r - A) * r⁻¹)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ C_err := by
            refine setIntegral_mono_on hint_err_cut.norm herr_int.norm measurableSet_Ioc
              fun r _ ↦ ?_
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hcut_le_one r).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hcut_le_one r).2
  -- Evaluate and bound the main `A` integral on `(0, ε] ∪ (ε, 2ε] ∪ (2ε, R]`
  have hmain_split :
      ∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * A * r⁻¹ =
        A * (∫ r in Icc ε (2 * ε), (1 - dyadicCutoff (r / ε)) ^ p * r⁻¹) +
          A * log (R / (2 * ε)) := by
    have hu1 : Ioc (0 : ℝ) R = Ioc 0 (2 * ε) ∪ Ioc (2 * ε) R :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) h2ε_le_R).symm
    have hu2 : Ioc (0 : ℝ) (2 * ε) = Ioc 0 ε ∪ Ioc ε (2 * ε) :=
      (Ioc_union_Ioc_eq_Ioc hε_pos.le (by linarith)).symm
    rw [hu1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_const.mono_set (Ioc_subset_Ioc_right h2ε_le_R))
      (hint_const.mono_set (Ioc_subset_Ioc_left (by linarith)))]
    rw [hu2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_const.mono_set (Ioc_subset_Ioc_right (by linarith)))
      (hint_const.mono_set (Ioc_subset_Ioc (hε_pos.le) h2ε_le_R))]
    have hz0 : ∫ r in Ioc 0 ε, (1 - dyadicCutoff (r / ε)) ^ p * A * r⁻¹ = 0 := by
      refine (setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_).trans (integral_zero _ _)
      rw [hvanish_le r hr.2, zero_mul, zero_mul]
    have hcollar : ∫ r in Ioc ε (2 * ε), (1 - dyadicCutoff (r / ε)) ^ p * A * r⁻¹ =
        A * ∫ r in Icc ε (2 * ε), (1 - dyadicCutoff (r / ε)) ^ p * r⁻¹ := by
      rw [setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
      ring
    have htail : ∫ r in Ioc (2 * ε) R, (1 - dyadicCutoff (r / ε)) ^ p * A * r⁻¹ =
        A * log (R / (2 * ε)) := by
      have heq : EqOn (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p * A * r⁻¹)
          (fun r : ℝ ↦ A * r⁻¹) (Ioc (2 * ε) R) := fun r hr ↦ by
        have h2 : 2 ≤ r / ε := (le_div_iff₀ hε_pos).mpr hr.1.le
        dsimp only
        rw [dyadicCutoff_eq_zero_of_le h2, sub_zero, one_rpow, one_mul]
      rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_const_mul,
        setIntegral_Ioc_inv (by linarith) h2ε_le_R]
    rw [hz0, zero_add, hcollar, htail]
  have hlog_id : log (R / (2 * ε)) = |log ε| + log R - log 2 := by
    rw [log_div hR.ne' (by positivity), log_mul two_ne_zero hε_pos.ne',
      abs_of_neg (log_neg hε_pos hε_lt_one)]
    ring
  have hcollar_le :
      |∫ r in Icc ε (2 * ε), (1 - dyadicCutoff (r / ε)) ^ p * r⁻¹| ≤ log 2 := by
    simpa only [one_mul] using
      abs_setIntegral_Icc_collar_div_inv_le (φ := fun t ↦ (1 - dyadicCutoff t) ^ p)
        hε_pos zero_le_one fun t _ ↦ by
          rw [abs_of_nonneg (rpow_nonneg (one_sub_dyadicCutoff_nonneg t) p)]
          exact rpow_le_one (one_sub_dyadicCutoff_nonneg t) (one_sub_dyadicCutoff_le_one t) hp.le
  simp only [Real.norm_eq_abs, norm_one, mul_one]
  rw [hsplit_int, hmain_split, hlog_id]
  set I_err := ∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * ((w r - A) * r⁻¹)
  set I_col := ∫ r in Icc ε (2 * ε), (1 - dyadicCutoff (r / ε)) ^ p * r⁻¹
  have halg :
      I_err + (A * I_col + A * (|log ε| + log R - log 2)) - A * |log ε| =
        I_err + A * (I_col + log R - log 2) := by
    ring
  rw [halg]
  refine (abs_add_le _ _).trans (add_le_add hbound_err ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg A)
  have h1 := abs_sub_le (I_col + log R) 0 (log 2)
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (log_nonneg one_le_two)] at h1
  have h2 := abs_add_le I_col (log R)
  linarith

/-- Helper: `|log ε| → +∞` as `ε → 0⁺`. -/
private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ |log ε|) (𝓝[>] 0) atTop :=
  tendsto_abs_atBot_atTop.comp tendsto_log_nhdsGT_zero

/-- **Logarithmic singularity ratio limit on `(0, R]`**:
under the hypotheses of `isBigO_setIntegral_Ioc_excision_inv_sub_abs_log`,
`(∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * w r * r⁻¹) / |log ε| → A` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_Ioc_excision_inv_div_abs_log {w : ℝ → ℝ} {R A δ p : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hδ : 0 < δ) (hw_loc : LocallyIntegrableOn w (Icc 0 R))
    (hw_asy : (fun r : ℝ ↦ w r - A) =O[𝓝[>] 0] fun r ↦ r ^ δ) :
    Tendsto (fun ε : ℝ ↦
      (∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * w r * r⁻¹) / |log ε|)
      (𝓝[>] 0) (𝓝 A) := by
  have hbig := isBigO_setIntegral_Ioc_excision_inv_sub_abs_log hR hp hδ hw_loc hw_asy
  obtain ⟨C, hC⟩ := isBigO_iff.mp hbig
  rw [Metric.tendsto_nhds]
  intro η hη
  have hlog_large : ∀ᶠ ε : ℝ in 𝓝[>] 0, max 1 (|C| / (η / 2)) < |log ε| :=
    tendsto_abs_log_nhdsGT_zero.eventually (eventually_gt_atTop _)
  filter_upwards [hC, hlog_large] with ε hε hlog
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hε
  set L := |log ε|
  set I_ε := ∫ r in Ioc 0 R, (1 - dyadicCutoff (r / ε)) ^ p * w r * r⁻¹
  have hlog_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlog.le)
  rw [Real.dist_eq, div_sub' hlog_pos.ne', abs_div, abs_of_pos hlog_pos, mul_comm L A]
  have h1 : |I_ε - A * L| / L ≤ |C| / L :=
    div_le_div_of_nonneg_right (hε.trans (le_abs_self C)) hlog_pos.le
  have h2 : |C| / L ≤ η / 2 := by
    rw [div_le_iff₀ hlog_pos]
    have hmax : |C| / (η / 2) < L := lt_of_le_of_lt (le_max_right _ _) hlog
    have hmul := (div_lt_iff₀ (half_pos hη)).mp hmax
    linarith
  linarith

/-- **Global logarithmic singularity extraction on `(0, ∞)` with outer dyadic cutoff**:
for `0 < p`, `0 < q`, `0 < δ`, and `w : ℝ → ℝ` locally integrable on `[0, 2]` satisfying
`w r - A = O(r ^ δ)` as `r → 0⁺`,
`∫ r in Ioi 0, (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹ = A * |log ε| + O(1)`
as `ε → 0⁺`. -/
theorem isBigO_setIntegral_Ioi_dyadicCutoff_excision_inv_sub_abs_log
    {w : ℝ → ℝ} {A δ p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ)
    (hw_loc : LocallyIntegrableOn w (Icc 0 2))
    (hw_asy : (fun r : ℝ ↦ w r - A) =O[𝓝[>] 0] fun r ↦ r ^ δ) :
    (fun ε : ℝ ↦
      (∫ r in Ioi (0 : ℝ),
        (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹) - A * |log ε|)
      =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  let w_cut : ℝ → ℝ := fun r ↦ dyadicCutoff r ^ q * w r
  have hcut_cont : Continuous (fun r : ℝ ↦ dyadicCutoff r ^ q) :=
    continuous_dyadicCutoff.rpow_const fun _ ↦ Or.inr hq.le
  have hw_cut_loc : LocallyIntegrableOn w_cut (Icc 0 2) :=
    hw_loc.continuousOn_mul hcut_cont.continuousOn isClosed_Icc.isLocallyClosed
  have hw_cut_asy : (fun r : ℝ ↦ w_cut r - A) =O[𝓝[>] 0] fun r ↦ r ^ δ := by
    refine hw_asy.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    dsimp only [w_cut]
    rw [dyadicCutoff_eq_one_of_le hr.2.le, one_rpow, one_mul]
  have hIoc := isBigO_setIntegral_Ioc_excision_inv_sub_abs_log
    (R := 2) two_pos hp hδ hw_cut_loc hw_cut_asy
  refine hIoc.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  congr 1
  have hvanish_gt2 : ∀ r : ℝ, 2 < r →
      (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹ = 0 := fun r hr ↦ by
    rw [dyadicCutoff_eq_zero_of_le hr.le, zero_rpow hq.ne', mul_zero, zero_mul, zero_mul]
  have hvanish_le : ∀ r ≤ ε,
      (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹ = 0 := fun r hr ↦ by
    have h1 : r / ε ≤ 1 := (div_le_one hε.1).mpr hr
    rw [dyadicCutoff_eq_one_of_le h1, sub_self, zero_rpow hp.ne', zero_mul, zero_mul, zero_mul]
  have hint_Ioc : IntegrableOn
      (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹)
      (Ioc 0 2) := by
    rw [show Ioc (0 : ℝ) 2 = Ioc 0 ε ∪ Ioc ε 2 from
      (Ioc_union_Ioc_eq_Ioc hε.1.le (by linarith [hε.2])).symm]
    refine integrableOn_union.mpr ⟨?_, ?_⟩
    · refine (integrableOn_zero (s := Ioc 0 ε)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
      exact (hvanish_le r hr.2).symm
    · have hw_int : IntegrableOn w_cut (Icc ε 2) :=
        (hw_cut_loc.integrableOn_isCompact isCompact_Icc).mono_set (Icc_subset_Icc_left hε.1.le)
      have hc : ContinuousOn (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p * r⁻¹) (Icc ε 2) := by
        refine ((continuous_const.sub
          (continuous_dyadicCutoff.comp (continuous_id.div_const ε))).rpow_const
          fun _ ↦ Or.inr hp.le).continuousOn.mul ?_
        exact continuousOn_inv₀.mono fun r hr ↦ (lt_of_lt_of_le hε.1 hr.1).ne'
      exact ((hw_int.continuousOn_mul hc isCompact_Icc).congr_fun
        (fun r _ ↦ by dsimp [w_cut]; ring) measurableSet_Icc).mono_set Ioc_subset_Icc_self
  have hint_Ioi2 : IntegrableOn
      (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹)
      (Ioi 2) := by
    refine (integrableOn_zero (s := Ioi 2)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    exact (hvanish_gt2 r hr).symm
  have hsplit_Ioi : Ioi (0 : ℝ) = Ioc 0 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi zero_le_two).symm
  rw [hsplit_Ioi, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_Ioi2]
  have hz2 : ∫ r in Ioi 2,
      (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹ = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hvanish_gt2 r hr).trans
      (integral_zero _ _)
  rw [hz2, add_zero]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  dsimp [w_cut]
  ring

/-- **Global logarithmic singularity ratio limit on `(0, ∞)` with outer dyadic cutoff**:
under the hypotheses of `isBigO_setIntegral_Ioi_dyadicCutoff_excision_inv_sub_abs_log`,
`(∫ r in Ioi 0, (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹) / |log ε| → A`
as `ε → 0⁺`. -/
theorem tendsto_setIntegral_Ioi_dyadicCutoff_excision_inv_div_abs_log
    {w : ℝ → ℝ} {A δ p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ)
    (hw_loc : LocallyIntegrableOn w (Icc 0 2))
    (hw_asy : (fun r : ℝ ↦ w r - A) =O[𝓝[>] 0] fun r ↦ r ^ δ) :
    Tendsto (fun ε : ℝ ↦
      (∫ r in Ioi (0 : ℝ),
        (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹) / |log ε|)
      (𝓝[>] 0) (𝓝 A) := by
  have hbig := isBigO_setIntegral_Ioi_dyadicCutoff_excision_inv_sub_abs_log
    hp hq hδ hw_loc hw_asy
  obtain ⟨C, hC⟩ := isBigO_iff.mp hbig
  rw [Metric.tendsto_nhds]
  intro η hη
  have hlog_large : ∀ᶠ ε : ℝ in 𝓝[>] 0, max 1 (|C| / (η / 2)) < |log ε| :=
    tendsto_abs_log_nhdsGT_zero.eventually (eventually_gt_atTop _)
  filter_upwards [hC, hlog_large] with ε hε hlog
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hε
  set L := |log ε|
  set I_ε := ∫ r in Ioi (0 : ℝ), (1 - dyadicCutoff (r / ε)) ^ p * dyadicCutoff r ^ q * w r * r⁻¹
  have hlog_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlog.le)
  rw [Real.dist_eq, div_sub' hlog_pos.ne', abs_div, abs_of_pos hlog_pos, mul_comm L A]
  have h1 : |I_ε - A * L| / L ≤ |C| / L :=
    div_le_div_of_nonneg_right (hε.trans (le_abs_self C)) hlog_pos.le
  have h2 : |C| / L ≤ η / 2 := by
    rw [div_le_iff₀ hlog_pos]
    have hmax : |C| / (η / 2) < L := lt_of_le_of_lt (le_max_right _ _) hlog
    have hmul := (div_lt_iff₀ (half_pos hη)).mp hmax
    linarith
  linarith

end LogSingularityExtraction

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open Real

/-- Positive non-vacuity witness: for `w r = 3 + r` on `(0, 1]`,
`(∫ r in Ioc 0 1, (1 - dyadicCutoff (r / ε)) ^ 2 * (3 + r) * r⁻¹) / |log ε| → 3` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_Ioc_excision_inv_div_abs_log_const_witness :
    Tendsto (fun ε : ℝ ↦
      (∫ r in Ioc 0 1, (1 - dyadicCutoff (r / ε)) ^ (2 : ℝ) * (3 + r) * r⁻¹) / |log ε|)
      (𝓝[>] 0) (𝓝 3) := by
  have hw_cont : Continuous (fun r : ℝ ↦ (3 : ℝ) + r) := continuous_const.add continuous_id
  refine tendsto_setIntegral_Ioc_excision_inv_div_abs_log zero_lt_one two_pos zero_lt_one
    (hw_cont.locallyIntegrable.locallyIntegrableOn _) ?_
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp [Real.norm_eq_abs, abs_of_pos hr]

/-- Sharpness witness for cutoff excision: without the `(1 - dyadicCutoff (r / ε)) ^ p` excision
factor, `r ↦ r⁻¹` is not integrable on `Ioc 0 1`. -/
theorem not_integrableOn_inv_Ioc_zero_one_witness :
    ¬ IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc (0 : ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, intervalIntegrable_inv_iff]
  simp

/-- Sharpness witness for the Hölder/Dini exponent `δ > 0`: for `w r = |log r|` (so `w` is not
bounded near `0`), the integral `∫ r in Ioc 0 1, (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹` grows
like `(1 / 2) * |log ε| ^ 2` rather than `A * |log ε| + O(1)` (specifically, its ratio to `|log ε|`
diverges to `+∞` as `ε → 0⁺`). -/
theorem tendsto_setIntegral_Ioc_excision_abs_log_inv_div_abs_log_atTop_witness :
    Tendsto (fun ε : ℝ ↦
      (∫ r in Ioc 0 1, (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹) / |log ε|)
      (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro B
  have hlog_large : ∀ᶠ ε : ℝ in 𝓝[>] 0, max 2 (2 * max B 0 + 2 * log 2) < |log ε| :=
    tendsto_abs_log_nhdsGT_zero.eventually (eventually_gt_atTop _)
  have hsmall : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hsmall, hlog_large] with ε hε hlog
  have hε_pos : 0 < ε := hε.1
  have h2ε_lt : 2 * ε < 1 := by linarith [hε.2]
  have hlog_pos : 0 < |log ε| := lt_of_lt_of_le two_pos ((le_max_left _ _).trans hlog.le)
  have hvanish_le : ∀ r ≤ ε, (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹ = 0 := fun r hr ↦ by
    have h1 : r / ε ≤ 1 := (div_le_one hε_pos).mpr hr
    rw [dyadicCutoff_eq_one_of_le h1, sub_self, zero_mul, zero_mul]
  have hint_full : IntegrableOn
      (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹) (Ioc 0 1) := by
    rw [show Ioc (0 : ℝ) 1 = Ioc 0 ε ∪ Ioc ε 1 from
      (Ioc_union_Ioc_eq_Ioc hε_pos.le (by linarith)).symm]
    refine integrableOn_union.mpr ⟨?_, ?_⟩
    · refine (integrableOn_zero (s := Ioc 0 ε)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
      exact (hvanish_le r hr.2).symm
    · have hcont_on : ContinuousOn
          (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹) (Icc ε 1) := by
        have hc1 : ContinuousOn (fun r : ℝ ↦ 1 - dyadicCutoff (r / ε)) (Icc ε 1) :=
          (continuous_const.sub
            (continuous_dyadicCutoff.comp (continuous_id.div_const ε))).continuousOn
        have hc2 : ContinuousOn (fun r : ℝ ↦ |log r|) (Icc ε 1) :=
          (continuousOn_log.mono fun r (hr : r ∈ Icc ε 1) ↦
            (lt_of_lt_of_le hε_pos hr.1).ne').abs
        have hc3 : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc ε 1) :=
          continuousOn_inv₀.mono fun r (hr : r ∈ Icc ε 1) ↦ (lt_of_lt_of_le hε_pos hr.1).ne'
        exact (hc1.mul hc2).mul hc3
      exact (hcont_on.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hnonneg : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹ :=
    fun r hr ↦ mul_nonneg (mul_nonneg (one_sub_dyadicCutoff_nonneg _) (abs_nonneg _))
      (inv_pos.mpr hr.1).le
  have hsub : Ioc (2 * ε) 1 ⊆ Ioc 0 1 := Ioc_subset_Ioc_left (by linarith)
  have hmono_set :
      ∫ r in Ioc (2 * ε) 1, (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹ ≤
        ∫ r in Ioc 0 1, (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹ :=
    setIntegral_mono_set hint_full
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnonneg))
      hsub.eventuallySubset
  have htail_eq :
      ∫ r in Ioc (2 * ε) 1, (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹ =
        (log (2 * ε)) ^ 2 / 2 := by
    have heq : EqOn (fun r : ℝ ↦ (1 - dyadicCutoff (r / ε)) * |log r| * r⁻¹)
        (fun r : ℝ ↦ (-log r) * r⁻¹) (Ioc (2 * ε) 1) := fun r hr ↦ by
      have h2 : 2 ≤ r / ε := (le_div_iff₀ hε_pos).mpr hr.1.le
      have hr_pos : 0 < r := lt_trans (by positivity) hr.1
      have hlog_nonpos : log r ≤ 0 := log_nonpos hr_pos.le hr.2
      dsimp only
      rw [dyadicCutoff_eq_zero_of_le h2, sub_zero, one_mul, abs_of_nonpos hlog_nonpos]
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le h2ε_lt.le]
    have hderiv : ∀ x ∈ uIcc (2 * ε) 1,
        HasDerivAt (fun r : ℝ ↦ -(log r ^ 2 / 2)) ((-log x) * x⁻¹) x := by
      intro x hx
      rw [uIcc_of_le h2ε_lt.le] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hd := ((hasDerivAt_log hx_pos.ne').pow 2).div_const 2 |>.neg
      convert hd using 1
      ring
    have hcont_d : ContinuousOn (fun r : ℝ ↦ (-log r) * r⁻¹) (uIcc (2 * ε) 1) := by
      rw [uIcc_of_le h2ε_lt.le]
      have hcl : ContinuousOn (fun r : ℝ ↦ -log r) (Icc (2 * ε) 1) :=
        (continuousOn_log.mono fun r (hr : r ∈ Icc (2 * ε) 1) ↦
          (lt_of_lt_of_le (by positivity) hr.1).ne').neg
      have hci : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc (2 * ε) 1) :=
        continuousOn_inv₀.mono fun r (hr : r ∈ Icc (2 * ε) 1) ↦
          (lt_of_lt_of_le (by positivity) hr.1).ne'
      exact hcl.mul hci
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d.intervalIntegrable]
    simp
  have hlog2ε : (log (2 * ε)) ^ 2 / 2 = (|log ε| - log 2) ^ 2 / 2 := by
    have hε_lt1 : ε < 1 := by linarith [hε.2]
    rw [log_mul two_ne_zero hε_pos.ne', abs_of_neg (log_neg hε_pos hε_lt1)]
    ring
  have hlower : B * |log ε| ≤ (|log ε| - log 2) ^ 2 / 2 := by
    have hgt : 2 * max B 0 + 2 * log 2 < |log ε| := lt_of_le_of_lt (le_max_right _ _) hlog
    have hlog2_nn : 0 ≤ log 2 := log_nonneg one_le_two
    have hB_le : B ≤ max B 0 := le_max_left B 0
    have hB0 : 0 ≤ max B 0 := le_max_right B 0
    nlinarith
  rw [le_div_iff₀ hlog_pos]
  linarith [hmono_set, htail_eq, hlog2ε, hlower]

end Witnesses

end MeasureTheory
