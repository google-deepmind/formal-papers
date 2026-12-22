/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import PaperLib.Probability.ConfigurationModel.Conductance
public import PaperLib.Probability.Percolation.Isoperimetry

import PaperLib.Probability.Combinatorics.ConfigurationModel.SimpleProbBase
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Configuration Model One-Third Cut Expansion and Regular Edge Expanders

Rate-exponent and small-cut probability bounds at expansion threshold $\alpha \le 1 / 3$ in the
configuration model $\mathbb{CM}(\mathbf{d})$, exact measure-preserving bridge between
zero-loss configurations (`erasedEdgeLoss = 0`) and simple pairings (`IsSimplePairing`),
unconditional existence of $d_1$-regular $d_1 / 3$-edge-expanders on $\mathrm{Fin}\,N$ for
$d_0 \le d_1 \le 3000 \log N$, and concrete `[Nontrivial]` expander examples, proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.configurationEquivPairing`: canonical equivalence between configurations
  `Configuration d` and pairings `{σ : Equiv.Perm (HalfEdge d) // IsPairing σ}`.

## Main results

- **One-third cut-rate and small-cut bounds (`PaperLib.ProbabilityTheory.ConfigurationModel`)**:
  `cutRateExponent_one_half_one_third`, `cutRateExponent_le_neg_one_thirtieth_binaryEntropy`,
  `configProb_cutStubCount_le_one_third_le`.
- **Simple-configuration bridge (`PaperLib.SimpleGraph`)**: `configurationEquivPairing_apply`,
  `configurationEquivPairing_symm_apply`, `pairingToSimpleGraph_configurationEquivPairing`,
  `erasedEdgeLoss_eq_zero_iff_degree`, `erasedEdgeLoss_eq_zero_iff_isSimplePairing`,
  `ncard_edgeBoundarySet_eq_simpleCutCount`, `configProb_eq_configPairingMeasure_real`,
  `configProb_erasedEdgeLoss_eq_zero`.
- **Regular edge expanders (`PaperLib.SimpleGraph`)**:
  `ncard_edgeBoundarySet_ge_of_isRegularOfDegree`,
  `exists_regular_edgeExpander_of_four_million_le`, `exists_regular_edgeExpander_of_le_log`,
  `ncard_edgeBoundarySet_top`, `exists_nontrivial_complete_four_edgeExpander`.

## References

- B. Bollobás, *A probabilistic proof of an asymptotic formula for the number of labelled regular
  graphs*, European J. Combin. **1** (1980), no. 4, 311–316,
  `doi:10.1016/S0195-6698(80)80030-8`.
- B. Bollobás, *The isoperimetric number of random regular graphs*, European J. Combin. **9**
  (1988), no. 3, 241–244, `doi:10.1016/S0195-6698(88)80014-3`.
- B. D. McKay and N. C. Wormald, *Asymptotic enumeration by degree sequence of graphs with degrees
  $o(n^{1/2})$*, Combinatorica **11** (1991), no. 4, 369–382, `doi:10.1007/BF01275671`.
* Sahar Diskin, Anna Geisler, *Minimum degree $k$ and $k$-connectedness usually arrive
  together*, arXiv:2409.14398 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. One-Third Cut-Rate Exponent and Small-Cut Probability Bounds -/

namespace PaperLib.ProbabilityTheory.ConfigurationModel

open _root_.ProbabilityTheory.ConfigurationModel

section OneThirdCutBound

/-- Exact value of `cutRateExponent` at `(1 / 2, 1 / 3)`:
`cutRateExponent (1 / 2) (1 / 3) = (1 / 2) * Real.log 3 - (5 / 6) * Real.log 2`. -/
theorem cutRateExponent_one_half_one_third :
    cutRateExponent (1 / 2) (1 / 3) = (1 / 2 : ℝ) * Real.log 3 - (5 / 6 : ℝ) * Real.log 2 := by
  rw [cutRateExponent_def, binaryEntropy_one_half,
    show (1 / 3 : ℝ) * (1 / 2) = 6⁻¹ by norm_num,
    show (1 - 1 / 3 : ℝ) * (1 / 2) = 3⁻¹ by norm_num,
    show 1 - (1 + 1 / 3 : ℝ) * (1 / 2) = 3⁻¹ by norm_num,
    Real.log_inv, Real.log_inv,
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  ring

private lemma cutRateExponent_monoOn_alpha {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    MonotoneOn (cutRateExponent x) (Set.Icc 0 (1 / 3)) := by
  -- Step 1: Compute the derivative of `α ↦ cutRateExponent x α` on `(0, 1 / 3)`.
  have hderiv : ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 3),
      HasDerivAt (cutRateExponent x)
        ((x / 2) * Real.log (((1 - α) * (1 - (1 + α) * x)) / (α ^ 2 * x))) α := by
    intro α hα
    have hα0 : 0 < α := hα.1
    have h1α : 0 < 1 - α := by linarith [hα.2]
    have h11αx : 0 < 1 - (1 + α) * x := by nlinarith [hα.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(s * x) * Real.log (s * x))
        (-x * (Real.log (α * x) + 1)) α := by
      have h := ((Real.hasDerivAt_mul_log (mul_pos hα0 hx0).ne').comp α
        ((hasDerivAt_id α).mul_const x)).fun_neg
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv
        (by simp; ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ -((1 - s) * x / 2) * Real.log ((1 - s) * x))
        ((x / 2) * (Real.log ((1 - α) * x) + 1)) α := by
      have hin : HasDerivAt (fun s : ℝ ↦ (1 - s) * x) (-x) α := by
        simpa using (((hasDerivAt_id α).const_sub (1 : ℝ)).mul_const x).congr_deriv (by ring)
      have h := ((Real.hasDerivAt_mul_log (mul_pos h1α hx0).ne').comp α hin).const_mul
        (-(1 / 2 : ℝ))
      refine (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp; ring)).congr_deriv (by simp; ring)
    have hd3 : HasDerivAt (fun s : ℝ ↦ -((1 - (1 + s) * x) / 2) * Real.log (1 - (1 + s) * x))
        ((x / 2) * (Real.log (1 - (1 + α) * x) + 1)) α := by
      have hin : HasDerivAt (fun s : ℝ ↦ 1 - (1 + s) * x) (-x) α := by
        simpa using ((((hasDerivAt_id α).const_add (1 : ℝ)).mul_const x).const_sub
          (1 : ℝ)).congr_deriv (by ring)
      have h := ((Real.hasDerivAt_mul_log h11αx.ne').comp α hin).const_mul (-(1 / 2 : ℝ))
      refine (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp; ring)).congr_deriv (by simp; ring)
    have hsum := ((hd1.fun_add hd2).fun_add hd3).fun_sub (hasDerivAt_const α (binaryEntropy x))
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [cutRateExponent_def]; ring
    · rw [Real.log_div (mul_pos h1α h11αx).ne' (mul_pos (sq_pos_of_pos hα0) hx0).ne',
        Real.log_mul h1α.ne' hx0.ne', Real.log_mul h1α.ne' h11αx.ne',
        Real.log_mul (sq_pos_of_pos hα0).ne' hx0.ne',
        Real.log_mul hα0.ne' hx0.ne', Real.log_pow]; push_cast; ring
  -- Step 2: Conclude continuity on `[0, 1 / 3]` and nonnegativity of the derivative.
  have hcont : ContinuousOn (cutRateExponent x) (Set.Icc 0 (1 / 3)) := by
    have heq : cutRateExponent x = fun α ↦ -(α * x * Real.log (α * x)) -
        ((1 - α) * x * Real.log ((1 - α) * x)) / 2 -
        ((1 - (1 + α) * x) * Real.log (1 - (1 + α) * x)) / 2 - binaryEntropy x := by
      ext α; rw [cutRateExponent_def]; ring
    rw [heq]; fun_prop
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) hcont ?_ ?_
  · intro α hα; rw [interior_Icc] at hα
    exact (hderiv α hα).differentiableAt.differentiableWithinAt
  · intro α hα; rw [interior_Icc] at hα; rw [(hderiv α hα).deriv]
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    have hnum_gt : α ^ 2 * x ≤ (1 - α) * (1 - (1 + α) * x) := by
      nlinarith [hα.2]
    exact (one_le_div (mul_pos (sq_pos_of_pos hα.1) hx0)).mpr hnum_gt

private lemma fifteen_log_sub_twenty_nine_log_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 ≤ 15 * Real.log (1 - 4 / 3 * x) - 29 * Real.log (1 - x) := by
  let h : ℝ → ℝ := fun t ↦ 15 * Real.log (1 - 4 / 3 * t) - 29 * Real.log (1 - t)
  have hcont : ContinuousOn h (Set.Icc (0 : ℝ) (1 / 2)) := by
    dsimp only [h]
    fun_prop (disch := intro t ht; exact ne_of_gt (by linarith [ht.2]))
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt h ((27 - 56 * t) / (3 * (1 - 4 / 3 * t) * (1 - t))) t := fun t ht ↦ by
    have h1 : 0 < 1 - 4 / 3 * t := by linarith [ht.2]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have h3 : 3 - 4 * t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - 4 / 3 * s) (-(4 / 3)) t := by
      simpa using (((hasDerivAt_id t).const_mul (4 / 3 : ℝ)).const_sub (1 : ℝ)).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
    refine (((hd1.log h1.ne').const_mul 15).fun_sub
      ((hd2.log h2.ne').const_mul 29)).congr_deriv ?_
    rw [show 1 - 4 / 3 * t = (3 - 4 * t) / 3 by ring]
    field_simp [h2.ne', h3]; ring
  by_cases hle : x ≤ 27 / 56
  · have hmono : MonotoneOn h (Set.Icc (0 : ℝ) (27 / 56)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (27 / 56))
        (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
        (fun t ht ↦ by rw [interior_Icc] at ht; exact
          (hderiv t ⟨ht.1, ht.2.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hderiv t ⟨ht.1, ht.2.trans (by norm_num)⟩).deriv]
          exact div_nonneg (by linarith [ht.2])
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) (by linarith [ht.2])))
    exact (by simp [h] : h 0 = 0) ▸ hmono ⟨le_rfl, by norm_num⟩ ⟨hx.1, hle⟩ hx.1
  · push Not at hle
    have hanti : AntitoneOn h (Set.Icc (27 / 56 : ℝ) (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (27 / 56) (1 / 2))
        (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
        (fun t ht ↦ by rw [interior_Icc] at ht; exact
          (hderiv t ⟨lt_trans (by norm_num) ht.1, ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hderiv t ⟨lt_trans (by norm_num) ht.1, ht.2⟩).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1])
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) (by linarith [ht.2])))
    have hhalf : 0 ≤ h (1 / 2) := by
      dsimp only [h]
      rw [show (1 : ℝ) - 4 / 3 * (1 / 2) = 3⁻¹ by norm_num,
        show (1 : ℝ) - (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, Real.log_inv,
        show (15 : ℝ) * -Real.log 3 - 29 * -Real.log 2 =
          29 * Real.log 2 - 15 * Real.log 3 by ring, sub_nonneg,
        show (15 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (15 : ℕ)) by rw [Real.log_pow]; norm_num,
        show (29 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (29 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by norm_num)
    exact hhalf.trans (hanti ⟨hle.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2)

private lemma cutRateExponent_one_third_add_le_zero {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    cutRateExponent x (1 / 3) + (1 / 30 : ℝ) * binaryEntropy x ≤ 0 := by
  let R : ℝ → ℝ := fun t ↦
    1 / 3 * Real.log (9 / 2) + 3 / 10 * Real.log t + 29 / 30 * ((1 - t) / t) * Real.log (1 - t) -
      (1 - 4 / 3 * t) / (2 * t) * Real.log (1 - 4 / 3 * t)
  -- Step 1: Identify `R t = (cutRateExponent t (1 / 3) + (1 / 30) * binaryEntropy t) / t`.
  have hR_eq : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
      R t = (cutRateExponent t (1 / 3) + (1 / 30 : ℝ) * binaryEntropy t) / t := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    rw [cutRateExponent_def, binaryEntropy_def]
    have hl1 : Real.log (1 / 3 * t) = -Real.log 3 + Real.log t := by
      rw [one_div, Real.log_mul (by norm_num) ht0.ne', Real.log_inv]
    have hl2 : Real.log ((1 - 1 / 3) * t) = Real.log 2 - Real.log 3 + Real.log t := by
      rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, Real.log_mul (by norm_num) ht0.ne',
        Real.log_div two_ne_zero (by norm_num)]
    have hl3 : Real.log (9 / 2 : ℝ) = 2 * Real.log 3 - Real.log 2 := by
      rw [Real.log_div (by norm_num) two_ne_zero, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
        Real.log_pow]; norm_num
    rw [show (1 + 1 / 3 : ℝ) * t = 4 / 3 * t by ring, hl1, hl2]
    dsimp only [R]; rw [hl3]; field_simp [ht0.ne']; ring
  -- Step 2: Differentiate `R` on `(0, 1 / 2)` and establish monotonicity via `R' ≥ 0`.
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt R ((15 * Real.log (1 - 4 / 3 * t) - 29 * Real.log (1 - t)) / (30 * t ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h14t : 0 < 1 - 4 / 3 * t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 / 3 * Real.log (9 / 2) + 3 / 10 * Real.log s)
        (3 / (10 * t)) t :=
      ((hasDerivAt_const t (1 / 3 * Real.log (9 / 2))).fun_add
        ((Real.hasDerivAt_log ht0.ne').const_mul (3 / 10 : ℝ))).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) / s * Real.log (1 - s))
        (-(Real.log (1 - t) / t ^ 2) - 1 / t) t := by
      have hq : HasDerivAt (fun s : ℝ ↦ (1 - s) / s) (-1 / t ^ 2) t :=
        (((hasDerivAt_id t).const_sub (1 : ℝ)).fun_div (hasDerivAt_id t) ht0.ne').congr_deriv
          (by dsimp only [id]; field_simp [ht0.ne']; ring)
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring) |>.log h1t.ne'
      exact (hq.fun_mul hl).congr_deriv (by field_simp [ht0.ne', h1t.ne']; ring)
    have hd3 : HasDerivAt (fun s : ℝ ↦ (1 - 4 / 3 * s) / (2 * s) * Real.log (1 - 4 / 3 * s))
        (-(Real.log (1 - 4 / 3 * t) / (2 * t ^ 2)) - 2 / (3 * t)) t := by
      have hin : HasDerivAt (fun s : ℝ ↦ 1 - 4 / 3 * s) (-(4 / 3)) t := by
        simpa using (((hasDerivAt_id t).const_mul (4 / 3 : ℝ)).const_sub (1 : ℝ)).congr_deriv
          (by ring)
      have hq : HasDerivAt (fun s : ℝ ↦ (1 - 4 / 3 * s) / (2 * s)) (-(1 / (2 * t ^ 2))) t :=
        (hin.fun_div (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
          (mul_ne_zero two_ne_zero ht0.ne')).congr_deriv (by field_simp [ht0.ne']; ring)
      exact (hq.fun_mul (hin.log h14t.ne')).congr_deriv (by
        calc -(1 / (2 * t ^ 2)) * Real.log (1 - 4 / 3 * t) +
              (1 - 4 / 3 * t) / (2 * t) * (-(4 / 3) / (1 - 4 / 3 * t))
            = -(Real.log (1 - 4 / 3 * t) / (2 * t ^ 2)) -
              ((1 - 4 / 3 * t) / (1 - 4 / 3 * t)) * (2 / (3 * t)) := by ring
          _ = -(Real.log (1 - 4 / 3 * t) / (2 * t ^ 2)) - 2 / (3 * t) := by
              rw [div_self h14t.ne', one_mul])
    refine (((hd1.fun_add (hd2.const_mul (29 / 30 : ℝ))).fun_sub hd3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [R]; ring)).congr_deriv
      (by field_simp [ht0.ne']; ring)
  have hcont : ContinuousOn R (Set.Ioc (0 : ℝ) (1 / 2)) := by
    dsimp only [R]
    fun_prop (disch := intro t ht; first | exact ht.1.ne' |
      exact mul_ne_zero two_ne_zero ht.1.ne' | exact ne_of_gt (by linarith [ht.2]))
  have hmono : MonotoneOn R (Set.Ioc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2)) hcont ?_ ?_
    · intro t ht; rw [interior_Ioc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht; rw [(hderiv t ht).deriv]
      exact div_nonneg (fifteen_log_sub_twenty_nine_log_nonneg ⟨ht.1.le, ht.2.le⟩) (by positivity)
  -- Step 3: Bound `R x ≤ R (1 / 2) ≤ 0` and clear the `1 / x` denominator.
  have hR_half : R (1 / 2) ≤ 0 := by
    rw [hR_eq (1 / 2) ⟨by norm_num, le_rfl⟩]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
    rw [cutRateExponent_one_half_one_third, binaryEntropy_one_half]
    have hlog_ineq : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
      rw [show (5 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (5 : ℕ)) by rw [Real.log_pow]; norm_num,
        show (8 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (8 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by norm_num)
    linarith
  have hRx : R x ≤ 0 := (hmono hx ⟨by norm_num, le_rfl⟩ hx.2).trans hR_half
  rw [hR_eq x hx, div_le_iff₀ hx.1, zero_mul] at hRx; exact hRx

/-- Uniform rate-exponent upper bound for $\alpha \in [0, 1/3]$ and $x \in (0, 1/2]$:
`cutRateExponent x α ≤ -(1 / 30 : ℝ) * binaryEntropy x`. -/
theorem cutRateExponent_le_neg_one_thirtieth_binaryEntropy {x α : ℝ}
    (hx : x ∈ Set.Ioc 0 (1 / 2)) (hα : α ∈ Set.Icc 0 (1 / 3)) :
    cutRateExponent x α ≤ -(1 / 30 : ℝ) * binaryEntropy x := by
  have h1 := cutRateExponent_monoOn_alpha hx.1 hx.2 hα ⟨by norm_num, le_rfl⟩ hα.2
  have h2 := cutRateExponent_one_third_add_le_zero hx
  linarith

/-- Uniform small-cut decay at expansion threshold $1 / 3$: for any finite vertex set $V$ and
subset $A \subseteq V$ with $1 \le \mathrm{vol}_d(A) \le L(d) / 2$ and $L(d) = 2m$,
$\Pr_d(e^{\mathrm{full}}_C(A, A^c) \le \mathrm{vol}_d(A) / 3) \le
3 \sqrt{\mathrm{vol}_d(A)} (\mathrm{vol}_d(A) / 3 + 1) \exp(-L(d) H(\mathrm{vol}_d(A)/L(d)) / 30)$.
-/
theorem configProb_cutStubCount_le_one_third_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m) (A : Finset V)
    (hs1 : 1 ≤ stubVolume d A) (hs2 : 2 * stubVolume d A ≤ degreeSequenceSum d) :
    configProb d (fun C ↦ (cutStubCount C A : ℝ) ≤ (1 / 3 : ℝ) * (stubVolume d A : ℝ)) ≤
      3 * Real.sqrt (stubVolume d A) * ((stubVolume d A : ℝ) / 3 + 1) *
        Real.exp (-(1 / 30 : ℝ) * (degreeSequenceSum d : ℝ) *
          binaryEntropy ((stubVolume d A : ℝ) / (degreeSequenceSum d : ℝ))) := by
  let s : ℕ := stubVolume d A; let L : ℕ := degreeSequenceSum d
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  let x : ℝ := (s : ℝ) / (L : ℝ)
  have hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨div_pos hs_pos hL_pos, by
    rw [div_le_div_iff₀ hL_pos two_pos]; exact_mod_cast (by omega : s * 2 ≤ 1 * L)⟩
  -- Step 1: Decompose the small-cut event over integer cut counts `r ≤ ⌊s / 3⌋`.
  have hsub : configProb d (fun C ↦ (cutStubCount C A : ℝ) ≤ (1 / 3 : ℝ) * (s : ℝ)) ≤
      ∑ r ∈ Finset.range (s / 3 + 1), configProb d (fun C ↦ cutStubCount C A = r) := by
    rw [configProb_def]; simp_rw [configProb_def, div_eq_mul_inv, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    norm_cast
    refine (Finset.card_le_card (t := (Finset.range (s / 3 + 1)).biUnion fun r ↦
      Finset.univ.filter (fun C : Configuration d ↦ cutStubCount C A = r)) ?_).trans
      Finset.card_biUnion_le
    intro C hC; rw [Finset.mem_biUnion]
    refine ⟨cutStubCount C A, Finset.mem_range.mpr ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ C, rfl⟩⟩
    have hC' := (Finset.mem_filter.mp hC).2
    have hnat : 3 * cutStubCount C A ≤ s := by
      exact_mod_cast (show (3 : ℝ) * (cutStubCount C A : ℝ) ≤ (s : ℝ) by linarith)
    omega
  -- Step 2: Apply the pointwise Stirling bound and uniform rate-exponent bound to each `r`.
  have hterm : ∀ r ∈ Finset.range (s / 3 + 1),
      configProb d (fun C ↦ cutStubCount C A = r) ≤
        3 * Real.sqrt s * Real.exp (-(1 / 30 : ℝ) * (L : ℝ) * binaryEntropy x) := fun r hr ↦ by
    have hr_le : r ≤ s / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hα : (r : ℝ) / (s : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨by positivity, by
      rw [div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 3)]
      exact_mod_cast (by omega : r * 3 ≤ 1 * s)⟩
    refine (configProb_cutStubCount_eq_le hd A hs1 hs2 (by omega)).trans ?_
    have hrate := cutRateExponent_le_neg_one_thirtieth_binaryEntropy hx hα
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hrate hL_pos.le
    change (L : ℝ) * cutRateExponent x ((r : ℝ) / (s : ℝ)) ≤
      -(1 / 30 : ℝ) * (L : ℝ) * binaryEntropy x
    linarith
  -- Step 3: Sum over the `⌊s / 3⌋ + 1 ≤ s / 3 + 1` terms.
  have hsum_le : ∑ r ∈ Finset.range (s / 3 + 1), configProb d (fun C ↦ cutStubCount C A = r) ≤
      ((s / 3 + 1 : ℕ) : ℝ) *
        (3 * Real.sqrt s * Real.exp (-(1 / 30 : ℝ) * (L : ℝ) * binaryEntropy x)) :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hcnt : ((s / 3 + 1 : ℕ) : ℝ) ≤ (s : ℝ) / 3 + 1 := by
    have h3 : (3 : ℝ) * ((s / 3 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.mul_div_le s 3
    push_cast; linarith
  refine hsub.trans (hsum_le.trans ?_)
  calc ((s / 3 + 1 : ℕ) : ℝ) *
        (3 * Real.sqrt s * Real.exp (-(1 / 30 : ℝ) * (L : ℝ) * binaryEntropy x))
      ≤ ((s : ℝ) / 3 + 1) *
          (3 * Real.sqrt s * Real.exp (-(1 / 30 : ℝ) * (L : ℝ) * binaryEntropy x)) := by gcongr
    _ = 3 * Real.sqrt s * ((s : ℝ) / 3 + 1) *
          Real.exp (-(1 / 30 : ℝ) * (L : ℝ) * binaryEntropy x) := by ring

end OneThirdCutBound

section CutWitness

private theorem exists_nontrivial_cutRateExponent_witness :
    ((1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) ∧
      cutRateExponent (1 / 2) (1 / 3) < 0 ∧
      cutRateExponent (1 / 2) (1 / 3) ≤ -(1 / 30 : ℝ) * binaryEntropy (1 / 2)) ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (d : V → ℕ) (m : ℕ) (A : Finset V),
      degreeSequenceSum d = 2 * m ∧ 1 ≤ stubVolume d A ∧
      2 * stubVolume d A ≤ degreeSequenceSum d ∧
      configProb d (fun C ↦ (cutStubCount C A : ℝ) ≤ (1 / 3 : ℝ) * (stubVolume d A : ℝ)) < 1 := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hα : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨by norm_num, le_rfl⟩
  have hle := cutRateExponent_le_neg_one_thirtieth_binaryEntropy hx hα
  have hneg : cutRateExponent (1 / 2) (1 / 3) < 0 :=
    hle.trans_lt (mul_neg_of_neg_of_pos (by norm_num) (by rw [binaryEntropy_one_half]; positivity))
  let d : Fin 4 → ℕ := fun _ ↦ 100; let A : Finset (Fin 4) := {0, 1}
  have hd : degreeSequenceSum d = 2 * 200 := by decide
  have hs1 : 1 ≤ stubVolume d A := by decide
  have hs2 : 2 * stubVolume d A ≤ degreeSequenceSum d := by decide
  have hprob := configProb_cutStubCount_le_one_third_le hd A hs1 hs2
  have hvol : stubVolume d A = 200 := by decide
  have hsum : degreeSequenceSum d = 400 := by decide
  rw [hvol, hsum] at hprob
  have hsqrt : Real.sqrt (200 : ℝ) < 15 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp_le : Real.exp (-(1 / 30 : ℝ) * (400 : ℝ) * binaryEntropy ((200 : ℝ) / 400)) ≤
      1 / 8192 := by
    rw [show (200 : ℝ) / 400 = 1 / 2 by norm_num, binaryEntropy_one_half]
    have hpow : -(1 / 30 : ℝ) * 400 * Real.log 2 ≤ -((13 : ℕ) * Real.log 2) := by
      have : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le; push_cast; linarith
    have hexp13 : Real.exp (-((13 : ℕ) * Real.log 2)) = 1 / 8192 := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos]; norm_num
    exact hexp13 ▸ Real.exp_le_exp.mpr hpow
  have hrhs_lt : 3 * Real.sqrt (200 : ℝ) * ((200 : ℝ) / 3 + 1) *
      Real.exp (-(1 / 30 : ℝ) * (400 : ℝ) * binaryEntropy ((200 : ℝ) / 400)) < 1 := by
    have h3 : 3 * Real.sqrt (200 : ℝ) * ((200 : ℝ) / 3 + 1) ≤ (3 * 15) * 68 :=
      mul_le_mul (by linarith) (by norm_num) (by positivity) (by positivity)
    calc 3 * Real.sqrt (200 : ℝ) * ((200 : ℝ) / 3 + 1) *
          Real.exp (-(1 / 30 : ℝ) * (400 : ℝ) * binaryEntropy ((200 : ℝ) / 400))
        ≤ ((3 * 15) * 68) * (1 / 8192) := mul_le_mul h3 hexp_le (by positivity) (by positivity)
      _ < 1 := by norm_num
  exact ⟨⟨hx, hα, hneg, hle⟩,
    Fin 4, inferInstance, inferInstance, inferInstance, d, 200, A, hd, hs1, hs2,
    hprob.trans_lt hrhs_lt⟩

end CutWitness

end PaperLib.ProbabilityTheory.ConfigurationModel

/-! ### 2. Simple-Configuration Bridge and Regular Edge Expanders -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open _root_.ProbabilityTheory.ConfigurationModel
open PaperLib.ProbabilityTheory.ConfigurationModel
open scoped Finset

section SimpleConfigBridge

/-- Canonical equivalence between configurations `Configuration d` and subtypes of pairings
`{σ : Equiv.Perm (HalfEdge d) // IsPairing σ}`. -/
@[expose]
def configurationEquivPairing {V : Type*} (d : V → ℕ) :
    Configuration d ≃ {σ : Equiv.Perm (HalfEdge d) // IsPairing σ} where
  toFun C := ⟨C.toEquiv, C.involutive, C.no_fixed_point⟩
  invFun σ := ⟨σ.val, σ.property.1, σ.property.2⟩
  left_inv C := by cases C; rfl
  right_inv σ := by rcases σ with ⟨_, _⟩; rfl

/-- Applying `configurationEquivPairing d` to a configuration `C` preserves stub pairing values. -/
@[simp, grind =]
theorem configurationEquivPairing_apply {V : Type*} (d : V → ℕ) (C : Configuration d)
    (x : HalfEdge d) : (configurationEquivPairing d C).val x = C x := rfl

/-- Applying `(configurationEquivPairing d).symm` to a pairing `σ` preserves stub pairing values. -/
@[simp, grind =]
theorem configurationEquivPairing_symm_apply {V : Type*} (d : V → ℕ)
    (σ : {σ : Equiv.Perm (HalfEdge d) // IsPairing σ}) (x : HalfEdge d) :
    (configurationEquivPairing d).symm σ x = σ.val x := rfl

/-- The simple graph induced by `configurationEquivPairing d C` coincides with `C.toSimpleGraph`. -/
@[simp]
theorem pairingToSimpleGraph_configurationEquivPairing {V : Type*} {d : V → ℕ}
    (C : Configuration d) :
    pairingToSimpleGraph (configurationEquivPairing d C).val = C.toSimpleGraph := by
  ext u v
  rw [(configurationEquivPairing d C).property.pairingToSimpleGraph_adj,
      Configuration.toSimpleGraph_adj]
  rfl

/-- Zero erased edge loss holds iff every vertex achieves its full prescribed degree `d v`. -/
theorem erasedEdgeLoss_eq_zero_iff_degree {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (C : Configuration d) :
    C.erasedEdgeLoss = 0 ↔ ∀ v : V, C.toSimpleGraph.degree v = d v := by
  have hev : Even (degreeSequenceSum d) := by rw [← card_stub]; exact C.even_card
  obtain ⟨m, hm⟩ := hev; have hm' : degreeSequenceSum d = 2 * m := by omega
  have hle_edges : C.toSimpleGraph.edgeFinset.card ≤ m := by
    have := hm' ▸ C.card_edgeFinset_toSimpleGraph_le; omega
  have hsum_deg : ∑ v : V, C.toSimpleGraph.degree v = 2 * C.toSimpleGraph.edgeFinset.card :=
    sum_degrees_eq_twice_card_edges C.toSimpleGraph
  rw [Configuration.erasedEdgeLoss_def, hm', Nat.mul_div_right _ (by decide : 0 < 2)]
  constructor
  · intro h0
    have hcard : C.toSimpleGraph.edgeFinset.card = m := by omega
    have hsum_eq : ∑ v : V, C.toSimpleGraph.degree v = ∑ v : V, d v := by
      rw [hsum_deg, hcard, ← hm', degreeSequenceSum_def]
    exact fun v ↦ (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ C.degree_toSimpleGraph_le w)).mp
      hsum_eq v (Finset.mem_univ v)
  · intro hdeg
    have hsum_eq : 2 * C.toSimpleGraph.edgeFinset.card = 2 * m := by
      rw [← hsum_deg, ← hm', degreeSequenceSum_def]; exact Finset.sum_congr rfl fun v _ ↦ hdeg v
    omega

private lemma neighborFinset_subset_stubImage {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (C : Configuration d) (v : V) :
    C.toSimpleGraph.neighborFinset v ⊆
      Finset.univ.image (fun t : Fin (d v) ↦ (C ⟨v, t⟩).1) := by
  intro w hw
  obtain ⟨_, t, ht⟩ := (Configuration.toSimpleGraph_adj C v w).mp
    ((mem_neighborFinset _ _ _).mp hw)
  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩

/-- Zero erased edge loss for `C : Configuration d` is equivalent to `IsSimplePairing` of the
underlying permutation `configurationEquivPairing d C`. -/
theorem erasedEdgeLoss_eq_zero_iff_isSimplePairing {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (C : Configuration d) :
    C.erasedEdgeLoss = 0 ↔ IsSimplePairing (configurationEquivPairing d C).val := by
  rw [erasedEdgeLoss_eq_zero_iff_degree]
  constructor
  · intro hdeg
    rw [isSimplePairing_iff]
    have himg_eq : ∀ v : V, C.toSimpleGraph.neighborFinset v =
        Finset.univ.image (fun t : Fin (d v) ↦ (C ⟨v, t⟩).1) := fun v ↦ by
      have hcard_le : #(Finset.univ.image (fun t : Fin (d v) ↦ (C ⟨v, t⟩).1)) ≤ d v :=
        Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
      have hcard_nb : #(C.toSimpleGraph.neighborFinset v) = d v := by
        rw [card_neighborFinset_eq_degree, hdeg v]
      exact Finset.eq_of_subset_of_card_le (neighborFinset_subset_stubImage C v) (by omega)
    refine ⟨(configurationEquivPairing d C).property, fun ⟨v, s⟩ ↦ ?_, fun ⟨v, s₁⟩ ⟨w, s₂⟩ h1 h2 ↦
        ?_⟩
    · have hmem : (C ⟨v, s⟩).1 ∈ C.toSimpleGraph.neighborFinset v := by
        rw [himg_eq v]; exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
      exact ((mem_neighborFinset _ _ _).mp hmem).ne'
    · dsimp only at h1; subst h1
      have hcard_eq : #(Finset.univ.image (fun t : Fin (d v) ↦ (C ⟨v, t⟩).1)) =
          #(Finset.univ : Finset (Fin (d v))) := by
        rw [← himg_eq v, card_neighborFinset_eq_degree, hdeg v, Finset.card_univ, Fintype.card_fin]
      have hinj := (Finset.card_image_iff (s := (Finset.univ : Finset (Fin (d v))))
        (f := fun t : Fin (d v) ↦ (C ⟨v, t⟩).1)).mp hcard_eq
      have hs : s₁ = s₂ := hinj (Finset.mem_univ s₁) (Finset.mem_univ s₂) h2
      subst hs; rfl
  · intro hsimple v
    have heq : (pairingToSimpleGraph (configurationEquivPairing d C).val).neighborFinset v =
        C.toSimpleGraph.neighborFinset v := by
      ext w; simp [pairingToSimpleGraph_configurationEquivPairing]
    rw [← card_neighborFinset_eq_degree, ← heq, card_neighborFinset_eq_degree,
      hsimple.degree_pairingToSimpleGraph v]

/-- For any finite simple graph `G` and vertex subset `U`, `(G.edgeBoundarySet (U : Set V)).ncard`
equals `simpleCutCount G U`. -/
theorem ncard_edgeBoundarySet_eq_simpleCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (G.edgeBoundarySet (U : Set V)).ncard = simpleCutCount G U := by
  rw [simpleCutCount_def]
  let S : Finset (V × V) := (U ×ˢ Uᶜ).filter (fun p : V × V ↦ G.Adj p.1 p.2)
  have himg : (fun p : V × V ↦ s(p.1, p.2)) '' (S : Set (V × V)) =
      G.edgeBoundarySet (U : Set V) := by
    ext e; refine Sym2.ind (fun u v ↦ ?_) e; rw [mem_edgeBoundarySet_mk]
    simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hadj⟩, hab⟩
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩
      · exact ⟨hadj.symm, Or.inr ⟨ha, hb⟩⟩
    · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · exact ⟨(u, v), ⟨⟨hu, hv⟩, hadj⟩, rfl⟩
      · exact ⟨(v, u), ⟨⟨hv, hu⟩, hadj.symm⟩, Sym2.eq_swap⟩
  have hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) (S : Set (V × V)) := by
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1.1 h₂.1.2
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]

/-- General measure-bridge identity equating `configProb d P` with
`(configPairingMeasure d).real {σ | Q σ}` whenever `P C ↔ Q (configurationEquivPairing d C).1`. -/
theorem configProb_eq_configPairingMeasure_real {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))]
    (P : Configuration d → Prop) [DecidablePred P]
    (Q : Equiv.Perm (HalfEdge d) → Prop)
    (hPQ : ∀ C : Configuration d, P C ↔ Q (configurationEquivPairing d C).val) :
    configProb d P = (configPairingMeasure d).real {σ | Q σ} := by
  classical
  let Qfin : Finset (Equiv.Perm (HalfEdge d)) := Finset.univ.filter Q
  have hQset : ({σ : Equiv.Perm (HalfEdge d) | Q σ} : Set (Equiv.Perm (HalfEdge d))) =
      (Qfin : Set (Equiv.Perm (HalfEdge d))) := by ext σ; simp [Qfin]
  have hmeas : (configPairingMeasure d).real {σ | Q σ} =
      (#((pairingFinset (HalfEdge d)).filter Q) : ℝ) / (#(pairingFinset (HalfEdge d)) : ℝ) := by
    rw [configPairingMeasure_def, hQset, MeasureTheory.measureReal_def,
      ProbabilityTheory.uniformOn_apply_finset]
    have hinter : pairingFinset (HalfEdge d) ∩ Qfin = (pairingFinset (HalfEdge d)).filter Q := by
      ext σ; simp [Qfin]
    rw [hinter, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hcard_tot : Fintype.card (Configuration d) = #(pairingFinset (HalfEdge d)) := by
    rw [Fintype.card_congr (configurationEquivPairing d), Fintype.card_subtype, pairingFinset_def]
  have hcard_filt : #(Finset.univ.filter P) = #((pairingFinset (HalfEdge d)).filter Q) := by
    refine Finset.card_bij (fun C _ ↦ (configurationEquivPairing d C).val) ?_ ?_ ?_
    · intro C hC
      exact Finset.mem_filter.mpr
        ⟨mem_pairingFinset.mpr (configurationEquivPairing d C).property,
          (hPQ C).mp (Finset.mem_filter.mp hC).2⟩
    · intro C₁ _ C₂ _ hEq; exact (configurationEquivPairing d).injective (Subtype.ext hEq)
    · intro σ hσ; obtain ⟨hσP, hσQ⟩ := Finset.mem_filter.mp hσ
      refine ⟨(configurationEquivPairing d).symm ⟨σ, mem_pairingFinset.mp hσP⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ _).mpr (by simpa using hσQ)⟩
  rw [configProb_def, hmeas, hcard_tot, hcard_filt]

/-- Exact probability bridge: the `configProb` probability of zero erased edge loss equals the
`configPairingMeasure` probability of `IsSimplePairing`. -/
theorem configProb_erasedEdgeLoss_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))] :
    configProb d (fun C ↦ C.erasedEdgeLoss = 0) =
      (configPairingMeasure d).real {σ | IsSimplePairing σ} :=
  configProb_eq_configPairingMeasure_real d (fun C ↦ C.erasedEdgeLoss = 0) IsSimplePairing
    erasedEdgeLoss_eq_zero_iff_isSimplePairing

end SimpleConfigBridge

section RegularExpander

/-- Deterministic edge-boundary lower bound for `d₁`-regular graphs: for any `U : Finset V`,
`(#U : ℝ) * ((d₁ : ℝ) + 1 - (#U : ℝ)) ≤ ((G.edgeBoundarySet (U : Set V)).ncard : ℝ)`. -/
theorem ncard_edgeBoundarySet_ge_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d₁ : ℕ} (hreg : G.IsRegularOfDegree d₁)
    (U : Finset V) :
    (#U : ℝ) * ((d₁ : ℝ) + 1 - (#U : ℝ)) ≤ ((G.edgeBoundarySet (U : Set V)).ncard : ℝ) := by
  classical
  by_cases hU : U = ∅
  · subst hU; simp
  have hU_pos : 1 ≤ #U := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hU)
  rw [ncard_edgeBoundarySet_eq_simpleCutCount]
  have hcut_eq : simpleCutCount G U = ∑ u ∈ U, #(G.neighborFinset u \ U) := by
    rw [simpleCutCount_def]
    have hpart : (U ×ˢ Uᶜ).filter (fun p : V × V ↦ G.Adj p.1 p.2) =
        U.biUnion (fun u ↦ (G.neighborFinset u \ U).image (u, ·)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_sdiff, mem_neighborFinset]
      constructor
      · rintro ⟨⟨hu, hv⟩, hadj⟩; exact ⟨u, hu, v, ⟨hadj, hv⟩, rfl⟩
      · rintro ⟨u', hu', v', ⟨hadj, hv'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨hu', hv'⟩, hadj⟩
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro ⟨_, _⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  have hterm : ∀ u ∈ U, (d₁ : ℝ) + 1 - (#U : ℝ) ≤ (#(G.neighborFinset u \ U) : ℝ) := by
    intro u hu
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u \ U) ∪ U.erase u := by
      intro v hv
      by_cases hvU : v ∈ U
      · exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hv).ne', hvU⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvU⟩)
    have hle : d₁ ≤ #(G.neighborFinset u \ U) + (#U - 1) := by
      calc d₁ = G.degree u := (hreg.degree_eq u).symm
        _ = #(G.neighborFinset u) := (card_neighborFinset_eq_degree G u).symm
        _ ≤ #((G.neighborFinset u \ U) ∪ U.erase u) := Finset.card_le_card hsub
        _ ≤ #(G.neighborFinset u \ U) + #(U.erase u) := Finset.card_union_le _ _
        _ = #(G.neighborFinset u \ U) + (#U - 1) := by rw [Finset.card_erase_of_mem hu]
    have hcast : ((#U - 1 : ℕ) : ℝ) = (#U : ℝ) - 1 := by rw [Nat.cast_sub hU_pos, Nat.cast_one]
    have hleR : (d₁ : ℝ) ≤ (#(G.neighborFinset u \ U) : ℝ) + ((#U : ℝ) - 1) := by
      rw [← hcast]; exact_mod_cast hle
    linarith
  calc (#U : ℝ) * ((d₁ : ℝ) + 1 - (#U : ℝ))
      = ∑ _u ∈ U, ((d₁ : ℝ) + 1 - (#U : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ U, (#(G.neighborFinset u \ U) : ℝ) := Finset.sum_le_sum hterm
    _ = (simpleCutCount G U : ℝ) := by rw [hcut_eq, Nat.cast_sum]

private lemma log_le_six_div_million_mul {d₁ : ℕ} (hd₁ : 4000000 ≤ d₁) :
    Real.log (d₁ : ℝ) ≤ (6 / 1000000 : ℝ) * (d₁ : ℝ) := by
  have hd_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (by omega)
  have hd_ge : (4000000 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have hlog_div := Real.log_le_sub_one_of_pos (div_pos hd_pos (by norm_num : (0 : ℝ) < 1000000))
  rw [Real.log_div hd_pos.ne' (by norm_num)] at hlog_div
  have hlog106 : Real.log (1000000 : ℝ) ≤ 20 := by
    have h2 : Real.log ((2 : ℝ) ^ (20 : ℕ)) = 20 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith [Real.log_le_log (by positivity) (by norm_num : (1000000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ)),
      Real.log_two_lt_d9]
  linarith

private lemma thousand_sq_le_of_le_log {N d₁ : ℕ} (hd₁ : 4000000 ≤ d₁) (hN : 2 * d₁ ≤ N)
    (hlog : (d₁ : ℝ) ≤ 3000 * Real.log (N : ℝ)) : 1000 * d₁ ^ 2 ≤ N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (by omega)
  have hd_ge : (4000000 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have hlog_d := log_le_six_div_million_mul hd₁
  have hlog1000 : Real.log (1000 : ℝ) ≤ 10 := by
    have h2 : Real.log ((2 : ℝ) ^ (10 : ℕ)) = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith [Real.log_le_log (by positivity) (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ)),
      Real.log_two_lt_d9]
  have hlog_lhs : Real.log (1000 * (d₁ : ℝ) ^ 2) ≤ Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) (sq_pos_of_pos hd_pos).ne', Real.log_pow]; push_cast; linarith
  have hexp := Real.exp_le_exp.mpr hlog_lhs
  rw [Real.exp_log (by positivity), Real.exp_log hN_pos] at hexp
  exact_mod_cast hexp

private lemma sum_Icc_exp_neg_lt_one (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, Real.exp (-(k : ℝ)) < 1 := by
  by_cases hab : a ≤ b
  · have hIcc : Finset.Icc a b = (Finset.range (b + 1 - a)).image (· + a) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨k - a, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
    let q : ℝ := Real.exp (-1)
    have hq0 : 0 < q := Real.exp_pos (-1)
    have hq_lt : q ≤ 2 / 5 := by
      dsimp only [q]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2 / 5)]
      linarith [Real.exp_one_gt_d9]
    have hsum : ∑ k ∈ Finset.Icc a b, Real.exp (-(k : ℝ)) =
        q ^ a * ∑ j ∈ Finset.range (b + 1 - a), q ^ j := by
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [q, ← Real.exp_natCast_mul]; rw [← Real.exp_add]; congr 1; push_cast; ring
    have hgeom : ∑ j ∈ Finset.range (b + 1 - a), q ^ j ≤ 5 / 3 := by
      rw [geom_sum_eq (by linarith : q ≠ 1),
        show (q ^ (b + 1 - a) - 1) / (q - 1) = (1 - q ^ (b + 1 - a)) / (1 - q) by
          have : q - 1 ≠ 0 := by linarith
          have : 1 - q ≠ 0 := by linarith
          field_simp; ring,
        div_le_iff₀ (by linarith)]
      linarith [pow_nonneg hq0.le (b + 1 - a)]
    have hqa : q ^ a ≤ 2 / 5 :=
      (pow_le_pow_of_le_one hq0.le (by linarith) ha).trans (by simpa using hq_lt)
    calc ∑ k ∈ Finset.Icc a b, Real.exp (-(k : ℝ))
        = q ^ a * ∑ j ∈ Finset.range (b + 1 - a), q ^ j := hsum
      _ ≤ (2 / 5 : ℝ) * (5 / 3 : ℝ) := mul_le_mul hqa hgeom (by positivity) (by norm_num)
      _ < 1 := by norm_num
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; norm_num

private lemma prefactor_le_exp {N d₁ k : ℕ} (hd₁ : 4000000 ≤ d₁) (hk1 : 1 ≤ k) (hkN : 2 * k ≤ N) :
    3 * Real.sqrt ((k : ℝ) * (d₁ : ℝ)) * (((k : ℝ) * (d₁ : ℝ)) / 3 + 1) ≤
      Real.exp (-(k : ℝ)) * Real.exp ((1 / 2500 : ℝ) * (N : ℝ) * (d₁ : ℝ) *
        binaryEntropy ((k : ℝ) / (N : ℝ))) := by
  let s : ℝ := (k : ℝ) * (d₁ : ℝ)
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hs_ge : (4000000 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (4000000 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
    change (4000000 : ℝ) ≤ (k : ℝ) * (d₁ : ℝ); nlinarith
  have hs3 : 3 * Real.sqrt s * (s / 3 + 1) ≤ 3 * s ^ 2 := by
    have hsq : Real.sqrt s ≤ s := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    nlinarith
  have hse : s ≤ 10000 * Real.exp (s / 10000) := by linarith [Real.add_one_le_exp (s / 10000)]
  have hc : (300000000 : ℝ) ≤ Real.exp (s / 10000) := by
    have h2e : (2 : ℝ) ^ (29 : ℕ) ≤ Real.exp (29 : ℝ) := by
      calc (2 : ℝ) ^ (29 : ℕ) ≤ (Real.exp 1) ^ (29 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 29
        _ = Real.exp 29 := by rw [← Real.exp_natCast_mul]; norm_num
    exact (by norm_num : (300000000 : ℝ) ≤ (2 : ℝ) ^ (29 : ℕ)).trans
      (h2e.trans (Real.exp_le_exp.mpr (by linarith)))
  have hcomb1 : 3 * s ^ 2 ≤ Real.exp ((3 / 10000 : ℝ) * s) := by
    calc 3 * s ^ 2 ≤ 3 * (10000 * Real.exp (s / 10000)) ^ 2 := by gcongr
      _ = 300000000 * (Real.exp (s / 10000) * Real.exp (s / 10000)) := by ring
      _ ≤ Real.exp (s / 10000) * (Real.exp (s / 10000) * Real.exp (s / 10000)) := by gcongr
      _ = Real.exp ((3 / 10000 : ℝ) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hk_le_s : (k : ℝ) ≤ s / 10000 := by
    have : (10000 : ℝ) ≤ d₁ := by exact_mod_cast (by omega : 10000 ≤ d₁)
    change (k : ℝ) ≤ (k : ℝ) * (d₁ : ℝ) / 10000; nlinarith [show (0 : ℝ) ≤ k by positivity]
  have hH_ge : s ≤ (N : ℝ) * (d₁ : ℝ) * binaryEntropy ((k : ℝ) / (N : ℝ)) := by
    have hx12 : (k : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hN_pos two_pos]; exact_mod_cast (by omega : k * 2 ≤ 1 * N)
    have hH := two_mul_log_two_mul_le_binaryEntropy (by positivity) hx12
    have hkn : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
    have hkx : (k : ℝ) / (N : ℝ) ≤ binaryEntropy ((k : ℝ) / (N : ℝ)) :=
      le_trans (by nlinarith [Real.log_two_gt_d9]) hH
    have hmul := mul_le_mul_of_nonneg_left hkx (mul_nonneg hN_pos.le hd₁_pos.le)
    refine le_trans (le_of_eq ?_) hmul; dsimp only [s]; field_simp [hN_pos.ne']
  calc 3 * Real.sqrt s * (s / 3 + 1) ≤ Real.exp ((3 / 10000 : ℝ) * s) := hs3.trans hcomb1
    _ = Real.exp (-(k : ℝ)) * Real.exp ((k : ℝ) + (3 / 10000 : ℝ) * s) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(k : ℝ)) * Real.exp ((1 / 2500 : ℝ) * s) := by gcongr; linarith
    _ ≤ Real.exp (-(k : ℝ)) * Real.exp ((1 / 2500 : ℝ) * (N : ℝ) * (d₁ : ℝ) *
          binaryEntropy ((k : ℝ) / (N : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith [mul_le_mul_of_nonneg_left hH_ge (by norm_num : (0 : ℝ) ≤ 1 / 2500)]

private lemma badLargeCut_fiber_bound {N d₁ k : ℕ} (hd₁ : 4000000 ≤ d₁) (heven : Even d₁)
    (hN : 2 * d₁ ≤ N) (hk_lo : 2 * d₁ / 3 + 1 ≤ k) (hk_hi : k ≤ N / 2) :
    let d : Fin N → ℕ := fun _ ↦ d₁
    ∑ U ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun U ↦ #U = k),
      configProb d (fun C ↦ (cutStubCount C U : ℝ) ≤ (1 / 3 : ℝ) * (stubVolume d U : ℝ)) ≤
      Real.exp (-(k : ℝ)) *
        Real.exp (-((247 / 7500 : ℝ) * (d₁ : ℝ) - 1) * (N : ℝ) *
          binaryEntropy (((2 * d₁ / 3 + 1 : ℕ) : ℝ) / (N : ℝ))) := by
  classical
  intro d; obtain ⟨m₁, hm₁⟩ := heven
  have hd_sum : degreeSequenceSum d = 2 * (N * m₁) := by
    simp only [degreeSequenceSum_def, d, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hm₁]; ring
  have hL_eq : degreeSequenceSum d = N * d₁ := by simp [degreeSequenceSum_def, d]
  have hk1 : 1 ≤ k := by omega
  have hN1 : 1 ≤ N := by omega
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hterm : ∀ U ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun U ↦ #U = k),
      configProb d (fun C ↦ (cutStubCount C U : ℝ) ≤ (1 / 3 : ℝ) * (stubVolume d U : ℝ)) ≤
      3 * Real.sqrt ((k : ℝ) * (d₁ : ℝ)) * (((k : ℝ) * (d₁ : ℝ)) / 3 + 1) *
        Real.exp (-(1 / 30 : ℝ) * (N : ℝ) * (d₁ : ℝ) * binaryEntropy ((k : ℝ) / (N : ℝ))) := by
    intro U hU
    have hcard : #U = k := (Finset.mem_filter.mp hU).2
    have hvol : stubVolume d U = k * d₁ := by simp [stubVolume_def, d, hcard]
    have hs1 : 1 ≤ stubVolume d U := by rw [hvol]; exact Nat.mul_pos hk1 (by omega)
    have hs2 : 2 * stubVolume d U ≤ degreeSequenceSum d := by
      rw [hvol, hL_eq]; calc 2 * (k * d₁) = (2 * k) * d₁ := by ring
        _ ≤ N * d₁ := Nat.mul_le_mul_right d₁ (by omega)
    refine (configProb_cutStubCount_le_one_third_le hd_sum U hs1 hs2).trans_eq ?_
    rw [hvol, hL_eq]
    have hdiv : ((k * d₁ : ℕ) : ℝ) / ((N * d₁ : ℕ) : ℝ) = (k : ℝ) / (N : ℝ) := by
      push_cast; field_simp [hd₁_pos.ne']
    rw [hdiv]; simp_rw [Nat.cast_mul]; simp only [mul_assoc]
  have hfilt_card : #((Finset.univ : Finset (Finset (Fin N))).filter (fun U ↦ #U = k)) ≤
      N.choose k := by
    rw [show (Finset.univ : Finset (Finset (Fin N))).filter (fun U ↦ #U = k) =
      (Finset.univ : Finset (Fin N)).powersetCard k by ext U; simp [Finset.mem_powersetCard],
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose := choose_le_exp_binaryEntropy hN1 (by omega : k ≤ N)
  have hpref := prefactor_le_exp hd₁ hk1 (by omega : 2 * k ≤ N)
  have hH_mono : binaryEntropy (((2 * d₁ / 3 + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
      binaryEntropy ((k : ℝ) / (N : ℝ)) :=
    binaryEntropy_mono_on
      ⟨by positivity, by rw [div_le_div_iff₀ hN_pos two_pos]; exact_mod_cast (by omega :
        (2 * d₁ / 3 + 1) * 2 ≤ 1 * N)⟩
      ⟨by positivity, by rw [div_le_div_iff₀ hN_pos two_pos]; exact_mod_cast (by omega :
        k * 2 ≤ 1 * N)⟩
      (div_le_div_of_nonneg_right (by exact_mod_cast hk_lo) hN_pos.le)
  have hcoef_nn : 0 ≤ (247 / 7500 : ℝ) * (d₁ : ℝ) - 1 := by
    have hge : (4000000 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
    linarith
  calc ∑ U ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun U ↦ #U = k),
        configProb d (fun C ↦ (cutStubCount C U : ℝ) ≤ (1 / 3 : ℝ) * (stubVolume d U : ℝ))
      ≤ ∑ _U ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun U ↦ #U = k),
          (3 * Real.sqrt ((k : ℝ) * (d₁ : ℝ)) * (((k : ℝ) * (d₁ : ℝ)) / 3 + 1) *
            Real.exp (-(1 / 30 : ℝ) * (N : ℝ) * (d₁ : ℝ) * binaryEntropy ((k : ℝ) / (N : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ ≤ (N.choose k : ℝ) * (3 * Real.sqrt ((k : ℝ) * (d₁ : ℝ)) * (((k : ℝ) * (d₁ : ℝ)) / 3 + 1) *
          Real.exp (-(1 / 30 : ℝ) * (N : ℝ) * (d₁ : ℝ) * binaryEntropy ((k : ℝ) / (N : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfilt_card) (by positivity)
    _ ≤ Real.exp ((N : ℝ) * binaryEntropy ((k : ℝ) / (N : ℝ))) *
          ((Real.exp (-(k : ℝ)) * Real.exp ((1 / 2500 : ℝ) * (N : ℝ) * (d₁ : ℝ) *
            binaryEntropy ((k : ℝ) / (N : ℝ)))) *
            Real.exp (-(1 / 30 : ℝ) * (N : ℝ) * (d₁ : ℝ) *
              binaryEntropy ((k : ℝ) / (N : ℝ)))) := by gcongr
    _ = Real.exp (-(k : ℝ)) * Real.exp (-((247 / 7500 : ℝ) * (d₁ : ℝ) - 1) * (N : ℝ) *
          binaryEntropy ((k : ℝ) / (N : ℝ))) := by
        rw [mul_assoc (Real.exp (-(k : ℝ))), mul_left_comm (Real.exp ((N : ℝ) * _)),
          ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-(k : ℝ)) * Real.exp (-((247 / 7500 : ℝ) * (d₁ : ℝ) - 1) * (N : ℝ) *
          binaryEntropy (((2 * d₁ / 3 + 1 : ℕ) : ℝ) / (N : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith [mul_le_mul_of_nonneg_left hH_mono (mul_nonneg hcoef_nn hN_pos.le)]

private lemma bad_exponent_le_neg_twenty_sq {N d₁ : ℕ} (hd₁ : 4000000 ≤ d₁) (hN : 2 * d₁ ≤ N)
    (hlog : (d₁ : ℝ) ≤ 3000 * Real.log (N : ℝ)) :
    Real.exp (-((247 / 7500 : ℝ) * (d₁ : ℝ) - 1) * (N : ℝ) *
        binaryEntropy (((2 * d₁ / 3 + 1 : ℕ) : ℝ) / (N : ℝ))) ≤
      Real.exp (-20 * (d₁ : ℝ) ^ 2) := by
  let k₀ : ℕ := 2 * d₁ / 3 + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd_ge : (4000000 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have hlog_d := log_le_six_div_million_mul hd₁
  have hk0_le_d : (k₀ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast (by omega : k₀ ≤ d₁)
  have hk0_ge : (2 / 3 : ℝ) * (d₁ : ℝ) ≤ (k₀ : ℝ) := by
    have : 2 * d₁ ≤ 3 * k₀ := by omega
    linarith [show (2 : ℝ) * (d₁ : ℝ) ≤ 3 * (k₀ : ℝ) by exact_mod_cast this]
  have hk0_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
  have hk0_le_N : (k₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k₀ ≤ N)
  have hH_lb := neg_mul_log_le_binaryEntropy
    (div_nonneg hk0_pos.le hN_pos.le) ((div_le_one hN_pos).mpr hk0_le_N)
  have hlog_div : (327 / 1000000 : ℝ) * (d₁ : ℝ) ≤ -Real.log ((k₀ : ℝ) / (N : ℝ)) := by
    rw [Real.log_div hk0_pos.ne' hN_pos.ne']; linarith [Real.log_le_log hk0_pos hk0_le_d]
  have hNH : (2 / 3 : ℝ) * (327 / 1000000 : ℝ) * (d₁ : ℝ) ^ 2 ≤
      (N : ℝ) * binaryEntropy ((k₀ : ℝ) / (N : ℝ)) := by
    have h1 : (k₀ : ℝ) * (-Real.log ((k₀ : ℝ) / (N : ℝ))) ≤
        (N : ℝ) * binaryEntropy ((k₀ : ℝ) / (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hH_lb hN_pos.le
      refine le_trans (le_of_eq ?_) this; field_simp [hN_pos.ne']
    calc (2 / 3 : ℝ) * (327 / 1000000 : ℝ) * (d₁ : ℝ) ^ 2
        = ((2 / 3 : ℝ) * (d₁ : ℝ)) * ((327 / 1000000 : ℝ) * (d₁ : ℝ)) := by ring
      _ ≤ (k₀ : ℝ) * (-Real.log ((k₀ : ℝ) / (N : ℝ))) :=
          mul_le_mul hk0_ge hlog_div (by positivity) (by positivity)
      _ ≤ (N : ℝ) * binaryEntropy ((k₀ : ℝ) / (N : ℝ)) := h1
  have hcoef_ge : (20 : ℝ) * (d₁ : ℝ) ^ 2 ≤
      ((247 / 7500 : ℝ) * (d₁ : ℝ) - 1) * ((2 / 3 : ℝ) * (327 / 1000000 : ℝ) * (d₁ : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (d₁ : ℝ)]
  have hcoef_pos : 0 ≤ (247 / 7500 : ℝ) * (d₁ : ℝ) - 1 := by linarith
  rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left hNH hcoef_pos]

/-- Explicit-threshold existence of $d_1$-regular $d_1 / 3$-edge-expanders on $\mathrm{Fin}\,N$ for
$4000000 \le d_1 \le 3000 \log N$ with `Even d₁` and `2 * d₁ ≤ N`. -/
theorem exists_regular_edgeExpander_of_four_million_le {N d₁ : ℕ}
    (hd₁ : 4000000 ≤ d₁) (heven : Even d₁) (hN : 2 * d₁ ≤ N)
    (hlog : (d₁ : ℝ) ≤ 3000 * Real.log (N : ℝ)) :
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree d₁ ∧
      ∀ U : Finset (Fin N), #U ≤ N / 2 →
        (d₁ : ℝ) / 3 * (#U : ℝ) ≤ ((G.edgeBoundarySet (U : Set (Fin N))).ncard : ℝ) := by
  classical
  let d : Fin N → ℕ := fun _ ↦ d₁; let k₀ : ℕ := 2 * d₁ / 3 + 1
  have hN1 : 1 ≤ N := by omega
  have h1000_d : 1000 * d₁ ^ 2 ≤ N := thousand_sq_le_of_le_log hd₁ hN hlog
  have hsum_d : ∑ v : Fin N, d v = N * d₁ := by simp [d]
  have hsup_d : Finset.univ.sup d = d₁ := Finset.sup_const ⟨⟨0, hN1⟩, Finset.mem_univ _⟩ d₁
  have heven_d : Even (∑ v : Fin N, d v) := by rw [hsum_d]; exact heven.mul_left N
  have h1000_d3 : 1000 * (Finset.univ.sup d) ^ 3 ≤ ∑ v : Fin N, d v := by
    rw [hsup_d, hsum_d]; calc 1000 * d₁ ^ 3 = (1000 * d₁ ^ 2) * d₁ := by ring
      _ ≤ N * d₁ := Nat.mul_le_mul_right d₁ h1000_d
  let _ : MeasurableSpace (Equiv.Perm (HalfEdge d)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (HalfEdge d)) := ⟨fun _ ↦ trivial⟩
  -- Step 1: Lower-bound the simplicity probability via McKay–Wormald (`1000 * Δ^3 ≤ L`).
  have hsimple_low : Real.exp (-20 * (d₁ : ℝ) ^ 2) ≤
      configProb d (fun C ↦ C.erasedEdgeLoss = 0) := by
    have hbr := configProb_erasedEdgeLoss_eq_zero d
    have hlow := configPairingMeasure_real_isSimplePairing_exp_lower d heven_d h1000_d3
    rw [hsup_d] at hlow; linarith
  -- Step 2: Union-bound the bad large-cut event `Bad` over subset sizes `k₀ ≤ k ≤ N / 2`.
  let Bad : Configuration d → Prop :=
    fun C ↦ ∃ U : Finset (Fin N), k₀ ≤ #U ∧ #U ≤ N / 2 ∧
      (cutStubCount C U : ℝ) < (d₁ : ℝ) / 3 * (#U : ℝ)
  have hbad_lt : configProb d Bad < Real.exp (-20 * (d₁ : ℝ) ^ 2) := by
    let badSets := (Finset.univ : Finset (Finset (Fin N))).filter (fun U ↦ k₀ ≤ #U ∧ #U ≤ N / 2)
    have hunion : configProb d Bad ≤ ∑ U ∈ badSets, configProb d
        (fun C ↦ (cutStubCount C U : ℝ) ≤ (1 / 3 : ℝ) * (stubVolume d U : ℝ)) := by
      refine (configProb_mono
        (Q := fun C ↦ ∃ U ∈ badSets,
          (cutStubCount C U : ℝ) ≤ (1 / 3 : ℝ) * (stubVolume d U : ℝ)) fun C hC ↦ ?_).trans
        (configProb_biUnion_le badSets d _)
      obtain ⟨U, hk_lo, hk_hi, hcut⟩ := hC
      refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lo, hk_hi⟩, ?_⟩
      have hvol : (stubVolume d U : ℝ) = (#U : ℝ) * (d₁ : ℝ) := by simp [stubVolume_def, d]
      linarith
    have hpart : ∀ U ∈ badSets, #U ∈ Finset.Icc k₀ (N / 2) := fun U hU ↦
      Finset.mem_Icc.mpr (Finset.mem_filter.mp hU).2
    have hfib : ∑ U ∈ badSets,
        configProb d (fun C ↦ (cutStubCount C U : ℝ) ≤ (1 / 3 : ℝ) * (stubVolume d U : ℝ)) ≤
        (∑ k ∈ Finset.Icc k₀ (N / 2), Real.exp (-(k : ℝ))) *
          Real.exp (-((247 / 7500 : ℝ) * (d₁ : ℝ) - 1) * (N : ℝ) *
            binaryEntropy ((k₀ : ℝ) / (N : ℝ))) := by
      rw [← Finset.sum_fiberwise_of_maps_to hpart, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
      have hcongr : badSets.filter (fun U ↦ #U = k) =
          (Finset.univ : Finset (Finset (Fin N))).filter (fun U ↦ #U = k) := by
        ext U; simp only [badSets, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hcongr]; exact badLargeCut_fiber_bound hd₁ heven hN hk_lo hk_hi
    calc configProb d Bad
        ≤ (∑ k ∈ Finset.Icc k₀ (N / 2), Real.exp (-(k : ℝ))) *
            Real.exp (-((247 / 7500 : ℝ) * (d₁ : ℝ) - 1) * (N : ℝ) *
              binaryEntropy ((k₀ : ℝ) / (N : ℝ))) := hunion.trans hfib
      _ < 1 * Real.exp (-((247 / 7500 : ℝ) * (d₁ : ℝ) - 1) * (N : ℝ) *
            binaryEntropy ((k₀ : ℝ) / (N : ℝ))) :=
          mul_lt_mul_of_pos_right (sum_Icc_exp_neg_lt_one k₀ (N / 2) (by omega)) (Real.exp_pos _)
      _ ≤ Real.exp (-20 * (d₁ : ℝ) ^ 2) := by
          simpa only [one_mul, k₀] using bad_exponent_le_neg_twenty_sq hd₁ hN hlog
  -- Step 3: Extract a simple configuration avoiding `Bad`, and handle small/large cuts.
  have hexists : ∃ C : Configuration d, C.erasedEdgeLoss = 0 ∧ ¬ Bad C := by
    by_contra hno; push Not at hno; linarith [configProb_mono hno, hbad_lt, hsimple_low]
  obtain ⟨C, hloss, hnotBad⟩ := hexists
  refine ⟨C.toSimpleGraph, inferInstance,
    fun v ↦ (erasedEdgeLoss_eq_zero_iff_degree C).mp hloss v, fun U hU ↦ ?_⟩
  by_cases hsmall : 3 * #U ≤ 2 * d₁
  · by_cases hU0 : #U = 0
    · simp [hU0]
    · have hU_pos : (0 : ℝ) < #U := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU0)
      have hdet := ncard_edgeBoundarySet_ge_of_isRegularOfDegree
        (fun v ↦ (erasedEdgeLoss_eq_zero_iff_degree C).mp hloss v) U
      have h3 : (d₁ : ℝ) / 3 ≤ (d₁ : ℝ) + 1 - (#U : ℝ) := by
        linarith [show (3 : ℝ) * (#U : ℝ) ≤ 2 * (d₁ : ℝ) by exact_mod_cast hsmall]
      exact (mul_le_mul_of_nonneg_right h3 hU_pos.le).trans_eq (by ring) |>.trans hdet
  · have hnot := hnotBad; dsimp only [Bad] at hnot; push Not at hnot
    have hcut := hnot U (by omega : k₀ ≤ #U) hU
    have hcut_eq : (C.toSimpleGraph.edgeBoundarySet (U : Set (Fin N))).ncard =
        cutStubCount C U := by
      rw [ncard_edgeBoundarySet_eq_simpleCutCount]
      have h1 := simpleCutCount_toSimpleGraph_le_cutStubCount C U
      have h2 := cutStubCount_le_simpleCutCount_add_erasedEdgeLoss C U
      omega
    rwa [hcut_eq]

/-- Existence of a $d_1$-regular $d_1 / 3$-edge-expander on $\mathrm{Fin}\,N$ whenever
$d_0 \le d_1$, $\mathrm{Even}\,d_1$, $2 d_1 \le N$, and $d_1 \le 3000 \log N$. -/
theorem exists_regular_edgeExpander_of_le_log :
    ∃ d₀ : ℕ, ∀ N d₁ : ℕ, d₀ ≤ d₁ → Even d₁ → 2 * d₁ ≤ N →
      (d₁ : ℝ) ≤ 3000 * Real.log (N : ℝ) →
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree d₁ ∧
        ∀ U : Finset (Fin N), #U ≤ N / 2 →
          (d₁ : ℝ) / 3 * (#U : ℝ) ≤ ((G.edgeBoundarySet (U : Set (Fin N))).ncard : ℝ) :=
  ⟨4000000, fun _ _ ↦ exists_regular_edgeExpander_of_four_million_le⟩

end RegularExpander

section ExpanderExamples

/-- Exact edge-boundary cardinality of the complete graph `⊤ : SimpleGraph V`:
`((⊤ : SimpleGraph V).edgeBoundarySet (U : Set V)).ncard = #U * (Fintype.card V - #U)`. -/
theorem ncard_edgeBoundarySet_top {V : Type*} [Fintype V] (U : Finset V) :
    ((⊤ : SimpleGraph V).edgeBoundarySet (U : Set V)).ncard = #U * (Fintype.card V - #U) := by
  classical
  rw [ncard_edgeBoundarySet_eq_simpleCutCount, simpleCutCount_def]
  have hfilt : (U ×ˢ Uᶜ).filter (fun p : V × V ↦ (⊤ : SimpleGraph V).Adj p.1 p.2) = U ×ˢ Uᶜ := by
    rw [Finset.filter_eq_self]
    intro ⟨u, v⟩ huv; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    exact fun heq ↦ Finset.mem_compl.mp hv (heq ▸ hu)
  rw [hfilt, Finset.card_product, Finset.card_compl]

/-- Concrete `[Nontrivial]` example: $K_4 = \top$ on `Fin 4` is $3$-regular and satisfies
`((⊤ : SimpleGraph (Fin 4)).edgeBoundarySet (U : Set (Fin 4))).ncard ≥ (3 / 3) * #U` for all
`U` with `#U ≤ 4 / 2`, whereas `K₂ ⊔ K₂` on `Fin 4` is $1$-regular and fails expansion. -/
theorem exists_nontrivial_complete_four_edgeExpander :
    Nontrivial (Fin 4) ∧
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
    (∀ U : Finset (Fin 4), #U ≤ 4 / 2 →
      (3 : ℝ) / 3 * (#U : ℝ) ≤
        (((⊤ : SimpleGraph (Fin 4)).edgeBoundarySet (U : Set (Fin 4))).ncard : ℝ)) ∧
    ∃ (H : SimpleGraph (Fin 4)) (_ : DecidableRel H.Adj), H.IsRegularOfDegree 1 ∧
      ∃ U : Finset (Fin 4), #U ≤ 4 / 2 ∧
        ((H.edgeBoundarySet (U : Set (Fin 4))).ncard : ℝ) < (1 : ℝ) / 3 * (#U : ℝ) := by
  refine ⟨inferInstance, IsRegularOfDegree.top, fun U hU ↦ ?_, ?_⟩
  · rw [ncard_edgeBoundarySet_top, Fintype.card_fin]
    have hnat : #U ≤ #U * (4 - #U) := by
      rcases Nat.eq_zero_or_pos #U with h0 | hpos
      · simp [h0]
      · exact Nat.le_mul_of_pos_right #U (by omega)
    have hreal : (#U : ℝ) ≤ ((#U * (4 - #U) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  · let H : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ i ≠ j ∧ i.val / 2 = j.val / 2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let _ : DecidableRel H.Adj :=
      fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ i.val / 2 = j.val / 2))
    refine ⟨H, inferInstance, fun v ↦ by fin_cases v <;> decide, {0, 1}, by decide, ?_⟩
    rw [ncard_edgeBoundarySet_eq_simpleCutCount]
    have h0 : simpleCutCount H {0, 1} = 0 := by decide
    rw [h0]; norm_num

end ExpanderExamples

end PaperLib.SimpleGraph
