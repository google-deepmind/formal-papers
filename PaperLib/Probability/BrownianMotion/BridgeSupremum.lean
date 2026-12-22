module

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.TwoBarrierReflection
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.BrownianMotion.EuclideanStayBall
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Kolmogorov–Smirnov Supremum Distribution of the Brownian Bridge

This module establishes Kolmogorov's alternating theta-series law
`∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2)` (`0 < x`) for the uniform norm
`‖γ‖` under the canonical Brownian bridge measure `stdBrownianBridgeMeasure` on
`C(unitInterval, ℝ)` and for `sup_{t ∈ [0, 1]} |brownianBridge 1 W t|` of any continuous real
Brownian motion `W`:

1. **Kolmogorov–Smirnov cumulative distribution function
   (`ProbabilityTheory.kolmogorovSmirnovCdf`)**:
   absolute summability on `(0, ∞)`, positive-index folding
   `1 + 2 * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)`,
   alternating partial-sum brackets `1 - 2 e^{-2 x^2} < K(x) ≤ 1 - 2 (e^{-2 x^2} - e^{-8 x^2}) < 1`,
   continuity on `(0, ∞)` via the Weierstrass M-test, and limits as `x → ±∞`.
2. **Canonical path-space Brownian bridge measure (`ProbabilityTheory.bridgeProjCLM`,
   `ProbabilityTheory.stdBrownianBridgeMeasure`)**: continuous linear secant projection
   `(bridgeProjCLM γ) t = γ t - t * γ 1` with `‖bridgeProjCLM γ - γ‖ = |γ 1|`, stochastic
   independence of `bridgeProjCLM` and `γ ↦ γ 1` under `stdWienerMeasure`, Gaussian process
   structure with mean `0`, covariance `min s t - s * t`, and marginals
   `gaussianReal 0 ⟨t * (1 - t), _⟩`, and distributional equivalence between
   `sup_{t ∈ [0, 1]} |brownianBridge 1 W t ω|` under any `IsBrownianReal W P` and `‖·‖` under
   `stdBrownianBridgeMeasure`.
3. **Kolmogorov–Smirnov supremum law, global regularity, and weak-convergence transfers**:
   dividing the exact Wiener two-barrier formula (`stdWienerMeasure_norm_le_and_abs_eval_one_le`)
   by `P(|γ 1| ≤ ε)` as `ε ↓ 0` yields
   `stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf` for all `x : ℝ`, its transfer to any
   `IsBrownianReal W P`, global continuity and monotonicity of `kolmogorovSmirnovCdf`, strict
   positivity `0 < kolmogorovSmirnovCdf x` for `0 < x`, atomlessness of
   `stdBrownianBridgeMeasure.map norm`, Portmanteau / `TendstoInDistribution` transfers, and
   `[Nontrivial]` witnesses including separation from unpinned Wiener measure at radius `3`.

## Main declarations

* `ProbabilityTheory.kolmogorovSmirnovCdf`, `ProbabilityTheory.kolmogorovSmirnovCdf_def`,
  `ProbabilityTheory.kolmogorovSmirnovCdf_of_pos`,
  `ProbabilityTheory.kolmogorovSmirnovCdf_of_nonpos`,
  `ProbabilityTheory.summable_kolmogorovSmirnovTerm`,
  `ProbabilityTheory.kolmogorovSmirnovCdf_eq_one_add_two_tsum`,
  `ProbabilityTheory.kolmogorovSmirnovCdf_gt_one_sub_two_exp`,
  `ProbabilityTheory.kolmogorovSmirnovCdf_le_one_sub_two_sub_exp`,
  `ProbabilityTheory.kolmogorovSmirnovCdf_lt_one_of_pos`,
  `ProbabilityTheory.continuousOn_kolmogorovSmirnovCdf_Ioi`.
* `ProbabilityTheory.bridgeProjCLM`, `ProbabilityTheory.norm_bridgeProjCLM_sub_self`,
  `ProbabilityTheory.stdBrownianBridgeMeasure`,
  `ProbabilityTheory.indepFun_bridgeProjCLM_eval_one`,
  `ProbabilityTheory.hasLaw_eval_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.integral_eval_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.covariance_eval_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.isGaussianProcess_eval_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.IsBrownianReal.hasLaw_sSup_abs_brownianBridge`,
  `ProbabilityTheory.IsBrownianReal.identDistrib_sSup_abs_brownianBridge_norm`.
* `ProbabilityTheory.stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf`,
  `ProbabilityTheory.stdBrownianBridgeMeasure_norm_le_eq_tsum`,
  `ProbabilityTheory.IsBrownianReal.measureReal_sSup_abs_brownianBridge_le`,
  `ProbabilityTheory.IsBrownianReal.measureReal_iSup_abs_brownianBridge_le`,
  `ProbabilityTheory.IsBrownianReal.measureReal_sSup_abs_brownianBridge_le_eq_tsum`,
  `ProbabilityTheory.IsBrownianReal.measureReal_iSup_abs_brownianBridge_le_eq_tsum`.
* `ProbabilityTheory.continuous_kolmogorovSmirnovCdf`,
  `ProbabilityTheory.monotone_kolmogorovSmirnovCdf`,
  `ProbabilityTheory.tendsto_kolmogorovSmirnovCdf_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_kolmogorovSmirnovCdf_atTop`,
  `ProbabilityTheory.kolmogorovSmirnovCdf_pos_of_pos`,
  `ProbabilityTheory.nullSingletonClass_map_norm_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.tendsto_measureReal_Iic_of_tendsto_map_norm_stdBrownianBridge`,
  `ProbabilityTheory.tendsto_measureReal_le_of_tendstoInDistribution_bridge_norm`,
  `ProbabilityTheory.tendsto_measureReal_norm_le_of_tendsto_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.tendsto_measureReal_norm_le_of_tendstoInDistribution_bridge`,
  `ProbabilityTheory.exists_stdBrownianBridgeMeasure_supremum_witness`,
  `ProbabilityTheory.stdWienerMeasure_norm_le_lt_kolmogorovSmirnovCdf_three`.

## References

* Youri Davydov, Arkady Tempelman, *Randomized limit theorems for stationary ergodic random
  processes and fields*, arXiv:2201.08981 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Kolmogorov–Smirnov CDF and Alternating Gaussian Series Regularity -/

section KolmogorovSmirnovSeries

/-- **Kolmogorov–Smirnov cumulative distribution function**:
`∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2)` for `0 < x`, and `0` for `x ≤ 0`. -/
noncomputable def kolmogorovSmirnovCdf (x : ℝ) : ℝ :=
  if 0 < x then ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2) else 0

/-- Definitional unfolding of `kolmogorovSmirnovCdf`. -/
theorem kolmogorovSmirnovCdf_def (x : ℝ) :
    kolmogorovSmirnovCdf x =
      if 0 < x then ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2) else 0 := by
  rfl

/-- For `0 < x`, `kolmogorovSmirnovCdf x` equals the doubly infinite alternating Gaussian series. -/
theorem kolmogorovSmirnovCdf_of_pos {x : ℝ} (hx : 0 < x) :
    kolmogorovSmirnovCdf x = ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2) := by
  rw [kolmogorovSmirnovCdf_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- For `x ≤ 0`, `kolmogorovSmirnovCdf x` vanishes. -/
@[simp, grind =]
theorem kolmogorovSmirnovCdf_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    kolmogorovSmirnovCdf x = 0 := by
  rw [kolmogorovSmirnovCdf_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- At `x = 0`, `kolmogorovSmirnovCdf 0 = 0`. -/
theorem kolmogorovSmirnovCdf_zero : kolmogorovSmirnovCdf 0 = 0 :=
  kolmogorovSmirnovCdf_of_nonpos le_rfl

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_eq_pow_natAbs (k : ℤ) : (-1 : ℝ) ^ k = (-1 : ℝ) ^ k.natAbs := by
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    exact zpow_natCast (-1 : ℝ) k.natAbs
  · conv_lhs => rw [h]
    rw [neg_one_zpow_neg, zpow_natCast]

private lemma norm_neg_one_zpow (k : ℤ) : ‖(-1 : ℝ) ^ k‖ = 1 := by
  rw [Real.norm_eq_abs, neg_one_zpow_eq_pow_natAbs, abs_pow, abs_neg, abs_one, one_pow]

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hr₀ : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one hr₀ hr₁
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hgeom
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
      · norm_num
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        nlinarith
    nlinarith
  refine Summable.of_nat_of_neg_add_one hnat ?_
  refine ((summable_nat_add_iff 1).mpr hnat).congr fun n ↦ ?_
  congr 2; push_cast; ring

/-- For every `0 < x`, the Kolmogorov–Smirnov alternating Gaussian series is summable on `ℤ`. -/
theorem summable_kolmogorovSmirnovTerm {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℤ ↦ (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2)) := by
  refine (summable_exp_neg_mul_int_sq (c := 2 * x ^ 2) (by positivity)).of_norm_bounded fun k ↦ ?_
  rw [norm_mul, norm_neg_one_zpow, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_of_eq (by ring_nf)

/-- Positive-index folding of `kolmogorovSmirnovCdf x` for `0 < x`:
`kolmogorovSmirnovCdf x = 1 + 2 * ∑' k : ℕ, (-1) ^ (k + 1) * exp (-2 * (k + 1) ^ 2 * x ^ 2)`. -/
theorem kolmogorovSmirnovCdf_eq_one_add_two_tsum {x : ℝ} (hx : 0 < x) :
    kolmogorovSmirnovCdf x =
      1 + 2 * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) := by
  let f : ℤ → ℝ := fun k ↦ (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2)
  have hf : Summable f := summable_kolmogorovSmirnovTerm hx
  have hf_nat : Summable (fun n : ℕ ↦ f n) := hf.comp_injective Nat.cast_injective
  have hf_neg : Summable (fun n : ℕ ↦ f (-(n + 1))) :=
    hf.comp_injective fun a b h ↦ by omega
  rw [kolmogorovSmirnovCdf_of_pos hx, tsum_of_nat_of_neg_add_one hf_nat hf_neg,
    hf_nat.tsum_eq_zero_add]
  have hf0 : f ((0 : ℕ) : ℤ) = 1 := by simp [f]
  have hsymm : (fun n : ℕ ↦ f (-(n + 1))) = fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) := by
    ext n
    simp only [f]
    have h1 : (-1 : ℝ) ^ (-(n + 1 : ℤ)) = (-1 : ℝ) ^ ((n + 1 : ℕ) : ℤ) := by
      rw [neg_one_zpow_neg]; push_cast; rfl
    rw [h1]
    congr 2; push_cast; ring
  have hpos : (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) =
      fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) := by
    ext k; simp only [f, zpow_natCast]; push_cast; rfl
  rw [hf0, hsymm, hpos]
  ring

private lemma summable_ks_pos_nat {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) := by
  have hinj : Function.Injective (fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) :=
    fun _ _ h ↦ Nat.succ_injective (Nat.cast_injective h)
  have hf := (summable_kolmogorovSmirnovTerm hx).comp_injective hinj
  refine hf.congr fun k ↦ ?_
  simp only [Function.comp_apply, zpow_natCast]
  push_cast; rfl

private lemma tsum_pair_nat {h : ℕ → ℝ} (hh : Summable h) :
    Summable (fun j : ℕ ↦ h (2 * j) + h (2 * j + 1)) ∧
      (∑' k : ℕ, h k) = ∑' j : ℕ, (h (2 * j) + h (2 * j + 1)) := by
  have he : Summable (fun j : ℕ ↦ h (2 * j)) :=
    hh.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have ho : Summable (fun j : ℕ ↦ h (2 * j + 1)) :=
    hh.comp_injective (fun a b hab ↦ by omega)
  have hpair_hs := he.hasSum.add ho.hasSum
  have hall_hs := he.hasSum.even_add_odd ho.hasSum
  exact ⟨hpair_hs.summable, hall_hs.tsum_eq.trans hpair_hs.tsum_eq.symm⟩

/-- Alternating lower bracket: for every `0 < x`,
`1 - 2 * Real.exp (-2 * x ^ 2) < kolmogorovSmirnovCdf x`. -/
theorem kolmogorovSmirnovCdf_gt_one_sub_two_exp {x : ℝ} (hx : 0 < x) :
    1 - 2 * Real.exp (-2 * x ^ 2) < kolmogorovSmirnovCdf x := by
  let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
  have hg : Summable g := summable_ks_pos_nat hx
  rw [kolmogorovSmirnovCdf_eq_one_add_two_tsum hx, hg.tsum_eq_zero_add]
  have hg_shift : Summable (fun k : ℕ ↦ g (k + 1)) := (summable_nat_add_iff 1).mpr hg
  obtain ⟨hsum_pair, htsum_eq⟩ := tsum_pair_nat hg_shift
  have hg0 : g 0 = -Real.exp (-2 * x ^ 2) := by simp [g]
  have hpair_pos : ∀ j : ℕ, 0 < g (2 * j + 1) + g (2 * j + 1 + 1) := fun j ↦ by
    have hev : (-1 : ℝ) ^ (2 * j + 2) = 1 := Even.neg_one_pow ⟨j + 1, by ring⟩
    have hodd : (-1 : ℝ) ^ (2 * j + 3) = -1 := Odd.neg_one_pow ⟨j + 1, by ring⟩
    simp only [g, show 2 * j + 1 + 1 = 2 * j + 2 by ring,
      show 2 * j + 2 + 1 = 2 * j + 3 by ring, hev, hodd, one_mul, neg_one_mul]
    push_cast
    have hlt : -2 * (2 * (j : ℝ) + 2 + 1) ^ 2 * x ^ 2 <
        -2 * (2 * (j : ℝ) + 1 + 1) ^ 2 * x ^ 2 := by
      have hsq : (2 * (j : ℝ) + 1 + 1) ^ 2 < (2 * (j : ℝ) + 2 + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
      nlinarith [sq_pos_of_pos hx]
    linarith [Real.exp_lt_exp.mpr hlt]
  have htsum_pos : 0 < ∑' k : ℕ, g (k + 1) := by
    rw [htsum_eq, hsum_pair.tsum_eq_zero_add]
    have h0 := hpair_pos 0
    have htail : 0 ≤ ∑' j : ℕ, (g (2 * (j + 1) + 1) + g (2 * (j + 1) + 1 + 1)) :=
      tsum_nonneg fun j ↦ (hpair_pos (j + 1)).le
    linarith
  rw [hg0]
  linarith

/-- Alternating upper bracket: for every `0 < x`,
`kolmogorovSmirnovCdf x ≤ 1 - 2 * (Real.exp (-2 * x ^ 2) - Real.exp (-8 * x ^ 2))`. -/
theorem kolmogorovSmirnovCdf_le_one_sub_two_sub_exp {x : ℝ} (hx : 0 < x) :
    kolmogorovSmirnovCdf x ≤
      1 - 2 * (Real.exp (-2 * x ^ 2) - Real.exp (-8 * x ^ 2)) := by
  let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
  have hg : Summable g := summable_ks_pos_nat hx
  obtain ⟨hsum_pair, htsum_eq⟩ := tsum_pair_nat hg
  have hpair_neg : ∀ j : ℕ, g (2 * j) + g (2 * j + 1) < 0 := fun j ↦ by
    have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
    have hev : (-1 : ℝ) ^ (2 * j + 2) = 1 := Even.neg_one_pow ⟨j + 1, by ring⟩
    simp only [g, show 2 * j + 1 + 1 = 2 * j + 2 by ring, hodd, hev, neg_one_mul, one_mul]
    push_cast
    have hlt : -2 * (2 * (j : ℝ) + 1 + 1) ^ 2 * x ^ 2 < -2 * (2 * (j : ℝ) + 1) ^ 2 * x ^ 2 := by
      have hsq : (2 * (j : ℝ) + 1) ^ 2 < (2 * (j : ℝ) + 1 + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
      nlinarith [sq_pos_of_pos hx]
    linarith [Real.exp_lt_exp.mpr hlt]
  rw [kolmogorovSmirnovCdf_eq_one_add_two_tsum hx]
  change 1 + 2 * (∑' k : ℕ, g k) ≤ _
  rw [htsum_eq, hsum_pair.tsum_eq_zero_add]
  have hg01 : g 0 + g 1 = -(Real.exp (-2 * x ^ 2) - Real.exp (-8 * x ^ 2)) := by
    simp only [g]; norm_num; ring_nf
  have htail : ∑' j : ℕ, (g (2 * (j + 1)) + g (2 * (j + 1) + 1)) ≤ 0 :=
    tsum_nonpos fun j ↦ (hpair_neg (j + 1)).le
  linarith

/-- For every `0 < x`, `kolmogorovSmirnovCdf x < 1`. -/
theorem kolmogorovSmirnovCdf_lt_one_of_pos {x : ℝ} (hx : 0 < x) :
    kolmogorovSmirnovCdf x < 1 := by
  have hlt : -8 * x ^ 2 < -2 * x ^ 2 := by nlinarith [sq_pos_of_pos hx]
  linarith [kolmogorovSmirnovCdf_le_one_sub_two_sub_exp hx, Real.exp_lt_exp.mpr hlt]

/-- `kolmogorovSmirnovCdf` is continuous on `Set.Ioi 0` (by uniform Weierstrass M-test on `[c, ∞)`
for every `c > 0`). -/
theorem continuousOn_kolmogorovSmirnovCdf_Ioi :
    ContinuousOn kolmogorovSmirnovCdf (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hx₀_pos : 0 < x₀.val := x₀.property
  let c : ℝ := x₀.val / 2
  have hc : 0 < c := half_pos hx₀_pos
  have hcont_Ici : ContinuousOn
      (fun x : ℝ ↦ ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2)) (Set.Ici c) := by
    refine continuousOn_tsum (fun k ↦ ?_) (summable_exp_neg_mul_int_sq (c := 2 * c ^ 2)
        (by positivity)) (fun k x hx ↦ ?_)
    · fun_prop
    · rw [norm_mul, norm_neg_one_zpow, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hcx : c ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith [mem_Ici.mp hx]) (mem_Ici.mp hx)
      nlinarith [sq_nonneg (k : ℝ)]
  have hmem : Set.Ici c ∈ 𝓝 x₀.val := Ici_mem_nhds (by dsimp [c]; linarith)
  have hat := (hcont_Ici.continuousAt hmem).comp continuous_subtypeVal.continuousAt
  refine hat.congr (Eventually.of_forall fun y ↦ ?_)
  exact (kolmogorovSmirnovCdf_of_pos y.property).symm

/-- Upper tail limit: `kolmogorovSmirnovCdf x → 1` as `x → +∞`. -/
theorem tendsto_kolmogorovSmirnovCdf_atTop :
    Tendsto kolmogorovSmirnovCdf atTop (𝓝 1) := by
  let f : ℝ → ℕ → ℝ := fun x k ↦
    (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
  have hsum_bd : Summable (fun k : ℕ ↦ Real.exp (-2 * ((k : ℝ) + 1) ^ 2)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) :=
      fun _ _ hab ↦ Nat.succ_injective (Nat.cast_injective hab)
    have h := (summable_exp_neg_mul_int_sq (c := 2) two_pos).comp_injective hinj
    exact h.congr fun k ↦ by simp only [Function.comp_apply]; push_cast; rfl
  have hlim0 : Tendsto (fun x : ℝ ↦ ∑' k : ℕ, f x k) atTop (𝓝 0) := by
    rw [← (tsum_zero : ∑' _ : ℕ, (0 : ℝ) = 0)]
    exact tendsto_tsum_of_dominated_convergence (f := f) hsum_bd
        (fun k ↦ by
          have hc : 0 < 2 * ((k : ℝ) + 1) ^ 2 := by positivity
          have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
            tendsto_pow_atTop (by norm_num : 2 ≠ 0)
          have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2))
              atTop (𝓝 0) := by
            refine Real.tendsto_exp_atBot.comp ?_
            have hneg_eq : (fun x : ℝ ↦ -2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) =
                Neg.neg ∘ (fun x : ℝ ↦ 2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) := by
              ext x; simp
            rw [hneg_eq]
            exact tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop hc)
          simpa only [f, mul_zero] using hexp.const_mul ((-1 : ℝ) ^ (k + 1)))
        (by
          filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with x hx k
          have hx_sq : 1 ≤ x ^ 2 := by nlinarith [mem_Ici.mp hx]
          rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((k : ℝ) + 1)]))
  have h1 : Tendsto (fun x : ℝ ↦ 1 + 2 * ∑' k : ℕ, f x k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hlim0.const_mul 2)
  refine h1.congr' ?_
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with x hx
  exact (kolmogorovSmirnovCdf_eq_one_add_two_tsum hx).symm

/-- Lower tail limit: `kolmogorovSmirnovCdf x → 0` as `x → -∞`. -/
theorem tendsto_kolmogorovSmirnovCdf_atBot :
    Tendsto kolmogorovSmirnovCdf atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Iic_mem_atBot (0 : ℝ)] with x hx
  exact (kolmogorovSmirnovCdf_of_nonpos hx).symm

end KolmogorovSmirnovSeries

/-! ### 2. Canonical Path-Space Brownian Bridge Measure on `C(unitInterval, ℝ)` -/

section BridgePathMeasure

/-- Continuous linear secant projection `C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)` sending
`γ ↦ (t ↦ γ t - (t : ℝ) * γ 1)`. -/
noncomputable def bridgeProjCLM : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun γ := ⟨fun t ↦ γ t - (t : ℝ) * γ 1,
        γ.continuous.sub (continuous_subtypeVal.mul continuous_const)⟩
      map_add' γ₁ γ₂ := by ext t; simp; ring
      map_smul' c γ := by ext t; simp; ring }
    2
    (fun γ ↦ ContinuousMap.norm_le _ (by positivity) |>.mpr fun t ↦ by
      rw [Real.norm_eq_abs]
      calc |γ t - (t : ℝ) * γ 1|
          ≤ |γ t| + |(t : ℝ) * γ 1| := abs_sub _ _
        _ = |γ t| + (t : ℝ) * |γ 1| := by rw [abs_mul, abs_of_nonneg t.property.1]
        _ ≤ ‖γ‖ + 1 * ‖γ‖ := add_le_add (γ.norm_coe_le_norm t)
            (mul_le_mul t.property.2 (γ.norm_coe_le_norm 1) (abs_nonneg _) zero_le_one)
        _ = 2 * ‖γ‖ := by ring)

/-- Pointwise evaluation of `bridgeProjCLM`. -/
@[simp, grind =]
theorem bridgeProjCLM_apply (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    bridgeProjCLM γ t = γ t - (t : ℝ) * γ 1 := by
  rfl

/-- Definitional unfolding of `bridgeProjCLM γ` as a bundled `ContinuousMap`. -/
theorem bridgeProjCLM_def (γ : C(unitInterval, ℝ)) :
    bridgeProjCLM γ =
      ⟨fun t ↦ γ t - (t : ℝ) * γ 1,
        γ.continuous.sub (continuous_subtypeVal.mul continuous_const)⟩ := by
  rfl

/-- At `t = 0`, `bridgeProjCLM γ 0 = γ 0`. -/
theorem bridgeProjCLM_apply_zero (γ : C(unitInterval, ℝ)) :
    bridgeProjCLM γ 0 = γ 0 := by
  simp

/-- At `t = 1`, `bridgeProjCLM γ 1 = 0`. -/
theorem bridgeProjCLM_apply_one (γ : C(unitInterval, ℝ)) :
    bridgeProjCLM γ 1 = 0 := by
  simp

/-- `bridgeProjCLM` is an idempotent projection on `C(unitInterval, ℝ)`. -/
@[simp]
theorem bridgeProjCLM_idem (γ : C(unitInterval, ℝ)) :
    bridgeProjCLM (bridgeProjCLM γ) = bridgeProjCLM γ := by
  ext t; simp

/-- Operator bound `‖bridgeProjCLM γ‖ ≤ 2 * ‖γ‖` for every `γ : C(unitInterval, ℝ)`. -/
theorem norm_bridgeProjCLM_le (γ : C(unitInterval, ℝ)) :
    ‖bridgeProjCLM γ‖ ≤ 2 * ‖γ‖ :=
  (bridgeProjCLM.le_opNorm γ).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_two _) (norm_nonneg γ))

/-- Exact secant chord distance: `‖bridgeProjCLM γ - γ‖ = |γ 1|` for all
`γ : C(unitInterval, ℝ)`. -/
@[simp]
theorem norm_bridgeProjCLM_sub_self (γ : C(unitInterval, ℝ)) :
    ‖bridgeProjCLM γ - γ‖ = |γ 1| := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs]
    simp only [sub_apply, bridgeProjCLM_apply, sub_sub_cancel_left, abs_neg,
      abs_mul, abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (abs_nonneg _) t.property.2
  · have h1 := (bridgeProjCLM γ - γ).norm_coe_le_norm 1
    simpa using h1

/-- **Standard Brownian bridge probability measure** on `C(unitInterval, ℝ)`, defined as the
pushforward of `stdWienerMeasure` along `bridgeProjCLM`. -/
noncomputable def stdBrownianBridgeMeasure : ProbabilityMeasure C(unitInterval, ℝ) :=
  stdWienerMeasure.map bridgeProjCLM

/-- Definitional expansion of `stdBrownianBridgeMeasure`. -/
theorem stdBrownianBridgeMeasure_def :
    stdBrownianBridgeMeasure = stdWienerMeasure.map bridgeProjCLM := by
  rfl

/-- Coercion of `stdBrownianBridgeMeasure` to `Measure C(unitInterval, ℝ)`. -/
@[simp, grind =]
theorem coe_stdBrownianBridgeMeasure :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).map bridgeProjCLM := by
  rfl

private lemma unitInterval_one_mk_nnreal :
    (⟨(1 : unitInterval).val, (1 : unitInterval).property.1⟩ : ℝ≥0) = 1 := by
  ext; simp

private def gluedRestrict : (ℕ → C(unitInterval, ℝ)) → C(unitInterval, ℝ) :=
  unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess

private lemma measurable_gluedRestrict : Measurable gluedRestrict :=
  measurable_unitIntervalRestrict continuous_gluedWienerProcess measurable_gluedWienerProcess

private lemma map_gluedRestrict :
    stdWienerInfinitePi.map gluedRestrict = (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
  (hasLaw_unitIntervalRestrict_stdWienerMeasure isPreBrownianReal_gluedWienerProcess
    continuous_gluedWienerProcess).map_eq

private lemma stdWienerMeasure_map_eval_one :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
      (fun γ : C(unitInterval, ℝ) ↦ γ 1) = gaussianReal 0 1 := by
  rw [← map_gluedRestrict,
    Measure.map_map (ContinuousMap.measurable_eval 1) measurable_gluedRestrict]
  have heq : ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ∘ gluedRestrict) = gluedWienerProcess 1 := by
    ext ω
    simp only [Function.comp_apply, gluedRestrict, unitIntervalRestrict_apply,
      unitInterval_one_mk_nnreal]
    rfl
  rw [heq, (isPreBrownianReal_gluedWienerProcess.hasLaw_eval 1).map_eq]

private lemma stdBrownianBridgeMeasure_eq_map_glued :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) =
      stdWienerInfinitePi.map (bridgeProjCLM ∘ gluedRestrict) := by
  rw [coe_stdBrownianBridgeMeasure, ← map_gluedRestrict,
    Measure.map_map bridgeProjCLM.continuous.measurable measurable_gluedRestrict]

private lemma bridgeProjCLM_gluedRestrict_apply (ω : ℕ → C(unitInterval, ℝ)) (t : unitInterval) :
    (bridgeProjCLM (gluedRestrict ω)) t =
      brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω := by
  have ht_le : (⟨t.val, t.property.1⟩ : ℝ≥0) ≤ 1 :=
      NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2)
  simp only [bridgeProjCLM_apply, gluedRestrict, unitIntervalRestrict_apply]
  rw [brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_le, unitInterval_one_mk_nnreal]
  simp; rfl

/-- **Independence of `bridgeProjCLM` and terminal evaluation `γ ↦ γ 1` under
`stdWienerMeasure`.** -/
theorem indepFun_bridgeProjCLM_eval_one :
    IndepFun bridgeProjCLM (fun γ : C(unitInterval, ℝ) ↦ γ 1) stdWienerMeasure := by
  have hind_glued : IndepFun (fun ω t ↦ brownianBridge 1 gluedWienerProcess t ω)
      (gluedWienerProcess 1) stdWienerInfinitePi :=
    indepFun_brownianBridge_eval isPreBrownianReal_gluedWienerProcess (zero_lt_one : (0 : ℝ≥0) < 1)
  have hcomap_left : MeasurableSpace.comap (bridgeProjCLM ∘ gluedRestrict) inferInstance ≤
      MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ brownianBridge 1 gluedWienerProcess t ω)
        inferInstance := by
    have hborel : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
        ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (fun f ↦ f t) :=
      ContinuousMap.borel_eq_iSup_comap_eval
    rw [hborel, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    have heq : ((fun f : C(unitInterval, ℝ) ↦ f t) ∘ (bridgeProjCLM ∘ gluedRestrict)) =
        (fun g : ℝ≥0 → ℝ ↦ g ⟨t.val, t.property.1⟩) ∘
          (fun ω (s : ℝ≥0) ↦ brownianBridge 1 gluedWienerProcess s ω) := by
      ext ω; exact bridgeProjCLM_gluedRestrict_apply ω t
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_pi_apply (a := (⟨t.val, t.property.1⟩ : ℝ≥0)) :
        Measurable fun g : ℝ≥0 → ℝ ↦ g ⟨t.val, t.property.1⟩).comap_le)
  have hcomap_right :
      MeasurableSpace.comap ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ∘ gluedRestrict) inferInstance ≤
        MeasurableSpace.comap (gluedWienerProcess 1) inferInstance := by
    have heq : ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ∘ gluedRestrict) = gluedWienerProcess 1 := by
      ext ω
      simp only [Function.comp_apply, gluedRestrict, unitIntervalRestrict_apply,
        unitInterval_one_mk_nnreal]
      rfl
    rw [heq]
  have hind_comp : IndepFun (bridgeProjCLM ∘ gluedRestrict)
      ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ∘ gluedRestrict) stdWienerInfinitePi := by
    rw [IndepFun_iff_Indep] at hind_glued ⊢
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_glued hcomap_right)
      hcomap_left
  have hm1 : Measurable bridgeProjCLM := bridgeProjCLM.continuous.measurable
  have hm2 : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ 1) := ContinuousMap.measurable_eval 1
  rw [← map_gluedRestrict, indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
    Measure.map_map (hm1.prodMk hm2) measurable_gluedRestrict,
    Measure.map_map hm1 measurable_gluedRestrict, Measure.map_map hm2 measurable_gluedRestrict]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hm1.comp measurable_gluedRestrict).aemeasurable
    (hm2.comp measurable_gluedRestrict).aemeasurable).mp hind_comp

/-- Coordinate evaluation `γ ↦ γ t` under `stdBrownianBridgeMeasure` has centered Gaussian law
`gaussianReal 0 ⟨t * (1 - t), _⟩`. -/
theorem hasLaw_eval_stdBrownianBridgeMeasure (t : unitInterval) :
    HasLaw (fun γ : C(unitInterval, ℝ) ↦ γ t)
      (gaussianReal 0 ⟨(t : ℝ) * (1 -
          (t : ℝ)), mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)⟩)
      stdBrownianBridgeMeasure := by
  have ht_le : (⟨t.val, t.property.1⟩ : ℝ≥0) ≤ 1 :=
      NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2)
  have hglued := hasLaw_brownianBridge_of_le isPreBrownianReal_gluedWienerProcess
    (zero_lt_one : (0 : ℝ≥0) < 1) ht_le
  refine ⟨(ContinuousMap.measurable_eval t).aemeasurable, ?_⟩
  rw [stdBrownianBridgeMeasure_eq_map_glued,
    Measure.map_map (ContinuousMap.measurable_eval t)
      (bridgeProjCLM.continuous.measurable.comp measurable_gluedRestrict)]
  have hcomp : ((fun γ : C(unitInterval, ℝ) ↦ γ t) ∘ (bridgeProjCLM ∘ gluedRestrict)) =
      brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ :=
    funext fun ω ↦ bridgeProjCLM_gluedRestrict_apply ω t
  rw [hcomp, hglued.map_eq]
  congr 1; ext; simp; rfl

/-- Every coordinate evaluation under `stdBrownianBridgeMeasure` has expectation `0`. -/
theorem integral_eval_stdBrownianBridgeMeasure (t : unitInterval) :
    ∫ γ : C(unitInterval, ℝ), γ t ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) = 0 := by
  have hm : Measurable (bridgeProjCLM ∘ gluedRestrict) :=
    bridgeProjCLM.continuous.measurable.comp measurable_gluedRestrict
  rw [stdBrownianBridgeMeasure_eq_map_glued,
    integral_map hm.aemeasurable (ContinuousMap.measurable_eval t).aestronglyMeasurable]
  have hcomp : ((fun γ : C(unitInterval, ℝ) ↦ γ t) ∘ (bridgeProjCLM ∘ gluedRestrict)) =
      brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ :=
    funext fun ω ↦ bridgeProjCLM_gluedRestrict_apply ω t
  change ∫ ω, ((fun γ : C(unitInterval, ℝ) ↦ γ t) ∘ (bridgeProjCLM ∘ gluedRestrict)) ω
      ∂stdWienerInfinitePi = 0
  rw [hcomp]
  exact integral_brownianBridge isPreBrownianReal_gluedWienerProcess 1 ⟨t.val, t.property.1⟩

/-- Covariance kernel of `stdBrownianBridgeMeasure`: for `s, t : unitInterval`,
`cov[fun γ ↦ γ s, fun γ ↦ γ t; stdBrownianBridgeMeasure] = min s t - s * t`. -/
theorem covariance_eval_stdBrownianBridgeMeasure (s t : unitInterval) :
    cov[fun γ : C(unitInterval, ℝ) ↦ γ s, fun γ ↦ γ t; stdBrownianBridgeMeasure] =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) := by
  have hm : Measurable (bridgeProjCLM ∘ gluedRestrict) :=
    bridgeProjCLM.continuous.measurable.comp measurable_gluedRestrict
  rw [stdBrownianBridgeMeasure_eq_map_glued,
    covariance_map (ContinuousMap.measurable_eval s).aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aestronglyMeasurable hm.aemeasurable]
  have hcomp_s : ((fun γ : C(unitInterval, ℝ) ↦ γ s) ∘ (bridgeProjCLM ∘ gluedRestrict)) =
      brownianBridge 1 gluedWienerProcess ⟨s.val, s.property.1⟩ :=
    funext fun ω ↦ bridgeProjCLM_gluedRestrict_apply ω s
  have hcomp_t : ((fun γ : C(unitInterval, ℝ) ↦ γ t) ∘ (bridgeProjCLM ∘ gluedRestrict)) =
      brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ :=
    funext fun ω ↦ bridgeProjCLM_gluedRestrict_apply ω t
  rw [hcomp_s, hcomp_t, covariance_brownianBridge_of_le isPreBrownianReal_gluedWienerProcess
    (T := 1) (s := ⟨s.val, s.property.1⟩) (t := ⟨t.val, t.property.1⟩) (zero_lt_one : (0 : ℝ≥0) < 1)
    (NNReal.coe_le_coe.mp (show s.val ≤ 1 from s.property.2))
    (NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2))]
  simp only [NNReal.coe_one, div_one]; rfl

/-- Coordinate evaluation on `unitInterval` under `stdBrownianBridgeMeasure` is a Gaussian
process. -/
theorem isGaussianProcess_eval_stdBrownianBridgeMeasure :
    IsGaussianProcess (fun (t : unitInterval) (γ : C(unitInterval, ℝ)) ↦ γ t)
      stdBrownianBridgeMeasure where
  hasGaussianLaw I := by
    have hm : Measurable (bridgeProjCLM ∘ gluedRestrict) :=
      bridgeProjCLM.continuous.measurable.comp measurable_gluedRestrict
    have hgp := (isGaussianProcess_brownianBridge isPreBrownianReal_gluedWienerProcess 1).comp_right
      (fun t : unitInterval ↦ (⟨t.val, t.property.1⟩ : ℝ≥0))
    have hlaw := hgp.hasGaussianLaw I
    have hproj : Measurable (fun γ : C(unitInterval, ℝ) ↦ I.restrict (fun t ↦ γ t)) :=
      Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval t.val
    refine ⟨hproj.aemeasurable, ?_⟩
    rw [stdBrownianBridgeMeasure_eq_map_glued, Measure.map_map hproj hm]
    have heq : ((fun γ : C(unitInterval, ℝ) ↦ I.restrict (fun t ↦ γ t)) ∘
        (bridgeProjCLM ∘ gluedRestrict)) =
        fun ω ↦ I.restrict
          (fun t ↦ brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω) := by
      ext ω t; exact bridgeProjCLM_gluedRestrict_apply ω t.val
    rw [heq]
    exact hlaw.isGaussian_map

/-- The zero path has `stdBrownianBridgeMeasure`-measure `0`. -/
theorem stdBrownianBridgeMeasure_singleton_zero :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) {0} = 0 := by
  let thalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hsub : ({0} : Set C(unitInterval, ℝ)) ⊆ {γ | γ thalf = 0} := by
    intro γ hγ; rw [mem_singleton_iff.mp hγ]; rfl
  refine measure_mono_null hsub ?_
  have hlaw := (hasLaw_eval_stdBrownianBridgeMeasure thalf).map_eq
  have hpre : {γ : C(unitInterval, ℝ) | γ thalf = 0} =
      (fun γ : C(unitInterval, ℝ) ↦ γ thalf) ⁻¹' ({0} : Set ℝ) := rfl
  rw [hpre, ← Measure.map_apply (ContinuousMap.measurable_eval thalf) (measurableSet_singleton 0),
    hlaw]
  have hv : (⟨(thalf : ℝ) * (1 - (thalf : ℝ)),
      mul_nonneg thalf.property.1 (sub_nonneg.mpr thalf.property.2)⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hc : (thalf : ℝ) * (1 - (thalf : ℝ)) = 0 := congrArg NNReal.toReal h
    norm_num [thalf] at hc
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  exact measure_singleton 0

private lemma norm_continuousMap_eq_sSup_Icc (γ : C(unitInterval, ℝ)) :
    ‖γ‖ = sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ |γ t|) '' Set.univ) := by
  let S : Set ℝ := (fun t : Set.Icc (0 : ℝ) 1 ↦ |γ t|) '' Set.univ
  have hne : S.Nonempty := ⟨|γ 0|, 0, Set.mem_univ _, rfl⟩
  have hbdd : BddAbove S := ⟨‖γ‖, fun _ ⟨t, _, ht⟩ ↦ ht ▸ γ.norm_coe_le_norm t⟩
  have hnn : 0 ≤ sSup S := Real.sSup_nonneg fun y hy ↦ by
    rcases hy with ⟨t, _, rfl⟩; exact abs_nonneg _
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨t, _, ht⟩ ↦ ht ▸ γ.norm_coe_le_norm t)
  refine (ContinuousMap.norm_le γ hnn).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs]
  exact le_csSup hbdd ⟨t, Set.mem_univ _, rfl⟩

/-- **Law of `sup_{t ∈ [0, 1]} |brownianBridge 1 W t|` under any `IsBrownianReal W P`**:
the pathwise supremum over `[0, 1]` has the pushforward law of `‖·‖` under
`stdBrownianBridgeMeasure`. -/
theorem IsBrownianReal.hasLaw_sSup_abs_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    HasLaw
      (fun ω ↦ sSup ((fun t : Set.Icc
          (0 : ℝ) 1 ↦ |brownianBridge 1 W ⟨t.val, t.property.1⟩ ω|) '' Set.univ))
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map norm) P := by
  classical
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (fun s ↦ W s ω) then W t ω else 0
  have hW'_cont : ∀ ω, Continuous (fun t ↦ W' t ω) := fun ω ↦ by
    by_cases h : Continuous (fun s ↦ W s ω)
    · simp [W', h]
    · simp only [W', h, ↓reduceIte]; exact continuous_const
  have hW'_pre : IsPreBrownianReal W' P :=
    hW.toIsPreBrownianReal.congr fun t ↦ by
      filter_upwards [hW.cont] with ω hcont
      simp [W', hcont]
  let R' : Ω → C(unitInterval, ℝ) := unitIntervalRestrict W' hW'_cont
  have hR'_law : HasLaw R' stdWienerMeasure P :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure hW'_pre hW'_cont
  have hbridge_law : HasLaw ((norm ∘ bridgeProjCLM) ∘ R')
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map norm) P := by
    refine ⟨(continuous_norm.comp bridgeProjCLM.continuous).measurable.comp_aemeasurable
      hR'_law.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable
      (continuous_norm.comp bridgeProjCLM.continuous).measurable.aemeasurable
      hR'_law.aemeasurable, hR'_law.map_eq, coe_stdBrownianBridgeMeasure,
      Measure.map_map continuous_norm.measurable bridgeProjCLM.continuous.measurable]
  refine hbridge_law.congr ?_
  filter_upwards [hW.cont] with ω hcont
  simp only [Function.comp_apply]
  rw [norm_continuousMap_eq_sSup_Icc]
  congr 1; ext y; constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩ <;>
    (have ht_le : (⟨t.val, t.property.1⟩ : ℝ≥0) ≤ 1 :=
        NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2)
     simp only [bridgeProjCLM_apply, R', unitIntervalRestrict_apply, W', hcont, ↓reduceIte]
     rw [brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_le, unitInterval_one_mk_nnreal]
     simp; rfl)

/-- `IdentDistrib` form of `IsBrownianReal.hasLaw_sSup_abs_brownianBridge`. -/
theorem IsBrownianReal.identDistrib_sSup_abs_brownianBridge_norm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    IdentDistrib
      (fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        |brownianBridge 1 W ⟨t.val, t.property.1⟩ ω|) '' Set.univ))
      (fun γ : C(unitInterval, ℝ) ↦ ‖γ‖) P stdBrownianBridgeMeasure :=
  ⟨(hW.hasLaw_sSup_abs_brownianBridge).aemeasurable, continuous_norm.measurable.aemeasurable,
    (hW.hasLaw_sSup_abs_brownianBridge).map_eq⟩

end BridgePathMeasure

/-! ### 3. Kolmogorov's Bridge Supremum Theorem, Global Regularity, and Transfers -/

section KolmogorovSmirnovSupremum

private lemma gaussianReal_Icc_eq_intervalIntegral (a b : ℝ) (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) = ∫ u in a..b, gaussianPDFReal 0 1 u := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      gaussianPDFReal_nonneg 0 1 _),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private lemma gaussianReal_Icc_symm_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (gaussianReal 0 1).real (Set.Icc (-ε) ε) := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.ofReal_pos]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ gaussianPDFReal_nonneg 0 1 _)
    (integrable_gaussianPDFReal 0 1).integrableOn).mpr ?_
  have hvol : (0 : ℝ≥0∞) < volume (Set.Icc (-ε) ε) := by
    rw [Real.volume_Icc]; simp [sub_eq_add_neg, add_pos hε hε]
  exact hvol.trans_le (measure_mono fun u hu ↦ ⟨(gaussianPDFReal_pos 0 1 u one_ne_zero).ne', hu⟩)

private lemma gaussianPDFReal_shift (c s : ℝ) :
    gaussianPDFReal 0 1 (c + s) = Real.exp (-(c ^ 2) / 2 - c * s) * gaussianPDFReal 0 1 s := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

private lemma tendsto_ks_ratio_series {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε : ℝ ↦
        (∑' k : ℤ, (-1 : ℝ) ^ k *
          (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * y - ε) (2 * (k : ℝ) * y + ε))) /
          (gaussianReal 0 1).real (Set.Icc (-ε) ε))
      (𝓝[>] 0) (𝓝 (kolmogorovSmirnovCdf y)) := by
  let den : ℝ → ℝ := fun ε ↦ (gaussianReal 0 1).real (Set.Icc (-ε) ε)
  let fn : ℝ → ℤ → ℝ := fun ε k ↦ (-1 : ℝ) ^ k *
    ((gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * y - ε) (2 * (k : ℝ) * y + ε)) / den ε)
  have hden_pos : ∀ {ε : ℝ}, 0 < ε → 0 < den ε := fun hε ↦ gaussianReal_Icc_symm_pos hε
  have hratio_bounds : ∀ {ε : ℝ}, 0 < ε → ∀ k : ℤ,
      Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2 - 2 * |(k : ℝ)| * y * ε) ≤
        (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * y - ε) (2 * (k : ℝ) * y + ε)) / den ε ∧
      (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * y - ε) (2 * (k : ℝ) * y + ε)) / den ε ≤
        Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2 + 2 * |(k : ℝ)| * y * ε) := by
    intro ε hε k
    let c : ℝ := 2 * (k : ℝ) * y
    have hden_eq : den ε = ∫ s in (-ε)..ε, gaussianPDFReal 0 1 s :=
      gaussianReal_Icc_eq_intervalIntegral (-ε) ε (by linarith)
    have hnum_eq : (gaussianReal 0 1).real (Set.Icc (c - ε) (c + ε)) =
        ∫ s in (-ε)..ε, gaussianPDFReal 0 1 (c + s) := by
      rw [gaussianReal_Icc_eq_intervalIntegral (c - ε) (c + ε) (by linarith),
        show c - ε = c + -ε by ring,
        ← intervalIntegral.integral_comp_add_left (fun u ↦ gaussianPDFReal 0 1 u) c]
    have hint1 : IntervalIntegrable (gaussianPDFReal 0 1) volume (-ε) ε :=
      (integrable_gaussianPDFReal 0 1).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ gaussianPDFReal 0 1 (c + s)) volume (-ε) ε :=
      ((integrable_gaussianPDFReal 0 1).comp_add_left c).intervalIntegrable
    have habs_c : |c| = 2 * |(k : ℝ)| * y := by
      simp only [c, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hy]
    have hcs_abs : ∀ s ∈ Set.Icc (-ε) ε, |c * s| ≤ 2 * |(k : ℝ)| * y * ε := fun s hs ↦ by
      rw [abs_mul, habs_c]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity)
    have hc2 : -(c ^ 2) / 2 = -2 * (k : ℝ) ^ 2 * y ^ 2 := by simp only [c]; ring
    have hlo_int : Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2 - 2 * |(k : ℝ)| * y * ε) * den ε ≤
        (gaussianReal 0 1).real (Set.Icc (c - ε) (c + ε)) := by
      rw [hden_eq, hnum_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (hint1.const_mul _) hint2 fun s hs ↦ ?_
      rw [gaussianPDFReal_shift]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gaussianPDFReal_nonneg 0 1 s)
      linarith [(abs_le.mp (hcs_abs s hs)).1, (abs_le.mp (hcs_abs s hs)).2]
    have hhi_int : (gaussianReal 0 1).real (Set.Icc (c - ε) (c + ε)) ≤
        Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2 + 2 * |(k : ℝ)| * y * ε) * den ε := by
      rw [hden_eq, hnum_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) hint2 (hint1.const_mul _) fun s hs ↦ ?_
      rw [gaussianPDFReal_shift]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gaussianPDFReal_nonneg 0 1 s)
      linarith [(abs_le.mp (hcs_abs s hs)).1, (abs_le.mp (hcs_abs s hs)).2]
    exact ⟨(le_div_iff₀ (hden_pos hε)).mpr hlo_int, (div_le_iff₀ (hden_pos hε)).mpr hhi_int⟩
  have htsum_eq : ∀ {ε : ℝ}, 0 < ε →
      (∑' k : ℤ, (-1 : ℝ) ^ k *
        (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * y - ε) (2 * (k : ℝ) * y + ε))) / den ε =
        ∑' k : ℤ, fn ε k := fun {ε} _ ↦ by
    rw [div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    simp only [fn, div_eq_mul_inv]; ring
  have hbd_dom : ∀ {ε : ℝ}, 0 < ε → ε ≤ y / 2 → ∀ k : ℤ,
      ‖fn ε k‖ ≤ Real.exp (-(y ^ 2) * (k : ℝ) ^ 2) := fun {ε} hε hεy k ↦ by
    have hr := hratio_bounds hε k
    have hnn : 0 ≤ (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * y - ε) (2 * (k : ℝ) * y + ε)) /
        den ε := div_nonneg measureReal_nonneg (hden_pos hε).le
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs ((-1 : ℝ) ^ k), norm_neg_one_zpow, one_mul,
      abs_of_nonneg hnn]
    refine hr.2.trans (Real.exp_le_exp.mpr ?_)
    have hk_sq : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
      rw [← Int.cast_abs, ← sq_abs (k : ℝ)]
      have h1 : (|k| : ℤ) ≤ |k| ^ 2 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
          nlinarith
      exact_mod_cast h1
    have h1 : 2 * |(k : ℝ)| * y * ε ≤ |(k : ℝ)| * y ^ 2 := by
      have : 2 * y * ε ≤ y ^ 2 := by nlinarith
      nlinarith [abs_nonneg (k : ℝ)]
    have h2 : |(k : ℝ)| * y ^ 2 ≤ (k : ℝ) ^ 2 * y ^ 2 :=
      mul_le_mul_of_nonneg_right hk_sq (sq_nonneg y)
    linarith
  have hpt : ∀ k : ℤ, Tendsto (fun ε ↦ fn ε k) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2))) := fun k ↦ by
    refine Tendsto.const_mul ((-1 : ℝ) ^ k) ?_
    have hlo_t : Tendsto (fun ε : ℝ ↦ Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2 - 2 * |(k : ℝ)| * y * ε))
        (𝓝[>] 0) (𝓝 (Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2))) :=
      ((Real.continuous_exp.tendsto _).comp ((continuous_const.sub
        (continuous_const.mul continuous_id)).tendsto' 0
        (-2 * (k : ℝ) ^ 2 * y ^ 2) (by dsimp; ring))).mono_left nhdsWithin_le_nhds
    have hhi_t : Tendsto (fun ε : ℝ ↦ Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2 + 2 * |(k : ℝ)| * y * ε))
        (𝓝[>] 0) (𝓝 (Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2))) :=
      ((Real.continuous_exp.tendsto _).comp ((continuous_const.add
        (continuous_const.mul continuous_id)).tendsto' 0
        (-2 * (k : ℝ) ^ 2 * y ^ 2) (by dsimp; ring))).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hratio_bounds hε k).1)
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hratio_bounds hε k).2)
  have hlim : Tendsto (fun ε ↦ ∑' k : ℤ, fn ε k) (𝓝[>] 0) (𝓝 (kolmogorovSmirnovCdf y)) := by
    rw [kolmogorovSmirnovCdf_of_pos hy]
    refine tendsto_tsum_of_dominated_convergence (f := fn)
      (summable_exp_neg_mul_int_sq (c := y ^ 2) (sq_pos_of_pos hy)) hpt ?_
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hy)))]
      with ε ⟨hε0, hεy⟩ k using hbd_dom hε0 (le_of_lt hεy) k
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (htsum_eq hε).symm

/-- **Kolmogorov–Smirnov theorem for `stdBrownianBridgeMeasure`**: for every `x : ℝ`,
`(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ x} =
  kolmogorovSmirnovCdf x`. -/
theorem stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf (x : ℝ) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ x} =
      kolmogorovSmirnovCdf x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h_empty : {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun γ hγ ↦ not_le.mpr (hx.trans_le (norm_nonneg γ)) hγ
    rw [h_empty, measureReal_empty, kolmogorovSmirnovCdf_of_nonpos hx.le]
  · have h_zero : {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ 0} = ({0} : Set C(unitInterval, ℝ)) := by
      ext γ; simp [norm_le_zero_iff]
    rw [h_zero, measureReal_def, stdBrownianBridgeMeasure_singleton_zero, ENNReal.toReal_zero,
      kolmogorovSmirnovCdf_zero]
  · let F : ℝ → ℝ := fun u ↦
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ u}
    have hF_mono : Monotone F := fun u v huv ↦
      measureReal_mono fun _ hγ ↦ hγ.trans huv
    have hF_eq_W : ∀ u : ℝ,
        F u = (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖bridgeProjCLM γ‖ ≤ u} :=
      fun u ↦ by
      dsimp only [F]
      rw [measureReal_def, coe_stdBrownianBridgeMeasure,
        Measure.map_apply bridgeProjCLM.continuous.measurable
          (isClosed_le continuous_norm continuous_const).measurableSet, ← measureReal_def]
      rfl
    have hF_prod : ∀ u ε : ℝ,
        (stdWienerMeasure : Measure C(unitInterval, ℝ)).real
          {γ | ‖bridgeProjCLM γ‖ ≤ u ∧ |γ 1| ≤ ε} =
          F u * (gaussianReal 0 1).real (Set.Icc (-ε) ε) := fun u ε ↦ by
      have hm2 : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ 1) := ContinuousMap.measurable_eval 1
      have hs1 : MeasurableSet {η : C(unitInterval, ℝ) | ‖η‖ ≤ u} :=
        (isClosed_le continuous_norm continuous_const).measurableSet
      have hs2 : MeasurableSet (Set.Icc (-ε) ε) := measurableSet_Icc
      have hind := indepFun_bridgeProjCLM_eval_one.measure_inter_preimage_eq_mul
        {η : C(unitInterval, ℝ) | ‖η‖ ≤ u} (Set.Icc (-ε) ε) hs1 hs2
      have hinter : {γ : C(unitInterval, ℝ) | ‖bridgeProjCLM γ‖ ≤ u ∧ |γ 1| ≤ ε} =
          bridgeProjCLM ⁻¹' {η | ‖η‖ ≤ u} ∩ (fun γ ↦ γ 1) ⁻¹' Set.Icc (-ε) ε := by
        ext γ; simp [abs_le]
      have hmap1 : (stdWienerMeasure : Measure C(unitInterval, ℝ)).real
          ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ⁻¹' Set.Icc (-ε) ε) =
          (gaussianReal 0 1).real (Set.Icc (-ε) ε) := by
        rw [measureReal_def, measureReal_def, ← Measure.map_apply hm2 measurableSet_Icc,
          stdWienerMeasure_map_eval_one]
      rw [hinter, measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hF_eq_W, hmap1]
      rfl
    have hsandwich : ∀ {y ε : ℝ}, 0 < ε → ε < y →
        F (y - ε) ≤
          (∑' k : ℤ, (-1 : ℝ) ^ k *
            (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * y - ε) (2 * (k : ℝ) * y + ε))) /
            (gaussianReal 0 1).real (Set.Icc (-ε) ε) ∧
        (∑' k : ℤ, (-1 : ℝ) ^ k *
          (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * y - ε) (2 * (k : ℝ) * y + ε))) /
          (gaussianReal 0 1).real (Set.Icc (-ε) ε) ≤ F (y + ε) := by
      intro y ε hε hεy
      have hden_pos : 0 < (gaussianReal 0 1).real (Set.Icc (-ε) ε) := gaussianReal_Icc_symm_pos hε
      have hsub1 : {γ : C(unitInterval, ℝ) | ‖bridgeProjCLM γ‖ ≤ y - ε ∧ |γ 1| ≤ ε} ⊆
          {γ | ‖γ‖ ≤ y ∧ |γ 1| ≤ ε} := fun γ ⟨h1, h2⟩ ↦ ⟨by
        have htri := norm_le_norm_sub_add γ (bridgeProjCLM γ)
        rw [norm_sub_rev, norm_bridgeProjCLM_sub_self] at htri
        linarith, h2⟩
      have hsub2 : {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ y ∧ |γ 1| ≤ ε} ⊆
          {γ | ‖bridgeProjCLM γ‖ ≤ y + ε ∧ |γ 1| ≤ ε} := fun γ ⟨h1, h2⟩ ↦ ⟨by
        have htri := norm_le_norm_sub_add (bridgeProjCLM γ) γ
        rw [norm_bridgeProjCLM_sub_self] at htri
        linarith, h2⟩
      have hm1 := measureReal_mono (μ := stdWienerMeasure) hsub1
      have hm2 := measureReal_mono (μ := stdWienerMeasure) hsub2
      rw [hF_prod (y - ε) ε, stdWienerMeasure_norm_le_and_abs_eval_one_le hε hεy] at hm1
      rw [hF_prod (y + ε) ε, stdWienerMeasure_norm_le_and_abs_eval_one_le hε hεy] at hm2
      exact ⟨(le_div_iff₀ hden_pos).mpr hm1, (div_le_iff₀ hden_pos).mpr hm2⟩
    have hδ_bounds : ∀ {δ : ℝ}, 0 < δ → δ < x →
        kolmogorovSmirnovCdf (x - δ) ≤ F x ∧ F x ≤ kolmogorovSmirnovCdf (x + δ) := by
      intro δ hδ hδx
      have hlo : kolmogorovSmirnovCdf (x - δ) ≤ F x := by
        refine le_of_tendsto (tendsto_ks_ratio_series (sub_pos.mpr hδx)) ?_
        filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ (sub_pos.mpr hδx))))] with ε ⟨hε0, hεm⟩
        have hεm' : ε < min δ (x - δ) := mem_Iio.mp hεm
        have hεd : ε < δ := hεm'.trans_le (min_le_left _ _)
        have hεx : ε < x - δ := hεm'.trans_le (min_le_right _ _)
        exact (hsandwich (mem_Ioi.mp hε0) hεx).2.trans (hF_mono (by linarith))
      have hhi : F x ≤ kolmogorovSmirnovCdf (x + δ) := by
        refine ge_of_tendsto (tendsto_ks_ratio_series (by linarith)) ?_
        filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds hδ))] with ε ⟨hε0, hεd⟩
        have hε0' : 0 < ε := mem_Ioi.mp hε0
        have hεd' : ε < δ := mem_Iio.mp hεd
        exact (hF_mono (by linarith)).trans (hsandwich hε0' (by linarith)).1
      exact ⟨hlo, hhi⟩
    let δn : ℕ → ℝ := fun m ↦ (x / 2) / ((m : ℝ) + 1)
    have hδn_lim : Tendsto δn atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hcont_at : ContinuousAt kolmogorovSmirnovCdf x :=
      continuousOn_kolmogorovSmirnovCdf_Ioi.continuousAt (Ioi_mem_nhds hx)
    have hlim_sub : Tendsto (fun m ↦ kolmogorovSmirnovCdf (x - δn m)) atTop
        (𝓝 (kolmogorovSmirnovCdf x)) :=
      hcont_at.tendsto.comp (by simpa using tendsto_const_nhds.sub hδn_lim)
    have hlim_add : Tendsto (fun m ↦ kolmogorovSmirnovCdf (x + δn m)) atTop
        (𝓝 (kolmogorovSmirnovCdf x)) :=
      hcont_at.tendsto.comp (by simpa using tendsto_const_nhds.add hδn_lim)
    have hδn_pos : ∀ m, 0 < δn m := fun m ↦ div_pos (half_pos hx) (by positivity)
    have hδn_lt : ∀ m, δn m < x := fun m ↦ by
      have hle : δn m ≤ x / 2 :=
        div_le_self (half_pos hx).le (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
      linarith
    exact le_antisymm
      (ge_of_tendsto hlim_add (Eventually.of_forall fun m ↦ (hδ_bounds (hδn_pos m) (hδn_lt m)).2))
      (le_of_tendsto hlim_sub (Eventually.of_forall fun m ↦ (hδ_bounds (hδn_pos m) (hδn_lt m)).1))

/-- Explicit alternating Gaussian series form of
`stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf` for `0 < x`. -/
theorem stdBrownianBridgeMeasure_norm_le_eq_tsum {x : ℝ} (hx : 0 < x) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ x} =
      ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2) :=
  (stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf x).trans
    (kolmogorovSmirnovCdf_of_pos hx)

/-- **Kolmogorov–Smirnov law for any continuous real Brownian motion (`sSup` form)**:
for any `IsBrownianReal W P` and any `x : ℝ`, the `P.real`-probability that
`sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ |brownianBridge 1 W ⟨t.1, t.2.1⟩ ω|) '' Set.univ) ≤ x`
equals `kolmogorovSmirnovCdf x`. -/
theorem IsBrownianReal.measureReal_sSup_abs_brownianBridge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (x : ℝ) :
    P.real {ω | sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        |brownianBridge 1 W ⟨t.val, t.property.1⟩ ω|) '' Set.univ) ≤ x} =
      kolmogorovSmirnovCdf x := by
  have hlaw := hW.hasLaw_sSup_abs_brownianBridge
  rw [measureReal_def,
    show {ω | sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        |brownianBridge 1 W ⟨t.val, t.property.1⟩ ω|) '' Set.univ) ≤ x} =
      (fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        |brownianBridge 1 W ⟨t.val, t.property.1⟩ ω|) '' Set.univ)) ⁻¹' Set.Iic x from rfl,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic,
    hlaw.map_eq, Measure.map_apply continuous_norm.measurable measurableSet_Iic,
    ← measureReal_def]
  exact stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf x

/-- **Kolmogorov–Smirnov law for any continuous real Brownian motion (`⨆` form)**:
for any `IsBrownianReal W P` and any `x : ℝ`,
`P.real {ω | (⨆ t : unitInterval, |brownianBridge 1 W ⟨t.1, t.2.1⟩ ω|) ≤ x} =
  kolmogorovSmirnovCdf x`. -/
theorem IsBrownianReal.measureReal_iSup_abs_brownianBridge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (x : ℝ) :
    P.real {ω | (⨆ t : unitInterval, |brownianBridge 1 W ⟨t.val, t.property.1⟩ ω|) ≤ x} =
      kolmogorovSmirnovCdf x := by
  simpa only [iSup, Set.image_univ] using hW.measureReal_sSup_abs_brownianBridge_le x

/-- Explicit alternating Gaussian series form of
`IsBrownianReal.measureReal_sSup_abs_brownianBridge_le` for `0 < x`. -/
theorem IsBrownianReal.measureReal_sSup_abs_brownianBridge_le_eq_tsum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {x : ℝ} (hx : 0 < x) :
    P.real {ω | sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        |brownianBridge 1 W ⟨t.val, t.property.1⟩ ω|) '' Set.univ) ≤ x} =
      ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2) :=
  (hW.measureReal_sSup_abs_brownianBridge_le x).trans (kolmogorovSmirnovCdf_of_pos hx)

/-- Explicit alternating Gaussian series form of
`IsBrownianReal.measureReal_iSup_abs_brownianBridge_le` for `0 < x`. -/
theorem IsBrownianReal.measureReal_iSup_abs_brownianBridge_le_eq_tsum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {x : ℝ} (hx : 0 < x) :
    P.real {ω | (⨆ t : unitInterval, |brownianBridge 1 W ⟨t.val, t.property.1⟩ ω|) ≤ x} =
      ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2) :=
  (hW.measureReal_iSup_abs_brownianBridge_le x).trans (kolmogorovSmirnovCdf_of_pos hx)

/-- Nonnegativity of `kolmogorovSmirnovCdf` on all of `ℝ`. -/
theorem kolmogorovSmirnovCdf_nonneg (x : ℝ) : 0 ≤ kolmogorovSmirnovCdf x := by
  rw [← stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf]
  exact measureReal_nonneg

/-- Unit upper bound `kolmogorovSmirnovCdf x ≤ 1` on all of `ℝ`. -/
theorem kolmogorovSmirnovCdf_le_one (x : ℝ) : kolmogorovSmirnovCdf x ≤ 1 := by
  rw [← stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf]
  exact measureReal_le_one

/-- `kolmogorovSmirnovCdf` is monotone nondecreasing on all of `ℝ`. -/
theorem monotone_kolmogorovSmirnovCdf : Monotone kolmogorovSmirnovCdf := fun x y hxy ↦ by
  rw [← stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf x,
    ← stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf y]
  exact measureReal_mono fun _ hγ ↦ hγ.trans hxy

/-- Right-hand limit at zero: `kolmogorovSmirnovCdf x → 0` as `x → 0+` (by downward continuity
of `stdBrownianBridgeMeasure` along `{γ | ‖γ‖ ≤ 1 / (m + 1)}`). -/
theorem tendsto_kolmogorovSmirnovCdf_nhdsGT_zero :
    Tendsto kolmogorovSmirnovCdf (𝓝[>] 0) (𝓝 0) := by
  let S : ℕ → Set C(unitInterval, ℝ) := fun m ↦ {γ | ‖γ‖ ≤ 1 / ((m : ℝ) + 1)}
  have hS_anti : Antitone S := fun m n hmn γ hγ ↦ by
    dsimp only [S, mem_ofPred_eq] at hγ ⊢
    exact hγ.trans (one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr hmn) le_rfl))
  have hS_meas : ∀ m, NullMeasurableSet (S m) stdBrownianBridgeMeasure := fun m ↦
    (isClosed_le continuous_norm continuous_const).measurableSet.nullMeasurableSet
  have hS_fin : ∃ m, (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) (S m) ≠ ∞ :=
    ⟨0, measure_ne_top _ _⟩
  have hS_inter : ⋂ m : ℕ, S m = ({0} : Set C(unitInterval, ℝ)) := by
    ext γ; simp only [mem_iInter, S, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun h ↦ norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (norm_nonneg γ)), fun h m ↦ by rw [h, norm_zero]; positivity⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact (h m).trans (by linarith)
  have ht_enn : Tendsto (fun m ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) (S m))
      atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop hS_meas hS_anti hS_fin
    rwa [hS_inter, stdBrownianBridgeMeasure_singleton_zero] at h
  have ht_seq : Tendsto (fun m : ℕ ↦ kolmogorovSmirnovCdf (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp)).comp ht_enn
    refine h.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [← measureReal_def]
    exact stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf (1 / ((m : ℝ) + 1))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht_seq) ε hε
  refine ⟨1 / ((M : ℝ) + 1), by positivity, fun x hx0 hxd ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (kolmogorovSmirnovCdf_nonneg x)]
  have hx_le : x < 1 / ((M : ℝ) + 1) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hxd; exact hxd
  have hM_val := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (kolmogorovSmirnovCdf_nonneg _)] at hM_val
  exact (monotone_kolmogorovSmirnovCdf hx_le.le).trans_lt hM_val

/-- **Global continuity**: `kolmogorovSmirnovCdf` is continuous on all of `ℝ`. -/
theorem continuous_kolmogorovSmirnovCdf : Continuous kolmogorovSmirnovCdf := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦
        (kolmogorovSmirnovCdf_of_nonpos hy.le).symm)
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, kolmogorovSmirnovCdf_zero]
      exact tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
        (kolmogorovSmirnovCdf_of_nonpos hy.le).symm)
    · rw [ContinuousWithinAt, kolmogorovSmirnovCdf_zero]
      exact tendsto_kolmogorovSmirnovCdf_nhdsGT_zero
  · exact continuousOn_kolmogorovSmirnovCdf_Ioi.continuousAt (Ioi_mem_nhds hx)

/-- Strict positivity: for every `0 < x`, `0 < kolmogorovSmirnovCdf x`. -/
theorem kolmogorovSmirnovCdf_pos_of_pos {x : ℝ} (hx : 0 < x) :
    0 < kolmogorovSmirnovCdf x := by
  rw [← stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf x]
  have hsub_stay : {ω | ∀ s ≤ (1 : ℝ≥0), |gluedWienerProcess s ω| ≤ x / 2} ⊆
      {ω | ‖gluedRestrict ω‖ ≤ x / 2} := fun ω hω ↦
    (ContinuousMap.norm_le (gluedRestrict ω) (half_pos hx).le).mpr fun t ↦ by
      rw [Real.norm_eq_abs, gluedRestrict, unitIntervalRestrict_apply]
      exact hω ⟨t.val, t.property.1⟩ (NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2))
  have hpos_W : 0 < (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ x / 2} := by
    rw [measureReal_def, ← map_gluedRestrict, Measure.map_apply measurable_gluedRestrict
      (isClosed_le continuous_norm continuous_const).measurableSet, ← measureReal_def]
    exact (isBrownianReal_gluedWienerProcess.probReal_stay_Icc_pos (half_pos hx) 1).trans_le
      (measureReal_mono hsub_stay)
  have hsub_proj : {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ x / 2} ⊆ {γ | ‖bridgeProjCLM γ‖ ≤ x} :=
    fun γ hγ ↦ (norm_bridgeProjCLM_le γ).trans (by linarith [show ‖γ‖ ≤ x / 2 from hγ])
  rw [measureReal_def, coe_stdBrownianBridgeMeasure,
    Measure.map_apply bridgeProjCLM.continuous.measurable
      (isClosed_le continuous_norm continuous_const).measurableSet, ← measureReal_def]
  exact hpos_W.trans_le (measureReal_mono hsub_proj)

/-- The pushforward law of `‖·‖` under `stdBrownianBridgeMeasure` is atomless. -/
theorem nullSingletonClass_map_norm_stdBrownianBridgeMeasure :
    NullSingletonClass ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map norm) := by
  refine ⟨fun x ↦ ?_⟩
  rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton x)]
  have h_real : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ = x} = 0 := by
    have hbd : ∀ m : ℕ,
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ = x} ≤
          kolmogorovSmirnovCdf x - kolmogorovSmirnovCdf (x - ((m : ℝ) + 1)⁻¹) := fun m ↦ by
      have hsub : {γ : C(unitInterval, ℝ) | ‖γ‖ = x} ⊆
          {γ | ‖γ‖ ≤ x} \ {γ | ‖γ‖ ≤ x - ((m : ℝ) + 1)⁻¹} := fun γ hγ ↦
        ⟨(show ‖γ‖ = x from hγ).le, fun hle ↦ by
          have : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
          linarith [show ‖γ‖ = x from hγ, show ‖γ‖ ≤ x - ((m : ℝ) + 1)⁻¹ from hle]⟩
      have hinc : {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ x - ((m : ℝ) + 1)⁻¹} ⊆
          {γ | ‖γ‖ ≤ x} := fun γ hγ ↦
        (show ‖γ‖ ≤ x - ((m : ℝ) + 1)⁻¹ from hγ).trans (sub_le_self _ (by positivity))
      refine (measureReal_mono hsub).trans ?_
      rw [measureReal_sdiff hinc (isClosed_le continuous_norm continuous_const).measurableSet,
        stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf,
        stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf]
    have hlim : Tendsto (fun m : ℕ ↦
        kolmogorovSmirnovCdf x - kolmogorovSmirnovCdf (x - ((m : ℝ) + 1)⁻¹))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun m : ℕ ↦ x - ((m : ℝ) + 1)⁻¹) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
      have hsub_lim : Tendsto (fun m : ℕ ↦
          kolmogorovSmirnovCdf x - kolmogorovSmirnovCdf (x - ((m : ℝ) + 1)⁻¹))
          atTop (𝓝 (kolmogorovSmirnovCdf x - kolmogorovSmirnovCdf x)) :=
        (tendsto_const_nhds (x := kolmogorovSmirnovCdf x)).sub
          ((continuous_kolmogorovSmirnovCdf.continuousAt (x := x)).tendsto.comp harg)
      rwa [sub_self] at hsub_lim
    exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbd)) measureReal_nonneg
  have hpre : norm ⁻¹' {x} = {γ : C(unitInterval, ℝ) | ‖γ‖ = x} := rfl
  rw [hpre]
  exact (ENNReal.toReal_eq_zero_iff _).mp h_real |>.resolve_right (measure_ne_top _ _)

/-- **Weak-convergence transfer for real laws**: if `μ i → stdBrownianBridgeMeasure.map norm`
weakly along a filter `l`, then `(μ i).real (Set.Iic x) → kolmogorovSmirnovCdf x` for every
`x : ℝ`. -/
theorem tendsto_measureReal_Iic_of_tendsto_map_norm_stdBrownianBridge
    {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure ℝ}
    (hμ : Tendsto μ l (𝓝 (stdBrownianBridgeMeasure.map norm)))
    (x : ℝ) :
    Tendsto (fun i ↦ (μ i : Measure ℝ).real (Set.Iic x)) l (𝓝 (kolmogorovSmirnovCdf x)) := by
  have : NullSingletonClass ((stdBrownianBridgeMeasure.map norm : ProbabilityMeasure ℝ) :
      Measure ℝ) :=
    nullSingletonClass_map_norm_stdBrownianBridgeMeasure
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hμ
    (Measure.continuous_cdf_of_noAtoms _).continuousAt (x := x)
  simp only [ProbabilityMeasure.toMeasure_map, cdf_eq_real] at hcdf
  rw [measureReal_def, Measure.map_apply continuous_norm.measurable measurableSet_Iic,
    ← measureReal_def, show norm ⁻¹' Set.Iic x = {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ x} from rfl,
    stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf] at hcdf
  exact hcdf

/-- **`TendstoInDistribution` transfer for real statistics**: if `S i → ‖·‖` in distribution
under `stdBrownianBridgeMeasure`, then `(P i).real {ω | S i ω ≤ x} → kolmogorovSmirnovCdf x`
for every `x : ℝ`. -/
theorem tendsto_measureReal_le_of_tendstoInDistribution_bridge_norm
    {ι : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {S : ∀ i, Ω i → ℝ} {l : Filter ι}
    (hS : TendstoInDistribution S l (fun γ : C(unitInterval, ℝ) ↦ ‖γ‖)
      P stdBrownianBridgeMeasure)
    (x : ℝ) :
    Tendsto (fun i ↦ (P i).real {ω | S i ω ≤ x}) l (𝓝 (kolmogorovSmirnovCdf x)) := by
  have hlim := tendsto_measureReal_Iic_of_tendsto_map_norm_stdBrownianBridge
    (by simpa [ProbabilityMeasure.map] using hS.tendsto) x
  refine hlim.congr fun i ↦ ?_
  simp only [ProbabilityMeasure.coe_mk, measureReal_def]
  rw [Measure.map_apply_of_aemeasurable (hS.forall_aemeasurable i) measurableSet_Iic]
  rfl

/-- **Weak-convergence transfer on `C(unitInterval, ℝ)`**: if `μ i → stdBrownianBridgeMeasure`
weakly along `l`, then `(μ i).real {γ | ‖γ‖ ≤ x} → kolmogorovSmirnovCdf x` for every `x : ℝ`. -/
theorem tendsto_measureReal_norm_le_of_tendsto_stdBrownianBridgeMeasure
    {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure C(unitInterval, ℝ)}
    (hμ : Tendsto μ l (𝓝 stdBrownianBridgeMeasure)) (x : ℝ) :
    Tendsto (fun i ↦ (μ i : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ x}) l
      (𝓝 (kolmogorovSmirnovCdf x)) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_norm
  have hlim := tendsto_measureReal_Iic_of_tendsto_map_norm_stdBrownianBridge hmap x
  refine hlim.congr fun i ↦ ?_
  simp only [ProbabilityMeasure.toMeasure_map, measureReal_def]
  rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic]
  rfl

/-- **`TendstoInDistribution` transfer on `C(unitInterval, ℝ)`**: if `Z i → id` in distribution
under `stdBrownianBridgeMeasure`, then `(P i).real {ω | ‖Z i ω‖ ≤ x} → kolmogorovSmirnovCdf x`
for every `x : ℝ`. -/
theorem tendsto_measureReal_norm_le_of_tendstoInDistribution_bridge
    {ι : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Z : ∀ i, Ω i → C(unitInterval, ℝ)} {l : Filter ι}
    (hZ : TendstoInDistribution Z l id P stdBrownianBridgeMeasure) (x : ℝ) :
    Tendsto (fun i ↦ (P i).real {ω | ‖Z i ω‖ ≤ x}) l (𝓝 (kolmogorovSmirnovCdf x)) := by
  have ht := hZ.tendsto
  simp only [Measure.map_id, ProbabilityMeasure.toProbabilityMeasure_coe] at ht
  have hlim := tendsto_measureReal_norm_le_of_tendsto_stdBrownianBridgeMeasure ht x
  refine hlim.congr fun i ↦ ?_
  simp only [Measure.coe_toProbabilityMeasure, measureReal_def]
  rw [Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable i)
    (isClosed_le continuous_norm continuous_const).measurableSet]
  rfl

/-- **Domain-authentic `[Nontrivial]` witnesses for Kolmogorov–Smirnov bridge supremum law**:
on `Nontrivial C(unitInterval, ℝ)`, the radius-`1` bridge ball has strictly positive and strictly
sub-unit probability (`= kolmogorovSmirnovCdf 1`), whereas radius `0` gives probability `0`, and
`gluedWienerProcess` realizes `0 < P(|sup brownianBridge| ≤ 1) < 1`. -/
theorem exists_stdBrownianBridgeMeasure_supremum_witness :
    Nontrivial C(unitInterval, ℝ) ∧
      0 < (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 1} ∧
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 1} < 1 ∧
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 0} = 0 ∧
      0 < stdWienerInfinitePi.real {ω |
        (⨆ t : unitInterval, |brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω|) ≤ 1} ∧
      stdWienerInfinitePi.real {ω |
        (⨆ t : unitInterval, |brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω|) ≤
            1} < 1 := by
  have hnt : Nontrivial C(unitInterval, ℝ) := ⟨⟨0, 1, fun h ↦ by
    have h0 := congrArg (fun f : C(unitInterval, ℝ) ↦ f 0) h; norm_num at h0⟩⟩
  have hpos1 : 0 < kolmogorovSmirnovCdf 1 := kolmogorovSmirnovCdf_pos_of_pos one_pos
  have hlt1 : kolmogorovSmirnovCdf 1 < 1 := kolmogorovSmirnovCdf_lt_one_of_pos one_pos
  have hbb1 := stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf 1
  have hbb0 := stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf 0
  have hglued1 := isBrownianReal_gluedWienerProcess.measureReal_iSup_abs_brownianBridge_le 1
  exact ⟨hnt, hbb1 ▸ hpos1, hbb1 ▸ hlt1, by rw [hbb0, kolmogorovSmirnovCdf_zero],
    hglued1 ▸ hpos1, hglued1 ▸ hlt1⟩

/-- **Strict separation between unpinned Wiener measure and Brownian bridge at radius `3`**:
`(stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 3} < kolmogorovSmirnovCdf 3`. -/
theorem stdWienerMeasure_norm_le_lt_kolmogorovSmirnovCdf_three :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 3} <
      kolmogorovSmirnovCdf 3 := by
  have hks : 1 - 2 * Real.exp (-18) < kolmogorovSmirnovCdf 3 := by
    simpa [show (-2 : ℝ) * 3 ^ 2 = -18 by norm_num] using
      kolmogorovSmirnovCdf_gt_one_sub_two_exp (by norm_num : (0 : ℝ) < 3)
  have hmap1 : (stdWienerMeasure : Measure C(unitInterval, ℝ)).real
      ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ⁻¹' Set.Icc (-3) 3) =
      (gaussianReal 0 1).real (Set.Icc (-3) 3) := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Icc,
      stdWienerMeasure_map_eval_one]
  have hcompl : Real.exp (-8) / √(2 * Real.pi) ≤
      (gaussianReal 0 1).real (Set.Icc (-3 : ℝ) 3)ᶜ := by
    have hsub : Set.Ioc (3 : ℝ) 4 ⊆ (Set.Icc (-3 : ℝ) 3)ᶜ :=
      fun u hu hmem ↦ by linarith [hu.1, hmem.2]
    refine le_trans ?_ (measureReal_mono (μ := gaussianReal 0 1) hsub)
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        gaussianPDFReal_nonneg 0 1 _),
      ← intervalIntegral.integral_of_le (by norm_num : (3 : ℝ) ≤ 4)]
    have hconst : Real.exp (-8) / √(2 * Real.pi) =
        ∫ _ in (3 : ℝ)..4, Real.exp (-8) / √(2 * Real.pi) := by simp; norm_num
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (integrable_gaussianPDFReal 0 1).intervalIntegrable fun u hu ↦ ?_
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hu.1, hu.2]
  have hwiener_le : (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 3} ≤
      1 - Real.exp (-8) / √(2 * Real.pi) := by
    have hsub : {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ 3} ⊆
        (fun γ : C(unitInterval, ℝ) ↦ γ 1) ⁻¹' Set.Icc (-3) 3 := fun γ hγ ↦
      abs_le.mp ((Real.norm_eq_abs (γ 1)).symm.trans_le ((γ.norm_coe_le_norm 1).trans hγ))
    have hsum1 : (gaussianReal 0 1).real (Set.Icc (-3 : ℝ) 3) +
        (gaussianReal 0 1).real (Set.Icc (-3 : ℝ) 3)ᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
        (s := Set.Icc (-3 : ℝ) 3) measurableSet_Icc
    linarith [measureReal_mono (μ := stdWienerMeasure) hsub]
  have hgap : 2 * Real.exp (-18) < Real.exp (-8) / √(2 * Real.pi) := by
    have hsqrt_lt : √(2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp10 : 2 * √(2 * Real.pi) < Real.exp 10 := by
      have hpow : (2 : ℝ) ^ 10 < Real.exp 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      linarith
    have hmul := mul_lt_mul_of_pos_right hexp10 (Real.exp_pos (-18))
    rw [← Real.exp_add, show (10 : ℝ) + (-18 : ℝ) = -8 by norm_num] at hmul
    exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by linarith)
  linarith

end KolmogorovSmirnovSupremum

end ProbabilityTheory
