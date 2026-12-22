/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.LocalizedHardy
public import Mathlib.Topology.Baire.CompleteMetrizable

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Completeness, Embeddings, Equivalences, and Taylor Functionals on $H^p_{[A, B]}$

This module completes the topological and operator theory of `Complex.LocalizedHardySpace p A B`
(`0 < p ≤ ∞`, `A < B`):

1. **Completeness, Baireness & TVS Structure**: `instCompleteSpace`, `baireSpace`,
   `instContinuousAdd`, `instIsTopologicalAddGroup`, `instContinuousSMulComplex`,
   `instContinuousSMulReal`, `instT2Space`.
2. **Jensen Inclusions & Hardy Embeddings**: `toSmaller` (`0 < p ≤ q ≤ ∞`), `ofDiskHardy`
   (`0 < p < ∞`), and `ofHInfty`.
3. **Full-Arc Equivalences (`2 * Real.pi ≤ B - A`), Monomials & Taylor Functionals**:
   `equivDiskHardy`, `equivHInfty`, `monomial`, `nontrivial`, and `taylorCoeffCLM`
   (`taylorCoeffCLM_eq_iteratedDeriv`, `taylorCoeffCLM_monomial`,
   `taylorCoeffCLM_succ_iteratedDeriv`, `taylorCoeffCLM_deriv`).

## Main declarations

- `Complex.LocalizedHardySpace.instCompleteSpace`, `Complex.LocalizedHardySpace.baireSpace`,
  `Complex.LocalizedHardySpace.instContinuousAdd`,
  `Complex.LocalizedHardySpace.instIsTopologicalAddGroup`,
  `Complex.LocalizedHardySpace.instContinuousSMulComplex`,
  `Complex.LocalizedHardySpace.instContinuousSMulReal`,
  `Complex.LocalizedHardySpace.instT2Space`
- `Complex.LocalizedHardySpace.toSmaller`, `Complex.LocalizedHardySpace.toSmaller_apply`,
  `Complex.LocalizedHardySpace.ofDiskHardy`, `Complex.LocalizedHardySpace.ofDiskHardy_apply`,
  `Complex.LocalizedHardySpace.ofHInfty`, `Complex.LocalizedHardySpace.ofHInfty_apply`,
  `Complex.LocalizedHardySpace.ofHInfty_apply_of_mem`
- `Complex.LocalizedHardySpace.equivDiskHardy`, `Complex.LocalizedHardySpace.equivHInfty`,
  `Complex.LocalizedHardySpace.monomial`, `Complex.LocalizedHardySpace.monomial_apply_of_mem`,
  `Complex.LocalizedHardySpace.nontrivial`, `Complex.LocalizedHardySpace.taylorCoeffCLM`,
  `Complex.LocalizedHardySpace.taylorCoeffCLM_eq_iteratedDeriv`,
  `Complex.LocalizedHardySpace.taylorCoeffCLM_monomial`,
  `Complex.LocalizedHardySpace.taylorCoeffCLM_succ_iteratedDeriv`,
  `Complex.LocalizedHardySpace.taylorCoeffCLM_deriv`

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Real Uniformity

namespace LocalizedHardySpace

/-! ### Section 1: Completeness, Baireness, and Topological Vector Space Structure -/

section CompletenessAndTVS

variable {p : ℝ≥0∞} {A B : ℝ} [Fact (0 < p)] [Fact (A < B)]

private lemma hAB_lt' : A < B := Fact.out

private lemma hp_pos' : (0 : ℝ≥0∞) < p := Fact.out

private lemma nonempty_radii' : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} :=
  ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩⟩

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma tendsto_arcMean_sub_of_locUnif {u : ℕ → LocalizedHardySpace p A B}
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_loc : TendstoLocallyUniformlyOn (fun k z ↦ u k z) g atTop (Metric.ball (0 : ℂ) 1))
    {f₀ : ℂ → ℂ} (hf₀ : ContinuousOn f₀ (Metric.ball (0 : ℂ) 1))
    {q : ℝ} (hq : 0 < q) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun k ↦ arcMean q A B (fun z ↦ f₀ z - u k z) r) atTop
      (𝓝 (arcMean q A B (fun z ↦ f₀ z - g z) r)) := by
  simp only [arcMean_def]
  refine Tendsto.const_mul (B - A)⁻¹ ?_
  have hg_unif : TendstoUniformlyOn (fun k z ↦ u k z) g atTop (Metric.closedBall 0 r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hg_loc
      (Metric.closedBall 0 r) (Metric.closedBall_subset_ball hr.2) (isCompact_closedBall 0 r)
  have hF_cont : ∀ k : ℕ, ContinuousOn (fun θ : ℝ ↦
      ‖f₀ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        u k ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ q) [[A, B]] := fun k ↦
    (continuous_arcNorm_rpow_of_continuousOn hq.le (hf₀.sub (u k).continuousOn) hr).continuousOn
  have hlim_unif : TendstoUniformlyOn
      (fun k (θ : ℝ) ↦ ‖f₀ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        u k ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ q)
      (fun θ : ℝ ↦ ‖f₀ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ q) atTop [[A, B]] := by
    obtain ⟨C_diff, hC_diff⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      ((hf₀.sub hg.continuousOn).mono (Metric.closedBall_subset_ball hr.2))
    set R : ℝ := max C_diff 0 + 1
    have huc : UniformContinuousOn (fun t : ℝ ↦ t ^ q) (Icc 0 R) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (Continuous.continuousOn (by fun_prop))
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg_unif
      (min δ 1) (lt_min hδ zero_lt_one)] with k hk θ _
    set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hw : w ∈ Metric.closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hgw := hk w hw
    rw [Complex.dist_eq] at hgw
    have h1 : ‖f₀ w - g w‖ ∈ Icc 0 R := ⟨_root_.norm_nonneg _,
      (hC_diff w hw).trans (by dsimp [R]; linarith [le_max_left C_diff 0])⟩
    have h2 : ‖f₀ w - u k w‖ ∈ Icc 0 R := ⟨_root_.norm_nonneg _, by
      calc ‖f₀ w - u k w‖ = ‖(f₀ w - g w) + (g w - u k w)‖ := by congr 1; ring
        _ ≤ ‖f₀ w - g w‖ + ‖g w - u k w‖ := norm_add_le _ _
        _ ≤ max C_diff 0 + 1 := add_le_add ((hC_diff w hw).trans (le_max_left C_diff 0))
            (hgw.le.trans (min_le_right _ _))⟩
    have hdist_norm : dist ‖f₀ w - g w‖ ‖f₀ w - u k w‖ < δ := by
      rw [Real.dist_eq]
      calc |‖f₀ w - g w‖ - ‖f₀ w - u k w‖|
          ≤ ‖(f₀ w - g w) - (f₀ w - u k w)‖ := abs_norm_sub_norm_le _ _
        _ = ‖g w - u k w‖ := by
            rw [show (f₀ w - g w) - (f₀ w - u k w) = -(g w - u k w) by ring, norm_neg]
        _ < δ := hgw.trans_le (min_le_left _ _)
    exact hδ_unif _ h1 _ h2 hdist_norm
  exact hlim_unif.tendsto_intervalIntegral_of_continuousOn (Eventually.of_forall hF_cont)

private lemma arcSemiDist_lim_le_of_locUnif {u : ℕ → LocalizedHardySpace p A B}
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_loc : TendstoLocallyUniformlyOn (fun k z ↦ u k z) g atTop (Metric.ball (0 : ℂ) 1))
    {f₀ : ℂ → ℂ} (hf₀ : ContinuousOn f₀ (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (N : ℕ)
    (hN : ∀ k ≥ N,
      (p = ⊤ → ∀ r ∈ Set.Ico (0 : ℝ) 1, arcSup A B (fun z ↦ f₀ z - u k z) r ≤ M) ∧
      (p ≠ ⊤ → 1 ≤ p → ∀ r ∈ Set.Ico (0 : ℝ) 1,
        (arcMean p.toReal A B (fun z ↦ f₀ z - u k z) r) ^ (1 / p.toReal) ≤ M) ∧
      (p ≠ ⊤ → ¬ 1 ≤ p → ∀ r ∈ Set.Ico (0 : ℝ) 1,
        arcMean p.toReal A B (fun z ↦ f₀ z - u k z) r ≤ M)) :
    (p = ⊤ → ∀ r ∈ Set.Ico (0 : ℝ) 1, arcSup A B (fun z ↦ f₀ z - g z) r ≤ M) ∧
    (p ≠ ⊤ → 1 ≤ p → ∀ r ∈ Set.Ico (0 : ℝ) 1,
      (arcMean p.toReal A B (fun z ↦ f₀ z - g z) r) ^ (1 / p.toReal) ≤ M) ∧
    (p ≠ ⊤ → ¬ 1 ≤ p → ∀ r ∈ Set.Ico (0 : ℝ) 1,
      arcMean p.toReal A B (fun z ↦ f₀ z - g z) r ≤ M) := by
  refine ⟨fun hp r hr ↦ ?_, fun hp hp1 r hr ↦ ?_, fun hp hp1 r hr ↦ ?_⟩
  · subst hp; rw [arcSup_def]
    refine csSup_le ((Set.nonempty_Icc.mpr hAB_lt'.le).image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have htend : Tendsto (fun k ↦ ‖f₀ z - u k z‖) atTop (𝓝 ‖f₀ z - g z‖) :=
      (tendsto_const_nhds.sub (hg_loc.tendsto_at (radialArcPoint_mem_ball_of_mem hr θ))).norm
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    exact (le_csSup (arcSup_bddAbove_of_continuousOn (hf₀.sub (u k).continuousOn) hr)
      ⟨θ, hθ, rfl⟩).trans ((hN k hk).1 rfl r hr)
  · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos'.ne' hp
    have htend :
        Tendsto (fun k ↦ (arcMean p.toReal A B (fun z ↦ f₀ z - u k z) r) ^ (1 / p.toReal))
          atTop (𝓝 ((arcMean p.toReal A B (fun z ↦ f₀ z - g z) r) ^ (1 / p.toReal))) :=
      ((Real.continuous_rpow_const (by positivity)).tendsto _).comp
        (tendsto_arcMean_sub_of_locUnif hg hg_loc hf₀ hpR hr)
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun k hk ↦ (hN k hk).2.1 hp hp1 r hr⟩)
  · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos'.ne' hp
    exact le_of_tendsto (tendsto_arcMean_sub_of_locUnif hg hg_loc hf₀ hpR hr)
      (eventually_atTop.mpr ⟨N, fun k hk ↦ (hN k hk).2.2 hp hp1 r hr⟩)

private lemma arcSemiDist_cauchy_of_cauchySeq {u : ℕ → LocalizedHardySpace p A B}
    (hu : CauchySeq u) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, arcSemiDist p A B (u m - u n) ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hlt := hN m hm n hn; rw [dist_def] at hlt
  linarith [compactExhaustionDist_nonneg_of_mem (u m) (u n)]

private lemma arcSemiDist_lim_le_one_of_cauchy {u : ℕ → LocalizedHardySpace p A B}
    (hu : CauchySeq u) {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_loc : TendstoLocallyUniformlyOn (fun k z ↦ u k z) g atTop (Metric.ball (0 : ℂ) 1)) :
    ∃ N₁ : ℕ,
      (p = ⊤ → ∀ r ∈ Set.Ico (0 : ℝ) 1, arcSup A B (fun z ↦ u N₁ z - g z) r ≤ 1) ∧
      (p ≠ ⊤ → 1 ≤ p → ∀ r ∈ Set.Ico (0 : ℝ) 1,
        (arcMean p.toReal A B (fun z ↦ u N₁ z - g z) r) ^ (1 / p.toReal) ≤ 1) ∧
      (p ≠ ⊤ → ¬ 1 ≤ p → ∀ r ∈ Set.Ico (0 : ℝ) 1,
        arcMean p.toReal A B (fun z ↦ u N₁ z - g z) r ≤ 1) := by
  obtain ⟨N₁, hN₁⟩ := arcSemiDist_cauchy_of_cauchySeq hu 1 zero_lt_one
  refine ⟨N₁, arcSemiDist_lim_le_of_locUnif hg_diff hg_loc (u N₁).continuousOn N₁ fun k hk ↦
    ⟨fun hp r hr ↦ by
      subst hp
      exact (arcSup_le_arcSemiDist_of_mem (f := u N₁ - u k) hr).trans (hN₁ N₁ le_rfl k hk),
     fun hp hp1 r hr ↦ (arcMean_rpow_le_arcSemiDist_of_mem (f := u N₁ - u k) hp hp1 hr).trans
       (hN₁ N₁ le_rfl k hk),
     fun hp hp1 r hr ↦ (arcMean_le_arcSemiDist_of_mem (f := u N₁ - u k) hp hp1 hr).trans
       (hN₁ N₁ le_rfl k hk)⟩⟩

private lemma satisfiesBound_of_cauchy_lim {u : ℕ → LocalizedHardySpace p A B}
    (hu : CauchySeq u) {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_loc : TendstoLocallyUniformlyOn (fun k z ↦ u k z) g atTop (Metric.ball (0 : ℂ) 1)) :
    SatisfiesBound p A B g := by
  obtain ⟨N₁, hlim1⟩ := arcSemiDist_lim_le_one_of_cauchy hu hg_diff hg_loc
  by_cases hp : p = ⊤
  · subst hp; rw [satisfiesBound_top_iff]
    rcases (satisfiesBound_top_iff A B (u N₁)).mp (u N₁).hardyBound with ⟨M₀, hM₀⟩
    refine ⟨M₀ + 1, fun r hr ↦ ?_⟩
    have htri : arcSup A B g r ≤
        arcSup A B (u N₁) r + arcSup A B (fun z ↦ u N₁ z - g z) r := by
      rw [arcSup_def]
      refine csSup_le ((Set.nonempty_Icc.mpr hAB_lt'.le).image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hle : ‖g w‖ ≤ ‖u N₁ w‖ + ‖u N₁ w - g w‖ := by
        calc ‖g w‖ = ‖u N₁ w - (u N₁ w - g w)‖ := by congr 1; ring
          _ ≤ ‖u N₁ w‖ + ‖u N₁ w - g w‖ := norm_sub_le _ _
      exact hle.trans (add_le_add
        (le_csSup (arcSup_bddAbove_of_continuousOn (u N₁).continuousOn hr) ⟨θ, hθ, rfl⟩)
        (le_csSup (arcSup_bddAbove_of_continuousOn
          ((u N₁).continuousOn.sub hg_diff.continuousOn) hr) ⟨θ, hθ, rfl⟩))
    exact htri.trans (add_le_add (hM₀ r hr) (hlim1.1 rfl r hr))
  · rw [satisfiesBound_of_ne_top_iff hp]
    have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos'.ne' hp
    rcases (satisfiesBound_of_ne_top_iff hp A B (u N₁)).mp (u N₁).hardyBound with ⟨M₀, hM₀⟩
    have hneg_sub : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        arcMean p.toReal A B (fun z ↦ g z - u N₁ z) r =
          arcMean p.toReal A B (fun z ↦ u N₁ z - g z) r := fun r _ ↦ by
      simp only [arcMean_def, norm_sub_rev]
    refine ⟨max 1 ((2 : ℝ) ^ (p.toReal - 1)) * (M₀ + 1), fun r hr ↦ ?_⟩
    have hrem : arcMean p.toReal A B (fun z ↦ u N₁ z - g z) r ≤ 1 := by
      by_cases hp1 : 1 ≤ p
      · calc arcMean p.toReal A B (fun z ↦ u N₁ z - g z) r
            = ((arcMean p.toReal A B (fun z ↦ u N₁ z - g z) r) ^ (1 / p.toReal)) ^ p.toReal := by
              rw [← Real.rpow_mul (arcMean_nonneg_of_le hAB_lt'.le _ r),
                one_div_mul_cancel hpR.ne', Real.rpow_one]
          _ ≤ 1 ^ p.toReal := Real.rpow_le_rpow (Real.rpow_nonneg
              (arcMean_nonneg_of_le hAB_lt'.le _ r) _) (hlim1.2.1 hp hp1 r hr) hpR.le
          _ = 1 := Real.one_rpow p.toReal
      · exact hlim1.2.2 hp hp1 r hr
    have heq : arcMean p.toReal A B g r =
        arcMean p.toReal A B (fun z ↦ u N₁ z + (g z - u N₁ z)) r := by congr 1; funext z; ring
    rw [heq]
    have hadd := arcMean_add_le_of_pos (A := A) (B := B) hpR hAB_lt'.le (u N₁).continuousOn
      (hg_diff.continuousOn.sub (u N₁).continuousOn) hr
    change arcMean p.toReal A B (fun z ↦ u N₁ z + (g z - u N₁ z)) r ≤
      max 1 ((2 : ℝ) ^ (p.toReal - 1)) *
        (arcMean p.toReal A B (u N₁) r + arcMean p.toReal A B (fun z ↦ g z - u N₁ z) r) at hadd
    rw [hneg_sub r hr] at hadd
    exact hadd.trans (mul_le_mul_of_nonneg_left (add_le_add (hM₀ r hr) hrem) (by positivity))

private lemma arcSemiDist_sub_tendsto_zero_of_cauchy {u : ℕ → LocalizedHardySpace p A B}
    (hu : CauchySeq u) {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_loc : TendstoLocallyUniformlyOn (fun k z ↦ u k z) g atTop (Metric.ball (0 : ℂ) 1))
    (hg_bound : SatisfiesBound p A B g) :
    Tendsto (fun k ↦ arcSemiDist p A B (u k - mkOfDifferentiableOn g hg_diff hg_bound))
      atTop (𝓝 0) := by
  let f : LocalizedHardySpace p A B := mkOfDifferentiableOn g hg_diff hg_bound
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := arcSemiDist_cauchy_of_cauchySeq hu (ε / 2) (half_pos hε)
  rw [eventually_atTop]; refine ⟨N, fun m hm ↦ ?_⟩
  have hsub_m : ∀ k ≥ N,
      (p = ⊤ → ∀ r ∈ Set.Ico (0 : ℝ) 1, arcSup A B (fun z ↦ u m z - u k z) r ≤ ε / 2) ∧
      (p ≠ ⊤ → 1 ≤ p → ∀ r ∈ Set.Ico (0 : ℝ) 1,
        (arcMean p.toReal A B (fun z ↦ u m z - u k z) r) ^ (1 / p.toReal) ≤ ε / 2) ∧
      (p ≠ ⊤ → ¬ 1 ≤ p → ∀ r ∈ Set.Ico (0 : ℝ) 1,
        arcMean p.toReal A B (fun z ↦ u m z - u k z) r ≤ ε / 2) := fun k hk ↦
    ⟨fun hp r hr ↦ by
        subst hp; exact (arcSup_le_arcSemiDist_of_mem (f := u m - u k) hr).trans (hN m hm k hk),
      fun hp hp1 r hr ↦ (arcMean_rpow_le_arcSemiDist_of_mem (f := u m - u k) hp hp1 hr).trans
        (hN m hm k hk),
      fun hp hp1 r hr ↦ (arcMean_le_arcSemiDist_of_mem (f := u m - u k) hp hp1 hr).trans
        (hN m hm k hk)⟩
  have hlim_m := arcSemiDist_lim_le_of_locUnif hg_diff hg_loc (u m).continuousOn N hsub_m
  have h_le : arcSemiDist p A B (u m - f) ≤ ε / 2 := by
    have _ : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := nonempty_radii'
    have hcongr_arcSup : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        arcSup A B (u m - f) r = arcSup A B (fun z ↦ u m z - g z) r := fun r hr ↦ by
      simp only [arcSup_def]; congr 1; ext t; simp only [Set.mem_image]
      refine exists_congr fun θ ↦ and_congr_right fun _ ↦ ?_
      rw [Pi.sub_apply, mkOfDifferentiableOn_apply_of_mem hg_diff hg_bound
        (radialArcPoint_mem_ball_of_mem hr θ)]
    have hcongr_arcMean : ∀ q : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1,
        arcMean q A B (u m - f) r = arcMean q A B (fun z ↦ u m z - g z) r := fun q r hr ↦ by
      simp only [arcMean_def]
      refine congrArg ((B - A)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
      rw [Pi.sub_apply, mkOfDifferentiableOn_apply_of_mem hg_diff hg_bound
        (radialArcPoint_mem_ball_of_mem hr θ)]
    rw [arcSemiDist_def]
    split_ifs with hp hp1
    · subst hp; refine ciSup_le fun r ↦ ?_; rw [hcongr_arcSup r.val r.property]; exact hlim_m.1
        rfl r.val r.property
    · refine ciSup_le fun r ↦ ?_; rw [hcongr_arcMean p.toReal r.val r.property]
      exact hlim_m.2.1 hp hp1 r.val r.property
    · refine ciSup_le fun r ↦ ?_; rw [hcongr_arcMean p.toReal r.val r.property]
      exact hlim_m.2.2 hp hp1 r.val r.property
  have hnn := arcSemiDist_nonneg_of_mem (u m - f)
  change |arcSemiDist p A B ⇑(u m - f) - 0| < ε
  rw [sub_zero, abs_of_nonneg hnn]
  exact h_le.trans_lt (half_lt_self hε)

/-- `LocalizedHardySpace p A B` is a complete metric space for all `0 < p ≤ ∞` and `A < B`. -/
instance instCompleteSpace : CompleteSpace (LocalizedHardySpace p A B) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨g, hg_diff, hg_loc⟩ := exists_differentiableOn_tendstoLocallyUniformlyOn_of_cauchySeq hu
  have hg_bound : SatisfiesBound p A B g := satisfiesBound_of_cauchy_lim hu hg_diff hg_loc
  let f : LocalizedHardySpace p A B := mkOfDifferentiableOn g hg_diff hg_bound
  have hf_loc : TendstoLocallyUniformlyOn (fun k z ↦ u k z) f atTop (Metric.ball (0 : ℂ) 1) :=
    hg_loc.congr_right fun _ hz ↦ (mkOfDifferentiableOn_apply_of_mem hg_diff hg_bound hz).symm
  exact ⟨f, tendsto_iff.mpr
    ⟨arcSemiDist_sub_tendsto_zero_of_cauchy hu hg_diff hg_loc hg_bound, hf_loc⟩⟩

/-- Addition on `LocalizedHardySpace p A B` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (LocalizedHardySpace p A B) where
  continuous_add := by
    rw [continuous_iff_continuousAt]; rintro ⟨f₀, g₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    rw [nhds_prod_eq, Filter.eventually_prod_iff]
    refine ⟨fun f ↦ dist f f₀ < ε / 2, Metric.ball_mem_nhds f₀ (half_pos hε),
      fun g ↦ dist g g₀ < ε / 2, Metric.ball_mem_nhds g₀ (half_pos hε), fun {f} hf {g} hg ↦ ?_⟩
    calc dist (f + g) (f₀ + g₀)
        ≤ dist (f + g) (f₀ + g) + dist (f₀ + g) (f₀ + g₀) := dist_triangle _ _ _
      _ = dist f f₀ + dist g g₀ := by
          rw [dist_add_right f f₀ g, add_comm f₀ g, add_comm f₀ g₀, dist_add_right g g₀ f₀]
      _ < ε / 2 + ε / 2 := add_lt_add hf hg
      _ = ε := add_halves ε

/-- `LocalizedHardySpace p A B` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LocalizedHardySpace p A B) where
  continuous_add := continuous_add
  continuous_neg := by
    rw [continuous_iff_continuousAt]; intro f₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds f₀ hε] with f hf
    have heq : dist (-f) (-f₀) = dist f f₀ := by
      rw [← dist_add_right (-f) (-f₀) (f + f₀), neg_add_cancel_left,
        add_comm f f₀, neg_add_cancel_left, dist_comm]
    rwa [heq]

private lemma arcSemiDist_sub_zero_eq (f : LocalizedHardySpace p A B) :
    arcSemiDist p A B ⇑(f - 0) = arcSemiDist p A B ⇑f := by
  have hsub : (⇑(f - 0) : ℂ → ℂ) = ⇑f := funext fun z ↦ by
    change f z - (0 : LocalizedHardySpace p A B) z = f z; simp
  rw [hsub]

private lemma tendsto_zero_of_arc_and_locUnif {F : ℕ → LocalizedHardySpace p A B}
    (ha : Tendsto (fun n ↦ arcSemiDist p A B (F n)) atTop (𝓝 0))
    (hloc : TendstoLocallyUniformlyOn (fun n z ↦ F n z) (0 : LocalizedHardySpace p A B)
      atTop (Metric.ball (0 : ℂ) 1)) :
    Tendsto F atTop (𝓝 0) :=
  tendsto_iff.mpr ⟨ha.congr fun n ↦ (arcSemiDist_sub_zero_eq (F n)).symm, hloc⟩

private lemma tendsto_smul_zero_of_bdd {α : ℕ → ℂ} {g : ℕ → LocalizedHardySpace p A B}
    (hR : ∃ R : ℝ, ∀ n, ‖α n‖ ≤ R) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ α n • g n) atTop (𝓝 0) := by
  rcases hR with ⟨R, hR⟩
  have hR0 : 0 ≤ R := (_root_.norm_nonneg (α 0)).trans (hR 0)
  have ha_g : Tendsto (fun n ↦ arcSemiDist p A B (g n)) atTop (𝓝 0) :=
    (tendsto_iff.mp hg).1.congr fun n ↦ arcSemiDist_sub_zero_eq (g n)
  have ha_smul : Tendsto (fun n ↦ arcSemiDist p A B (α n • g n)) atTop (𝓝 0) := by
    let K : ℝ := if p = ⊤ then R else if 1 ≤ p then R else R ^ p.toReal
    refine squeeze_zero (fun n ↦ arcSemiDist_nonneg_of_mem (α n • g n)) (fun n ↦ ?_)
      (by simpa using ha_g.const_mul K)
    rw [arcSemiDist_smul_eq]
    refine mul_le_mul_of_nonneg_right ?_ (arcSemiDist_nonneg_of_mem (g n))
    by_cases hp : p = ⊤
    · simp only [K, hp, ite_true]; exact hR n
    · by_cases hp1 : 1 ≤ p
      · simp only [K, hp, ite_false, hp1, ite_true]; exact hR n
      · simp only [K, hp, ite_false, hp1]
        exact Real.rpow_le_rpow (_root_.norm_nonneg _) (hR n) (ENNReal.toReal_pos hp_pos'.ne' hp).le
  have hloc_smul : TendstoLocallyUniformlyOn (fun n z ↦ (α n • g n) z)
      (0 : LocalizedHardySpace p A B) atTop (Metric.ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK_sub hK_comp
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp
      (tendstoLocallyUniformlyOn_of_tendsto hg) K hK_sub hK_comp
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    have hR1 : 0 < R + 1 := add_pos_of_nonneg_of_pos hR0 zero_lt_one
    have hpos : 0 < ε / (R + 1) := div_pos hε hR1
    filter_upwards [hunif _ hpos] with n hn z hz
    have hdz := hn z hz
    rw [dist_comm, Complex.dist_eq, zero_apply, sub_zero] at hdz ⊢
    rw [smul_apply, norm_mul]
    calc ‖α n‖ * ‖g n z‖
        ≤ R * ‖g n z‖ := mul_le_mul_of_nonneg_right (hR n) (_root_.norm_nonneg _)
      _ ≤ (R + 1) * ‖g n z‖ := mul_le_mul_of_nonneg_right (by linarith) (_root_.norm_nonneg _)
      _ < (R + 1) * (ε / (R + 1)) := mul_lt_mul_of_pos_left hdz hR1
      _ = ε := mul_div_cancel₀ ε hR1.ne'
  exact tendsto_zero_of_arc_and_locUnif ha_smul hloc_smul

private lemma tendsto_smul_const_zero {α : ℕ → ℂ} (hα : Tendsto α atTop (𝓝 0))
    (f₀ : LocalizedHardySpace p A B) : Tendsto (fun n ↦ α n • f₀) atTop (𝓝 0) := by
  have hc_norm : Tendsto (fun n ↦ ‖α n‖) atTop (𝓝 0) := by
    simpa only [_root_.norm_zero] using hα.norm
  have ha2 : Tendsto (fun n ↦ arcSemiDist p A B (α n • f₀)) atTop (𝓝 0) := by
    by_cases hp : p = ⊤
    · subst hp; simpa only [arcSemiDist_smul_eq, ite_true, zero_mul] using
        hc_norm.mul_const (arcSemiDist ⊤ A B f₀)
    · by_cases hp1 : 1 ≤ p
      · simpa only [arcSemiDist_smul_eq, hp, ite_false, hp1, ite_true, zero_mul] using
          hc_norm.mul_const (arcSemiDist p A B f₀)
      · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos'.ne' hp
        have hrpow : Tendsto (fun n ↦ ‖α n‖ ^ p.toReal) atTop (𝓝 0) := by
          have hcomp := ((Real.continuous_rpow_const hpR.le).tendsto 0).comp hc_norm
          simpa [Function.comp_def, Real.zero_rpow hpR.ne'] using hcomp
        simpa only [arcSemiDist_smul_eq, hp, ite_false, hp1, zero_mul] using
          hrpow.mul_const (arcSemiDist p A B f₀)
  have hloc2 : TendstoLocallyUniformlyOn (fun n z ↦ (α n • f₀) z)
      (0 : LocalizedHardySpace p A B) atTop (Metric.ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK_sub hK_comp
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (f₀.continuousOn.mono hK_sub)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hpos : 0 < ε / (max M 0 + 1) := div_pos hε (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hc_norm _ hpos] with n hn z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (_root_.norm_nonneg _)] at hn
    rw [dist_comm, Complex.dist_eq, zero_apply, sub_zero, smul_apply, norm_mul]
    calc ‖α n‖ * ‖f₀ z‖
        ≤ ‖α n‖ * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_left M 0)) (_root_.norm_nonneg _)
      _ ≤ ‖α n‖ * (max M 0 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (_root_.norm_nonneg _)
      _ < (ε / (max M 0 + 1)) * (max M 0 + 1) :=
          mul_lt_mul_of_pos_right hn (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  exact tendsto_zero_of_arc_and_locUnif ha2 hloc2

/-- Complex scalar multiplication on `LocalizedHardySpace p A B` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (LocalizedHardySpace p A B) where
  continuous_smul := by
    refine continuous_iff_continuousAt.mpr fun ⟨c₀, f₀⟩ ↦ ?_
    rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]
    intro seq hseq
    have hc : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 c₀) :=
      (continuous_fst.tendsto (c₀, f₀)).comp hseq
    have hf : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 f₀) :=
      (continuous_snd.tendsto (c₀, f₀)).comp hseq
    have hsplit : ∀ n : ℕ, (seq n).1 • (seq n).2 - c₀ • f₀ =
        ((seq n).1 - c₀) • ((seq n).2 - f₀) + ((seq n).1 - c₀) • f₀ +
          c₀ • ((seq n).2 - f₀) := fun n ↦ by
      rw [sub_smul, smul_sub, smul_sub, sub_smul]; abel
    have hc_sub_zero : Tendsto (fun n ↦ (seq n).1 - c₀) atTop (𝓝 0) := by
      simpa using hc.sub_const c₀
    have hf_sub_zero : Tendsto (fun n ↦ (seq n).2 - f₀) atTop (𝓝 0) := by
      simpa using hf.sub_const f₀
    have hc_bd : ∃ R : ℝ, ∀ n, ‖(seq n).1 - c₀‖ ≤ R := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc_sub_zero 1 zero_lt_one
      refine ⟨1 + ∑ n ∈ Finset.range N, ‖(seq n).1 - c₀‖, fun n ↦ ?_⟩
      by_cases hn : N ≤ n
      · have hlt := hN n hn; rw [Complex.dist_eq, sub_zero] at hlt
        linarith [Finset.sum_nonneg (s := Finset.range N) fun k _ ↦
          _root_.norm_nonneg ((seq k).1 - c₀)]
      · exact (Finset.single_le_sum (fun k _ ↦ _root_.norm_nonneg ((seq k).1 - c₀))
          (Finset.mem_range.mpr (lt_of_not_ge hn))).trans (by linarith)
    have hterm1 := tendsto_smul_zero_of_bdd hc_bd hf_sub_zero
    have hterm2 := tendsto_smul_const_zero hc_sub_zero f₀
    have hterm3 := tendsto_smul_zero_of_bdd ⟨‖c₀‖, fun _ ↦ le_rfl⟩ hf_sub_zero
    have hdiff0 : Tendsto (fun n ↦ (seq n).1 • (seq n).2 - c₀ • f₀) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n ↦ ((seq n).1 - c₀) • ((seq n).2 - f₀) +
          ((seq n).1 - c₀) • f₀ + c₀ • ((seq n).2 - f₀)) atTop (𝓝 (0 + 0 + 0)) :=
        (hterm1.add hterm2).add hterm3
      rw [add_zero, add_zero] at hsum
      exact hsum.congr fun n ↦ (hsplit n).symm
    have hgoal : Tendsto (fun n ↦ ((seq n).1 • (seq n).2 - c₀ • f₀) + c₀ • f₀) atTop
        (𝓝 (0 + c₀ • f₀)) := hdiff0.add tendsto_const_nhds
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hgoal

/-- Real scalar multiplication on `LocalizedHardySpace p A B` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (LocalizedHardySpace p A B) where
  continuous_smul :=
    (continuous_smul (M := ℂ) (X := LocalizedHardySpace p A B)).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)

/-- `LocalizedHardySpace p A B` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (LocalizedHardySpace p A B) := inferInstance

end CompletenessAndTVS

/-- `LocalizedHardySpace p A B` is a Baire space via completeness. -/
theorem baireSpace (p : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)] :
    BaireSpace (LocalizedHardySpace p A B) :=
  inferInstance

/-! ### Section 2: Jensen Inclusions, Embeddings, and Full-Arc Equivalences -/

section Embeddings

private lemma arcSup_nonneg_of_continuousOn {A B : ℝ} (hAB : A ≤ B) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ arcSup A B f r :=
  (_root_.norm_nonneg _).trans
    (le_csSup (arcSup_bddAbove_of_continuousOn hf hr) ⟨A, left_mem_Icc.mpr hAB, rfl⟩)

private lemma arcMean_rpow_le_of_le'' {p q A B : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hAB : A < B)
    {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (arcMean p A B f r) ^ (1 / p) ≤ (arcMean q A B f r) ^ (1 / q) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  set μ : Measure ℝ := volume
  have hIoc0 : μ (Ioc A B) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact mt ENNReal.ofReal_eq_zero.mp (not_le.mpr (sub_pos.mpr hAB))
  have hIoc_top : μ (Ioc A B) ≠ ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  set g : ℝ → ℝ := fun θ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
  have hg_cont : Continuous g := continuous_arcNorm_rpow_of_continuousOn hp.le hf hr
  have hg_int : IntegrableOn g (Ioc A B) μ := hg_cont.integrableOn_Ioc
  have hcomp_eq : ((fun t : ℝ ↦ t ^ (q / p)) ∘ g) =
      fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ q := funext fun θ ↦ by
    dsimp [g]; rw [← Real.rpow_mul (_root_.norm_nonneg _), mul_div_cancel₀ q hp.ne']
  have hgs_int : IntegrableOn ((fun t : ℝ ↦ t ^ (q / p)) ∘ g) (Ioc A B) μ :=
    hcomp_eq ▸ (continuous_arcNorm_rpow_of_continuousOn hq.le hf hr).integrableOn_Ioc
  have havg_p : ⨍ θ in Ioc A B, g θ ∂μ = arcMean p A B f r := by
    rw [setAverage_eq, Real.volume_real_Ioc_of_le hAB.le, smul_eq_mul,
      ← intervalIntegral.integral_of_le hAB.le, arcMean_def]
  have havg_q : ⨍ θ in Ioc A B, ((fun t : ℝ ↦ t ^ (q / p)) ∘ g) θ ∂μ = arcMean q A B f r := by
    rw [hcomp_eq, setAverage_eq, Real.volume_real_Ioc_of_le hAB.le, smul_eq_mul,
      ← intervalIntegral.integral_of_le hAB.le, arcMean_def]
  have hjensen : (arcMean p A B f r) ^ (q / p) ≤ arcMean q A B f r := by
    have hmap := (convexOn_rpow hqp).map_set_average_le
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity))
      isClosed_Ici hIoc0 hIoc_top
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p) hg_int hgs_int
    rw [havg_p] at hmap
    exact hmap.trans_eq havg_q
  have hpow : ((arcMean p A B f r) ^ (q / p)) ^ (1 / q) ≤ (arcMean q A B f r) ^ (1 / q) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (arcMean_nonneg_of_le hAB.le f r) _)
      hjensen (one_div_nonneg.mpr hq.le)
  have hmul : (arcMean p A B f r) ^ (1 / p) = ((arcMean p A B f r) ^ (q / p)) ^ (1 / q) := by
    rw [← Real.rpow_mul (arcMean_nonneg_of_le hAB.le f r)]
    congr 1
    field_simp [hq.ne']
  exact hmul.trans_le hpow

private lemma arcMean_le_arcSup_rpow'' {p A B : ℝ} (hp : 0 < p) (hAB : A < B)
    {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcMean p A B f r ≤ arcSup A B f r ^ p := by
  rw [arcMean_def]
  have hcont := continuous_arcNorm_rpow_of_continuousOn hp.le hf hr
  have hle : ∫ θ in A..B, ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤
      ∫ _ in A..B, arcSup A B f r ^ p := by
    refine intervalIntegral.integral_mono_on hAB.le (hcont.intervalIntegrable A B)
      (intervalIntegrable_const (μ := volume)) fun θ hθ ↦ ?_
    exact Real.rpow_le_rpow (_root_.norm_nonneg _)
      (le_csSup (arcSup_bddAbove_of_continuousOn hf hr) ⟨θ, hθ, rfl⟩) hp.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  calc
    (B - A)⁻¹ * ∫ θ in A..B, ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
        ≤ (B - A)⁻¹ * ((B - A) * arcSup A B f r ^ p) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (sub_pos.mpr hAB).le)
    _ = arcSup A B f r ^ p := inv_mul_cancel_left₀ (sub_pos.mpr hAB).ne' _

private lemma satisfiesBound_toSmaller {p q : ℝ≥0∞} {A B : ℝ}
    [Fact (0 < p)] [Fact (0 < q)] [Fact (A < B)] (hpq : p ≤ q)
    (f : LocalizedHardySpace q A B) : SatisfiesBound p A B f := by
  have hp_pos : (0 : ℝ≥0∞) < p := Fact.out
  have hq_pos : (0 : ℝ≥0∞) < q := Fact.out
  have hAB : A < B := Fact.out
  by_cases hp : p = ⊤
  · subst hp
    have hq_eq : q = ⊤ := top_le_iff.mp hpq
    subst hq_eq
    exact f.hardyBound
  · rw [satisfiesBound_of_ne_top_iff hp]
    have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
    by_cases hq : q = ⊤
    · subst hq
      refine ⟨arcSemiDist ⊤ A B f ^ p.toReal, fun r hr ↦ ?_⟩
      calc arcMean p.toReal A B f r
          ≤ arcSup A B f r ^ p.toReal := arcMean_le_arcSup_rpow'' hpR hAB f.continuousOn hr
        _ ≤ arcSemiDist ⊤ A B f ^ p.toReal :=
            Real.rpow_le_rpow (arcSup_nonneg_of_continuousOn hAB.le f.continuousOn hr)
              (arcSup_le_arcSemiDist_of_mem hr) hpR.le
    · have hqR : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq
      have hpqR : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
      rcases (satisfiesBound_of_ne_top_iff hq A B f).mp f.hardyBound with ⟨Mq, hMq⟩
      refine ⟨(max Mq 0) ^ (p.toReal / q.toReal), fun r hr ↦ ?_⟩
      have hj := arcMean_rpow_le_of_le'' hpR hpqR hAB f.continuousOn hr
      have hq_bd : (arcMean q.toReal A B f r) ^ (1 / q.toReal) ≤ (max Mq 0) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow (arcMean_nonneg_of_le hAB.le f r)
          ((hMq r hr).trans (le_max_left _ _)) (by positivity)
      calc arcMean p.toReal A B f r
          = ((arcMean p.toReal A B f r) ^ (1 / p.toReal)) ^ p.toReal := by
            rw [← Real.rpow_mul (arcMean_nonneg_of_le hAB.le f r),
              one_div_mul_cancel hpR.ne', Real.rpow_one]
        _ ≤ ((max Mq 0) ^ (1 / q.toReal)) ^ p.toReal :=
            Real.rpow_le_rpow (Real.rpow_nonneg (arcMean_nonneg_of_le hAB.le f r) _)
              (hj.trans hq_bd) hpR.le
        _ = (max Mq 0) ^ (p.toReal / q.toReal) := by
            rw [← Real.rpow_mul (le_max_right _ _), one_div_mul_eq_div]

private lemma arcSemiDist_toSmaller_le {p q : ℝ≥0∞} {A B : ℝ}
    [Fact (0 < p)] [Fact (0 < q)] [Fact (A < B)] (hpq : p ≤ q)
    (f : LocalizedHardySpace q A B) :
    (p ≠ ⊤ → 1 ≤ p → arcSemiDist p A B f ≤ arcSemiDist q A B f) ∧
    (p ≠ ⊤ → ¬ 1 ≤ p → q = ⊤ → arcSemiDist p A B f ≤ arcSemiDist ⊤ A B f ^ p.toReal) ∧
    (p ≠ ⊤ → ¬ 1 ≤ p → q ≠ ⊤ → 1 ≤ q →
      arcSemiDist p A B f ≤ arcSemiDist q A B f ^ p.toReal) ∧
    (p ≠ ⊤ → ¬ 1 ≤ p → q ≠ ⊤ → ¬ 1 ≤ q →
      arcSemiDist p A B f ≤ arcSemiDist q A B f ^ (p.toReal / q.toReal)) := by
  have hp_pos : (0 : ℝ≥0∞) < p := Fact.out
  have hq_pos : (0 : ℝ≥0∞) < q := Fact.out
  have hAB : A < B := Fact.out
  have _ : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := nonempty_radii'
  refine ⟨fun hp hp1 ↦ ?_, fun hp hp1 hq ↦ ?_, fun hp hp1 hq hq1 ↦ ?_,
    fun hp hp1 hq hq1 ↦ ?_⟩
  · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
    rw [arcSemiDist_def, ite_eq_right hp, ite_eq_left hp1]
    refine ciSup_le fun r ↦ ?_
    by_cases hq : q = ⊤
    · subst hq
      calc (arcMean p.toReal A B f r.val) ^ (1 / p.toReal)
          ≤ (arcSup A B f r.val ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (arcMean_nonneg_of_le hAB.le f r.val)
              (arcMean_le_arcSup_rpow'' hpR hAB f.continuousOn r.property) (by positivity)
        _ = arcSup A B f r.val := by
            rw [← Real.rpow_mul (arcSup_nonneg_of_continuousOn hAB.le f.continuousOn r.property),
              mul_one_div_cancel hpR.ne', Real.rpow_one]
        _ ≤ arcSemiDist ⊤ A B f := arcSup_le_arcSemiDist_of_mem r.property
    · have hpqR : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
      have hq1 : 1 ≤ q := hp1.trans hpq
      exact (arcMean_rpow_le_of_le'' hpR hpqR hAB f.continuousOn r.property).trans
        (arcMean_rpow_le_arcSemiDist_of_mem hq hq1 r.property)
  · subst hq
    have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
    rw [arcSemiDist_def, ite_eq_right hp, ite_eq_right hp1]
    refine ciSup_le fun r ↦ ?_
    exact (arcMean_le_arcSup_rpow'' hpR hAB f.continuousOn r.property).trans
      (Real.rpow_le_rpow (arcSup_nonneg_of_continuousOn hAB.le f.continuousOn r.property)
        (arcSup_le_arcSemiDist_of_mem r.property) hpR.le)
  · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
    have hpqR : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
    rw [arcSemiDist_def, ite_eq_right hp, ite_eq_right hp1]
    refine ciSup_le fun r ↦ ?_
    calc arcMean p.toReal A B f r.val
        = ((arcMean p.toReal A B f r.val) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← Real.rpow_mul (arcMean_nonneg_of_le hAB.le f r.val),
            one_div_mul_cancel hpR.ne', Real.rpow_one]
      _ ≤ ((arcMean q.toReal A B f r.val) ^ (1 / q.toReal)) ^ p.toReal :=
          Real.rpow_le_rpow (Real.rpow_nonneg (arcMean_nonneg_of_le hAB.le f r.val) _)
            (arcMean_rpow_le_of_le'' hpR hpqR hAB f.continuousOn r.property) hpR.le
      _ ≤ arcSemiDist q A B f ^ p.toReal :=
          Real.rpow_le_rpow (Real.rpow_nonneg (arcMean_nonneg_of_le hAB.le f r.val) _)
            (arcMean_rpow_le_arcSemiDist_of_mem hq hq1 r.property) hpR.le
  · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
    have hqR : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq
    have hpqR : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
    rw [arcSemiDist_def, ite_eq_right hp, ite_eq_right hp1]
    refine ciSup_le fun r ↦ ?_
    calc arcMean p.toReal A B f r.val
        = ((arcMean p.toReal A B f r.val) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← Real.rpow_mul (arcMean_nonneg_of_le hAB.le f r.val),
            one_div_mul_cancel hpR.ne', Real.rpow_one]
      _ ≤ ((arcMean q.toReal A B f r.val) ^ (1 / q.toReal)) ^ p.toReal :=
          Real.rpow_le_rpow (Real.rpow_nonneg (arcMean_nonneg_of_le hAB.le f r.val) _)
            (arcMean_rpow_le_of_le'' hpR hpqR hAB f.continuousOn r.property) hpR.le
      _ = (arcMean q.toReal A B f r.val) ^ (p.toReal / q.toReal) := by
          rw [← Real.rpow_mul (arcMean_nonneg_of_le hAB.le f r.val), one_div_mul_eq_div]
      _ ≤ arcSemiDist q A B f ^ (p.toReal / q.toReal) :=
          Real.rpow_le_rpow (arcMean_nonneg_of_le hAB.le f r.val)
            (arcMean_le_arcSemiDist_of_mem hq hq1 r.property) (by positivity)

private lemma arcSemiDist_toSmaller_sub_eq {p q : ℝ≥0∞} {A B : ℝ}
    [Fact (0 < p)] [Fact (0 < q)] [Fact (A < B)] (hpq : p ≤ q)
    (f f₀ : LocalizedHardySpace q A B) :
    arcSemiDist p A B
      ⇑(⟨f, f.eq_zero_of_notMem', f.differentiableOn, satisfiesBound_toSmaller hpq f⟩ -
        (⟨f₀, f₀.eq_zero_of_notMem', f₀.differentiableOn, satisfiesBound_toSmaller hpq f₀⟩ :
          LocalizedHardySpace p A B)) =
    arcSemiDist p A B ⇑(f - f₀) := by
  have heq :
      (⇑(⟨f, f.eq_zero_of_notMem', f.differentiableOn, satisfiesBound_toSmaller hpq f⟩ -
        (⟨f₀, f₀.eq_zero_of_notMem', f₀.differentiableOn, satisfiesBound_toSmaller hpq f₀⟩ :
          LocalizedHardySpace p A B)) : ℂ → ℂ) = ⇑(f - f₀) := rfl
  rw [heq]

private lemma continuous_toSmaller_aux (p q : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (0 < q)]
    [Fact (A < B)] (hpq : p ≤ q) :
    Continuous fun f : LocalizedHardySpace q A B ↦
      (⟨f, f.eq_zero_of_notMem', f.differentiableOn, satisfiesBound_toSmaller hpq f⟩ :
        LocalizedHardySpace p A B) := by
  let toS : LocalizedHardySpace q A B → LocalizedHardySpace p A B := fun f ↦
    ⟨f, f.eq_zero_of_notMem', f.differentiableOn, satisfiesBound_toSmaller hpq f⟩
  change Continuous toS
  rw [continuous_iff_continuousAt]; intro f₀
  rw [ContinuousAt, tendsto_iff]
  have hp_pos : (0 : ℝ≥0∞) < p := Fact.out
  have hq_pos : (0 : ℝ≥0∞) < q := Fact.out
  have hloc : TendstoLocallyUniformlyOn (fun f z ↦ toS f z) (toS f₀) (𝓝 f₀)
      (Metric.ball (0 : ℂ) 1) :=
    tendstoLocallyUniformlyOn_of_tendsto
      (F := fun f : LocalizedHardySpace q A B ↦ f) (f := f₀) tendsto_id
  refine ⟨?_, hloc⟩
  have ht_q : Tendsto (fun f : LocalizedHardySpace q A B ↦ arcSemiDist q A B (f - f₀))
      (𝓝 f₀) (𝓝 0) := (tendsto_iff.mp tendsto_id).1
  have ha_nn : ∀ f : LocalizedHardySpace q A B, 0 ≤ arcSemiDist p A B ⇑(toS f - toS f₀) :=
    fun f ↦ arcSemiDist_nonneg_of_mem _
  by_cases hp : p = ⊤
  · subst hp; have hq : q = ⊤ := top_le_iff.mp hpq; subst hq
    exact ht_q.congr fun f ↦ (arcSemiDist_toSmaller_sub_eq hpq f f₀).symm
  · by_cases hp1 : 1 ≤ p
    · refine squeeze_zero ha_nn (fun f ↦ ?_) ht_q
      change arcSemiDist p A B ⇑(toS f - toS f₀) ≤ arcSemiDist q A B ⇑(f - f₀)
      rw [arcSemiDist_toSmaller_sub_eq hpq f f₀]
      exact (arcSemiDist_toSmaller_le hpq (f - f₀)).1 hp hp1
    · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
      by_cases hq : q = ⊤
      · subst hq
        have hpow : Tendsto (fun f : LocalizedHardySpace ⊤ A B ↦
            arcSemiDist ⊤ A B (f - f₀) ^ p.toReal) (𝓝 f₀) (𝓝 0) := by
          have hcomp := ((Real.continuous_rpow_const hpR.le).tendsto 0).comp ht_q
          simpa [Function.comp_def, Real.zero_rpow hpR.ne'] using hcomp
        refine squeeze_zero ha_nn (fun f ↦ ?_) hpow
        change arcSemiDist p A B ⇑(toS f - toS f₀) ≤ arcSemiDist ⊤ A B ⇑(f - f₀) ^ p.toReal
        rw [arcSemiDist_toSmaller_sub_eq hpq f f₀]
        exact (arcSemiDist_toSmaller_le hpq (f - f₀)).2.1 hp hp1 rfl
      · have hqR : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq
        by_cases hq1 : 1 ≤ q
        · have hpow : Tendsto (fun f : LocalizedHardySpace q A B ↦
              arcSemiDist q A B (f - f₀) ^ p.toReal) (𝓝 f₀) (𝓝 0) := by
            have hcomp := ((Real.continuous_rpow_const hpR.le).tendsto 0).comp ht_q
            simpa [Function.comp_def, Real.zero_rpow hpR.ne'] using hcomp
          refine squeeze_zero ha_nn (fun f ↦ ?_) hpow
          change arcSemiDist p A B ⇑(toS f - toS f₀) ≤ arcSemiDist q A B ⇑(f - f₀) ^ p.toReal
          rw [arcSemiDist_toSmaller_sub_eq hpq f f₀]
          exact (arcSemiDist_toSmaller_le hpq (f - f₀)).2.2.1 hp hp1 hq hq1
        · have hpow : Tendsto (fun f : LocalizedHardySpace q A B ↦
              arcSemiDist q A B (f - f₀) ^ (p.toReal / q.toReal)) (𝓝 f₀) (𝓝 0) := by
            have hdiv : 0 < p.toReal / q.toReal := div_pos hpR hqR
            have hcomp := ((Real.continuous_rpow_const hdiv.le).tendsto 0).comp ht_q
            simpa [Function.comp_def, Real.zero_rpow hdiv.ne'] using hcomp
          refine squeeze_zero ha_nn (fun f ↦ ?_) hpow
          change arcSemiDist p A B ⇑(toS f - toS f₀) ≤
            arcSemiDist q A B ⇑(f - f₀) ^ (p.toReal / q.toReal)
          rw [arcSemiDist_toSmaller_sub_eq hpq f f₀]
          exact (arcSemiDist_toSmaller_le hpq (f - f₀)).2.2.2 hp hp1 hq hq1

/-- Continuous `ℂ`-linear inclusion `LocalizedHardySpace q A B →L[ℂ] LocalizedHardySpace p A B`
for `0 < p ≤ q ≤ ∞`. -/
noncomputable def toSmaller (p q : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (0 < q)]
    [Fact (A < B)] (hpq : p ≤ q) :
    LocalizedHardySpace q A B →L[ℂ] LocalizedHardySpace p A B where
  toFun f :=
    { toFun := f
      eq_zero_of_notMem' := f.eq_zero_of_notMem'
      differentiableOn' := f.differentiableOn'
      hardyBound' := by exact satisfiesBound_toSmaller hpq f }
  map_add' f g := ext fun z _ ↦ rfl
  map_smul' c f := ext fun z _ ↦ rfl
  cont := by exact continuous_toSmaller_aux p q A B hpq

@[simp]
theorem toSmaller_apply (p q : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (0 < q)]
    [Fact (A < B)] (hpq : p ≤ q) (f : LocalizedHardySpace q A B) (z : ℂ) :
    toSmaller p q A B hpq f z = f z := rfl

private lemma periodic_arcNorm_rpow {p : ℝ} (f : ℂ → ℂ) (r : ℝ) :
    Function.Periodic (fun θ : ℝ ↦
      ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) (2 * Real.pi) := fun θ ↦ by
  have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = (2 * (Real.pi : ℂ)) * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [hexp]

private lemma arcMean_le_mul_radialMean_of_le {p A B : ℝ} (hp : 0 < p) (hAB : A < B)
    {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcMean p A B f r ≤ ((⌈(B - A) / (2 * Real.pi)⌉₊ : ℝ) * (2 * Real.pi) / (B - A)) *
      DiskHardySpace.radialMean p f r := by
  have hcont := continuous_arcNorm_rpow_of_continuousOn hp.le hf hr
  let n : ℕ := ⌈(B - A) / (2 * Real.pi)⌉₊
  have hn_ge : (B - A) / (2 * Real.pi) ≤ (n : ℝ) := Nat.le_ceil _
  have hBA_le : B ≤ A + (n : ℝ) * (2 * Real.pi) := by
    have hmul := mul_le_mul_of_nonneg_right hn_ge Real.two_pi_pos.le
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hmul; linarith
  have hper := periodic_arcNorm_rpow (p := p) f r
  have hmono : ∫ θ in A..B, ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤
      ∫ θ in A..(A + (n : ℝ) * (2 * Real.pi)),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p :=
    intervalIntegral.integral_mono_interval le_rfl hAB.le hBA_le (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (_root_.norm_nonneg _) p)
      (hcont.intervalIntegrable A (A + (n : ℝ) * (2 * Real.pi)))
  have hper_n : ∫ θ in A..(A + (n : ℝ) * (2 * Real.pi)),
      ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p =
      (n : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p := by
    have h1 := hper.intervalIntegral_add_zsmul_eq (n : ℤ) A
      fun t₁ t₂ ↦ hcont.intervalIntegrable t₁ t₂
    have h2 := hper.intervalIntegral_add_eq A 0
    rw [zero_add] at h2
    rw [zsmul_eq_mul, Int.cast_natCast] at h1
    rw [h1, h2, zsmul_eq_mul, Int.cast_natCast]
  rw [arcMean_def, DiskHardySpace.radialMean_eq_intervalIntegral]
  calc
    (B - A)⁻¹ * ∫ θ in A..B, ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
        ≤ (B - A)⁻¹ * ((n : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) :=
          mul_le_mul_of_nonneg_left (hmono.trans_eq hper_n)
            (inv_nonneg.mpr (sub_pos.mpr hAB).le)
    _ = ((n : ℝ) * (2 * Real.pi) / (B - A)) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) := by
          field_simp [Real.two_pi_pos.ne', (sub_pos.mpr hAB).ne']

private lemma radialMean_le_mul_arcMean_of_le {p A B : ℝ} (hp : 0 < p) (hAB2 : 2 * Real.pi ≤ B - A)
    {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean p f r ≤ ((B - A) / (2 * Real.pi)) * arcMean p A B f r := by
  have hAB : A < B := by linarith [Real.two_pi_pos]
  have hcont := continuous_arcNorm_rpow_of_continuousOn hp.le hf hr
  have hper := periodic_arcNorm_rpow (p := p) f r
  have hmono : ∫ θ in A..(A + 2 * Real.pi),
      ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤
      ∫ θ in A..B, ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith [Real.two_pi_pos]) (by linarith)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
      (hcont.intervalIntegrable A B)
  have hshift := hper.intervalIntegral_add_eq A 0
  rw [zero_add] at hshift
  rw [DiskHardySpace.radialMean_eq_intervalIntegral, arcMean_def]
  calc
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
        = (2 * Real.pi)⁻¹ * ∫ θ in A..(A + 2 * Real.pi),
            ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p := by rw [hshift]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in A..B,
          ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = ((B - A) / (2 * Real.pi)) *
          ((B - A)⁻¹ * ∫ θ in A..B, ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) := by
        field_simp [Real.two_pi_pos.ne', (sub_pos.mpr hAB).ne']

private lemma arcSup_le_norm_of_isBounded {A B : ℝ}
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (r : ℝ) :
    arcSup A B (bcfZeroExtend F.val) r ≤ ‖F‖ := by
  by_cases hAB : A ≤ B
  · rw [arcSup_def]
    refine csSup_le ((Set.nonempty_Icc.mpr hAB).image _) ?_
    rintro _ ⟨_, _, rfl⟩; exact norm_bcfZeroExtend_le_norm F _
  · have himg : ((fun θ : ℝ ↦ ‖bcfZeroExtend F.val
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) '' Set.Icc A B) = ∅ := by
      rw [Set.image_eq_empty, Set.Icc_eq_empty]; exact fun h ↦ hAB h
    rw [arcSup_def, himg, Real.sSup_empty]; exact _root_.norm_nonneg F

private lemma satisfiesBound_ofDiskHardy (p : ℝ) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (f : DiskHardyFSpace p) : SatisfiesBound (ENNReal.ofReal p) A B f := by
  have hp : (0 : ℝ) < p := Fact.out
  have hAB : A < B := Fact.out
  rw [satisfiesBound_of_ne_top_iff ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  refine ⟨((⌈(B - A) / (2 * Real.pi)⌉₊ : ℝ) * (2 * Real.pi) / (B - A)) * ‖f‖ ^ p, fun r hr ↦ ?_⟩
  exact (arcMean_le_mul_radialMean_of_le hp hAB f.continuousOn hr).trans
    (mul_le_mul_of_nonneg_left (f.radialMean_le_norm_rpow hr) (by positivity))

private lemma arcSemiDist_ofDiskHardy_le (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (f : DiskHardyFSpace p) :
    arcSemiDist (ENNReal.ofReal p) A B f ≤
      if 1 ≤ p then ((⌈(B - A) / (2 * Real.pi)⌉₊ : ℝ) * (2 * Real.pi) / (B - A)) ^ (1 / p) * ‖f‖
      else ((⌈(B - A) / (2 * Real.pi)⌉₊ : ℝ) * (2 * Real.pi) / (B - A)) * ‖f‖ ^ p := by
  have hp : (0 : ℝ) < p := Fact.out
  have hAB : A < B := Fact.out
  have _ : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := nonempty_radii'
  let C : ℝ := (⌈(B - A) / (2 * Real.pi)⌉₊ : ℝ) * (2 * Real.pi) / (B - A)
  have hC : 0 ≤ C := by positivity
  by_cases hp1 : 1 ≤ p
  · have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
    rw [arcSemiDist_def, ite_eq_right ENNReal.ofReal_ne_top, ite_eq_left h1q,
      ENNReal.toReal_ofReal hp.le, ite_eq_left hp1]
    refine ciSup_le fun r ↦ ?_
    calc (arcMean p A B f r.val) ^ (1 / p)
        ≤ (C * ‖f‖ ^ p) ^ (1 / p) := Real.rpow_le_rpow (arcMean_nonneg_of_le hAB.le f r.val)
          ((arcMean_le_mul_radialMean_of_le hp hAB f.continuousOn r.property).trans
            (mul_le_mul_of_nonneg_left (f.radialMean_le_norm_rpow r.property) hC)) (by positivity)
      _ = C ^ (1 / p) * ‖f‖ := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg (DiskHardyFSpace.norm_nonneg f) _),
            ← Real.rpow_mul (DiskHardyFSpace.norm_nonneg f), mul_one_div_cancel hp.ne',
            Real.rpow_one]
  · have h1q : ¬ (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      intro hle; apply hp1
      simpa [ENNReal.toReal_ofReal hp.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [arcSemiDist_def, ite_eq_right ENNReal.ofReal_ne_top, ite_eq_right h1q,
      ENNReal.toReal_ofReal hp.le, ite_eq_right hp1]
    refine ciSup_le fun r ↦ ?_
    exact (arcMean_le_mul_radialMean_of_le hp hAB f.continuousOn r.property).trans
      (mul_le_mul_of_nonneg_left (f.radialMean_le_norm_rpow r.property) hC)

private lemma continuous_ofDiskHardy_aux (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)] :
    Continuous fun f : DiskHardyFSpace p ↦
      ({ toFun := f
         eq_zero_of_notMem' := fun _ hz ↦ f.eq_zero_of_notMem hz
         differentiableOn' := f.differentiableOn
         hardyBound' := satisfiesBound_ofDiskHardy p A B f } :
        LocalizedHardySpace (ENNReal.ofReal p) A B) := by
  have hp : (0 : ℝ) < p := Fact.out
  let emb : DiskHardyFSpace p → LocalizedHardySpace (ENNReal.ofReal p) A B := fun f ↦
    { toFun := f
      eq_zero_of_notMem' := fun _ hz ↦ f.eq_zero_of_notMem hz
      differentiableOn' := f.differentiableOn
      hardyBound' := satisfiesBound_ofDiskHardy p A B f }
  change Continuous emb
  rw [continuous_iff_continuousAt]; intro f₀
  rw [ContinuousAt, tendsto_iff]
  have hloc : TendstoLocallyUniformlyOn (fun f z ↦ emb f z) (emb f₀) (𝓝 f₀)
      (Metric.ball (0 : ℂ) 1) :=
    DiskHardyFSpace.tendstoLocallyUniformlyOn_of_tendsto (tendsto_id (x := 𝓝 f₀))
  refine ⟨?_, hloc⟩
  have hnorm_sub : Tendsto (fun f : DiskHardyFSpace p ↦ ‖f - f₀‖) (𝓝 f₀) (𝓝 0) :=
    DiskHardyFSpace.tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  have ha_nn : ∀ f : DiskHardyFSpace p,
      0 ≤ arcSemiDist (ENNReal.ofReal p) A B ⇑(emb f - emb f₀) :=
    fun f ↦ arcSemiDist_nonneg_of_mem _
  let C : ℝ := (⌈(B - A) / (2 * Real.pi)⌉₊ : ℝ) * (2 * Real.pi) / (B - A)
  by_cases hp1 : 1 ≤ p
  · have ht_rhs : Tendsto (fun f : DiskHardyFSpace p ↦ C ^ (1 / p) * ‖f - f₀‖) (𝓝 f₀) (𝓝 0) := by
      simpa only [mul_zero] using hnorm_sub.const_mul (C ^ (1 / p))
    refine squeeze_zero ha_nn (fun f ↦ ?_) ht_rhs
    have heq : (⇑(emb f - emb f₀) : ℂ → ℂ) = ⇑(f - f₀) := funext fun z ↦ by
      change emb f z - emb f₀ z = (f - f₀) z
      change f z - f₀ z = (f - f₀) z
      rw [DiskHardyFSpace.sub_apply]
    change arcSemiDist (ENNReal.ofReal p) A B ⇑(emb f - emb f₀) ≤ C ^ (1 / p) * ‖f - f₀‖
    rw [heq]
    simpa [ite_eq_left hp1] using arcSemiDist_ofDiskHardy_le p A B (f - f₀)
  · have ht_rhs : Tendsto (fun f : DiskHardyFSpace p ↦ C * ‖f - f₀‖ ^ p) (𝓝 f₀) (𝓝 0) := by
      have hpow : Tendsto (fun f : DiskHardyFSpace p ↦ ‖f - f₀‖ ^ p) (𝓝 f₀) (𝓝 0) := by
        have hcomp := ((Real.continuous_rpow_const hp.le).tendsto 0).comp hnorm_sub
        simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hcomp
      simpa only [mul_zero] using hpow.const_mul C
    refine squeeze_zero ha_nn (fun f ↦ ?_) ht_rhs
    have heq : (⇑(emb f - emb f₀) : ℂ → ℂ) = ⇑(f - f₀) := funext fun z ↦ by
      change f z - f₀ z = (f - f₀) z
      rw [DiskHardyFSpace.sub_apply]
    change arcSemiDist (ENNReal.ofReal p) A B ⇑(emb f - emb f₀) ≤ C * ‖f - f₀‖ ^ p
    rw [heq]
    simpa [ite_eq_right hp1] using arcSemiDist_ofDiskHardy_le p A B (f - f₀)

/-- Continuous `ℂ`-linear embedding
`DiskHardyFSpace p →L[ℂ] LocalizedHardySpace (ENNReal.ofReal p) A B` for `0 < p < ∞` and
`A < B`. -/
noncomputable def ofDiskHardy (p : ℝ) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)] :
    DiskHardyFSpace p →L[ℂ] LocalizedHardySpace (ENNReal.ofReal p) A B where
  toFun f :=
    { toFun := f
      eq_zero_of_notMem' := fun _ hz ↦ f.eq_zero_of_notMem hz
      differentiableOn' := f.differentiableOn
      hardyBound' := by exact satisfiesBound_ofDiskHardy p A B f }
  map_add' f g := ext fun z _ ↦ DiskHardyFSpace.add_apply f g z
  map_smul' c f := ext fun z _ ↦ DiskHardyFSpace.smul_apply c f z
  cont := by exact continuous_ofDiskHardy_aux p A B

@[simp]
theorem ofDiskHardy_apply (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (f : DiskHardyFSpace p) (z : ℂ) :
    ofDiskHardy p A B f z = f z := rfl

private lemma satisfiesBound_ofHInfty (A B : ℝ)
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    SatisfiesBound ⊤ A B (bcfZeroExtend F.val) := by
  rw [satisfiesBound_top_iff]
  exact ⟨‖F‖, fun r _ ↦ arcSup_le_norm_of_isBounded F r⟩

private lemma continuous_ofHInfty_aux (A B : ℝ) [Fact (A < B)] :
    Continuous fun F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦
      ({ toFun := bcfZeroExtend F.val
         eq_zero_of_notMem' := fun _ hz ↦ bcfZeroExtend_of_notMem F.val hz
         differentiableOn' := F.property
         hardyBound' := satisfiesBound_ofHInfty A B F } : LocalizedHardySpace ⊤ A B) := by
  let emb : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) → LocalizedHardySpace ⊤ A B := fun F ↦
    { toFun := bcfZeroExtend F.val
      eq_zero_of_notMem' := fun _ hz ↦ bcfZeroExtend_of_notMem F.val hz
      differentiableOn' := F.property
      hardyBound' := satisfiesBound_ofHInfty A B F }
  change Continuous emb
  rw [continuous_iff_continuousAt]; intro F₀
  rw [ContinuousAt, tendsto_iff]
  have hloc : TendstoLocallyUniformlyOn (fun F z ↦ emb F z) (emb F₀) (𝓝 F₀)
      (Metric.ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK_sub _
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds F₀ hε] with F hF z hz
    have hdz : ‖F₀.val ⟨z, hK_sub hz⟩ - F.val ⟨z, hK_sub hz⟩‖ < ε := by
      have hn := BoundedContinuousFunction.norm_coe_le_norm (F₀.val - F.val) ⟨z, hK_sub hz⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hF
      exact hn.trans_lt hF
    rw [Complex.dist_eq]
    change ‖emb F₀ z - emb F z‖ < ε
    rw [show emb F₀ z = F₀.val ⟨z, hK_sub hz⟩ from bcfZeroExtend_of_mem F₀.val (hK_sub hz),
      show emb F z = F.val ⟨z, hK_sub hz⟩ from bcfZeroExtend_of_mem F.val (hK_sub hz)]
    exact hdz
  refine ⟨?_, hloc⟩
  have hnorm_sub : Tendsto (fun F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦ ‖F - F₀‖)
      (𝓝 F₀) (𝓝 0) := by
    have hc : Continuous (fun F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦ ‖F - F₀‖) :=
      by fun_prop
    simpa only [sub_self, _root_.norm_zero] using hc.tendsto F₀
  refine squeeze_zero (fun F ↦ arcSemiDist_nonneg_of_mem (emb F - emb F₀)) (fun F ↦ ?_) hnorm_sub
  have _ : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := nonempty_radii'
  have heq : (⇑(emb F - emb F₀) : ℂ → ℂ) = bcfZeroExtend (F - F₀).val := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · change bcfZeroExtend F.val z - bcfZeroExtend F₀.val z = _
      rw [bcfZeroExtend_of_mem F.val hz, bcfZeroExtend_of_mem F₀.val hz,
        bcfZeroExtend_of_mem (F - F₀).val hz]
      rfl
    · rw [(emb F - emb F₀).eq_zero_of_notMem hz, bcfZeroExtend_of_notMem (F - F₀).val hz]
  change arcSemiDist ⊤ A B ⇑(emb F - emb F₀) ≤ ‖F - F₀‖
  rw [heq, arcSemiDist_def, ite_eq_left rfl]
  exact ciSup_le fun r ↦ arcSup_le_norm_of_isBounded (F - F₀) r.val

/-- Continuous `ℂ`-linear embedding
`HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] LocalizedHardySpace ⊤ A B` for `A < B`. -/
noncomputable def ofHInfty (A B : ℝ) [Fact (A < B)] :
    HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] LocalizedHardySpace ⊤ A B where
  toFun F :=
    { toFun := bcfZeroExtend F.val
      eq_zero_of_notMem' := fun _ hz ↦ bcfZeroExtend_of_notMem F.val hz
      differentiableOn' := F.property
      hardyBound' := by exact satisfiesBound_ofHInfty A B F }
  map_add' F G := ext fun z hz ↦ by
    change bcfZeroExtend (F + G).val z = bcfZeroExtend F.val z + bcfZeroExtend G.val z
    exact bcfZeroExtend_add_of_mem F G hz
  map_smul' c F := ext fun z hz ↦ by
    change bcfZeroExtend (c • F).val z = c * bcfZeroExtend F.val z
    exact bcfZeroExtend_smul_of_mem c F hz
  cont := by exact continuous_ofHInfty_aux A B

@[simp]
theorem ofHInfty_apply_of_mem (A B : ℝ) [Fact (A < B)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofHInfty A B F z = F.val ⟨z, hz⟩ :=
  bcfZeroExtend_of_mem F.val hz

@[simp]
theorem ofHInfty_apply (A B : ℝ) [Fact (A < B)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    ofHInfty A B F z = bcfZeroExtend F.val z := rfl

private lemma satisfiesHardyBound_of_fullArc {p A B : ℝ} [Fact (0 < p)]
    (hAB2 : 2 * Real.pi ≤ B - A) (f : LocalizedHardySpace (ENNReal.ofReal p) A B) :
    DiskHardySpace.SatisfiesHardyBound p f := by
  have hp : (0 : ℝ) < p := Fact.out
  rw [DiskHardySpace.satisfiesHardyBound_iff]
  rcases (satisfiesBound_of_ne_top_iff ENNReal.ofReal_ne_top A B f).mp f.hardyBound with ⟨M, hM⟩
  rw [ENNReal.toReal_ofReal hp.le] at hM
  refine ⟨((B - A) / (2 * Real.pi)) * max M 0, fun r hr ↦ ?_⟩
  exact (radialMean_le_mul_arcMean_of_le hp hAB2 f.continuousOn hr).trans
    (mul_le_mul_of_nonneg_left ((hM r hr).trans (le_max_left _ _))
      (div_nonneg (by linarith [Real.two_pi_pos]) Real.two_pi_pos.le))

private lemma norm_toDiskHardy_le {p A B : ℝ} [Fact (0 < p)] (hAB2 : 2 * Real.pi ≤ B - A)
    (f : LocalizedHardySpace (ENNReal.ofReal p) A B) :
    let g : DiskHardyFSpace p :=
      DiskHardyFSpace.mkOfDifferentiableOn f f.differentiableOn
        (satisfiesHardyBound_of_fullArc hAB2 f)
    (1 ≤ p → ‖g‖ ≤ ((B - A) / (2 * Real.pi)) ^ (1 / p) *
      arcSemiDist (ENNReal.ofReal p) A B f) ∧
    (¬ 1 ≤ p → ‖g‖ ^ p ≤ ((B - A) / (2 * Real.pi)) *
      arcSemiDist (ENNReal.ofReal p) A B f) := by
  have hp : (0 : ℝ) < p := Fact.out
  have hAB : A < B := by linarith [Real.two_pi_pos]
  let _ : Fact (A < B) := ⟨hAB⟩
  have hba_pos : 0 < (B - A) / (2 * Real.pi) :=
    div_pos (by linarith [Real.two_pi_pos]) Real.two_pi_pos
  let g : DiskHardyFSpace p :=
    DiskHardyFSpace.mkOfDifferentiableOn f f.differentiableOn
      (satisfiesHardyBound_of_fullArc hAB2 f)
  have hg_radial : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      DiskHardySpace.radialMean p g r ≤ ((B - A) / (2 * Real.pi)) * arcMean p A B f r :=
    fun r hr ↦ by
      have heq : DiskHardySpace.radialMean p g r = DiskHardySpace.radialMean p f r := by
        simp only [DiskHardySpace.radialMean_eq_intervalIntegral]
        refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
        rw [DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _
          (radialArcPoint_mem_ball_of_mem hr θ)]
      rw [heq]
      exact radialMean_le_mul_arcMean_of_le hp hAB2 f.continuousOn hr
  refine ⟨fun hp1 ↦ ?_, fun hp1 ↦ ?_⟩
  · have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
    refine g.norm_le_of_forall_radialMean_le (mul_nonneg (Real.rpow_nonneg hba_pos.le _)
      (arcSemiDist_nonneg_of_mem f)) fun r hr ↦ ?_
    have harc := arcMean_rpow_le_arcSemiDist_of_mem (A := A) (B := B) (f := f)
      ENNReal.ofReal_ne_top h1q hr
    rw [ENNReal.toReal_ofReal hp.le] at harc
    have hmean_le : arcMean p A B f r ≤ arcSemiDist (ENNReal.ofReal p) A B f ^ p := by
      calc arcMean p A B f r
          = ((arcMean p A B f r) ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul (arcMean_nonneg_of_le hAB.le f r),
              one_div_mul_cancel hp.ne', Real.rpow_one]
        _ ≤ arcSemiDist (ENNReal.ofReal p) A B f ^ p :=
            Real.rpow_le_rpow (Real.rpow_nonneg (arcMean_nonneg_of_le hAB.le f r) _) harc hp.le
    calc DiskHardySpace.radialMean p g r
        ≤ ((B - A) / (2 * Real.pi)) * arcMean p A B f r := hg_radial r hr
      _ ≤ ((B - A) / (2 * Real.pi)) * arcSemiDist (ENNReal.ofReal p) A B f ^ p :=
          mul_le_mul_of_nonneg_left hmean_le hba_pos.le
      _ = (((B - A) / (2 * Real.pi)) ^ (1 / p) * arcSemiDist (ENNReal.ofReal p) A B f) ^ p := by
          rw [Real.mul_rpow (Real.rpow_nonneg hba_pos.le _) (arcSemiDist_nonneg_of_mem f),
            ← Real.rpow_mul hba_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  · have h1q : ¬ (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      intro hle; apply hp1
      simpa [ENNReal.toReal_ofReal hp.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    have hbound : ‖g‖ ≤ (((B - A) / (2 * Real.pi)) *
        arcSemiDist (ENNReal.ofReal p) A B f) ^ (1 / p) := by
      refine g.norm_le_of_forall_radialMean_le (Real.rpow_nonneg (mul_nonneg hba_pos.le
        (arcSemiDist_nonneg_of_mem f)) _) fun r hr ↦ ?_
      have harc := arcMean_le_arcSemiDist_of_mem (A := A) (B := B) (f := f)
        ENNReal.ofReal_ne_top h1q hr
      rw [ENNReal.toReal_ofReal hp.le] at harc
      calc DiskHardySpace.radialMean p g r
          ≤ ((B - A) / (2 * Real.pi)) * arcMean p A B f r := hg_radial r hr
        _ ≤ ((B - A) / (2 * Real.pi)) * arcSemiDist (ENNReal.ofReal p) A B f :=
            mul_le_mul_of_nonneg_left harc hba_pos.le
        _ = ((((B - A) / (2 * Real.pi)) * arcSemiDist (ENNReal.ofReal p) A B f) ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul (mul_nonneg hba_pos.le (arcSemiDist_nonneg_of_mem f)),
              one_div_mul_cancel hp.ne', Real.rpow_one]
    calc ‖g‖ ^ p
        ≤ ((((B - A) / (2 * Real.pi)) * arcSemiDist (ENNReal.ofReal p) A B f) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (DiskHardyFSpace.norm_nonneg g) hbound hp.le
      _ = ((B - A) / (2 * Real.pi)) * arcSemiDist (ENNReal.ofReal p) A B f := by
          rw [← Real.rpow_mul (mul_nonneg hba_pos.le (arcSemiDist_nonneg_of_mem f)),
            one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma continuous_toDiskHardy_aux (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (hAB2 : 2 * Real.pi ≤ B - A) :
    Continuous fun f : LocalizedHardySpace (ENNReal.ofReal p) A B ↦
      DiskHardyFSpace.mkOfDifferentiableOn f f.differentiableOn
        (satisfiesHardyBound_of_fullArc hAB2 f) := by
  have hp : (0 : ℝ) < p := Fact.out
  rw [continuous_iff_continuousAt]; intro f₀
  rw [ContinuousAt, DiskHardyFSpace.tendsto_iff_norm_sub_tendsto_zero]
  have ha_t : Tendsto (fun f : LocalizedHardySpace (ENNReal.ofReal p) A B ↦
      arcSemiDist (ENNReal.ofReal p) A B (f - f₀)) (𝓝 f₀) (𝓝 0) :=
    (tendsto_iff.mp (tendsto_id (x := 𝓝 f₀))).1
  let toD : LocalizedHardySpace (ENNReal.ofReal p) A B → DiskHardyFSpace p := fun f ↦
    DiskHardyFSpace.mkOfDifferentiableOn f f.differentiableOn
      (satisfiesHardyBound_of_fullArc hAB2 f)
  change Tendsto (fun f ↦ ‖toD f - toD f₀‖) (𝓝 f₀) (𝓝 0)
  have hsub_eq : ∀ f : LocalizedHardySpace (ENNReal.ofReal p) A B,
      toD f - toD f₀ = toD (f - f₀) := fun f ↦ DiskHardyFSpace.ext fun z hz ↦ by
    dsimp [toD]
    rw [DiskHardyFSpace.sub_apply, DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, sub_apply]
  by_cases hp1 : 1 ≤ p
  · refine squeeze_zero (fun f ↦ DiskHardyFSpace.norm_nonneg _) (fun f ↦ ?_)
      (by simpa only [mul_zero] using ha_t.const_mul (((B - A) / (2 * Real.pi)) ^ (1 / p)))
    rw [hsub_eq]
    exact (norm_toDiskHardy_le hAB2 (f - f₀)).1 hp1
  · have hmul_t : Tendsto (fun f : LocalizedHardySpace (ENNReal.ofReal p) A B ↦
        ((B - A) / (2 * Real.pi)) * arcSemiDist (ENNReal.ofReal p) A B (f - f₀)) (𝓝 f₀) (𝓝 0) := by
      simpa only [mul_zero] using ha_t.const_mul ((B - A) / (2 * Real.pi))
    have hpow_t : Tendsto (fun f : LocalizedHardySpace (ENNReal.ofReal p) A B ↦
        (((B - A) / (2 * Real.pi)) * arcSemiDist (ENNReal.ofReal p) A B (f - f₀)) ^ (1 / p))
        (𝓝 f₀) (𝓝 0) := by
      have hcomp := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).tendsto 0).comp hmul_t
      have hpow0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (one_div_ne_zero hp.ne')
      rw [hpow0] at hcomp
      exact hcomp
    refine squeeze_zero (fun f ↦ DiskHardyFSpace.norm_nonneg _) (fun f ↦ ?_) hpow_t
    rw [hsub_eq]
    have hle := (norm_toDiskHardy_le hAB2 (f - f₀)).2 hp1
    calc ‖toD (f - f₀)‖
        = (‖toD (f - f₀)‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (DiskHardyFSpace.norm_nonneg _), mul_one_div_cancel hp.ne',
            Real.rpow_one]
      _ ≤ (((B - A) / (2 * Real.pi)) * arcSemiDist (ENNReal.ofReal p) A B (f - f₀)) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (DiskHardyFSpace.norm_nonneg _) _) hle
            (one_div_nonneg.mpr hp.le)

/-- Continuous `ℂ`-linear equivalence
`LocalizedHardySpace (ENNReal.ofReal p) A B ≃L[ℂ] DiskHardyFSpace p` whenever `2 * Real.pi ≤ B - A`
and `0 < p < ∞`. -/
noncomputable def equivDiskHardy (p : ℝ) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (hAB2 : 2 * Real.pi ≤ B - A) :
    LocalizedHardySpace (ENNReal.ofReal p) A B ≃L[ℂ] DiskHardyFSpace p where
  toFun f := DiskHardyFSpace.mkOfDifferentiableOn f f.differentiableOn
    (by exact satisfiesHardyBound_of_fullArc hAB2 f)
  map_add' f g := DiskHardyFSpace.ext fun z hz ↦ by
    rw [DiskHardyFSpace.add_apply, DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, add_apply]
  map_smul' c f := DiskHardyFSpace.ext fun z hz ↦ by
    rw [RingHom.id_apply, DiskHardyFSpace.smul_apply,
      DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, smul_apply]
  invFun := ofDiskHardy p A B
  left_inv f := ext fun z hz ↦ by
    rw [ofDiskHardy_apply, DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
  right_inv f := DiskHardyFSpace.ext fun z hz ↦ by
    rw [DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, ofDiskHardy_apply]
  continuous_toFun := by exact continuous_toDiskHardy_aux p A B hAB2
  continuous_invFun := (ofDiskHardy p A B).continuous

private lemma norm_le_arcSemiDist_of_fullArc {A B : ℝ} [Fact (A < B)]
    (hAB2 : 2 * Real.pi ≤ B - A) (f : LocalizedHardySpace ⊤ A B)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ arcSemiDist ⊤ A B f := by
  rcases eq_or_lt_of_le (_root_.norm_nonneg z) with hz0 | hz0
  · have hzeq : z = 0 := norm_eq_zero.mp hz0.symm
    subst hzeq
    have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have hle : ‖f 0‖ ≤ arcSup A B f 0 := by
      have hAB : A < B := Fact.out
      rw [arcSup_def]
      refine le_csSup (arcSup_bddAbove_of_continuousOn f.continuousOn h0mem)
        ⟨A, left_mem_Icc.mpr hAB.le, by simp⟩
    exact hle.trans (arcSup_le_arcSemiDist_of_mem h0mem)
  · have hr_mem : ‖z‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨_root_.norm_nonneg z, mem_ball_zero_iff.mp hz⟩
    let θ : ℝ := Complex.arg z
    have hθ_eq : (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z :=
      Complex.norm_mul_exp_arg_mul_I z
    let k : ℤ := ⌈(A - θ) / (2 * Real.pi)⌉
    let θ' : ℝ := θ + (k : ℝ) * (2 * Real.pi)
    have hθ'_mem : θ' ∈ Set.Icc A B := by
      have hk_ge : (A - θ) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
      have hk_lt : (k : ℝ) < (A - θ) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
      have h1 : A ≤ θ' := by
        have hm := mul_le_mul_of_nonneg_right hk_ge Real.two_pi_pos.le
        rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hm; dsimp [θ']; linarith
      have h2 : θ' < A + 2 * Real.pi := by
        have hm := mul_lt_mul_of_pos_right hk_lt Real.two_pi_pos
        rw [add_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne', one_mul] at hm; dsimp [θ']; linarith
      exact ⟨h1, h2.le.trans (by linarith)⟩
    have hzeq : (‖z‖ : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)) = z := by
      dsimp [θ']; push_cast
      rw [mul_add, Complex.exp_add,
        show Complex.I * ((k : ℂ) * (2 * Real.pi)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_comm Complex.I (θ : ℂ)]
      exact hθ_eq
    have hle : ‖f z‖ ≤ arcSup A B f ‖z‖ := by
      rw [arcSup_def]
      exact le_csSup (arcSup_bddAbove_of_continuousOn f.continuousOn hr_mem)
        ⟨θ', hθ'_mem, congrArg (‖f ·‖) hzeq⟩
    exact hle.trans (arcSup_le_arcSemiDist_of_mem hr_mem)

private lemma isBounded_of_fullArc {A B : ℝ} [Fact (A < B)]
    (hAB2 : 2 * Real.pi ≤ B - A) (f : LocalizedHardySpace ⊤ A B) :
    IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) f :=
  isBoundedHolomorphicOn_iff.mpr ⟨f.differentiableOn, arcSemiDist ⊤ A B f,
    arcSemiDist_nonneg_of_mem f, fun _ hz ↦ norm_le_arcSemiDist_of_fullArc hAB2 f hz⟩

private lemma continuous_toHInfty_aux (A B : ℝ) [Fact (A < B)] (hAB2 : 2 * Real.pi ≤ B - A) :
    Continuous fun f : LocalizedHardySpace ⊤ A B ↦
      toHInftyBanachAlg (isBounded_of_fullArc hAB2 f) := by
  rw [continuous_iff_continuousAt]; intro f₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have ha_t : Tendsto (fun f : LocalizedHardySpace ⊤ A B ↦ arcSemiDist ⊤ A B (f - f₀))
      (𝓝 f₀) (𝓝 0) := (tendsto_iff.mp (tendsto_id (x := 𝓝 f₀))).1
  filter_upwards [Metric.tendsto_nhds.mp ha_t ε hε] with f hf
  have hfa : arcSemiDist ⊤ A B (f - f₀) < ε := by
    change |arcSemiDist ⊤ A B ⇑(f - f₀) - 0| < ε at hf
    rwa [sub_zero, abs_of_nonneg (arcSemiDist_nonneg_of_mem (f - f₀))] at hf
  rw [Subtype.dist_eq, dist_eq_norm]
  have hnorm_le : ‖(toHInftyBanachAlg (isBounded_of_fullArc hAB2 f)).val -
      (toHInftyBanachAlg (isBounded_of_fullArc hAB2 f₀)).val‖ ≤ arcSemiDist ⊤ A B (f - f₀) := by
    have hle : ∀ z : Metric.ball (0 : ℂ) 1,
        ‖((toHInftyBanachAlg (isBounded_of_fullArc hAB2 f)).val -
          (toHInftyBanachAlg (isBounded_of_fullArc hAB2 f₀)).val) z‖ ≤
        arcSemiDist ⊤ A B (f - f₀) := by
      rintro ⟨z, hz⟩
      change ‖(toHInftyBanachAlg (isBounded_of_fullArc hAB2 f)).val ⟨z, hz⟩ -
        (toHInftyBanachAlg (isBounded_of_fullArc hAB2 f₀)).val ⟨z, hz⟩‖ ≤
        arcSemiDist ⊤ A B (f - f₀)
      rw [coe_toHInftyBanachAlg_apply, coe_toHInftyBanachAlg_apply, ← sub_apply f f₀ z]
      exact norm_le_arcSemiDist_of_fullArc hAB2 (f - f₀) hz
    exact (BoundedContinuousFunction.norm_le (arcSemiDist_nonneg_of_mem (f - f₀))).mpr hle
  exact hnorm_le.trans_lt hfa

/-- Continuous `ℂ`-linear equivalence
`LocalizedHardySpace ⊤ A B ≃L[ℂ] HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` whenever
`2 * Real.pi ≤ B - A`. -/
noncomputable def equivHInfty (A B : ℝ) [Fact (A < B)]
    (hAB2 : 2 * Real.pi ≤ B - A) :
    LocalizedHardySpace ⊤ A B ≃L[ℂ] HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  let toCLM : LocalizedHardySpace ⊤ A B →L[ℂ] HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    { toFun := fun f ↦ toHInftyBanachAlg (by exact isBounded_of_fullArc hAB2 f)
      map_add' := fun f g ↦ by ext ⟨z, hz⟩; simp [coe_toHInftyBanachAlg_apply]
      map_smul' := fun c f ↦ by ext ⟨z, hz⟩; simp [coe_toHInftyBanachAlg_apply]
      cont := by exact continuous_toHInfty_aux A B hAB2 }
  { toLinearEquiv :=
      { toFun := toCLM
        map_add' := toCLM.map_add
        map_smul' := toCLM.map_smul
        invFun := ofHInfty A B
        left_inv := fun f ↦ ext fun z hz ↦ by
          change ofHInfty A B (toHInftyBanachAlg (isBounded_of_fullArc hAB2 f)) z = f z
          rw [ofHInfty_apply_of_mem A B _ hz, coe_toHInftyBanachAlg_apply]
        right_inv := fun F ↦ by
          ext ⟨z, hz⟩
          change (toHInftyBanachAlg (isBounded_of_fullArc hAB2 (ofHInfty A B F))).val ⟨z, hz⟩ =
            F.val ⟨z, hz⟩
          rw [coe_toHInftyBanachAlg_apply, ofHInfty_apply_of_mem A B F hz] }
    continuous_toFun := toCLM.continuous
    continuous_invFun := (ofHInfty A B).continuous }

end Embeddings

/-! ### Section 3: Monomials, Nontriviality, and Taylor Coefficient Functionals -/

section MonomialsAndTaylor

/-- The canonical analytic monomial `z ↦ z ^ n` in `LocalizedHardySpace p A B` (canonically `0`
outside `Metric.ball (0 : ℂ) 1`). -/
noncomputable def monomial (p : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)] (n : ℕ) :
    LocalizedHardySpace p A B :=
  toSmaller p ⊤ A B le_top (ofHInfty A B (hInftyCoord ^ n))

@[simp]
theorem monomial_apply_of_mem (p : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)] (n : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : monomial p A B n z = z ^ n := by
  rw [monomial, toSmaller_apply, ofHInfty_apply_of_mem A B _ hz]
  induction n with
  | zero =>
    change ((1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)).val ⟨z, hz⟩) = z ^ 0
    simp
  | succ n ih =>
    change ((hInftyCoord ^ n * hInftyCoord).val ⟨z, hz⟩) = z ^ (n + 1)
    rw [Subalgebra.coe_mul, FunLike.coe_mul, Pi.mul_apply, ih, coe_hInftyCoord_apply, pow_succ]

@[simp]
theorem monomial_apply_of_notMem (p : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)] (n : ℕ)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : monomial p A B n z = 0 :=
  (monomial p A B n).eq_zero_of_notMem hz

/-- `LocalizedHardySpace p A B` is nontrivial for all `0 < p ≤ ∞` and `A < B`. -/
instance nontrivial (p : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)] :
    Nontrivial (LocalizedHardySpace p A B) := by
  refine ⟨⟨monomial p A B 0, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun f : LocalizedHardySpace p A B ↦ f 0) h
  rw [monomial_apply_of_mem p A B 0 (mem_ball_self zero_lt_one), pow_zero, zero_apply] at h0
  exact one_ne_zero h0

private lemma taylorCoeff_continuous_aux (p : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (n : ℕ) : Continuous (fun f : LocalizedHardySpace p A B ↦
      ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0) := by
  have ht_loc := tendsto_iteratedDeriv_of_tendsto
    (tendsto_id (x := 𝓝 (0 : LocalizedHardySpace p A B))) n
  have hzero : ContinuousAt (fun f : LocalizedHardySpace p A B ↦
      ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0) 0 :=
    (ht_loc.tendsto_at (mem_ball_self zero_lt_one)).const_mul ((n.factorial : ℂ)⁻¹)
  refine continuous_iff_continuousAt.mpr fun f₀ ↦ ?_
  have hshift : Tendsto (fun f : LocalizedHardySpace p A B ↦ f - f₀) (𝓝 f₀) (𝓝 0) := by
    have hc : Continuous (fun f : LocalizedHardySpace p A B ↦ f - f₀) := by fun_prop
    simpa only [sub_self] using hc.tendsto f₀
  have hdiff : Tendsto (fun f : LocalizedHardySpace p A B ↦
      ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (f - f₀) 0) (𝓝 f₀) (𝓝 0) := by
    have hc := hzero.tendsto.comp hshift
    have hz0 : (⇑(0 : LocalizedHardySpace p A B) : ℂ → ℂ) = 0 := rfl
    simpa [Function.comp_def, hz0] using hc
  have hlin : ∀ f : LocalizedHardySpace p A B,
      ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 =
        ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (f - f₀) 0 +
          ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f₀ 0 := fun f ↦ by
    have heq : (⇑f : ℂ → ℂ) = ⇑(f - f₀) + ⇑f₀ := funext fun z ↦ by
      rw [Pi.add_apply, sub_apply, sub_add_cancel]
    have ha1 : ContDiffAt ℂ n (⇑(f - f₀)) 0 :=
      ((f - f₀).analyticAt (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
    have ha2 : ContDiffAt ℂ n (⇑f₀) 0 :=
      (f₀.analyticAt (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
    rw [heq, iteratedDeriv_add ha1 ha2, mul_add]
  rw [ContinuousAt]
  simpa only [zero_add] using (hdiff.add_const (((n.factorial : ℂ)⁻¹) * iteratedDeriv n f₀ 0)).congr
    fun f ↦ (hlin f).symm

/-- Continuous complex-linear `n`-th Taylor coefficient functional at `0` on
`LocalizedHardySpace p A B`. -/
noncomputable def taylorCoeffCLM (p : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (n : ℕ) : LocalizedHardySpace p A B →L[ℂ] ℂ where
  toFun f := ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0
  map_add' f g := by
    rw [show (⇑(f + g) : ℂ → ℂ) = (⇑f : ℂ → ℂ) + (⇑g : ℂ → ℂ) from
          funext fun z ↦ add_apply f g z,
      iteratedDeriv_add ((f.analyticAt (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top)
        ((g.analyticAt (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top), mul_add]
  map_smul' c f := by
    rw [show (⇑(c • f) : ℂ → ℂ) = fun z : ℂ ↦ c * f z from funext fun z ↦ smul_apply c f z,
      iteratedDeriv_const_mul_field]
    simp only [RingHom.id_apply, smul_eq_mul]; ring
  cont := by exact taylorCoeff_continuous_aux p A B n

/-- Formula for `taylorCoeffCLM p A B n f` as `(n!)⁻¹ * iteratedDeriv n f 0`. -/
theorem taylorCoeffCLM_eq_iteratedDeriv (p : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (n : ℕ) (f : LocalizedHardySpace p A B) :
    taylorCoeffCLM p A B n f = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 := rfl

/-- The `n`-th Taylor coefficient of `monomial p A B m` is `1` if `n = m` and `0` otherwise. -/
theorem taylorCoeffCLM_monomial (p : ℝ≥0∞) (A B : ℝ) [Fact (0 < p)] [Fact (A < B)] (n m : ℕ) :
    taylorCoeffCLM p A B n (monomial p A B m) = if n = m then 1 else 0 := by
  have hev : (monomial p A B m : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ m) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun _ hz ↦ monomial_apply_of_mem p A B m hz
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq n, iteratedDeriv_fun_pow_zero]
  by_cases h : n = m
  · subst h; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp [h]

private lemma cast_descFactorial_mul_factorial' (k n : ℕ) :
    (((k + n).descFactorial n : ℕ) : ℂ) * (k.factorial : ℂ) = ((k + n).factorial : ℂ) := by
  have h := Nat.factorial_mul_descFactorial (n := k + n) (k := n) (Nat.le_add_left n k)
  rw [Nat.add_sub_cancel, mul_comm] at h; exact_mod_cast h

/-- Taylor coefficient formula for `mkOfDifferentiableOn (iteratedDeriv n f)`:
`taylorCoeffCLM p A B k (mkOfDifferentiableOn (iteratedDeriv n f) _ hb)` equals
`((k + n).descFactorial n) * taylorCoeffCLM p A B (k + n) f`. -/
theorem taylorCoeffCLM_succ_iteratedDeriv {p : ℝ≥0∞} {A B : ℝ} [Fact (0 < p)] [Fact (A < B)]
    (f : LocalizedHardySpace p A B) (n k : ℕ)
    (hb : SatisfiesBound p A B (iteratedDeriv n f)) :
    taylorCoeffCLM p A B k
        (mkOfDifferentiableOn (iteratedDeriv n f) (f.differentiableOn_iteratedDeriv n) hb) =
      (((k + n).descFactorial n : ℕ) : ℂ) * taylorCoeffCLM p A B (k + n) f := by
  have hev : (mkOfDifferentiableOn (iteratedDeriv n f)
      (f.differentiableOn_iteratedDeriv n) hb : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv n f :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun _ hz ↦ mkOfDifferentiableOn_apply_of_mem _ hb hz
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq k, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate,
    taylorCoeffCLM_eq_iteratedDeriv]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkn0 : ((k + n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + n))
  have hfac := cast_descFactorial_mul_factorial' k n
  calc ((k.factorial : ℂ)⁻¹) * iteratedDeriv (k + n) f 0
      = (((k + n).descFactorial n : ℕ) : ℂ) * ((k + n).factorial : ℂ)⁻¹ *
          iteratedDeriv (k + n) f 0 := by rw [← hfac]; field_simp [hk0, hkn0]
    _ = (((k + n).descFactorial n : ℕ) : ℂ) *
          (((k + n).factorial : ℂ)⁻¹ * iteratedDeriv (k + n) f 0) := by ring

/-- First-derivative shift formula for `taylorCoeffCLM`: if `deriv f` satisfies
`SatisfiesBound p A B`, then the `k`-th Taylor coefficient of `mkOfDifferentiableOn (deriv f) _ hb`
equals `(k + 1) * taylorCoeffCLM p A B (k + 1) f`. -/
theorem taylorCoeffCLM_deriv {p : ℝ≥0∞} {A B : ℝ} [Fact (0 < p)] [Fact (A < B)]
    (f : LocalizedHardySpace p A B) (k : ℕ) (hb : SatisfiesBound p A B (deriv f)) :
    taylorCoeffCLM p A B k
        (mkOfDifferentiableOn (deriv f)
          (DifferentiableOn.deriv f.differentiableOn Metric.isOpen_ball) hb) =
      ((k + 1 : ℕ) : ℂ) * taylorCoeffCLM p A B (k + 1) f := by
  have hev : (mkOfDifferentiableOn (deriv f)
      (DifferentiableOn.deriv f.differentiableOn Metric.isOpen_ball) hb :
      ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 1 f :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦ by
      rw [mkOfDifferentiableOn_apply_of_mem _ hb hz, iteratedDeriv_one]
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq k]
  have h1 := taylorCoeffCLM_succ_iteratedDeriv f 1 k (by simpa only [iteratedDeriv_one] using hb)
  have hev1 : (mkOfDifferentiableOn (iteratedDeriv 1 f) (f.differentiableOn_iteratedDeriv 1)
      (by simpa only [iteratedDeriv_one] using hb) : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 1 f :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun _ hz ↦ mkOfDifferentiableOn_apply_of_mem _ _ hz
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev1.iteratedDeriv_eq k] at h1; simpa using h1

end MonomialsAndTaylor

end LocalizedHardySpace

end Complex
