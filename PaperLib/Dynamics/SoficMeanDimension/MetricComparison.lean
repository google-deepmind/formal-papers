module

public import PaperLib.Dynamics.SoficMeanDimension.MetricMeanDim

import PaperLib.Topology.Dimension.EuclideanDimension
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Order.Lattice

/-!
# Metric Comparison Inequality for Sofic Mean Dimension

This module proves Hanfeng Li's fundamental comparison inequality (`[Li13, Thm 6.1]`) between
sofic mean dimension and sofic metric mean dimension: for every continuous action of a group $G$ on
a compact topological space $X$ and every sequence of permutations
$\sigma_i : G \to \mathrm{Sym}(d_i)$ with positive degrees $d_i > 0$,
$$
  \mathrm{mdim}_\Sigma(X, G; \rho) \le \underline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, G; \rho)
$$
for every compatible metric $\rho$ on $X$
(`Dynamics.soficMeanDimWith_le_soficLowerMetricMeanDimWith`), and consequently
$\mathrm{mdim}_\Sigma(X, G) \le \mathrm{mdim}_{\Sigma,\mathrm{M}}(X, G)$
(`Dynamics.soficMeanDim_le_soficMetricMeanDim`).

## Main declarations

- `Dynamics.soficMeanDimWith_le_soficLowerMetricMeanDimWith`: metric-dependent comparison
  $\mathrm{mdim}_\Sigma(X, \rho) \le \underline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, \rho)$
  for every compatible metric $\rho$ on a compact space $X$ with positive approximation degrees.
- `Dynamics.soficMeanDimWith_le_soficUpperMetricMeanDimWith`: metric-dependent upper metric mean
  dimension bound
  $\mathrm{mdim}_\Sigma(X, \rho) \le \overline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, \rho)$.
- `Dynamics.soficMeanDim_le_soficMetricMeanDim`: intrinsic comparison
  $\mathrm{mdim}_\Sigma(X) \le \mathrm{mdim}_{\Sigma,\mathrm{M}}(X)$.

## References

* Xianqiang Li, Zhuowei Liu, *A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the
  Sofic Approximation*, arXiv:2607.21398 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal Topology

namespace Dynamics

section RetractionHelpers

private noncomputable def distToInt (w : ℝ) : ℝ := |w - (round w : ℝ)|

private lemma distToInt_nonneg (w : ℝ) : 0 ≤ distToInt w := abs_nonneg _

private lemma distToInt_le_half (w : ℝ) : distToInt w ≤ 1 / 2 := abs_sub_round w

private lemma distToInt_le_abs_sub_int (w : ℝ) (z : ℤ) : distToInt w ≤ |w - (z : ℝ)| :=
  round_le w z

private lemma distToInt_eq_on_Icc (m : ℤ) {w : ℝ}
    (hw1 : (m : ℝ) - 1 / 2 ≤ w) (hw2 : w ≤ (m : ℝ) + 1 / 2) :
    distToInt w = |w - (m : ℝ)| := by
  refine le_antisymm (distToInt_le_abs_sub_int w m) ?_
  rcases eq_or_lt_of_le hw2 with rfl | hlt
  · have hm : |((m : ℝ) + 1 / 2) - (m : ℝ)| = 1 / 2 := by
      have hsub : ((m : ℝ) + 1 / 2) - (m : ℝ) = 1 / 2 := by ring
      rw [hsub, abs_of_pos (by norm_num)]
    rw [hm]
    by_contra hlt'
    push Not at hlt'
    have hlt2 : |((m : ℝ) + 1 / 2) - (round ((m : ℝ) + 1 / 2) : ℝ)| < 1 / 2 := hlt'
    rw [abs_lt] at hlt2
    have h1 : (m : ℝ) < (round ((m : ℝ) + 1 / 2) : ℝ) := by linarith
    have h2 : (round ((m : ℝ) + 1 / 2) : ℝ) < ((m + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hi1 : m < round ((m : ℝ) + 1 / 2) := Int.cast_lt.mp h1
    have hi2 : round ((m : ℝ) + 1 / 2) < m + 1 := Int.cast_lt.mp h2
    omega
  · have hr : round w = m := round_eq_iff.mpr ⟨hw1, hlt⟩
    rw [distToInt, hr]

private lemma continuous_distToInt : Continuous distToInt := by
  rw [continuous_iff_continuousAt]
  intro w₀
  let m : ℤ := Int.floor w₀
  have hm_le : (m : ℝ) ≤ w₀ := Int.floor_le w₀
  have hlt_m1 : w₀ < (m : ℝ) + 1 := Int.lt_floor_add_one w₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (ε / 2) (1 / 4), lt_min (half_pos hε) (by norm_num), fun {w} hw ↦ ?_⟩
  have hw_abs : |w - w₀| < min (ε / 2) (1 / 4) := hw
  have hw_lt_e : |w - w₀| < ε := (abs_lt.mpr (abs_lt.mp hw_abs) : |w - w₀| < min (ε / 2) (1 / 4))
    |>.trans_le ((min_le_left _ _).trans (by linarith))
  have hw_lt_q : |w - w₀| < 1 / 4 := hw_abs.trans_le (min_le_right _ _)
  have hw_lo : (m : ℝ) - 1 / 2 ≤ w := by linarith [(abs_lt.mp hw_lt_q).1]
  have hw_hi : w ≤ (m : ℝ) + 3 / 2 := by linarith [(abs_lt.mp hw_lt_q).2]
  have hdiff_le : |distToInt w - distToInt w₀| ≤ |w - w₀| := by
    by_cases hw0_mid : w₀ ≤ (m : ℝ) + 1 / 2
    · have hw0_eq : distToInt w₀ = |w₀ - (m : ℝ)| :=
        distToInt_eq_on_Icc m (by linarith) hw0_mid
      by_cases hw_mid : w ≤ (m : ℝ) + 1 / 2
      · have hw_eq : distToInt w = |w - (m : ℝ)| := distToInt_eq_on_Icc m hw_lo hw_mid
        rw [hw_eq, hw0_eq]
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
      · push Not at hw_mid
        have hw_eq : distToInt w = |w - ((m + 1 : ℤ) : ℝ)| :=
          distToInt_eq_on_Icc (m + 1) (by push_cast; linarith) (by push_cast; linarith)
        have hw_lt_m1 : w < (m : ℝ) + 1 := by linarith [(abs_lt.mp hw_lt_q).2]
        have hw_eq' : distToInt w = (m : ℝ) + 1 - w := by
          rw [hw_eq, abs_of_nonpos (by push_cast; linarith)]; push_cast; ring
        have hw0_eq' : distToInt w₀ = w₀ - (m : ℝ) := by
          rw [hw0_eq, abs_of_nonneg (by linarith)]
        have h1 : distToInt w - distToInt w₀ ≤ |w - w₀| := by
          rw [hw_eq', hw0_eq']; linarith [le_abs_self (w - w₀)]
        have h2 : distToInt w₀ - distToInt w ≤ |w - w₀| := by
          rw [hw_eq', hw0_eq']; linarith [le_abs_self (w - w₀)]
        exact abs_sub_le_iff.mpr ⟨h1, h2⟩
    · push Not at hw0_mid
      have hw0_eq : distToInt w₀ = |w₀ - ((m + 1 : ℤ) : ℝ)| :=
        distToInt_eq_on_Icc (m + 1) (by push_cast; linarith) (by push_cast; linarith)
      by_cases hw_mid : (m : ℝ) + 1 / 2 ≤ w
      · have hw_eq : distToInt w = |w - ((m + 1 : ℤ) : ℝ)| :=
          distToInt_eq_on_Icc (m + 1) (by push_cast; linarith) (by push_cast; linarith)
        rw [hw_eq, hw0_eq]
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
      · push Not at hw_mid
        have hw_eq : distToInt w = |w - (m : ℝ)| :=
          distToInt_eq_on_Icc m hw_lo hw_mid.le
        have h1 : distToInt w - distToInt w₀ ≤ |w - w₀| := by
          have h0_eq : |w₀ - ((m + 1 : ℤ) : ℝ)| = (m : ℝ) + 1 - w₀ := by
            push_cast; rw [abs_of_nonpos (by linarith)]; ring
          have hw_ge : (m : ℝ) + 1 / 4 < w := by linarith [(abs_lt.mp hw_lt_q).1]
          have hw_eq' : |w - (m : ℝ)| = w - (m : ℝ) := abs_of_pos (by linarith)
          rw [hw_eq, hw0_eq, h0_eq, hw_eq']
          have : w - (m : ℝ) - ((m : ℝ) + 1 - w₀) ≤ w₀ - w := by linarith
          linarith [neg_le_abs (w - w₀), abs_sub_comm w w₀]
        have h2 : distToInt w₀ - distToInt w ≤ |w - w₀| := by
          have hle_m : distToInt w₀ ≤ |w₀ - (m : ℝ)| := distToInt_le_abs_sub_int w₀ m
          have hdiff : |w₀ - (m : ℝ)| - |w - (m : ℝ)| ≤ |w - w₀| :=
            (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq
              (by rw [sub_sub_sub_cancel_right]; exact abs_sub_comm _ _))
          rw [← hw_eq] at hdiff
          linarith
        exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  exact hdiff_le.trans_lt hw_lt_e

private noncomputable def retractUnit (w μ : ℝ) : ℝ :=
  (round w : ℝ) + max (-1 / 2) (min (1 / 2) ((w - (round w : ℝ)) / (2 * μ)))

private noncomputable def retractBranch (k : ℤ) (w μ : ℝ) : ℝ :=
  (k : ℝ) + max (-1 / 2) (min (1 / 2) ((w - (k : ℝ)) / (2 * μ)))

private lemma retractBranch_continuousAt (k : ℤ) (w₀ : ℝ) {μ₀ : ℝ} (hμ0 : 0 < μ₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ retractBranch k p.1 p.2) (w₀, μ₀) := by
  have hdiv : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - (k : ℝ)) / (2 * p.2)) (w₀, μ₀) :=
    (continuous_fst.sub continuous_const).continuousAt.div
      (continuous_const.mul continuous_snd).continuousAt (by positivity)
  have hmin : ContinuousAt (fun p : ℝ × ℝ ↦ min (1 / 2) ((p.1 - (k : ℝ)) / (2 * p.2)))
      (w₀, μ₀) :=
    continuous_min.continuousAt.comp (continuousAt_const.prodMk hdiv)
  have hmax : ContinuousAt (fun p : ℝ × ℝ ↦ max (-1 / 2)
      (min (1 / 2) ((p.1 - (k : ℝ)) / (2 * p.2)))) (w₀, μ₀) :=
    continuous_max.continuousAt.comp (continuousAt_const.prodMk hmin)
  exact continuousAt_const.add hmax

private lemma retractUnit_eq_retractBranch_on_Icc (m : ℤ) {w μ : ℝ}
    (hw1 : (m : ℝ) - 1 / 2 ≤ w) (hw2 : w ≤ (m : ℝ) + 1 / 2)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) :
    retractUnit w μ = retractBranch m w μ := by
  dsimp [retractUnit, retractBranch]
  rcases eq_or_lt_of_le hw1 with hlo | hlt_lo
  · have hr_le : (m - 1 : ℤ) ≤ round w ∧ round w ≤ m := by
      have h1' : m - 1 ≤ round w := by
        rw [round_eq]
        exact Int.le_floor.mpr (by push_cast; linarith)
      have h2' : round w ≤ m := by
        rw [round_eq]
        exact Int.floor_le_iff.mpr (by linarith)
      exact ⟨h1', h2'⟩
    have hcases : round w = m ∨ round w = m - 1 := by omega
    rcases hcases with hr | hr
    · rw [hr]
    · rw [hr, ← hlo]
      have hpos : (1 : ℝ) / 2 ≤ (((m : ℝ) - 1 / 2) - ((m : ℝ) - 1)) / (2 * μ) := by
        rw [show (m : ℝ) - 1 / 2 - ((m : ℝ) - 1) = 1 / 2 by ring, le_div_iff₀ (by positivity)]
        linarith
      have hneg : (((m : ℝ) - 1 / 2) - (m : ℝ)) / (2 * μ) ≤ -1 / 2 := by
        rw [show (m : ℝ) - 1 / 2 - (m : ℝ) = -1 / 2 by ring, div_le_iff₀ (by positivity)]
        linarith
      push_cast
      conv_lhs => rw [min_eq_left hpos, max_eq_right (by norm_num)]
      conv_rhs => rw [min_eq_right (hneg.trans (by norm_num)), max_eq_left hneg]
      ring
  · rcases eq_or_lt_of_le hw2 with hhi | hlt_hi
    · have hr_le : m ≤ round w ∧ round w ≤ m + 1 := by
        have h1 : m ≤ round w := by
          rw [round_eq]
          exact Int.le_floor.mpr (by linarith)
        have h2 : round w ≤ m + 1 := by
          rw [round_eq]
          exact Int.floor_le_iff.mpr (by push_cast; linarith)
        exact ⟨h1, h2⟩
      have hcases : round w = m ∨ round w = m + 1 := by omega
      rcases hcases with hr | hr
      · rw [hr]
      · rw [hr, hhi]
        have hpos : (1 : ℝ) / 2 ≤ (((m : ℝ) + 1 / 2) - (m : ℝ)) / (2 * μ) := by
          rw [show (m : ℝ) + 1 / 2 - (m : ℝ) = 1 / 2 by ring, le_div_iff₀ (by positivity)]
          linarith
        have hneg : (((m : ℝ) + 1 / 2) - ((m : ℝ) + 1)) / (2 * μ) ≤ -1 / 2 := by
          rw [show (m : ℝ) + 1 / 2 - ((m : ℝ) + 1) = -1 / 2 by ring, div_le_iff₀ (by positivity)]
          linarith
        push_cast
        conv_rhs => rw [min_eq_left hpos, max_eq_right (by norm_num)]
        conv_lhs => rw [min_eq_right (hneg.trans (by norm_num)), max_eq_left hneg]
        ring
    · have hr : round w = m := round_eq_iff.mpr ⟨hw1, hlt_hi⟩
      rw [hr]

private lemma continuousOn_retractUnit :
    ContinuousOn (fun p : ℝ × ℝ ↦ retractUnit p.1 p.2)
      (Set.univ ×ˢ Set.Ioc (0 : ℝ) (1 / 2)) := by
  intro ⟨w₀, μ₀⟩ hmem
  have hμ0 : 0 < μ₀ := hmem.2.1
  have hμ1 : μ₀ ≤ 1 / 2 := hmem.2.2
  let m : ℤ := Int.floor w₀
  have hm_le : (m : ℝ) ≤ w₀ := Int.floor_le w₀
  have hlt_m1 : w₀ < (m : ℝ) + 1 := Int.lt_floor_add_one w₀
  have hcont_m : ContinuousAt (fun p : ℝ × ℝ ↦ retractBranch m p.1 p.2) (w₀, μ₀) :=
    retractBranch_continuousAt m w₀ hμ0
  have hcont_m1 : ContinuousAt (fun p : ℝ × ℝ ↦ retractBranch (m + 1) p.1 p.2) (w₀, μ₀) :=
    retractBranch_continuousAt (m + 1) w₀ hμ0
  by_cases hlt : w₀ < (m : ℝ) + 1 / 2
  · have hev : ∀ᶠ p in 𝓝[Set.univ ×ˢ Set.Ioc (0 : ℝ) (1 / 2)] (w₀, μ₀),
        retractUnit p.1 p.2 = retractBranch m p.1 p.2 := by
      have h1 : Set.Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) ×ˢ Set.univ ∈ 𝓝 (w₀, μ₀) :=
        prod_mem_nhds (Ioo_mem_nhds (by linarith) hlt) univ_mem
      refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono h1 fun p hp hpS ↦ ?_)
      exact retractUnit_eq_retractBranch_on_Icc m hp.1.1.le hp.1.2.le hpS.2.1 hpS.2.2
    have hval : retractUnit w₀ μ₀ = retractBranch m w₀ μ₀ :=
      retractUnit_eq_retractBranch_on_Icc m (by linarith) hlt.le hμ0 hμ1
    exact (hcont_m.continuousWithinAt).congr_of_eventuallyEq hev hval
  · push Not at hlt
    rcases eq_or_lt_of_le hlt with heq | hgt
    · have hval_m : retractUnit w₀ μ₀ = retractBranch m w₀ μ₀ :=
        retractUnit_eq_retractBranch_on_Icc m (by linarith) heq.symm.le hμ0 hμ1
      have hval_m1 : retractUnit w₀ μ₀ = retractBranch (m + 1) w₀ μ₀ :=
        retractUnit_eq_retractBranch_on_Icc (m + 1) (by push_cast; linarith)
          (by push_cast; linarith) hμ0 hμ1
      rw [ContinuousWithinAt, tendsto_nhds]
      intro U hU hmemU
      have hn1 : (fun p : ℝ × ℝ ↦ retractBranch m p.1 p.2) ⁻¹' U ∈ 𝓝 (w₀, μ₀) :=
        hcont_m.preimage_mem_nhds (hU.mem_nhds (by simpa [← hval_m] using hmemU))
      have hn2 : (fun p : ℝ × ℝ ↦ retractBranch (m + 1) p.1 p.2) ⁻¹' U ∈ 𝓝 (w₀, μ₀) :=
        hcont_m1.preimage_mem_nhds (hU.mem_nhds (by simpa [← hval_m1] using hmemU))
      have hn3 : Set.Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 3 / 2) ×ˢ Set.univ ∈ 𝓝 (w₀, μ₀) :=
        prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem
      refine eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.mono (Filter.inter_mem hn1 (Filter.inter_mem hn2 hn3))
          fun p ⟨hp1, hp2, hp3⟩ hpS ↦ ?_)
      by_cases hpm : p.1 ≤ (m : ℝ) + 1 / 2
      · dsimp only
        rw [retractUnit_eq_retractBranch_on_Icc m hp3.1.1.le hpm hpS.2.1 hpS.2.2]
        exact hp1
      · push Not at hpm
        dsimp only
        rw [retractUnit_eq_retractBranch_on_Icc (m + 1) (by push_cast; linarith)
          (by push_cast; linarith [hp3.1.2]) hpS.2.1 hpS.2.2]
        exact hp2
    · have hev : ∀ᶠ p in 𝓝[Set.univ ×ˢ Set.Ioc (0 : ℝ) (1 / 2)] (w₀, μ₀),
          retractUnit p.1 p.2 = retractBranch (m + 1) p.1 p.2 := by
        have h1 : Set.Ioo ((m : ℝ) + 1 / 2) ((m : ℝ) + 3 / 2) ×ˢ Set.univ ∈ 𝓝 (w₀, μ₀) :=
          prod_mem_nhds (Ioo_mem_nhds hgt (by linarith)) univ_mem
        refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono h1 fun p hp hpS ↦ ?_)
        exact retractUnit_eq_retractBranch_on_Icc (m + 1)
          (by push_cast; linarith [hp.1.1]) (by push_cast; linarith [hp.1.2]) hpS.2.1 hpS.2.2
      have hval : retractUnit w₀ μ₀ = retractBranch (m + 1) w₀ μ₀ :=
        retractUnit_eq_retractBranch_on_Icc (m + 1)
          (by push_cast; linarith) (by push_cast; linarith) hμ0 hμ1
      exact (hcont_m1.continuousWithinAt).congr_of_eventuallyEq hev hval

private lemma abs_retractUnit_sub_le (w : ℝ) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) :
    |retractUnit w μ - w| ≤ 1 / 2 := by
  let r : ℝ := w - (round w : ℝ)
  have hr_abs : |r| ≤ 1 / 2 := abs_sub_round w
  have hr_bounds := abs_le.mp hr_abs
  have h2μ0 : 0 < 2 * μ := by positivity
  have h2μ1 : 2 * μ ≤ 1 := by linarith
  have heq : retractUnit w μ - w = max (-1 / 2) (min (1 / 2) (r / (2 * μ))) - r := by
    dsimp [retractUnit, r]; ring
  rw [heq]
  rcases le_or_gt 0 r with hr0 | hr0
  · have hle_div : r ≤ r / (2 * μ) := by
      rw [le_div_iff₀ h2μ0]
      nlinarith
    have hclamp_ge : r ≤ max (-1 / 2) (min (1 / 2) (r / (2 * μ))) :=
      le_max_of_le_right (le_min hr_bounds.2 hle_div)
    have hclamp_le : max (-1 / 2) (min (1 / 2) (r / (2 * μ))) ≤ 1 / 2 :=
      max_le (by norm_num) (min_le_left _ _)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hdiv_le : r / (2 * μ) ≤ r := by
      rw [div_le_iff₀ h2μ0]
      nlinarith
    have hclamp_le : max (-1 / 2) (min (1 / 2) (r / (2 * μ))) ≤ r :=
      max_le (by linarith [hr_bounds.1] : (-1 : ℝ) / 2 ≤ r) ((min_le_right _ _).trans hdiv_le)
    have hclamp_ge : -1 / 2 ≤ max (-1 / 2) (min (1 / 2) (r / (2 * μ))) := le_max_left _ _
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma retractUnit_mem_Icc (w : ℝ) {μ : ℝ} :
    retractUnit w μ ∈ Set.Icc ((round w : ℝ) - 1 / 2) ((round w : ℝ) + 1 / 2) := by
  dsimp [retractUnit]
  have h1 : -1 / 2 ≤ max (-1 / 2) (min (1 / 2) ((w - (round w : ℝ)) / (2 * μ))) := le_max_left _ _
  have h2 : max (-1 / 2) (min (1 / 2) ((w - (round w : ℝ)) / (2 * μ))) ≤ 1 / 2 :=
    max_le (by norm_num) (min_le_left _ _)
  exact ⟨by linarith, by linarith⟩

private lemma retractUnit_eq_half_int_of_le (w : ℝ) {μ : ℝ} (hμ0 : 0 < μ)
    (hdist : μ ≤ distToInt w) :
    ∃ m : ℤ, (round w - 1 ≤ m ∧ m ≤ round w) ∧ retractUnit w μ = (m : ℝ) + 1 / 2 := by
  dsimp [retractUnit]
  rcases le_or_gt 0 (w - (round w : ℝ)) with hpos | hneg
  · have hge : μ ≤ w - (round w : ℝ) := by
      rwa [distToInt, abs_of_nonneg hpos] at hdist
    have hdiv : 1 / 2 ≤ (w - (round w : ℝ)) / (2 * μ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine ⟨round w, ⟨by omega, le_rfl⟩, ?_⟩
    rw [min_eq_left hdiv, max_eq_right (by norm_num)]
  · have hle : w - (round w : ℝ) ≤ -μ := by
      rw [distToInt, abs_of_neg hneg] at hdist
      linarith
    have hdiv : (w - (round w : ℝ)) / (2 * μ) ≤ -1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine ⟨round w - 1, ⟨le_rfl, by omega⟩, ?_⟩
    rw [min_eq_right (hdiv.trans (by norm_num)), max_eq_left hdiv]
    push_cast; ring

end RetractionHelpers

section FiniteScaleComparison

private lemma exists_finset_open_ball_cover {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset X, C.Nonempty ∧ ∀ x : X, ∃ c ∈ C, ρ x c < r := by
  classical
  let B : X → Set X := fun c ↦ {x : X | ρ x c < r}
  have hBo : ∀ c : X, IsOpen (B c) := fun c ↦
    isOpen_lt (hρ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hBc : Set.univ ⊆ ⋃ c : X, B c := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by change ρ x x < r; rw [hρ.dist_self]; exact hr⟩
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover B hBo hBc
  have hC_ne : C.Nonempty := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exfalso; have := hC (Set.mem_univ (Classical.arbitrary X)); simp at this
    · exact hne
  refine ⟨C, hC_ne, fun x ↦ ?_⟩
  obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp (hC (Set.mem_univ x))
  exact ⟨c, hcC, hxc⟩

private lemma exists_maximal_isSeparatedWith {Y : Type*} [TopologicalSpace Y]
    {ρ' : Y → Y → ℝ} (hρ' : TopologicalSpace.IsContinuousPseudometricFn ρ')
    {S : Set Y} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset Y, (E : Set Y) ⊆ S ∧ IsSeparatedWith ρ' ε (E : Set Y) ∧
      (E.card : ℕ∞) = sepCardWith ρ' ε S ∧
      ∀ y ∈ S, ∃ x ∈ E, ρ' y x ≤ ε := by
  classical
  let B : Y → Set Y := fun x ↦ {y : Y | ρ' y x < ε / 2}
  have hB_open : ∀ x : Y, IsOpen (B x) := fun x ↦
    isOpen_lt (hρ'.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hB_cov : S ⊆ ⋃ x ∈ S, B x := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨x, hx, by change ρ' x x < ε / 2; rw [hρ'.dist_self]; positivity⟩
  obtain ⟨t_set, _, ht_fin, ht_cov⟩ :=
    hS.elim_finite_subcover_image (fun x _ ↦ hB_open x) hB_cov
  let t : Finset Y := ht_fin.toFinset
  have hM : ∀ E : Finset Y, (E : Set Y) ⊆ S → IsSeparatedWith ρ' ε (E : Set Y) →
      E.card ≤ t.card := fun E hES hsep ↦ by
    have hex : ∀ x ∈ E, ∃ c ∈ t, x ∈ B c := fun x hx ↦ by
      obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (ht_cov (hES hx))
      exact ⟨c, ht_fin.mem_toFinset.mpr hct, hxc⟩
    choose c hct hxc using fun x : E ↦ hex x.val x.property
    have hinj : ∀ x₁ x₂ : E, c x₁ = c x₂ → x₁ = x₂ := fun x₁ x₂ heq ↦ by
      by_contra hne
      have h1 : ρ' x₁.val (c x₁) < ε / 2 := hxc x₁
      have h2 : ρ' (c x₁) x₂.val < ε / 2 := by rw [hρ'.dist_comm]; exact heq ▸ hxc x₂
      linarith [hρ'.dist_triangle x₁.val (c x₁) x₂.val,
        (isSeparatedWith_iff.mp hsep) x₁.property x₂.property (Subtype.coe_ne_coe.mpr hne)]
    have hcard : E.attach.card ≤ t.card :=
      Finset.card_le_card_of_injOn c (fun x _ ↦ hct x) fun x₁ _ x₂ _ h ↦ hinj x₁ x₂ h
    simpa using hcard
  let Nset : Set ℕ := {n : ℕ | ∃ E : Finset Y, (E : Set Y) ⊆ S ∧
    IsSeparatedWith ρ' ε (E : Set Y) ∧ E.card = n}
  have hN_ne : Nset.Nonempty :=
    ⟨0, ∅, by simp, isSeparatedWith_iff.mpr fun _ h ↦ by simp at h, Finset.card_empty⟩
  have hN_bdd : BddAbove Nset := ⟨t.card, fun n ⟨E, hES, hsep, hn⟩ ↦ hn ▸ hM E hES hsep⟩
  obtain ⟨E, hES, hsep, hEcard⟩ := Nat.sSup_mem hN_ne hN_bdd
  refine ⟨E, hES, hsep, ?_, fun y hy ↦ ?_⟩
  · refine le_antisymm (finset_card_le_sepCardWith hES hsep) ?_
    rw [sepCardWith_def]
    refine iSup₂_le fun E' hE'S ↦ iSup_le fun hsep' ↦ ?_
    exact Nat.cast_le.mpr (hEcard.symm ▸ le_csSup hN_bdd ⟨E', hE'S, hsep', rfl⟩)
  · by_cases hyE : y ∈ E
    · exact ⟨y, hyE, by rw [hρ'.dist_self]; exact hε.le⟩
    · by_contra hfar
      push Not at hfar
      have hsep_ins : IsSeparatedWith ρ' ε ((insert y E : Finset Y) : Set Y) := by
        rw [isSeparatedWith_iff]
        intro a ha b hb hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haE <;> rcases hb with rfl | hbE
        · exact (hne rfl).elim
        · exact hfar b hbE
        · rw [hρ'.dist_comm]; exact hfar a haE
        · exact (isSeparatedWith_iff.mp hsep) haE hbE hne
      have hmem_ins : (insert y E).card ∈ Nset :=
        ⟨insert y E, by simp [Set.insert_subset_iff, hy, hES], hsep_ins, rfl⟩
      have hle_m := le_csSup hN_bdd hmem_ins
      rw [Finset.card_insert_of_notMem hyE, hEcard] at hle_m
      omega

private lemma unique_shift_close_to_grid {z W η : ℝ} {L : ℕ}
    (hW : 0 < W) (hη : 0 < η) (hL : 2 ≤ L) (hs₀ : 2 * η < W / (L : ℝ))
    {u₁ u₂ : Fin L}
    (h1 : W * distToInt ((z - (u₁.val : ℝ) * (W / (L : ℝ))) / W) ≤ η)
    (h2 : W * distToInt ((z - (u₂.val : ℝ) * (W / (L : ℝ))) / W) ≤ η) :
    u₁ = u₂ := by
  by_contra hne
  wlog hlt : u₁.val < u₂.val generalizing u₁ u₂
  · exact this h2 h1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
  let s₀ : ℝ := W / (L : ℝ)
  let w₁ : ℝ := (z - (u₁.val : ℝ) * s₀) / W
  let w₂ : ℝ := (z - (u₂.val : ℝ) * s₀) / W
  let m₁ : ℤ := round w₁
  let m₂ : ℤ := round w₂
  have h1' : |w₁ - (m₁ : ℝ)| ≤ η / W := (le_div_iff₀ hW).mpr (by
    change W * |w₁ - (m₁ : ℝ)| ≤ η at h1; rwa [mul_comm] at h1)
  have h2' : |w₂ - (m₂ : ℝ)| ≤ η / W := (le_div_iff₀ hW).mpr (by
    change W * |w₂ - (m₂ : ℝ)| ≤ η at h2; rwa [mul_comm] at h2)
  have hdiff : |(w₁ - w₂) - ((m₁ - m₂ : ℤ) : ℝ)| ≤ 2 * η / W := by
    have heq : (w₁ - w₂) - ((m₁ - m₂ : ℤ) : ℝ) = (w₁ - (m₁ : ℝ)) - (w₂ - (m₂ : ℝ)) := by
      push_cast; ring
    rw [heq]
    have htri := abs_sub (w₁ - (m₁ : ℝ)) (w₂ - (m₂ : ℝ))
    linarith [htri, h1', h2', show η / W + η / W = 2 * η / W by ring]
  have hw_eq : w₁ - w₂ = ((u₂.val : ℝ) - (u₁.val : ℝ)) / (L : ℝ) := by
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [w₁, w₂, s₀]
    field_simp [hW.ne', hL0]
    ring
  rw [hw_eq] at hdiff
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : 1 / (L : ℝ) ≤ ((u₂.val : ℝ) - (u₁.val : ℝ)) / (L : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hL_pos.le
    have : (u₁.val : ℝ) + 1 ≤ (u₂.val : ℝ) := by exact_mod_cast hlt
    linarith
  have hhi : ((u₂.val : ℝ) - (u₁.val : ℝ)) / (L : ℝ) ≤ 1 - 1 / (L : ℝ) := by
    rw [show 1 - 1 / (L : ℝ) = ((L : ℝ) - 1) / (L : ℝ) by field_simp [hL_pos.ne']]
    refine div_le_div_of_nonneg_right ?_ hL_pos.le
    have hu₂ : (u₂.val : ℝ) ≤ (L : ℝ) - 1 := by
      have : (u₂.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast u₂.isLt
      linarith
    have hu₁ : (0 : ℝ) ≤ (u₁.val : ℝ) := Nat.cast_nonneg _
    linarith
  have hge : 1 / (L : ℝ) ≤ |((u₂.val : ℝ) - (u₁.val : ℝ)) / (L : ℝ) - ((m₁ - m₂ : ℤ) : ℝ)| := by
    rcases le_or_gt (m₁ - m₂) 0 with hk0 | hk1
    · have hk0' : ((m₁ - m₂ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hk0
      rw [abs_of_nonneg (by linarith [div_pos one_pos hL_pos])]
      linarith
    · have hk1' : (1 : ℝ) ≤ ((m₁ - m₂ : ℤ) : ℝ) := by exact_mod_cast hk1
      rw [abs_of_nonpos (by linarith [show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity])]
      linarith
  have hle_tot : 1 / (L : ℝ) ≤ 2 * η / W := hge.trans hdiff
  have hs₀_le : W / (L : ℝ) ≤ 2 * η := by
    rw [div_le_iff₀ hL_pos]
    calc W = (1 / (L : ℝ)) * (W * (L : ℝ)) := by field_simp [hL_pos.ne']
      _ ≤ (2 * η / W) * (W * (L : ℝ)) := mul_le_mul_of_nonneg_right hle_tot (by positivity)
      _ = 2 * η * (L : ℝ) := by field_simp [hW.ne']
  linarith

private lemma widimWithBot_le_natLog_of_compact {X : Type*} [TopologicalSpace X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {d : ℕ} (hd : 0 < d) {Y : Set (Fin d → X)} (hY_comp : IsCompact Y)
    {M : ℕ} (hM : 1 ≤ M) (c : Fin M → X) {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ x y : X, ρ x y ≤ B)
    {ε : ℝ} (hε : 0 < ε) (hnet : ∀ x : X, ∃ m : Fin M, ρ x (c m) < ε / 8)
    {η : ℝ} (hη0 : 0 < η) (hη_lt : 6 * η ≤ ε / 8) :
    let L : ℕ := Nat.floor ((ε / 8) / (3 * η))
    2 ≤ L ∧
    (Y.Nonempty → ∃ E : Finset ↥Y,
      (E.card : ℕ∞) = sepCardWith (fun a b : ↥Y ↦ prodDistInfty ρ a.val b.val) η Set.univ ∧
      E.Nonempty ∧
      widimWithBot (fun a b : ↥Y ↦ prodDistInfty ρ a.val b.val) ε ≤
        ((Nat.log L (E.card * 2 ^ (d * M)) : ℕ∞) : WithBot ℕ∞)) := by
  classical
  let W : ℝ := ε / 8
  have hW_pos : 0 < W := by positivity
  let L : ℕ := Nat.floor (W / (3 * η))
  have hL_ge2 : 2 ≤ L := Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; dsimp [W]; linarith)
  refine ⟨hL_ge2, fun hY_ne ↦ ?_⟩
  have : Nonempty ↥Y := hY_ne.to_subtype
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hY_comp
  have hρY : TopologicalSpace.IsCompatibleMetric (fun a b : ↥Y ↦ prodDistInfty ρ a.val b.val) :=
    (hρ.prodDistInfty hd).comap Topology.IsEmbedding.subtypeVal
  have hρY_cont : TopologicalSpace.IsContinuousPseudometricFn
      (fun a b : ↥Y ↦ prodDistInfty ρ a.val b.val) :=
    TopologicalSpace.IsContinuousPseudometricFn.of_isCompatibleMetric hρY
  obtain ⟨E, _, hE_sep, hE_card, hE_cov⟩ :=
    exists_maximal_isSeparatedWith hρY_cont isCompact_univ hη0
  have hE_ne : E.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty ↥Y›
    obtain ⟨e₀, he₀, _⟩ := hE_cov y₀ (Set.mem_univ y₀)
    exact ⟨e₀, he₀⟩
  let N : ℕ := d * M
  have hN_pos : 0 < N := Nat.mul_pos hd hM
  let k : ℕ := Nat.log L (E.card * 2 ^ N)
  refine ⟨E, hE_card, hE_ne, ?_⟩
  rw [widimWithBot_eq_coe, WithBot.coe_le_coe]
  let eN : Fin d × Fin M ≃ Fin N := finProdFinEquiv
  let Φ : ↥Y → (Fin N → ℝ) := fun y j ↦ ρ (y.val (eN.symm j).1) (c (eN.symm j).2)
  have hΦ_cont : Continuous Φ := continuous_pi fun j ↦ by
    have h1 : Continuous fun y : ↥Y ↦ (y.val (eN.symm j).1, c (eN.symm j).2) :=
      ((continuous_apply (eN.symm j).1).comp continuous_subtypeVal).prodMk continuous_const
    exact hρ.continuous.comp h1
  have hΦ_mem : ∀ y : ↥Y, ∀ j : Fin N, Φ y j ∈ Set.Icc (0 : ℝ) B := fun y j ↦
    ⟨hρ.nonneg _ _, hB _ _⟩
  have hΦ_lip : ∀ y y' : ↥Y, ∀ j : Fin N,
      |Φ y j - Φ y' j| ≤ prodDistInfty ρ y.val y'.val := fun y y' j ↦ by
    let v := (eN.symm j).1
    let m := (eN.symm j).2
    have h1 : ρ (y.val v) (c m) - ρ (y'.val v) (c m) ≤ ρ (y.val v) (y'.val v) := by
      linarith [hρ.dist_triangle (y.val v) (y'.val v) (c m)]
    have h2 : ρ (y'.val v) (c m) - ρ (y.val v) (c m) ≤ ρ (y.val v) (y'.val v) := by
      rw [hρ.dist_comm (y.val v) (y'.val v)]
      linarith [hρ.dist_triangle (y'.val v) (y.val v) (c m)]
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (le_prodDistInfty ρ y.val y'.val v)
  have hΦ_sep : ∀ y y' : ↥Y, (∀ j : Fin N, |Φ y j - Φ y' j| < ε / 4) →
      prodDistInfty ρ y.val y'.val < ε := fun y y' hj ↦ by
    refine (prodDistInfty_lt_iff hd).mpr fun v ↦ ?_
    obtain ⟨m, hm⟩ := hnet (y.val v)
    have hj' := hj (eN (v, m))
    have hΦ1 : Φ y (eN (v, m)) = ρ (y.val v) (c m) := by simp [Φ]
    have hΦ2 : Φ y' (eN (v, m)) = ρ (y'.val v) (c m) := by simp [Φ]
    rw [hΦ1, hΦ2, abs_lt] at hj'
    have htri := hρ.dist_triangle (y.val v) (c m) (y'.val v)
    rw [hρ.dist_comm (c m) (y'.val v)] at htri
    linarith
  by_cases hkN : N ≤ k
  · let Q := Set.Icc (fun _ : Fin N ↦ (0 : ℝ)) (fun _ : Fin N ↦ B)
    have hQ_comp : CompactSpace Q := isCompact_iff_compactSpace.mp isCompact_Icc
    have hQ_ne : Nonempty Q := ⟨⟨0, fun _ ↦ le_rfl, fun _ ↦ zero_le_one.trans hB1⟩⟩
    have hQ_dim : coveringDim Q ≤ (k : WithBot ℕ∞) :=
      (coveringDim_Icc_const_le N 0 B).trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hkN))
    let fQ : ↥Y → Q := fun y ↦ ⟨Φ y, fun j ↦ (hΦ_mem y j).1, fun j ↦ (hΦ_mem y j).2⟩
    have hfQ_eps : IsEpsEmbeddingWith (fun a b : ↥Y ↦ prodDistInfty ρ a.val b.val) ε fQ :=
      ⟨hΦ_cont.subtype_mk _, fun y y' heq ↦ hΦ_sep y y' fun j ↦ by
        have hfeq : Φ y j = Φ y' j := congr_fun (congr_arg Subtype.val heq) j
        rw [hfeq, sub_self, abs_zero]
        positivity⟩
    exact sInf_le ⟨Q, inferInstance, hQ_comp, inferInstance, hQ_ne, fQ, hfQ_eps, hQ_dim⟩
  · push Not at hkN
    have hk_lt_N : k < N := hkN
    let s₀ : ℝ := W / (L : ℝ)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs₀_gt : 2 * η < s₀ := by
      have hL_le : (L : ℝ) ≤ W / (3 * η) := Nat.floor_le (by positivity)
      have h3 : 3 * η ≤ s₀ := by
        dsimp [s₀]
        rw [le_div_iff₀ hL_pos]
        exact (mul_le_mul_of_nonneg_left hL_le (by positivity)).trans_eq
          (by field_simp [hη0.ne'])
      linarith
    have hs₀_pos : 0 < s₀ := by positivity
    let d_grid (j_val z : ℝ) (u_j : Fin L) : ℝ :=
      W * distToInt ((z - (u_j.val : ℝ) * s₀) / W)
    let badPred : (Fin N → Fin L) → Prop := fun u ↦
      ∃ e ∈ E, ∃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1),
        ∀ j ∈ S, d_grid 0 (Φ e j) (u j) ≤ η
    let badU : Finset (Fin N → Fin L) :=
      @Finset.filter _ badPred (Classical.decPred badPred) Finset.univ
    have hmem_badU : ∀ u : Fin N → Fin L, u ∈ badU ↔ badPred u := fun u ↦ by
      dsimp [badU]
      rw [@Finset.mem_filter _ _ (Classical.decPred badPred)]
      exact and_iff_right (Finset.mem_univ u)
    have hbad_card : badU.card < Fintype.card (Fin N → Fin L) := by
      let fib (e : ↥Y) (S : Finset (Fin N)) : Finset (Fin N → Fin L) :=
        Finset.univ.filter fun u ↦ ∀ j ∈ S, d_grid 0 (Φ e j) (u j) ≤ η
      have hsub : badU ⊆ E.biUnion fun e ↦
          ((Finset.univ : Finset (Fin N)).powersetCard (k + 1)).biUnion fun S ↦ fib e S := by
        intro u hu
        obtain ⟨e, he, S, hS, hgrid⟩ := (hmem_badU u).mp hu
        exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr
          ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgrid⟩⟩⟩
      have hfib_le : ∀ e ∈ E, ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1),
          (fib e S).card ≤ L ^ (N - (k + 1)) := fun e _ S hS ↦ by
        have hScard : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
        have hinj : ∀ u₁ ∈ fib e S, ∀ u₂ ∈ fib e S,
            (fun j : {j : Fin N // j ∉ S} ↦ u₁ j.val) =
              (fun j : {j : Fin N // j ∉ S} ↦ u₂ j.val) → u₁ = u₂ := by
          intro u₁ hu₁ u₂ hu₂ heq
          ext j
          by_cases hj : j ∈ S
          · exact congrArg Fin.val (unique_shift_close_to_grid hW_pos hη0 hL_ge2 hs₀_gt
              ((Finset.mem_filter.mp hu₁).2 j hj) ((Finset.mem_filter.mp hu₂).2 j hj))
          · exact congrArg Fin.val (congrFun heq ⟨j, hj⟩)
        have h1 := Finset.card_le_card_of_injOn
          (fun (u : Fin N → Fin L) (j : {j : Fin N // j ∉ S}) ↦ u j.val)
          (fun _ _ ↦ Finset.mem_univ _) hinj
        have hcompl : Fintype.card {j : Fin N // j ∉ S} = N - (k + 1) := by
          rw [Fintype.card_subtype]
          have hfin_eq : (Finset.univ.filter fun j : Fin N ↦ j ∉ S) = Finset.univ \ S := by
            ext j; simp
          have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
          rw [Finset.card_univ, Fintype.card_fin, hScard] at hsum
          have : (Finset.univ.filter fun j : Fin N ↦ j ∉ S).card = (Finset.univ \ S).card := by
            rw [hfin_eq]
          omega
        refine h1.trans_eq ?_
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcompl]
      have hpow_le : ((Finset.univ : Finset (Fin N)).powersetCard (k + 1)).card ≤ 2 ^ N := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_two_pow N (k + 1))
      have hcard_le1 : badU.card ≤
          E.card * ((Finset.univ : Finset (Fin N)).powersetCard (k + 1)).card *
            L ^ (N - (k + 1)) := by
        calc badU.card
            ≤ ∑ e ∈ E, ((((Finset.univ : Finset (Fin N)).powersetCard (k + 1)).biUnion
                fun S ↦ fib e S)).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ e ∈ E, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1),
                (fib e S).card := Finset.sum_le_sum fun e _ ↦ Finset.card_biUnion_le
          _ ≤ ∑ e ∈ E, ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1),
                L ^ (N - (k + 1)) :=
              Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun S hS ↦ hfib_le e he S hS
          _ = E.card * ((Finset.univ : Finset (Fin N)).powersetCard (k + 1)).card *
                L ^ (N - (k + 1)) := by
              simp [Finset.sum_const, mul_assoc]
      have hcard_le2 : badU.card ≤ E.card * 2 ^ N * L ^ (N - (k + 1)) :=
        hcard_le1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le))
      have hlog_lt : E.card * 2 ^ N < L ^ (k + 1) :=
        Nat.lt_pow_succ_log_self (by omega : 1 < L) (E.card * 2 ^ N)
      have hL_pow_pos : 0 < L ^ (N - (k + 1)) := pow_pos (by omega) _
      have hlt_pow : badU.card < L ^ (k + 1) * L ^ (N - (k + 1)) :=
        hcard_le2.trans_lt (Nat.mul_lt_mul_of_pos_right hlog_lt hL_pow_pos)
      have hsum_exp : (k + 1) + (N - (k + 1)) = N := by omega
      rw [← pow_add, hsum_exp] at hlt_pow
      simpa [Fintype.card_fun, Fintype.card_fin] using hlt_pow
    have hex_good : ∃ u : Fin N → Fin L, u ∉ badU := by
      by_contra hnot
      push Not at hnot
      have hcov : (Finset.univ : Finset (Fin N → Fin L)) ⊆ badU := fun u _ ↦ hnot u
      have := (Finset.card_le_card hcov).trans_lt hbad_card
      rw [Finset.card_univ] at this
      exact (lt_irrefl _ this)
    obtain ⟨u, hu_good⟩ := hex_good
    have hu_prop : ∀ e ∈ E, ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1),
        ∃ j ∈ S, η < d_grid 0 (Φ e j) (u j) := by
      intro e he S hS
      by_contra hnot
      push Not at hnot
      exact hu_good ((hmem_badU u).mpr ⟨e, he, S, hS, hnot⟩)
    have hy_zero_le : ∀ y : ↥Y,
        (Finset.univ.filter fun j : Fin N ↦ d_grid 0 (Φ y j) (u j) = 0).card ≤ k := fun y ↦ by
      obtain ⟨e, heE, hye⟩ := hE_cov y (Set.mem_univ y)
      by_contra hgt
      push Not at hgt
      have hle_filt : k + 1 ≤
          (Finset.univ.filter fun j : Fin N ↦ d_grid 0 (Φ y j) (u j) = 0).card := hgt
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle_filt
      have hS_mem : S ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
      obtain ⟨j, hjS, hgt_η⟩ := hu_prop e heE S hS_mem
      have hj0 : d_grid 0 (Φ y j) (u j) = 0 := (Finset.mem_filter.mp (hS_sub hjS)).2
      let w_y : ℝ := (Φ y j - (u j).val * s₀) / W
      let w_e : ℝ := (Φ e j - (u j).val * s₀) / W
      have hwy_int : distToInt w_y = 0 := by
        dsimp [d_grid, w_y] at hj0
        exact (mul_eq_zero.mp hj0).resolve_left hW_pos.ne'
      let m : ℤ := round w_y
      have hwy_eq : w_y = (m : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hwy_int)
      have hwe_le : distToInt w_e ≤ |w_e - w_y| := by
        rw [hwy_eq]
        exact distToInt_le_abs_sub_int w_e m
      have hdiff_we : |w_e - w_y| ≤ η / W := by
        rw [show w_e - w_y = (Φ e j - Φ y j) / W by dsimp [w_e, w_y]; ring,
          abs_div, abs_of_pos hW_pos]
        refine div_le_div_of_nonneg_right ?_ hW_pos.le
        rw [abs_sub_comm]
        exact (hΦ_lip y e j).trans hye
      have hle_η : d_grid 0 (Φ e j) (u j) ≤ η := by
        dsimp [d_grid]
        calc W * distToInt w_e
            ≤ W * (η / W) := mul_le_mul_of_nonneg_left (hwe_le.trans hdiff_we) hW_pos.le
          _ = η := mul_div_cancel₀ η hW_pos.ne'
      linarith
    let Sk : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard (k + 1)
    have hSk_ne : Sk.Nonempty :=
      Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    let ψ (x : Fin N → ℝ) (T : Finset (Fin N)) : ℝ :=
      if hT : T.Nonempty then T.sup' hT fun j ↦ d_grid 0 (x j) (u j) else 0
    let lam (x : Fin N → ℝ) : ℝ := Sk.inf' hSk_ne fun T ↦ ψ x T
    have hψ_cont : ∀ T ∈ Sk, Continuous fun x : Fin N → ℝ ↦ ψ x T := fun T hT ↦ by
      have hT_ne : T.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hT).2]; omega)
      rw [show (fun x : Fin N → ℝ ↦ ψ x T) =
          fun x ↦ T.sup' hT_ne fun j ↦ d_grid 0 (x j) (u j) from
        funext fun x ↦ dite_eq_left hT_ne]
      have hcomp : ∀ j ∈ T, Continuous fun x : Fin N → ℝ ↦ d_grid 0 (x j) (u j) := fun j _ ↦ by
        have hcoord : Continuous fun x : Fin N → ℝ ↦ x j := continuous_apply j
        have hsub : Continuous fun x : Fin N → ℝ ↦ (x j - ((u j).val : ℝ) * s₀) / W :=
          (hcoord.sub continuous_const).div_const W
        exact continuous_const.mul (continuous_distToInt.comp hsub)
      exact Continuous.finset_sup'_apply hT_ne hcomp
    have hlam_cont : Continuous lam := Continuous.finset_inf'_apply hSk_ne hψ_cont
    have hlam_pos : ∀ y : ↥Y, 0 < lam (Φ y) := fun y ↦ by
      dsimp [lam]
      rw [Finset.lt_inf'_iff]
      intro T hT
      have hT_ne : T.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hT).2]; omega)
      dsimp only [ψ]
      rw [dite_eq_left hT_ne, Finset.lt_sup'_iff]
      by_contra hnot
      push Not at hnot
      have hsub : T ⊆ Finset.univ.filter fun j : Fin N ↦ d_grid 0 (Φ y j) (u j) = 0 := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_antisymm (hnot j hj)
          (mul_nonneg hW_pos.le (distToInt_nonneg _))⟩
      have := (Finset.card_le_card hsub).trans (hy_zero_le y)
      rw [(Finset.mem_powersetCard.mp hT).2] at this
      omega
    have hlam_le : ∀ x : Fin N → ℝ, lam x ≤ W / 2 := fun x ↦ by
      obtain ⟨T₀, hT₀⟩ := hSk_ne
      refine (Finset.inf'_le (fun T ↦ ψ x T) hT₀).trans ?_
      have hT₀_ne : T₀.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hT₀).2]; omega)
      dsimp only [ψ]
      rw [dite_eq_left hT₀_ne, Finset.sup'_le_iff]
      intro j _
      calc d_grid 0 (x j) (u j) ≤ W * (1 / 2) :=
            mul_le_mul_of_nonneg_left (distToInt_le_half _) hW_pos.le
        _ = W / 2 := by ring
    let μ (y : ↥Y) : ℝ := lam (Φ y) / W
    have hμ_cont : Continuous μ := (hlam_cont.comp hΦ_cont).div_const W
    have hμ_pos : ∀ y : ↥Y, 0 < μ y := fun y ↦ div_pos (hlam_pos y) hW_pos
    have hμ_le : ∀ y : ↥Y, μ y ≤ 1 / 2 := fun y ↦ by
      rw [show μ y = lam (Φ y) / W from rfl, div_le_iff₀ hW_pos]
      linarith [hlam_le (Φ y)]
    let w_fn (y : ↥Y) (j : Fin N) : ℝ := (Φ y j - (u j).val * s₀) / W
    let g : ↥Y → (Fin N → ℝ) := fun y j ↦
      (u j).val * s₀ + W * retractUnit (w_fn y j) (μ y)
    have hg_cont : Continuous g := by
      refine continuous_pi fun j ↦ continuous_const.add (continuous_const.mul ?_)
      have hpair : Continuous fun y : ↥Y ↦ (w_fn y j, μ y) :=
        ((((continuous_apply j).comp hΦ_cont).sub continuous_const).div_const W).prodMk hμ_cont
      exact continuousOn_retractUnit.comp_continuous hpair fun y ↦
        ⟨Set.mem_univ _, hμ_pos y, hμ_le y⟩
    have hg_dist : ∀ y : ↥Y, ∀ j : Fin N, |g y j - Φ y j| ≤ W / 2 := fun y j ↦ by
      have heq : g y j - Φ y j = W * (retractUnit (w_fn y j) (μ y) - w_fn y j) := by
        dsimp [g, w_fn]; field_simp [hW_pos.ne']; ring
      rw [heq, abs_mul, abs_of_pos hW_pos]
      calc W * |retractUnit (w_fn y j) (μ y) - w_fn y j|
          ≤ W * (1 / 2) := mul_le_mul_of_nonneg_left
            (abs_retractUnit_sub_le _ (hμ_pos y) (hμ_le y)) hW_pos.le
        _ = W / 2 := by ring
    have hg_eps : ∀ y y' : ↥Y, g y = g y' → prodDistInfty ρ y.val y'.val < ε := fun y y' heq ↦ by
      refine hΦ_sep y y' fun j ↦ ?_
      have hgj : g y j = g y' j := congrFun heq j
      have h1 : |Φ y j - g y j| ≤ ε / 16 := by
        rw [abs_sub_comm]; exact (hg_dist y j).trans_eq (by dsimp [W]; ring)
      have h2 : |g y' j - Φ y' j| ≤ ε / 16 := (hg_dist y' j).trans_eq (by dsimp [W]; ring)
      have htri := abs_add_le (Φ y j - g y j) (g y' j - Φ y' j)
      rw [hgj, sub_add_sub_cancel] at htri
      rw [hgj] at h1
      linarith [hε]
    let K_hi : ℤ := Int.ceil (B / W) + 2
    let I_int : Finset ℤ := Finset.Icc (-2 : ℤ) K_hi
    have hK_neg2_mem : (-2 : ℤ) ∈ I_int := Finset.mem_Icc.mpr ⟨le_rfl, by
      have : (0 : ℤ) ≤ Int.ceil (B / W) := Int.ceil_nonneg (by positivity)
      omega⟩
    let Box (S : Finset (Fin N)) (m : Fin N → ℤ) : Set (Fin N → ℝ) :=
      {z : Fin N → ℝ |
        (∀ j ∈ S, z j ∈ Set.Icc ((u j).val * s₀ + W * ((m j : ℝ) - 1 / 2))
            ((u j).val * s₀ + W * ((m j : ℝ) + 1 / 2))) ∧
          (∀ j ∉ S, z j = (u j).val * s₀ + W * ((m j : ℝ) + 1 / 2))}
    let S_k : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
    have hS_k_ne : S_k.Nonempty :=
      Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    let ι := ↥S_k × (Fin N → ↥I_int)
    have hι_ne : Nonempty ι := ⟨⟨⟨hS_k_ne.choose, hS_k_ne.choose_spec⟩,
      fun _ ↦ ⟨(-2 : ℤ), hK_neg2_mem⟩⟩⟩
    let P : Set (Fin N → ℝ) := ⋃ p : ι, Box p.1.val (fun j ↦ (p.2 j).val)
    have hBox_eq_pi : ∀ S m, Box S m =
        Set.univ.pi (fun j : Fin N ↦ if j ∈ S
          then Set.Icc ((u j).val * s₀ + W * ((m j : ℝ) - 1 / 2))
            ((u j).val * s₀ + W * ((m j : ℝ) + 1 / 2))
          else {(u j).val * s₀ + W * ((m j : ℝ) + 1 / 2)}) := fun S m ↦ by
      ext z
      simp only [Box, Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h j
        split_ifs with hj
        · exact h.1 j hj
        · exact h.2 j hj
      · intro h
        exact ⟨fun j hj ↦ by simpa [hj] using h j, fun j hj ↦ by simpa [hj] using h j⟩
    have hBox_comp : ∀ S m, IsCompact (Box S m) := fun S m ↦ by
      rw [hBox_eq_pi]
      exact isCompact_univ_pi fun j ↦ by
        split_ifs <;> [exact isCompact_Icc; exact isCompact_singleton]
    have hBox_dim : ∀ p : ι, HasCoveringDimLE (Box p.1.val (fun j ↦ (p.2 j).val)) k := fun p ↦ by
      let S := p.1.val
      let m : Fin N → ℤ := fun j ↦ (p.2 j).val
      have hScard : S.card = k := (Finset.mem_powersetCard.mp p.1.property).2
      let eS : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
      let a : Fin k → ℝ := fun t ↦ (u (eS t).val).val * s₀ + W * ((m (eS t).val : ℝ) - 1 / 2)
      let b : Fin k → ℝ := fun t ↦ (u (eS t).val).val * s₀ + W * ((m (eS t).val : ℝ) + 1 / 2)
      have hcont_to : Continuous fun z : ↥(Box S m) ↦ fun t : Fin k ↦ z.val (eS t).val :=
        continuous_pi fun t ↦ (continuous_apply (eS t).val).comp continuous_subtypeVal
      have hcont_inv : Continuous fun (w : ↥(Set.Icc a b)) (j : Fin N) ↦
          if hj : j ∈ S then w.val (eS.symm ⟨j, hj⟩)
          else (u j).val * s₀ + W * ((m j : ℝ) + 1 / 2) :=
        continuous_pi fun j ↦ by
          by_cases hj : j ∈ S
          · simp only [dite_eq_left hj]
            exact (continuous_apply (eS.symm ⟨j, hj⟩)).comp continuous_subtypeVal
          · simp only [dite_eq_right hj]
            exact continuous_const
      let eBox : ↥(Box S m) ≃ₜ Set.Icc a b :=
        { toFun := fun z ↦ ⟨fun t ↦ z.val (eS t).val,
            fun t ↦ (z.property.1 (eS t).val (eS t).property).1,
            fun t ↦ (z.property.1 (eS t).val (eS t).property).2⟩
          invFun := fun w ↦ ⟨fun j ↦ if hj : j ∈ S then w.val (eS.symm ⟨j, hj⟩)
              else (u j).val * s₀ + W * ((m j : ℝ) + 1 / 2),
            ⟨fun j hj ↦ by
              have h1 := w.property.1 (eS.symm ⟨j, hj⟩)
              have h2 := w.property.2 (eS.symm ⟨j, hj⟩)
              dsimp [a, b] at h1 h2
              rw [Equiv.apply_symm_apply] at h1 h2
              simp only [dite_eq_left hj]
              exact ⟨h1, h2⟩,
              fun j hj ↦ by simp [hj]⟩⟩
          left_inv := fun z ↦ Subtype.ext (funext fun j ↦ by
            by_cases hj : j ∈ S
            · simp [hj]
            · simp [hj, z.property.2 j hj])
          right_inv := fun w ↦ Subtype.ext (funext fun t ↦ by
            simp [(eS t).property])
          continuous_toFun := hcont_to.subtype_mk _
          continuous_invFun := hcont_inv.subtype_mk _ }
      exact (eBox.hasCoveringDimLE k).mpr (hasCoveringDimLE_Icc_pi k a b)
    have hP_comp : IsCompact P := isCompact_iUnion fun p ↦ hBox_comp _ _
    have : CompactSpace P := isCompact_iff_compactSpace.mp hP_comp
    have hP_dim : HasCoveringDimLE P k := by
      let F_P : ι → Set P :=
          fun p ↦ (Subtype.val : P → Fin N → ℝ) ⁻¹' Box p.1.val (fun j ↦ (p.2 j).val)
      have hF_cov : (⋃ p, F_P p) = Set.univ := Set.eq_univ_of_forall fun ⟨_, hz⟩ ↦
        let ⟨p, hp⟩ := Set.mem_iUnion.mp hz; Set.mem_iUnion.mpr ⟨p, hp⟩
      exact hasCoveringDimLE_of_finite_closed_cover
        (fun p ↦ (hBox_comp _ _).isClosed.preimage continuous_subtypeVal) hF_cov fun p ↦
        ((Set.subtypePreimageHomeomorph (Set.subset_iUnion _ p)).hasCoveringDimLE k).mpr
          (hBox_dim p)
    have hg_mem_P : ∀ y : ↥Y, g y ∈ P := fun y ↦ by
      let S₀ : Finset (Fin N) :=
        Finset.univ.filter fun j : Fin N ↦ d_grid 0 (Φ y j) (u j) < lam (Φ y)
      have hS₀_le : S₀.card ≤ k := by
        by_contra hgt
        push Not at hgt
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ S₀.card)
        have hT_mem : T ∈ Sk := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩
        have hT_ne : T.Nonempty := Finset.card_pos.mp (by rw [hT_card]; omega)
        have h1 : lam (Φ y) ≤ ψ (Φ y) T := Finset.inf'_le (fun T ↦ ψ (Φ y) T) hT_mem
        have h2 : ψ (Φ y) T < lam (Φ y) := by
          dsimp only [ψ]
          rw [dite_eq_left hT_ne, Finset.sup'_lt_iff]
          exact fun j hj ↦ (Finset.mem_filter.mp (hT_sub hj)).2
        linarith
      obtain ⟨T_add, hT_add_sub, hT_add_card⟩ := Finset.exists_subset_card_eq
        (by
          have : (Finset.univ \ S₀).card = N - S₀.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
          omega : k - S₀.card ≤ (Finset.univ \ S₀).card)
      let S : Finset (Fin N) := S₀ ∪ T_add
      have hS_disj : Disjoint S₀ T_add :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦ (Finset.mem_sdiff.mp (hT_add_sub hj2)).2 hj1
      have hS_card : S.card = k := by
        rw [Finset.card_union_of_disjoint hS_disj, hT_add_card]; omega
      have hS_mem : S ∈ S_k := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
      have hw_bounds : ∀ j : Fin N,
          (-1 : ℝ) ≤ w_fn y j ∧ w_fn y j ≤ B / W := fun j ↦ by
        have hΦ0 : 0 ≤ Φ y j := (hΦ_mem y j).1
        have hΦB : Φ y j ≤ B := (hΦ_mem y j).2
        have hu0 : 0 ≤ ((u j).val : ℝ) * s₀ := by positivity
        have huW : ((u j).val : ℝ) * s₀ ≤ W := by
          have : ((u j).val : ℝ) ≤ (L : ℝ) := (Nat.cast_lt.mpr (u j).isLt).le
          calc ((u j).val : ℝ) * s₀ ≤ (L : ℝ) * (W / (L : ℝ)) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = W := mul_div_cancel₀ W hL_pos.ne'
        constructor
        · rw [show (-1 : ℝ) = (-W) / W by field_simp [hW_pos.ne']]
          exact div_le_div_of_nonneg_right (by linarith) hW_pos.le
        · exact div_le_div_of_nonneg_right (by linarith) hW_pos.le
      have hround_mem : ∀ j : Fin N,
          round (w_fn y j) ∈ I_int ∧ round (w_fn y j) - 1 ∈ I_int := fun j ↦ by
        have hr_abs := abs_sub_le_iff.mp (abs_sub_round (w_fn y j))
        have hwj := hw_bounds j
        have hlo : (-1 : ℤ) ≤ round (w_fn y j) := by
          have : ((-2 : ℤ) : ℝ) < (round (w_fn y j) : ℝ) := by push_cast; linarith
          have : (-2 : ℤ) < round (w_fn y j) := Int.cast_lt.mp this
          omega
        have hhi : round (w_fn y j) ≤ Int.ceil (B / W) + 1 := by
          have hc := Int.le_ceil (B / W)
          have : (round (w_fn y j) : ℝ) < ((Int.ceil (B / W) + 2 : ℤ) : ℝ) := by
            push_cast; linarith
          have : round (w_fn y j) < Int.ceil (B / W) + 2 := Int.cast_lt.mp this
          omega
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hj_choice : ∀ j : Fin N, ∃ m_j ∈ I_int,
          (j ∈ S → g y j ∈ Set.Icc ((u j).val * s₀ + W * ((m_j : ℝ) - 1 / 2))
            ((u j).val * s₀ + W * ((m_j : ℝ) + 1 / 2))) ∧
          (j ∉ S → g y j = (u j).val * s₀ + W * ((m_j : ℝ) + 1 / 2)) := fun j ↦ by
        by_cases hjS : j ∈ S
        · refine ⟨round (w_fn y j), (hround_mem j).1, fun _ ↦ ?_, fun h ↦ (h hjS).elim⟩
          have hmem := retractUnit_mem_Icc (μ := μ y) (w_fn y j)
          refine ⟨?_, ?_⟩ <;> dsimp [g] <;> nlinarith [hmem.1, hmem.2, hW_pos]
        · have hjS₀ : j ∉ S₀ := fun h ↦ hjS (Finset.mem_union_left T_add h)
          have hge_lam : lam (Φ y) ≤ d_grid 0 (Φ y j) (u j) := by
            by_contra hlt
            push Not at hlt
            exact hjS₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          have hge_μ : μ y ≤ distToInt (w_fn y j) := by
            rw [show μ y = lam (Φ y) / W from rfl, div_le_iff₀ hW_pos]
            simpa [d_grid, mul_comm] using hge_lam
          obtain ⟨m_j, hm_range, hm_eq⟩ := retractUnit_eq_half_int_of_le (w_fn y j) (hμ_pos y) hge_μ
          have hm_mem : m_j ∈ I_int := Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp (hround_mem j).2).1.trans hm_range.1,
              hm_range.2.trans (Finset.mem_Icc.mp (hround_mem j).1).2⟩
          exact ⟨m_j, hm_mem, fun h ↦ (hjS h).elim, fun _ ↦ by dsimp [g]; rw [hm_eq]⟩
      choose m hm_mem hm_S hm_nS using hj_choice
      refine Set.mem_iUnion.mpr ⟨⟨⟨S, hS_mem⟩, fun j ↦ ⟨m j, hm_mem j⟩⟩, ?_⟩
      exact ⟨fun j hj ↦ hm_S j hj, fun j hj ↦ hm_nS j hj⟩
    let fP : ↥Y → P := Set.codRestrict g P hg_mem_P
    have hfP_cont : Continuous fP := hg_cont.subtype_mk _
    have hfP_eps : IsEpsEmbeddingWith (fun a b : ↥Y ↦ prodDistInfty ρ a.val b.val) ε fP :=
      ⟨hfP_cont, fun y y' heq ↦ hg_eps y y' (congrArg Subtype.val heq)⟩
    have hP_ne : Nonempty P := Nonempty.map fP ‹Nonempty ↥Y›
    exact sInf_le ⟨P, inferInstance, inferInstance, inferInstance, hP_ne, fP, hfP_eps,
      coveringDim_le_iff.mpr hP_dim⟩

end FiniteScaleComparison

section AsymptoticComparison

private lemma withBot_limsup_divENN_le {α : Type*} {l : Filter α} [l.NeBot]
    (u : α → WithBot ℝ≥0∞) {c : ℝ≥0∞} (hc0 : 0 < c) (hc_top : c ≠ ⊤) :
    Filter.limsup (fun x ↦ divENNWithBotENN (u x) c) l ≤
      divENNWithBotENN (Filter.limsup u l) c := by
  rcases eq_or_ne (Filter.limsup u l) ⊥ with hL | hL_ne
  · have hlt : ∀ᶠ x in l, u x < ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) :=
      Filter.eventually_lt_of_limsup_lt (hL.symm ▸ WithBot.bot_lt_coe 0)
    have heq : (fun x ↦ divENNWithBotENN (u x) c) =ᶠ[l] fun _ ↦ ⊥ :=
      hlt.mono fun x hx ↦ by
        dsimp only
        rcases eq_or_ne (u x) ⊥ with hux | hux
        · rw [hux, divENNWithBotENN_bot]
        · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hux
          rw [← hr] at hx
          change ((r : ℝ≥0∞) : WithBot ℝ≥0∞) < ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) at hx
          rw [WithBot.coe_lt_coe] at hx
          exact absurd hx (not_lt_of_ge (zero_le : 0 ≤ r))
    rw [Filter.limsup_congr heq, Filter.limsup_const]
    exact bot_le
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hL_ne
    rw [← ha]
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · rw [divENNWithBotENN_coe, ENNReal.top_div_of_ne_top hc_top, WithBot.coe_top]
      exact le_top
    · rcases eq_or_ne (Filter.limsup (fun x ↦ divENNWithBotENN (u x) c) l) ⊥ with hR | hR_ne
      · rw [hR]; exact bot_le
      · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hR_ne
        rw [← hr, divENNWithBotENN_coe, WithBot.coe_le_coe]
        refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
        have ha_lt : ((a : ℝ≥0∞) : WithBot ℝ≥0∞) <
            ((a + (δ : ℝ≥0∞) * c : ℝ≥0∞) : WithBot ℝ≥0∞) :=
          WithBot.coe_lt_coe.mpr (ENNReal.lt_add_right ha_top
            (mul_ne_zero (ENNReal.coe_ne_zero.mpr hδ.ne') hc0.ne'))
        have hev : ∀ᶠ x in l, u x < ((a + (δ : ℝ≥0∞) * c : ℝ≥0∞) : WithBot ℝ≥0∞) :=
          Filter.eventually_lt_of_limsup_lt (ha.symm.trans_lt ha_lt)
        have hle : Filter.limsup (fun x ↦ divENNWithBotENN (u x) c) l ≤
            ((a / c + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
          refine Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun x hx ↦ ?_)
          rcases eq_or_ne (u x) ⊥ with hx_bot | hx_ne
          · rw [hx_bot, divENNWithBotENN_bot]; exact bot_le
          · obtain ⟨rx, hrx⟩ := WithBot.ne_bot_iff_exists.mp hx_ne
            rw [← hrx, divENNWithBotENN_coe, WithBot.coe_le_coe]
            rw [← hrx, WithBot.coe_lt_coe] at hx
            calc rx / c ≤ (a + (δ : ℝ≥0∞) * c) / c := ENNReal.div_le_div_right hx.le c
              _ = a / c + ((δ : ℝ≥0∞) * c) / c := ENNReal.add_div
              _ = a / c + (δ : ℝ≥0∞) := by
                  rw [ENNReal.mul_div_cancel_right hc0.ne' hc_top]
        rw [← hr, WithBot.coe_le_coe] at hle
        exact hle

private lemma withBot_limsup_add_le_const {α : Type*} {l : Filter α} [l.NeBot]
    (u : α → WithBot ℝ≥0∞) {c : ℝ≥0∞} (_hc : c ≠ ⊤) :
    Filter.limsup (fun x ↦ u x + (c : WithBot ℝ≥0∞)) l ≤
      Filter.limsup u l + (c : WithBot ℝ≥0∞) := by
  rcases eq_or_ne (Filter.limsup u l) ⊥ with hL | hL_ne
  · have hlt : ∀ᶠ x in l, u x < ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) :=
      Filter.eventually_lt_of_limsup_lt (hL.symm ▸ WithBot.bot_lt_coe 0)
    have heq : (fun x ↦ u x + (c : WithBot ℝ≥0∞)) =ᶠ[l] fun _ ↦ ⊥ :=
      hlt.mono fun x hx ↦ by
        dsimp only
        rcases eq_or_ne (u x) ⊥ with hux | hux
        · rw [hux]; rfl
        · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hux
          rw [← hr] at hx
          change ((r : ℝ≥0∞) : WithBot ℝ≥0∞) < ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) at hx
          rw [WithBot.coe_lt_coe] at hx
          exact absurd hx (not_lt_of_ge (zero_le : 0 ≤ r))
    rw [Filter.limsup_congr heq, Filter.limsup_const]
    exact bot_le
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hL_ne
    rw [← ha]
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · have : ((⊤ : ℝ≥0∞) : WithBot ℝ≥0∞) + (c : WithBot ℝ≥0∞) =
          ((⊤ + c : ℝ≥0∞) : WithBot ℝ≥0∞) := rfl
      rw [this, top_add, WithBot.coe_top]
      exact le_top
    · rcases eq_or_ne (Filter.limsup (fun x ↦ u x + (c : WithBot ℝ≥0∞)) l) ⊥ with hR | hR_ne
      · rw [hR]; exact bot_le
      · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hR_ne
        have heq_sum : ((a : ℝ≥0∞) : WithBot ℝ≥0∞) + (c : WithBot ℝ≥0∞) =
            ((a + c : ℝ≥0∞) : WithBot ℝ≥0∞) := rfl
        rw [← hr, heq_sum, WithBot.coe_le_coe]
        refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
        have ha_lt : ((a : ℝ≥0∞) : WithBot ℝ≥0∞) < ((a + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
          WithBot.coe_lt_coe.mpr (ENNReal.lt_add_right ha_top (ENNReal.coe_ne_zero.mpr hδ.ne'))
        have hev : ∀ᶠ x in l, u x < ((a + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
          Filter.eventually_lt_of_limsup_lt (ha.symm.trans_lt ha_lt)
        have hle : Filter.limsup (fun x ↦ u x + (c : WithBot ℝ≥0∞)) l ≤
            ((a + c + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
          refine Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun x hx ↦ ?_)
          rcases eq_or_ne (u x) ⊥ with hx_bot | hx_ne
          · simp [hx_bot]
          · obtain ⟨rx, hrx⟩ := WithBot.ne_bot_iff_exists.mp hx_ne
            rw [← hrx] at hx ⊢
            change ((rx + c : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
              ((a + c + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞)
            rw [WithBot.coe_le_coe]
            have hrx' : rx ≤ a + (δ : ℝ≥0∞) := (WithBot.coe_lt_coe.mp hx).le
            calc rx + c ≤ (a + (δ : ℝ≥0∞)) + c := add_le_add hrx' le_rfl
              _ = a + c + (δ : ℝ≥0∞) := by ring
        rw [← hr, WithBot.coe_le_coe] at hle
        exact hle

private lemma le_divENNWithBotENN_iInf₂_add {ι₁ : Type*} {ι₂ : ι₁ → Type*}
    {f : ∀ i, ι₂ i → WithBot ℝ≥0∞} {x : WithBot ℝ≥0∞} {c₁ c₂ : ℝ≥0∞}
    (hc₁0 : 0 < c₁) (hc₁_top : c₁ ≠ ⊤)
    (h : ∀ i j, x ≤ divENNWithBotENN (f i j) c₁ + (c₂ : WithBot ℝ≥0∞)) :
    x ≤ divENNWithBotENN (⨅ i, ⨅ j, f i j) c₁ + (c₂ : WithBot ℝ≥0∞) := by
  rcases eq_or_ne x ⊥ with rfl | hx_ne
  · exact bot_le
  · obtain ⟨rx, hrx⟩ := WithBot.ne_bot_iff_exists.mp hx_ne
    rw [← hrx] at h ⊢
    by_cases hbot : ∃ i j, f i j = ⊥
    · obtain ⟨i, j, hij⟩ := hbot
      have hbad := h i j
      rw [hij, divENNWithBotENN_bot] at hbad
      change ((rx : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ ⊥ at hbad
      exact absurd hbad (not_le_of_gt (WithBot.bot_lt_coe rx))
    · push Not at hbot
      choose g hg using fun i j ↦ WithBot.ne_bot_iff_exists.mp (hbot i j)
      have hsub : ∀ i j, (((rx - c₂) * c₁ : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ f i j := fun i j ↦ by
        have hij := h i j
        rw [← hg i j, divENNWithBotENN_coe] at hij
        change ((rx : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ ((g i j / c₁ + c₂ : ℝ≥0∞) : WithBot ℝ≥0∞) at hij
        rw [WithBot.coe_le_coe] at hij
        rw [← hg i j, WithBot.coe_le_coe]
        exact (ENNReal.le_div_iff_mul_le (Or.inl hc₁0.ne') (Or.inl hc₁_top)).mp
          (tsub_le_iff_right.mpr hij)
      have hinf : (((rx - c₂) * c₁ : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ ⨅ i, ⨅ j, f i j := le_iInf₂ hsub
      rcases eq_or_ne (⨅ i, ⨅ j, f i j) ⊥ with hinf_bot | hinf_ne
      · rw [hinf_bot] at hinf
        exact absurd hinf (not_le_of_gt (WithBot.bot_lt_coe ((rx - c₂) * c₁)))
      · obtain ⟨ra, hra⟩ := WithBot.ne_bot_iff_exists.mp hinf_ne
        rw [← hra, divENNWithBotENN_coe]
        change ((rx : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ ((ra / c₁ + c₂ : ℝ≥0∞) : WithBot ℝ≥0∞)
        rw [WithBot.coe_le_coe]
        rw [← hra, WithBot.coe_le_coe] at hinf
        exact tsub_le_iff_right.mp
          ((ENNReal.le_div_iff_mul_le (Or.inl hc₁0.ne') (Or.inl hc₁_top)).mpr hinf)

private lemma tendsto_absLog_div_floor_div {W : ℝ} (hW : 0 < W) :
    Tendsto (fun η : ℝ ↦
        ENNReal.ofReal |Real.log η| / ENNReal.ofReal (Real.log ((Nat.floor (W / (3 * η)) : ℕ) : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have hreal : Tendsto (fun η : ℝ ↦
      (-Real.log η) / Real.log ((Nat.floor (W / (3 * η)) : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have hlog_atTop : Tendsto (fun η : ℝ ↦ -Real.log η) (𝓝[>] 0) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hlo : Tendsto (fun η : ℝ ↦ 1 + Real.log (W / 6) / (-Real.log η)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds (x := (1 : ℝ)).add (tendsto_const_nhds.div_atTop hlog_atTop)
    have hhi : Tendsto (fun η : ℝ ↦ 1 + Real.log (W / 3) / (-Real.log η)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds (x := (1 : ℝ)).add (tendsto_const_nhds.div_atTop hlog_atTop)
    have hratio : Tendsto (fun η : ℝ ↦
        Real.log ((Nat.floor (W / (3 * η)) : ℕ) : ℝ) / (-Real.log η)) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
      · filter_upwards
          [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hW (by norm_num : (0 : ℝ) < 6)))]
          with η hη
        have hη0 : 0 < η := hη.1
        have hη1 : η < 1 := hη.2.trans_le (min_le_left _ _)
        have hηW : η < W / 6 := hη.2.trans_le (min_le_right _ _)
        have hneg_pos : 0 < -Real.log η := neg_pos.mpr (Real.log_neg hη0 hη1)
        have hfl_ge : W / (6 * η) ≤ (Nat.floor (W / (3 * η)) : ℝ) := by
          have hlt : W / (3 * η) - 1 < (Nat.floor (W / (3 * η)) : ℝ) :=
            Nat.sub_one_lt_floor _
          have hsub : W / (6 * η) ≤ W / (3 * η) - 1 := by
            have h1 : 1 < W / (6 * η) := by
              rw [one_lt_div (by positivity)]
              linarith
            have heq : W / (3 * η) - W / (6 * η) = W / (6 * η) := by
              field_simp [hη0.ne']; ring
            linarith
          exact hsub.trans hlt.le
        have hfl_le : (Nat.floor (W / (3 * η)) : ℝ) ≤ W / (3 * η) :=
          Nat.floor_le (by positivity)
        have hfl_pos : 0 < (Nat.floor (W / (3 * η)) : ℝ) := lt_of_lt_of_le (by positivity) hfl_ge
        have hlog_ge : Real.log (W / 6) + (-Real.log η) ≤
            Real.log ((Nat.floor (W / (3 * η)) : ℕ) : ℝ) := by
          have hge' : (W / 6) * η⁻¹ ≤ (Nat.floor (W / (3 * η)) : ℝ) :=
            (by ring : (W / 6) * η⁻¹ = W / (6 * η)).trans_le hfl_ge
          have hlog := Real.log_le_log (by positivity : 0 < (W / 6) * η⁻¹) hge'
          rw [Real.log_mul (by positivity) (inv_ne_zero hη0.ne'), Real.log_inv] at hlog
          linarith
        have hlog_le : Real.log ((Nat.floor (W / (3 * η)) : ℕ) : ℝ) ≤
            Real.log (W / 3) + (-Real.log η) := by
          have hle' : (Nat.floor (W / (3 * η)) : ℝ) ≤ (W / 3) * η⁻¹ :=
            hfl_le.trans_eq (by ring)
          have hlog := Real.log_le_log hfl_pos hle'
          rw [Real.log_mul (by positivity) (inv_ne_zero hη0.ne'), Real.log_inv] at hlog
          linarith
        have hlogη : Real.log η ≠ 0 := (Real.log_neg hη0 hη1).ne
        have h1_div : 1 + Real.log (W / 6) / (-Real.log η) =
            (Real.log (W / 6) + (-Real.log η)) / (-Real.log η) := by
          field_simp [hlogη]; ring
        have h2_div : 1 + Real.log (W / 3) / (-Real.log η) =
            (Real.log (W / 3) + (-Real.log η)) / (-Real.log η) := by
          field_simp [hlogη]; ring
        first
        | exact h1_div ▸ div_le_div_of_nonneg_right hlog_ge hneg_pos.le
        | exact h2_div ▸ div_le_div_of_nonneg_right hlog_le hneg_pos.le
    have hinv : Tendsto (fun η : ℝ ↦
        (Real.log ((Nat.floor (W / (3 * η)) : ℕ) : ℝ) / (-Real.log η))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa only [inv_one] using hratio.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hW (by norm_num : (0 : ℝ) < 6)))]
      with η hη
    rw [inv_div]
  have henn : Tendsto (ENNReal.ofReal ∘ fun η : ℝ ↦
      (-Real.log η) / Real.log ((Nat.floor (W / (3 * η)) : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hW (by norm_num : (0 : ℝ) < 6)))]
    with η hη
  have hη0 : 0 < η := hη.1
  have hη1 : η < 1 := hη.2.trans_le (min_le_left _ _)
  have hηW : η < W / 6 := hη.2.trans_le (min_le_right _ _)
  have hL : 2 ≤ Nat.floor (W / (3 * η)) :=
    Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; norm_num; linarith)
  have hlogL : 0 < Real.log ((Nat.floor (W / (3 * η)) : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.floor (W / (3 * η))))
  rw [Function.comp_apply, abs_of_neg (Real.log_neg hη0 hη1),
    ENNReal.ofReal_div_of_pos hlogL]

private lemma tendsto_log_floor_atTop {W : ℝ} (hW : 0 < W) :
    Tendsto (fun η : ℝ ↦ Real.log ((Nat.floor (W / (3 * η)) : ℕ) : ℝ)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun η : ℝ ↦ W / (3 * η) - 1) (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun η : ℝ ↦ (W / 3) * η⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (div_pos hW (by norm_num)) tendsto_inv_nhdsGT_zero
    have hdiv' : Tendsto (fun η : ℝ ↦ W / (3 * η)) (𝓝[>] 0) atTop :=
      hdiv.congr fun η ↦ by ring
    exact Filter.tendsto_atTop.mpr fun b ↦
      (Filter.tendsto_atTop.mp hdiv' (b + 1)).mono fun η hη ↦ by linarith
  have h2 : Tendsto (fun η : ℝ ↦ ((Nat.floor (W / (3 * η)) : ℕ) : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun η ↦ (Nat.sub_one_lt_floor (W / (3 * η))).le) h1
  exact Real.tendsto_log_atTop.comp h2

/-- **Metric comparison inequality** (`[Li13, Thm 6.1]`, metric-dependent form): for any
continuous action of a group $G$ on a compact topological space $X$, any sequence of permutations
$\sigma_i : G \to \mathrm{Sym}(d_i)$ with positive degrees $d_i > 0$, and any compatible metric
$\rho$ on $X$, $\mathrm{mdim}_\Sigma(X, \rho) \le
\underline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, \rho)$. -/
theorem soficMeanDimWith_le_soficLowerMetricMeanDimWith
    (G : Type*) {X : Type*} [SMul G X] [TopologicalSpace X] [CompactSpace X]
    [ContinuousConstSMul G X] {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (σ : ∀ i, G → Equiv.Perm (Fin (d i))) {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    soficMeanDimWith G d σ ρ ≤ soficLowerMetricMeanDimWith G d σ ρ := by
  rcases isEmpty_or_nonempty X with hempty | hne
  · rw [soficMeanDimWith_def]
    refine iSup_le fun ε ↦ (iInf₂_le ∅ ⟨1, zero_lt_one⟩).trans ?_
    have hemp : ∀ i, IsEmpty ↥(soficMapSet G ρ ∅ 1 (σ i)) := fun i ↦
      ⟨fun a ↦ isEmptyElim (a.val ⟨0, hd i⟩)⟩
    have hbot : (fun i ↦ divNatWithBot
        (widimWithBot (fun a b : ↥(soficMapSet G ρ ∅ 1 (σ i)) ↦
          prodDistInfty ρ a.val b.val) ε.val) (d i)) = fun _ ↦ ⊥ := by ext i; simp
    rw [hbot, Filter.limsup_const]
    exact bot_le
  · obtain ⟨B₀, hB₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set (X × X))).bddAbove_image
      hρ.continuous.continuousOn
    let B : ℝ := max 1 B₀
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB : ∀ x y : X, ρ x y ≤ B := fun x y ↦
      (hB₀ ⟨(x, y), Set.mem_univ _, rfl⟩).trans (le_max_right _ _)
    rw [soficMeanDimWith_def]
    refine iSup_le fun ε ↦ ?_
    let W : ℝ := ε.val / 8
    have hW : 0 < W := div_pos ε.property (by norm_num)
    obtain ⟨C, hC_ne, hC_cov⟩ := exists_finset_open_ball_cover hρ hW
    let M : ℕ := C.card
    have hM : 1 ≤ M := hC_ne.card_pos
    let c : Fin M → X := fun m ↦ (C.equivFin.symm m).val
    have hnet : ∀ x : X, ∃ m : Fin M, ρ x (c m) < W := fun x ↦ by
      obtain ⟨y, hyC, hxy⟩ := hC_cov x
      exact ⟨C.equivFin ⟨y, hyC⟩, by simpa [c] using hxy⟩
    let D_ε := ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}),
      Filter.limsup (fun i ↦ divNatWithBot
        (widimWithBot (fun a b : ↥(soficMapSet G ρ F δ.val (σ i)) ↦
          prodDistInfty ρ a.val b.val) ε.val) (d i)) atTop
    let L (η : ℝ) : ℕ := Nat.floor (W / (3 * η))
    have h_eta_bound : ∀ η : ℝ, 0 < η → η < min 1 (W / 6) →
        D_ε ≤ divENNWithBotENN (soficScaleEntropy G d σ ρ η)
          (ENNReal.ofReal (Real.log (L η : ℝ))) +
          ((ENNReal.ofReal ((M : ℝ) * Real.log 2 / Real.log (L η : ℝ)) : ℝ≥0∞) :
            WithBot ℝ≥0∞) := by
      intro η hη0 hη_lt
      have hη_W : 6 * η ≤ W := (by linarith [hη_lt.trans_le (min_le_right _ _)])
      have hL2 : 2 ≤ L η :=
        Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; norm_num; linarith)
      have hlogL_pos : 0 < Real.log (L η : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < L η))
      let c₁ : ℝ≥0∞ := ENNReal.ofReal (Real.log (L η : ℝ))
      let c₂ : ℝ≥0∞ := ENNReal.ofReal ((M : ℝ) * Real.log 2 / Real.log (L η : ℝ))
      have hc₁0 : 0 < c₁ := ENNReal.ofReal_pos.mpr hlogL_pos
      have hc₁_top : c₁ ≠ ⊤ := ENNReal.ofReal_ne_top
      have hc₂_top : c₂ ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [soficScaleEntropy_def G (ρ := ρ)]
      refine le_divENNWithBotENN_iInf₂_add hc₁0 hc₁_top fun F δ ↦ ?_
      refine (iInf₂_le F δ).trans ?_
      rw [soficScaleEntropyWith_def G (ρ := ρ)]
      refine le_trans ?_ (add_le_add
        (withBot_limsup_divENN_le _ hc₁0 hc₁_top) le_rfl)
      refine le_trans ?_ (withBot_limsup_add_le_const _ hc₂_top)
      refine Filter.limsup_le_limsup (Eventually.of_forall fun i ↦ ?_)
      let Y := soficMapSet G ρ F δ.val (σ i)
      rcases Y.eq_empty_or_nonempty with hY_emp | hY_ne
      · have hbot : widimWithBot (fun a b : ↥Y ↦ prodDistInfty ρ a.val b.val) ε.val = ⊥ := by
          have : IsEmpty ↥Y := ⟨fun y ↦ by rw [hY_emp] at y; exact y.property⟩
          simp
        rw [hbot, divNatWithBot_bot]
        exact bot_le
      · have hcompY : IsCompact Y := isCompact_soficMapSet G hρ F δ.val (σ i)
        obtain ⟨_, hret⟩ :=
            widimWithBot_le_natLog_of_compact hρ (hd i) hcompY hM c hB1 hB ε.property hnet
          hη0 hη_W
        obtain ⟨E, hE_card, hE_ne, hwid_le⟩ := hret hY_ne
        have hE_pos : 0 < E.card := hE_ne.card_pos
        let k : ℕ := Nat.log (L η) (E.card * 2 ^ (d i * M))
        have hdiv_le1 : divNatWithBot (widimWithBot
            (fun a b : ↥Y ↦ prodDistInfty ρ a.val b.val) ε.val)
            (d i) ≤ divNatWithBot ((k : ℕ∞) : WithBot ℕ∞) (d i) :=
          divNatWithBot_mono_left hwid_le (d i)
        have hpow_le : (L η) ^ k ≤ E.card * 2 ^ (d i * M) :=
          Nat.pow_log_le_self (L η) (Nat.mul_pos hE_pos (pow_pos (by norm_num) _)).ne'
        have hlog_ineq : (k : ℝ) * Real.log (L η : ℝ) ≤
            Real.log (E.card : ℝ) + ((d i : ℝ) * (M : ℝ)) * Real.log 2 := by
          have h1 : (1 : ℝ) ≤ ((L η : ℝ) ^ k) := by
            have : 1 ≤ (L η) ^ k := Nat.one_le_pow k (L η) (by omega)
            exact_mod_cast this
          have h2 : ((L η : ℝ) ^ k) ≤ (E.card : ℝ) * (2 : ℝ) ^ (d i * M) := by
            exact_mod_cast hpow_le
          have h3 := Real.log_le_log (by positivity) h2
          rw [Real.log_pow, Real.log_mul (Nat.cast_pos.mpr hE_pos).ne' (by positivity),
            Real.log_pow, Nat.cast_mul] at h3
          linarith
        have hdi_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd i)
        have hreal_div : (k : ℝ) / (d i : ℝ) ≤
            (Real.log (E.card : ℝ) / (d i : ℝ)) / Real.log (L η : ℝ) +
              (M : ℝ) * Real.log 2 / Real.log (L η : ℝ) := by
          have hdiv_d : (k : ℝ) / (d i : ℝ) * Real.log (L η : ℝ) ≤
              Real.log (E.card : ℝ) / (d i : ℝ) + (M : ℝ) * Real.log 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hdi_pos]
            calc (k : ℝ) * Real.log (L η : ℝ)
                ≤ Real.log (E.card : ℝ) + ((d i : ℝ) * (M : ℝ)) * Real.log 2 := hlog_ineq
              _ = (Real.log (E.card : ℝ) / (d i : ℝ) + (M : ℝ) * Real.log 2) * (d i : ℝ) := by
                  field_simp [hdi_pos.ne']
          rw [← add_div, le_div_iff₀ hlogL_pos]
          exact hdiv_d
        have hsep_coe : sepCardWith (prodDistInfty ρ) η Y = (E.card : ℕ∞) := by
          classical
          refine Eq.trans ?_ hE_card.symm
          rw [sepCardWith_def, sepCardWith_def]
          refine le_antisymm ?_ ?_
          · refine iSup₂_le fun E' hE'Y ↦ iSup_le fun hsep' ↦ ?_
            let fsub : {x : Fin (d i) → X // x ∈ E'} → ↥Y := fun a ↦ ⟨a.val, hE'Y a.property⟩
            have hfsub_inj : Function.Injective fsub := fun a b h ↦
              Subtype.ext (congrArg (Subtype.val : ↥Y → Fin (d i) → X) h)
            let E'sub : Finset ↥Y := E'.attach.image fsub
            have hE'sub_card : E'sub.card = E'.card := by
              rw [Finset.card_image_of_injective _ hfsub_inj, Finset.card_attach]
            rw [← hE'sub_card]
            refine le_iSup₂_of_le E'sub (Set.subset_univ _)
              (le_iSup_of_le (isSeparatedWith_iff.mpr fun a ha b hb hab ↦ ?_) le_rfl)
            rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a₀, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨b₀, _, rfl⟩
            exact (isSeparatedWith_iff.mp hsep') a₀.property b₀.property
              (fun h ↦ hab (Subtype.ext h))
          · refine iSup₂_le fun E' _ ↦ iSup_le fun hsep' ↦ ?_
            let E'amb : Finset (Fin (d i) → X) := E'.image Subtype.val
            have hE'amb_card : E'amb.card = E'.card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            rw [← hE'amb_card]
            refine le_iSup₂_of_le E'amb (fun x hx ↦ ?_)
              (le_iSup_of_le (isSeparatedWith_iff.mpr fun a ha b hb hab ↦ ?_) le_rfl)
            · rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩; exact a.property
            · rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a₀, ha₀, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨b₀, hb₀, rfl⟩
              exact (isSeparatedWith_iff.mp hsep') ha₀ hb₀ (fun h ↦ hab (congrArg Subtype.val h))
        rw [hsep_coe, ennLogNat_natCast hE_pos, divENNWithBot_coe, divENNWithBotENN_coe]
        refine hdiv_le1.trans ?_
        rw [divNatWithBot_coe, ENat.toENNReal_coe]
        change (((k : ℝ≥0∞) / (d i : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
          ((ENNReal.ofReal (Real.log (E.card : ℝ)) / (d i : ℝ≥0∞) / c₁ + c₂ : ℝ≥0∞) :
            WithBot ℝ≥0∞)
        rw [WithBot.coe_le_coe, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast (d i),
          ← ENNReal.ofReal_div_of_pos hdi_pos, ← ENNReal.ofReal_div_of_pos hdi_pos,
          ← ENNReal.ofReal_div_of_pos hlogL_pos, ← ENNReal.ofReal_add
            (div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hE_pos)) hdi_pos.le)
              hlogL_pos.le) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hreal_div
    rw [soficLowerMetricMeanDimWith_def]
    let R := Filter.liminf (fun η : ℝ ↦
      divENNWithBotENN (soficScaleEntropy G d σ ρ η) (ENNReal.ofReal |Real.log η|)) (𝓝[>] 0)
    change D_ε ≤ R
    rcases eq_or_ne D_ε ⊥ with hD_bot | hD_ne
    · rw [hD_bot]; exact bot_le
    · obtain ⟨d₀, hd₀⟩ := WithBot.ne_bot_iff_exists.mp hD_ne
      rcases eq_or_ne R ⊥ with hR_bot | hR_ne
      · have hR_lt : R < ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) := hR_bot.symm ▸ WithBot.bot_lt_coe 0
        have hfreq_lt0 := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hR_lt
        have hev_Ioo := Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hW (by norm_num : (0 : ℝ) < 6)))
        obtain ⟨η, hη_lt0, hη⟩ := (hfreq_lt0.and_eventually hev_Ioo).exists
        have hsc_bot : soficScaleEntropy G d σ ρ η = ⊥ := by
          rcases eq_or_ne (soficScaleEntropy G d σ ρ η) ⊥ with hbot | hne
          · exact hbot
          · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hne
            rw [← hr, divENNWithBotENN_coe] at hη_lt0
            change ((r / ENNReal.ofReal |Real.log η| : ℝ≥0∞) : WithBot ℝ≥0∞) <
              ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) at hη_lt0
            rw [WithBot.coe_lt_coe] at hη_lt0
            exact absurd hη_lt0 (not_lt_of_ge (zero_le : (0 : ℝ≥0∞) ≤ _))
        have hle := h_eta_bound η hη.1 hη.2
        rw [hsc_bot, divENNWithBotENN_bot] at hle
        exact absurd (eq_bot_iff.mpr hle) hD_ne
      · obtain ⟨r₀, hr₀⟩ := WithBot.ne_bot_iff_exists.mp hR_ne
        rcases eq_or_ne r₀ ⊤ with rfl | hr₀_top
        · exact (le_top : D_ε ≤ ⊤).trans_eq (hr₀.symm.trans WithBot.coe_top).symm
        · rw [← hd₀, ← hr₀, WithBot.coe_le_coe]
          refine ENNReal.le_of_forall_pos_le_add fun θ hθ _ ↦ ?_
          let θ₁ : ℝ≥0 := θ / 4
          have hθ₁ : 0 < θ₁ := div_pos hθ (by norm_num)
          have hR_lt : R < ((r₀ + (θ₁ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
            rw [← hr₀, WithBot.coe_lt_coe]
            exact ENNReal.lt_add_right hr₀_top (ENNReal.coe_ne_zero.mpr hθ₁.ne')
          have hfreq_R : ∃ᶠ η in 𝓝[>] (0 : ℝ),
              divENNWithBotENN (soficScaleEntropy G d σ ρ η) (ENNReal.ofReal |Real.log η|) <
                ((r₀ + (θ₁ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
            Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hR_lt
          have hev_Ioo : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioo (0 : ℝ) (min 1 (W / 6)) :=
            Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hW (by norm_num : (0 : ℝ) < 6)))
          have hev_ratio : ∀ᶠ η in 𝓝[>] (0 : ℝ),
              (r₀ + (θ₁ : ℝ≥0∞)) *
                (ENNReal.ofReal |Real.log η| / ENNReal.ofReal (Real.log (L η : ℝ))) <
                r₀ + 2 * (θ₁ : ℝ≥0∞) := by
            have hlim : Tendsto (fun η : ℝ ↦ (r₀ + (θ₁ : ℝ≥0∞)) *
                (ENNReal.ofReal |Real.log η| / ENNReal.ofReal (Real.log (L η : ℝ))))
                (𝓝[>] 0) (𝓝 (r₀ + (θ₁ : ℝ≥0∞))) := by
              simpa only [mul_one] using ENNReal.Tendsto.const_mul
                (tendsto_absLog_div_floor_div hW)
                (Or.inr (ENNReal.add_ne_top.mpr ⟨hr₀_top, ENNReal.coe_ne_top⟩))
            have hlt : r₀ + (θ₁ : ℝ≥0∞) < r₀ + 2 * (θ₁ : ℝ≥0∞) := by
              rw [two_mul, ← add_assoc]
              exact ENNReal.lt_add_right
                (ENNReal.add_ne_top.mpr ⟨hr₀_top, ENNReal.coe_ne_top⟩)
                (ENNReal.coe_ne_zero.mpr hθ₁.ne')
            exact hlim.eventually (gt_mem_nhds hlt)
          have hev_c2 : ∀ᶠ η in 𝓝[>] (0 : ℝ),
              ENNReal.ofReal ((M : ℝ) * Real.log 2 / Real.log (L η : ℝ)) < (θ₁ : ℝ≥0∞) := by
            have hreal_c2 : Tendsto (fun η : ℝ ↦ (M : ℝ) * Real.log 2 / Real.log (L η : ℝ))
                (𝓝[>] 0) (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_log_floor_atTop hW)
            have henn_c2 : Tendsto
                (ENNReal.ofReal ∘ fun η : ℝ ↦ (M : ℝ) * Real.log 2 / Real.log (L η : ℝ))
                (𝓝[>] 0) (𝓝 0) := by
              simpa only [ENNReal.ofReal_zero] using
                (ENNReal.continuous_ofReal.tendsto 0).comp hreal_c2
            exact henn_c2.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hθ₁))
          obtain ⟨η, hη_R, hη_Ioo, hη_rat, hη_c2⟩ :=
            (hfreq_R.and_eventually (hev_Ioo.and (hev_ratio.and hev_c2))).exists
          have hD_le := h_eta_bound η hη_Ioo.1 hη_Ioo.2
          rw [← hd₀] at hD_le
          rcases eq_or_ne (soficScaleEntropy G d σ ρ η) ⊥ with hbot | hsc_ne
          · rw [hbot, divENNWithBotENN_bot] at hD_le
            exact absurd hD_le (not_le_of_gt (WithBot.bot_lt_coe d₀))
          · obtain ⟨rs, hrs⟩ := WithBot.ne_bot_iff_exists.mp hsc_ne
            rw [← hrs, divENNWithBotENN_coe] at hη_R hD_le
            change ((d₀ : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
              ((rs / ENNReal.ofReal (Real.log (L η : ℝ)) +
                ENNReal.ofReal ((M : ℝ) * Real.log 2 / Real.log (L η : ℝ)) : ℝ≥0∞) :
                WithBot ℝ≥0∞) at hD_le
            rw [WithBot.coe_le_coe] at hD_le
            rw [WithBot.coe_lt_coe] at hη_R
            have hη1 : η < 1 := hη_Ioo.2.trans_le (min_le_left _ _)
            have hlog_ne0 : ENNReal.ofReal |Real.log η| ≠ 0 :=
              (ENNReal.ofReal_pos.mpr (abs_pos.mpr (Real.log_neg hη_Ioo.1 hη1).ne)).ne'
            have hrs_le : rs ≤ (r₀ + (θ₁ : ℝ≥0∞)) * ENNReal.ofReal |Real.log η| :=
              (ENNReal.div_lt_iff (Or.inl hlog_ne0) (Or.inl ENNReal.ofReal_ne_top)).mp hη_R |>.le
            have h3 : 2 * θ₁ + θ₁ ≤ θ := by
              dsimp [θ₁]; rw [← NNReal.coe_le_coe]; push_cast; linarith [θ.coe_nonneg]
            calc d₀ ≤ rs / ENNReal.ofReal (Real.log (L η : ℝ)) +
                  ENNReal.ofReal ((M : ℝ) * Real.log 2 / Real.log (L η : ℝ)) := hD_le
              _ ≤ ((r₀ + (θ₁ : ℝ≥0∞)) * ENNReal.ofReal |Real.log η|) /
                    ENNReal.ofReal (Real.log (L η : ℝ)) + (θ₁ : ℝ≥0∞) :=
                  add_le_add (ENNReal.div_le_div_right hrs_le _) hη_c2.le
              _ = (r₀ + (θ₁ : ℝ≥0∞)) *
                    (ENNReal.ofReal |Real.log η| / ENNReal.ofReal (Real.log (L η : ℝ))) +
                    (θ₁ : ℝ≥0∞) := by rw [mul_div_assoc]
              _ ≤ (r₀ + 2 * (θ₁ : ℝ≥0∞)) + (θ₁ : ℝ≥0∞) := add_le_add hη_rat.le le_rfl
              _ ≤ r₀ + (θ : ℝ≥0∞) := by rw [add_assoc]; exact add_le_add le_rfl (mod_cast h3)

/-- **Metric comparison inequality** (upper metric mean dimension form): for every compatible
metric $\rho$ on a compact space $X$ with positive approximation degrees $d_i > 0$,
$\mathrm{mdim}_\Sigma(X, \rho) \le \overline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, \rho)$. -/
theorem soficMeanDimWith_le_soficUpperMetricMeanDimWith
    (G : Type*) {X : Type*} [SMul G X] [TopologicalSpace X] [CompactSpace X]
    [ContinuousConstSMul G X] {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (σ : ∀ i, G → Equiv.Perm (Fin (d i))) {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    soficMeanDimWith G d σ ρ ≤ soficUpperMetricMeanDimWith G d σ ρ :=
  (soficMeanDimWith_le_soficLowerMetricMeanDimWith G hd σ hρ).trans
    (soficLowerMetricMeanDimWith_le_upper G d σ ρ)

/-- **Metric comparison inequality** (`[Li13, Thm 6.1]`, intrinsic form): for any continuous
action of a group $G$ on a compact topological space $X$ and any sequence of permutations
$\sigma_i : G \to \mathrm{Sym}(d_i)$ with $d_i > 0$,
$\mathrm{mdim}_\Sigma(X) \le \mathrm{mdim}_{\Sigma,\mathrm{M}}(X)$. -/
theorem soficMeanDim_le_soficMetricMeanDim
    (G X : Type*) [SMul G X] [TopologicalSpace X] [CompactSpace X]
    [ContinuousConstSMul G X] {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (σ : ∀ i, G → Equiv.Perm (Fin (d i))) :
    soficMeanDim G X d σ ≤ soficMetricMeanDim G X d σ := by
  classical
  rw [soficMetricMeanDim_def]
  refine le_iInf fun ρ ↦ ?_
  rw [soficMeanDim_eq_soficMeanDimWith G d σ ρ.property]
  exact soficMeanDimWith_le_soficLowerMetricMeanDimWith G hd σ ρ.property

end AsymptoticComparison

end Dynamics
