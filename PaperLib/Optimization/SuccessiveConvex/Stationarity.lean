/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SuccessiveConvex.Duality
public import PaperLib.Optimization.SuccessiveConvex.Convergence
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Sequences
import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# KKT Stationarity and Pathwise CSSCA Convergence

Constrained KKT stationarity, threshold-upcrossing and compact cluster-point convergence lemmas,
and pathwise Constrained Stochastic Successive Convex/Concave Approximation (CSSCA) convergence:

1. **KKT stationarity predicate and upcrossing / cluster-point lemmas**:
   Constrained KKT stationarity `Optimization.IsKKTStationaryOn`, `Set.univ` and interior
   characterizations (`Optimization.isKKTStationaryOn_univ_iff`,
   `Optimization.isKKTStationaryOn_univ_of_mem_interior`), the deterministic real-sequence
   threshold-upcrossing convergence lemma `Optimization.tendsto_zero_of_summable_mul_of_lipschitz`,
   and compact unique-cluster-point convergence
   `Optimization.tendsto_of_isCompact_of_unique_mapClusterPt`.
2. **Subproblem KKT bounds and pathwise CSSCA KKT stationarity**:
   Gradient-Lipschitz boundedness (`Optimization.bdd_and_lip_on_of_gradient_lip`), uniform Slater
   KKT multiplier bounds (`Optimization.exists_uniform_kkt_multiplier_seq`), subsequence KKT
   stationarity (`Optimization.isKKTStationaryOn_of_subseq_tendsto`), pathwise merit descent and
   subsequential KKT stationarity (`Optimization.cssca_pathwise_subseq_stationarity`), and
   full-sequence step vanishing and cluster-point KKT stationarity
   (`Optimization.cssca_pathwise_tendsto_of_lipschitz_oracle`).

## Main declarations

- **KKT stationarity and convergence lemmas**:
  `Optimization.IsKKTStationaryOn`, `Optimization.isKKTStationaryOn_def`,
  `Optimization.isKKTStationaryOn_iff`, `Optimization.isKKTStationaryOn_univ_iff`,
  `Optimization.isKKTStationaryOn_univ_of_mem_interior`,
  `Optimization.tendsto_zero_of_summable_mul_of_lipschitz`,
  `Optimization.tendsto_of_isCompact_of_unique_mapClusterPt`.
- **Subproblem multiplier bounds and pathwise CSSCA convergence**:
  `Optimization.bdd_and_lip_on_of_gradient_lip`,
  `Optimization.exists_uniform_kkt_multiplier_seq`,
  `Optimization.isKKTStationaryOn_of_subseq_tendsto`,
  `Optimization.cssca_pathwise_subseq_stationarity`,
  `Optimization.cssca_pathwise_tendsto_of_lipschitz_oracle`.

## References

* Minjie Tang, Photios A. Stavrou, Marios Kountouris, *CSI-Free Low-Complexity Remote State
  Estimation over Wireless MIMO Fading Channels using Semantic Analog Aggregation*,
  arXiv:2501.14358 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Optimization

/-! ### 1. KKT Stationarity and Threshold-Upcrossing Convergence -/

section KKTStationarity

/-- **Constrained KKT stationarity predicate** for maximizing `f₀ : E → ℝ` subject to `x ∈ C` and
`0 ≤ f₁ x` in a real Hilbert space `E`. -/
def IsKKTStationaryOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : Set E) (f₀ f₁ : E → ℝ) (xStar : E) : Prop :=
  xStar ∈ C ∧ 0 ≤ f₁ xStar ∧
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * f₁ xStar = 0 ∧
      ∀ y ∈ C, ⟪gradient f₀ xStar + lam • gradient f₁ xStar, y - xStar⟫_ℝ ≤ 0

/-- Definitional unfolding of `Optimization.IsKKTStationaryOn`. -/
theorem isKKTStationaryOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (C : Set E) (f₀ f₁ : E → ℝ) :
    IsKKTStationaryOn C f₀ f₁ =
      fun xStar ↦ xStar ∈ C ∧ 0 ≤ f₁ xStar ∧
        ∃ lam : ℝ, 0 ≤ lam ∧ lam * f₁ xStar = 0 ∧
          ∀ y ∈ C, ⟪gradient f₀ xStar + lam • gradient f₁ xStar, y - xStar⟫_ℝ ≤ 0 := rfl

/-- Characterization of `Optimization.IsKKTStationaryOn`. -/
@[simp, grind =] theorem isKKTStationaryOn_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (f₀ f₁ : E → ℝ) (xStar : E) :
    IsKKTStationaryOn C f₀ f₁ xStar ↔
      xStar ∈ C ∧ 0 ≤ f₁ xStar ∧
        ∃ lam : ℝ, 0 ≤ lam ∧ lam * f₁ xStar = 0 ∧
          ∀ y ∈ C, ⟪gradient f₀ xStar + lam • gradient f₁ xStar, y - xStar⟫_ℝ ≤ 0 := Iff.rfl

/-- Characterization of `Optimization.IsKKTStationaryOn` on `Set.univ`: primal feasibility,
nonnegative multiplier, complementary slackness, and vanishing Lagrangian gradient. -/
theorem isKKTStationaryOn_univ_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f₀ f₁ : E → ℝ) (xStar : E) :
    IsKKTStationaryOn Set.univ f₀ f₁ xStar ↔
      0 ≤ f₁ xStar ∧
        ∃ lam : ℝ, 0 ≤ lam ∧ lam * f₁ xStar = 0 ∧
          gradient f₀ xStar + lam • gradient f₁ xStar = 0 := by
  simp only [isKKTStationaryOn_iff, Set.mem_univ, forall_true_left, true_and]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ eq_zero_of_forall_inner_sub_nonpos h, fun h y ↦ by simp [h]⟩

/-- An interior KKT stationary point of `C` is KKT stationary on `Set.univ`. -/
theorem isKKTStationaryOn_univ_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} {f₀ f₁ : E → ℝ} {xStar : E}
    (hx_int : xStar ∈ interior C) (hkkt : IsKKTStationaryOn C f₀ f₁ xStar) :
    IsKKTStationaryOn Set.univ f₀ f₁ xStar := by
  rw [isKKTStationaryOn_univ_iff]
  obtain ⟨_, hfeas, lam, hlam, hcomp, hvi⟩ := hkkt
  refine ⟨hfeas, lam, hlam, hcomp, ?_⟩
  set g : E := gradient f₀ xStar + lam • gradient f₁ xStar
  by_contra hg_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let y : E := xStar + (r / (2 * ‖g‖)) • g
  have hy_mem : y ∈ C := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hy_sub : y - xStar = (r / (2 * ‖g‖)) • g := add_sub_cancel_left xStar _
    rw [hy_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : (r / (2 * ‖g‖)) * ‖g‖ = r / 2 := by field_simp [hg_pos.ne']
    linarith
  have h1 := hvi y hy_mem
  have hy_sub : y - xStar = (r / (2 * ‖g‖)) • g := add_sub_cancel_left xStar _
  rw [hy_sub, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have hpos : 0 < (r / (2 * ‖g‖)) * ‖g‖ ^ 2 := by positivity
  linarith

private lemma exists_strictMono_tendsto_zero_of_summable_mul {a γ : ℕ → ℝ}
    (ha_nonneg : ∀ r, 0 ≤ a r) (hγ_nonneg : ∀ r, 0 ≤ γ r)
    (hγ_ns : ¬ Summable γ) (hsum : Summable (fun r ↦ γ r * a r)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ a (φ k)) atTop (𝓝 0) := by
  have hfreq : ∀ k N : ℕ, ∃ r ≥ N, a r < 1 / ((k : ℝ) + 1) := by
    intro k N
    by_contra hall
    push Not at hall
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcomp : ∀ r ≥ N, γ r ≤ ((k : ℝ) + 1) * (γ r * a r) := by
      intro r hr
      have h1 : 1 ≤ a r * ((k : ℝ) + 1) := (div_le_iff₀ hk_pos).mp (hall r hr)
      calc γ r = γ r * 1 := (mul_one _).symm
        _ ≤ γ r * (a r * ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 (hγ_nonneg r)
        _ = ((k : ℝ) + 1) * (γ r * a r) := by ring
    have hsum_tail : Summable (fun r ↦ γ (r + N)) := by
      refine Summable.of_nonneg_of_le (fun r ↦ hγ_nonneg (r + N))
        (fun r ↦ hcomp (r + N) (Nat.le_add_left N r)) ?_
      exact ((summable_nat_add_iff N).mpr hsum).mul_left ((k : ℝ) + 1)
    exact hγ_ns ((summable_nat_add_iff N).mp hsum_tail)
  let step : ℕ → ℕ → ℕ := fun k prev ↦ Classical.choose (hfreq k (prev + 1))
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0 0)) (fun k prev ↦ step (k + 1) prev)
  have hφ_succ : ∀ k, φ k < φ (k + 1) := fun k ↦ by
    change φ k < Classical.choose (hfreq (k + 1) (φ k + 1))
    exact Nat.lt_of_succ_le (Classical.choose_spec (hfreq (k + 1) (φ k + 1))).1
  have hφ_bnd : ∀ k, a (φ k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero => simpa [φ] using (Classical.choose_spec (hfreq 0 0)).2
    | succ k =>
      change a (Classical.choose (hfreq (k + 1) (φ k + 1))) < 1 / (((k + 1 : ℕ) : ℝ) + 1)
      exact (Classical.choose_spec (hfreq (k + 1) (φ k + 1))).2
  refine ⟨φ, strictMono_nat_of_lt_succ hφ_succ, ?_⟩
  refine squeeze_zero (fun k ↦ ha_nonneg (φ k)) (fun k ↦ (hφ_bnd k).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Real-sequence threshold-upcrossing convergence lemma**: if `d r ≥ 0`, `γ r ≥ 0` satisfies
`∑ γ r = ∞` and `γ r → 0`, `∑ γ r * u r ^ 2 < ∞`, `d r - u r → 0`, and
`|d (r + 1) - d r| ≤ L * γ r`, then `d r → 0`. -/
theorem tendsto_zero_of_summable_mul_of_lipschitz
    {d u γ : ℕ → ℝ} (hd_nonneg : ∀ r, 0 ≤ d r) (hγ_nonneg : ∀ r, 0 ≤ γ r)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hu_sum : Summable (fun r ↦ γ r * u r ^ 2))
    (hdu : Tendsto (fun r ↦ d r - u r) atTop (𝓝 0))
    {L : ℝ} (hL : 0 ≤ L) (hd_lip : ∀ r, |d (r + 1) - d r| ≤ L * γ r) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε₂, hε₂_pos, hfreq₂⟩ := hnot
  let ε : ℝ := ε₂ / 2
  have hε_pos : 0 < ε := half_pos hε₂_pos
  have hfreq_hi : ∀ N : ℕ, ∃ r ≥ N, 2 * ε ≤ d r := by
    intro N
    obtain ⟨r, hrN, hr_dist⟩ := hfreq₂ N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg r)] at hr_dist
    dsimp only [ε]
    exact ⟨r, hrN, by linarith⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ r ≥ N₁, |d r - u r| ≤ ε / 2 := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdu (ε / 2) (half_pos hε_pos)
    refine ⟨N₁, fun r hr ↦ ?_⟩
    have h1 := hN₁ r hr
    rw [Real.dist_eq, sub_zero] at h1
    exact h1.le
  let ind : ℕ → ℝ := fun r ↦ γ r * (if ε ≤ d r then (1 : ℝ) else 0)
  have hind_nonneg : ∀ r, 0 ≤ ind r := fun r ↦ by
    dsimp only [ind]; split_ifs <;> positivity [hγ_nonneg r]
  have hind_sum : Summable ind := by
    rw [← summable_nat_add_iff N₁]
    refine Summable.of_nonneg_of_le (fun r ↦ hind_nonneg (r + N₁)) (fun r ↦ ?_)
      ((summable_nat_add_iff N₁).mpr (hu_sum.mul_left (4 / ε ^ 2)))
    have hr := hN₁ (r + N₁) (Nat.le_add_left N₁ r)
    dsimp only [ind]
    split_ifs with hd_ge
    · rw [mul_one]
      have hu_ge : ε / 2 ≤ u (r + N₁) := by linarith [(abs_le.mp hr).2]
      have hsq : (ε / 2) ^ 2 ≤ u (r + N₁) ^ 2 := pow_le_pow_left₀ (by positivity) hu_ge 2
      have h1 : 1 ≤ (4 / ε ^ 2) * u (r + N₁) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 / ε ^ 2)
        have : (4 / ε ^ 2) * (ε / 2) ^ 2 = 1 := by field_simp [hε_pos.ne']; ring
        linarith
      calc γ (r + N₁) = γ (r + N₁) * 1 := (mul_one _).symm
        _ ≤ γ (r + N₁) * ((4 / ε ^ 2) * u (r + N₁) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (hγ_nonneg (r + N₁))
        _ = (4 / ε ^ 2) * (γ (r + N₁) * u (r + N₁) ^ 2) := by ring
    · rw [mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hγ_nonneg (r + N₁)) (sq_nonneg _))
  have hfreq_lo : ∀ N : ℕ, ∃ r ≥ N, d r < ε := by
    intro N
    by_contra hall
    push Not at hall
    have htail : Summable (fun r ↦ γ (r + N)) := by
      refine Summable.of_nonneg_of_le (fun r ↦ hγ_nonneg (r + N)) (fun r ↦ ?_)
        ((summable_nat_add_iff N).mpr hind_sum)
      dsimp only [ind]
      split_ifs with h
      · rw [mul_one]
      · exact absurd (hall (r + N) (Nat.le_add_left N r)) h
    exact hγ_ns ((summable_nat_add_iff N).mp htail)
  obtain ⟨N₂, hN₂_γ⟩ : ∃ N₂ : ℕ, ∀ r ≥ N₂, L * γ r ≤ ε / 2 := by
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hγ_zero.const_mul L) (ε / 2) (half_pos hε_pos)
    refine ⟨N₂, fun r hr ↦ ?_⟩
    have h1 := hN₂ r hr
    rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hL (hγ_nonneg r))] at h1
    exact h1.le
  have hCauchy : ∃ N₃ : ℕ, ∀ a b : ℕ, N₃ ≤ a → a ≤ b →
      ∑ r ∈ Finset.Ico a b, ind r < ε / (2 * (L + 1)) := by
    have hlim := hind_sum.hasSum.tendsto_sum_nat
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hlim (ε / (4 * (L + 1))) (by positivity)
    refine ⟨N₃, fun a b ha hab ↦ ?_⟩
    have hda := hN₃ a ha
    have hdb := hN₃ b (ha.trans hab)
    rw [Real.dist_eq] at hda hdb
    have hsum_eq : ∑ r ∈ Finset.Ico a b, ind r =
        (∑ r ∈ Finset.range b, ind r) - (∑ r ∈ Finset.range a, ind r) :=
      Finset.sum_Ico_eq_sub ind hab
    rw [hsum_eq]
    have habs_le : |(∑ r ∈ Finset.range b, ind r) - (∑ r ∈ Finset.range a, ind r)| ≤
        |(∑ r ∈ Finset.range b, ind r) - ∑' r, ind r| +
          |(∑ r ∈ Finset.range a, ind r) - ∑' r, ind r| := by
      have : (∑ r ∈ Finset.range b, ind r) - (∑ r ∈ Finset.range a, ind r) =
          ((∑ r ∈ Finset.range b, ind r) - ∑' r, ind r) -
            ((∑ r ∈ Finset.range a, ind r) - ∑' r, ind r) := by ring
      rw [this]
      exact abs_sub _ _
    have hlt : |(∑ r ∈ Finset.range b, ind r) - (∑ r ∈ Finset.range a, ind r)| <
        ε / (4 * (L + 1)) + ε / (4 * (L + 1)) := by linarith
    have heq_eps : ε / (4 * (L + 1)) + ε / (4 * (L + 1)) = ε / (2 * (L + 1)) := by
      have : (L + 1) ≠ 0 := by linarith
      field_simp [this]; ring
    exact (le_abs_self _).trans_lt (hlt.trans_eq heq_eps)
  obtain ⟨N₃, hN₃⟩ := hCauchy
  let N₀ := max (max N₁ N₂) N₃
  obtain ⟨a, ha_ge, ha_lt⟩ := hfreq_lo N₀
  obtain ⟨b, hb_ge, hb_ge2⟩ := hfreq_hi (a + 1)
  let S_lo : Finset ℕ := (Finset.Icc a b).filter (fun r ↦ d r < ε)
  have hS_ne : S_lo.Nonempty := ⟨a, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ha_lt⟩⟩
  let k : ℕ := S_lo.max' hS_ne
  have hk_mem : k ∈ S_lo := Finset.max'_mem S_lo hS_ne
  have hk_icc : k ∈ Finset.Icc a b := (Finset.mem_filter.mp hk_mem).1
  have hk_lt : d k < ε := (Finset.mem_filter.mp hk_mem).2
  have ha_le_k : a ≤ k := (Finset.mem_Icc.mp hk_icc).1
  have hk_lt_b : k < b := by
    rcases (Finset.mem_Icc.mp hk_icc).2.eq_or_lt with hkb | hlt
    · rw [hkb] at hk_lt; linarith
    · exact hlt
  have hk1_ge : ε ≤ d (k + 1) := by
    by_contra hlt
    push Not at hlt
    have hk1_mem : k + 1 ∈ S_lo := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hk_lt_b⟩, hlt⟩
    exact (Nat.lt_succ_self k).not_ge (Finset.le_max' S_lo (k + 1) hk1_mem)
  have hk_ge_N2 : N₂ ≤ k :=
    ((le_max_right N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans ha_ge)).trans ha_le_k
  have hk1_lt : d (k + 1) < 3 * ε / 2 := by
    have hstep := hd_lip k
    have hγk := hN₂_γ k hk_ge_N2
    linarith [(abs_le.mp hstep).2]
  have hk1_lt_b : k + 1 < b := by
    rcases (by omega : k + 1 ≤ b).eq_or_lt with hkb | hlt
    · rw [hkb] at hk1_lt; linarith
    · exact hlt
  have hge_eps_ico : ∀ r ∈ Finset.Ico (k + 1) b, ε ≤ d r := by
    intro r hr
    by_contra hlt
    push Not at hlt
    have hr1 : k + 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hr2 : r < b := (Finset.mem_Ico.mp hr).2
    have hr_mem : r ∈ S_lo := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hr2.le⟩, hlt⟩
    have := Finset.le_max' S_lo r hr_mem
    omega
  have htele : d b - d (k + 1) ≤ ∑ r ∈ Finset.Ico (k + 1) b, |d (r + 1) - d r| := by
    have hsum_id : ∀ n ≥ k + 1,
        ∑ r ∈ Finset.Ico (k + 1) n, (d (r + 1) - d r) = d n - d (k + 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
    rw [← hsum_id b hk1_lt_b.le]
    exact Finset.sum_le_sum fun r _ ↦ le_abs_self _
  have hsum_lip : ∑ r ∈ Finset.Ico (k + 1) b, |d (r + 1) - d r| ≤
      L * ∑ r ∈ Finset.Ico (k + 1) b, ind r := by
    calc ∑ r ∈ Finset.Ico (k + 1) b, |d (r + 1) - d r|
        ≤ ∑ r ∈ Finset.Ico (k + 1) b, L * γ r := Finset.sum_le_sum fun r _ ↦ hd_lip r
      _ = ∑ r ∈ Finset.Ico (k + 1) b, L * ind r := Finset.sum_congr rfl fun r hr ↦ by
          dsimp only [ind]
          split_ifs with h
          · rw [mul_one]
          · exact absurd (hge_eps_ico r hr) h
      _ = L * ∑ r ∈ Finset.Ico (k + 1) b, ind r := (Finset.mul_sum _ _ _).symm
  have hk1_ge_N3 : N₃ ≤ k + 1 := by
    have hN3_le_a : N₃ ≤ a := (le_max_right _ N₃).trans ha_ge
    omega
  have hsmall := hN₃ (k + 1) b hk1_ge_N3 hk1_lt_b.le
  have hL_lt : L * ∑ r ∈ Finset.Ico (k + 1) b, ind r ≤ L * (ε / (2 * (L + 1))) :=
    mul_le_mul_of_nonneg_left hsmall.le hL
  have hL_bound : L * (ε / (2 * (L + 1))) < ε / 2 := by
    have hL1 : 0 < L + 1 := by linarith
    have heq : L * (ε / (2 * (L + 1))) = (L / (L + 1)) * (ε / 2) := by
      field_simp [hL1.ne']
    rw [heq]
    have hlt1 : L / (L + 1) < 1 := (div_lt_one hL1).mpr (by linarith)
    nlinarith
  linarith

/-- **Compact unique-cluster-point convergence**: in a pseudo-metric space, if a sequence
`x : ℕ → E` lies in a compact set `C` and every cluster point of `x` equals `xStar`, then `x`
converges to `xStar`. -/
theorem tendsto_of_isCompact_of_unique_mapClusterPt
    {E : Type*} [PseudoMetricSpace E]
    {C : Set E} (hC_comp : IsCompact C) {x : ℕ → E} (hx_mem : ∀ r, x r ∈ C) {xStar : E}
    (huniq : ∀ y : E, MapClusterPt y atTop x → y = xStar) :
    Tendsto x atTop (𝓝 xStar) := by
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε', hε'_pos, hfreq⟩ := hnot
  let step : ℕ → ℕ → ℕ := fun _ prev ↦ Classical.choose (hfreq (prev + 1))
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0)) (fun _ prev ↦ step 0 prev)
  have hφ_succ : ∀ k, φ k < φ (k + 1) := fun k ↦ by
    change φ k < Classical.choose (hfreq (φ k + 1))
    exact Nat.lt_of_succ_le (Classical.choose_spec (hfreq (φ k + 1))).1
  have hφ_far : ∀ k, ε' ≤ dist (x (φ k)) xStar := fun k ↦ by
    cases k with
    | zero => simpa [φ] using (Classical.choose_spec (hfreq 0)).2
    | succ k =>
      change ε' ≤ dist (x (Classical.choose (hfreq (φ k + 1)))) xStar
      exact (Classical.choose_spec (hfreq (φ k + 1))).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ
  obtain ⟨yStar, _, ψ, hψ_mono, hy_lim⟩ :=
    hC_comp.tendsto_subseq (fun k ↦ hx_mem (φ k))
  have hcl_y : MapClusterPt yStar atTop x := by
    rw [MapClusterPt, ClusterPt]
    have hle1 : Filter.map (x ∘ (φ ∘ ψ)) atTop ≤ 𝓝 yStar := hy_lim
    have hle2 : Filter.map (x ∘ (φ ∘ ψ)) atTop ≤ Filter.map x atTop := by
      rw [← Filter.map_map]
      exact Filter.map_mono (hφ_mono.comp hψ_mono).tendsto_atTop
    exact neBot_of_le (le_inf hle1 hle2)
  have hy_eq : yStar = xStar := huniq yStar hcl_y
  rw [hy_eq] at hy_lim
  have hdist_lim : Tendsto (fun k ↦ dist (x (φ (ψ k))) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hy_lim
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdist_lim (ε' / 2) (half_pos hε'_pos)
  have hK0 := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hK0
  linarith [hφ_far (ψ K)]

end KKTStationarity

/-! ### 2. Subproblem Multiplier Bounds and Pathwise CSSCA Convergence -/

section CSSCAConvergence

private lemma strongConcaveOn_qQuad_on {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) (ε : ℝ) (p : E) (q : ℝ) :
    StrongConcaveOn C (2 * (-ε)) (qQuad ε p q) :=
  ⟨hC, fun _ _ _ _ _ _ ha hb hab ↦ (strongConcaveOn_qQuad ε p q).2 (Set.mem_univ _) (Set.mem_univ _)
    ha hb hab⟩

private lemma concaveOn_qQuad_on {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {ε : ℝ} (hε : ε < 0) (p : E) (q : ℝ) :
    ConcaveOn ℝ C (qQuad ε p q) :=
  strongConcaveOn_zero.mp ((strongConcaveOn_qQuad_on hC ε p q).mono (by linarith))

private lemma hasFDeriv_neg_bound_of_gradient_lip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {S : Set E} {L : ℝ}
    (hf_diff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hf_lip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖) :
    (∀ z ∈ S, DifferentiableAt ℝ (fun w ↦ -f w) z) ∧
    (∀ y ∈ S, ∀ z ∈ S,
      ‖fderiv ℝ (fun w ↦ -f w) y - fderiv ℝ (fun w ↦ -f w) z‖ ≤ L * ‖y - z‖) ∧
    (∀ z ∈ S, ∀ d : E, fderiv ℝ (fun w ↦ -f w) z d = -⟪gradient f z, d⟫_ℝ) := by
  refine ⟨fun z hz ↦ (hf_diff z hz).neg, fun y hy z hz ↦ ?_, fun z hz d ↦ ?_⟩
  · have hy_eq : fderiv ℝ (fun w ↦ -f w) y = -(InnerProductSpace.toDual ℝ E (gradient f y)) :=
      ((hasGradientAt_iff_hasFDerivAt.mp (hf_diff y hy).hasGradientAt).neg).fderiv
    have hz_eq : fderiv ℝ (fun w ↦ -f w) z = -(InnerProductSpace.toDual ℝ E (gradient f z)) :=
      ((hasGradientAt_iff_hasFDerivAt.mp (hf_diff z hz).hasGradientAt).neg).fderiv
    rw [hy_eq, hz_eq, neg_sub_neg, ← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact hf_lip y hy z hz
  · have hfd := ((hasGradientAt_iff_hasFDerivAt.mp (hf_diff z hz).hasGradientAt).neg).fderiv
    change fderiv ℝ (-f) z d = _
    rw [hfd]
    simp

/-- On a bounded convex set `S`, a differentiable function `f : E → ℝ` with `L`-Lipschitz gradient
has bounded gradient, bounded values, and global Lipschitz continuity on `S`. -/
lemma bdd_and_lip_on_of_gradient_lip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {S : Set E} {L : ℝ}
    (hS : Convex ℝ S) (hS_bdd : Bornology.IsBounded S)
    (hf_diff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hf_lip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖) :
    ∃ G ≥ 0, ∃ B ≥ 0, (∀ z ∈ S, ‖gradient f z‖ ≤ G) ∧ (∀ z ∈ S, |f z| ≤ B) ∧
      (∀ y ∈ S, ∀ z ∈ S, |f y - f z| ≤ G * ‖y - z‖) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, 0, le_rfl, by simp, by simp, by simp⟩
  obtain ⟨R, hR⟩ := hS_bdd.exists_norm_le
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hnorm_le : ∀ z ∈ S, ‖z‖ ≤ R₀ := fun z hz ↦ (hR z hz).trans (le_max_left R 0)
  let L₀ : ℝ := max L 0
  have hL₀ : 0 ≤ L₀ := le_max_right L 0
  have hlip' : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L₀ * ‖y - z‖ := fun y hy z hz ↦
    (hf_lip y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  let G : ℝ := ‖gradient f x₀‖ + L₀ * (3 * R₀)
  have hG : 0 ≤ G := by positivity
  have hgrad_le : ∀ z ∈ S, ‖gradient f z‖ ≤ G := by
    intro z hz
    have h1 := norm_sub_le_norm_sub_add_norm_sub (gradient f z) (gradient f x₀) 0
    simp only [sub_zero] at h1
    have h2 := hlip' z hz x₀ hx₀
    have h3 : ‖z - x₀‖ ≤ 2 * R₀ := by
      have := norm_sub_le z x₀; linarith [hnorm_le z hz, hnorm_le x₀ hx₀]
    dsimp only [G]
    nlinarith [norm_nonneg (gradient f x₀), mul_nonneg hL₀ hR₀]
  have hlip_f : ∀ y ∈ S, ∀ z ∈ S, |f y - f z| ≤ G * ‖y - z‖ := by
    intro y hy z hz
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (y - z) ∈ S := by
      intro t ht
      have heq : z + t • (y - z) = (1 - t) • z + t • y := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hS hz hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    have hrem := abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment (f := f) (S := S)
      (x := z) (d := y - z) (α := 1) (L := L₀) zero_le_one hseg hf_diff hlip'
    simp only [one_smul, add_sub_cancel, one_pow, one_mul, mul_one] at hrem
    have hcs := abs_real_inner_le_norm (gradient f z) (y - z)
    have htri : |f y - f z| ≤
        |f y - f z - ⟪gradient f z, y - z⟫_ℝ| + |⟪gradient f z, y - z⟫_ℝ| := by
      have h := abs_add_le (f y - f z - ⟪gradient f z, y - z⟫_ℝ) ⟪gradient f z, y - z⟫_ℝ
      rwa [sub_add_cancel] at h
    have hzy : ‖y - z‖ ≤ 2 * R₀ := by
      have := norm_sub_le y z; linarith [hnorm_le y hy, hnorm_le z hz]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (gradient f z) (gradient f x₀) 0
    simp only [sub_zero] at h1
    have h2 := hlip' z hz x₀ hx₀
    have h3 : ‖z - x₀‖ ≤ 2 * R₀ := by
      have := norm_sub_le z x₀; linarith [hnorm_le z hz, hnorm_le x₀ hx₀]
    have hgrad_z2 : ‖gradient f z‖ ≤ ‖gradient f x₀‖ + L₀ * (2 * R₀) := by
      nlinarith [norm_nonneg (gradient f x₀)]
    have hL_mul : (L₀ / 2 * ‖y - z‖) * ‖y - z‖ ≤ (L₀ / 2 * (2 * R₀)) * ‖y - z‖ := by
      gcongr
    have hrem' : |f y - f z - ⟪gradient f z, y - z⟫_ℝ| ≤ (L₀ * R₀) * ‖y - z‖ := by
      calc |f y - f z - ⟪gradient f z, y - z⟫_ℝ|
          ≤ L₀ / 2 * ‖y - z‖ ^ 2 := hrem
        _ = (L₀ / 2 * ‖y - z‖) * ‖y - z‖ := by ring
        _ ≤ (L₀ / 2 * (2 * R₀)) * ‖y - z‖ := hL_mul
        _ = (L₀ * R₀) * ‖y - z‖ := by ring
    have hgrad_mul : ‖gradient f z‖ * ‖y - z‖ ≤ (‖gradient f x₀‖ + L₀ * (2 * R₀)) * ‖y - z‖ :=
      mul_le_mul_of_nonneg_right hgrad_z2 (norm_nonneg _)
    calc |f y - f z|
        ≤ |f y - f z - ⟪gradient f z, y - z⟫_ℝ| + |⟪gradient f z, y - z⟫_ℝ| := htri
      _ ≤ (L₀ * R₀) * ‖y - z‖ + ‖gradient f z‖ * ‖y - z‖ := add_le_add hrem' hcs
      _ ≤ (L₀ * R₀) * ‖y - z‖ + (‖gradient f x₀‖ + L₀ * (2 * R₀)) * ‖y - z‖ :=
          add_le_add le_rfl hgrad_mul
      _ = G * ‖y - z‖ := by dsimp only [G]; ring
  let B : ℝ := |f x₀| + G * (2 * R₀)
  have hB : 0 ≤ B := by positivity
  have hf_bdd : ∀ z ∈ S, |f z| ≤ B := by
    intro z hz
    have h1 : |f z| ≤ |f z - f x₀| + |f x₀| := by
      have h := abs_add_le (f z - f x₀) (f x₀)
      rwa [sub_add_cancel] at h
    have h2 := hlip_f z hz x₀ hx₀
    have h3 : ‖z - x₀‖ ≤ 2 * R₀ := by
      have := norm_sub_le z x₀; linarith [hnorm_le z hz, hnorm_le x₀ hx₀]
    dsimp only [B]
    nlinarith
  exact ⟨G, hG, B, hB, hgrad_le, hf_bdd, hlip_f⟩

/-- Uniform KKT multiplier upper bound across a sequence of Slater-regular concave quadratic
subproblems on a bounded convex set `C`. -/
lemma exists_uniform_kkt_multiplier_seq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    {f₀ : E → ℝ} {L₀ ε δ : ℝ} (hε : ε < 0) (hδ : 0 < δ)
    (hf₀_diff : ∀ z ∈ C, DifferentiableAt ℝ f₀ z)
    (hf₀_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₀ y - gradient f₀ z‖ ≤ L₀ * ‖y - z‖)
    {x xHat p₀ p₁ : ℕ → E} {q₀ q₁ : ℕ → ℝ}
    (hx_mem : ∀ r, x r ∈ C) (hxHat_mem : ∀ r, xHat r ∈ C)
    (hxHat_feas : ∀ r, 0 ≤ qQuad ε (p₁ r) (q₁ r) (xHat r))
    (hxHat_max : ∀ r, ∀ y ∈ C, 0 ≤ qQuad ε (p₁ r) (q₁ r) y →
      qQuad ε (p₀ r) (q₀ r) y ≤ qQuad ε (p₀ r) (q₀ r) (xHat r))
    (hSlater : ∃ x_s ∈ C, ∀ r, δ ≤ qQuad ε (p₁ r) (q₁ r) x_s)
    (hsur₀_unif : Tendsto (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₀ r) (q₀ r) y -
      (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) atTop (𝓝 0)) :
    ∃ M_lam ≥ 0, ∀ r : ℕ, ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ M_lam ∧
      lam * qQuad ε (p₁ r) (q₁ r) (xHat r) = 0 ∧
      (∀ y ∈ C, qQuad ε (p₀ r) (q₀ r) y + lam * qQuad ε (p₁ r) (q₁ r) y ≤
        qQuad ε (p₀ r) (q₀ r) (xHat r)) ∧
      (∀ y ∈ C, ⟪gradient (qQuad ε (p₀ r) (q₀ r)) (xHat r) +
        lam • gradient (qQuad ε (p₁ r) (q₁ r)) (xHat r), y - xHat r⟫_ℝ ≤ 0) := by
  obtain ⟨x_s, hx_s_mem, hx_s_slater⟩ := hSlater
  obtain ⟨R_c, hR_c⟩ := hC_bdd.exists_norm_le
  let R_b : ℝ := max R_c 0
  have hR_b : 0 ≤ R_b := le_max_right R_c 0
  let D : ℝ := 2 * R_b + 1
  have hD_pos : 0 < D := by positivity
  have hdiff_le_D : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ D := by
    intro y hy z hz
    have := norm_sub_le y z
    have hy' : ‖y‖ ≤ R_b := (hR_c y hy).trans (le_max_left R_c 0)
    have hz' : ‖z‖ ≤ R_b := (hR_c z hz).trans (le_max_left R_c 0)
    dsimp only [D]; linarith
  obtain ⟨G₀, hG₀, B₀, hB₀, hgrad₀_bdd, hf₀_bdd, _⟩ :=
    bdd_and_lip_on_of_gradient_lip hC_conv hC_bdd hf₀_diff hf₀_lip
  let sup₀ : ℕ → ℝ := fun r ↦ sSup ((fun y ↦ |qQuad ε (p₀ r) (q₀ r) y -
    (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)
  have hQ₀_bdd : ∀ r, ∀ y ∈ C,
      |f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2| ≤
        B₀ + G₀ * D + (-ε) * D ^ 2 := by
    intro r y hy
    have h1 := hf₀_bdd (x r) (hx_mem r)
    have h2 := abs_real_inner_le_norm (gradient f₀ (x r)) (y - x r)
    have h3 := hgrad₀_bdd (x r) (hx_mem r)
    have h4 := hdiff_le_D y hy (x r) (hx_mem r)
    have hsq : ‖y - x r‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have htri1 := abs_add_le (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ) (ε * ‖y - x r‖ ^ 2)
    have htri2 := abs_add_le (f₀ (x r)) ⟪gradient f₀ (x r), y - x r⟫_ℝ
    rw [abs_mul, abs_of_neg hε, abs_of_nonneg (sq_nonneg ‖y - x r‖)] at htri1
    nlinarith [norm_nonneg (y - x r)]
  have hpt₀ : ∀ r, ∀ y ∈ C, |qQuad ε (p₀ r) (q₀ r) y -
      (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)| ≤ sup₀ r := by
    intro r y hy
    have hbdd_ab : BddAbove ((fun z ↦ |qQuad ε (p₀ r) (q₀ r) z -
        (f₀ (x r) + ⟪gradient f₀ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)|) '' C) := by
      refine ⟨(‖p₀ r‖ * R_b + |q₀ r| + (-ε) * R_b ^ 2) + (B₀ + G₀ * D + (-ε) * D ^ 2), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have htri := abs_sub (qQuad ε (p₀ r) (q₀ r) z)
        (f₀ (x r) + ⟪gradient f₀ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)
      have hqz : |qQuad ε (p₀ r) (q₀ r) z| ≤ ‖p₀ r‖ * R_b + |q₀ r| + (-ε) * R_b ^ 2 := by
        rw [qQuad_apply]
        have ht1 := abs_add_le (ε * ‖z‖ ^ 2 + ⟪p₀ r, z⟫_ℝ) (q₀ r)
        have ht2 := abs_add_le (ε * ‖z‖ ^ 2) ⟪p₀ r, z⟫_ℝ
        rw [abs_mul, abs_of_neg hε, abs_of_nonneg (sq_nonneg ‖z‖)] at ht2
        have hcs := abs_real_inner_le_norm (p₀ r) z
        have hzR : ‖z‖ ≤ R_b := (hR_c z hz).trans (le_max_left R_c 0)
        have hzsq : ‖z‖ ^ 2 ≤ R_b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR 2
        nlinarith [norm_nonneg (p₀ r)]
      linarith [hQ₀_bdd r z hz]
    exact le_csSup hbdd_ab (mem_image_of_mem _ hy)
  obtain ⟨S₀, hS₀_pos, hS₀_le⟩ : ∃ S₀ > 0, ∀ r, sup₀ r ≤ S₀ := by
    obtain ⟨M, hM⟩ := hsur₀_unif.isBoundedUnder_le
    rw [eventually_map, eventually_atTop] at hM
    obtain ⟨N, hN⟩ := hM
    let S₀ := max (max M 1) (∑ r ∈ Finset.range N, max (sup₀ r) 0)
    refine ⟨S₀, by positivity, fun r ↦ ?_⟩
    by_cases hrN : N ≤ r
    · exact (hN r hrN).trans ((le_max_left M 1).trans (le_max_left _ _))
    · have hmem : r ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hrN)
      exact (le_max_left (sup₀ r) 0).trans
        ((Finset.single_le_sum (fun i _ ↦ le_max_right (sup₀ i) 0) hmem).trans (le_max_right _ _))
  let B_g₀ : ℝ := (B₀ + G₀ * D + (-ε) * D ^ 2) + S₀
  have hg₀_bdd : ∀ r, ∀ y ∈ C, |qQuad ε (p₀ r) (q₀ r) y| ≤ B_g₀ := by
    intro r y hy
    have htri := abs_add_le
      (qQuad ε (p₀ r) (q₀ r) y - (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2))
      (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)
    have heq : (qQuad ε (p₀ r) (q₀ r) y -
        (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)) +
        (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2) =
        qQuad ε (p₀ r) (q₀ r) y := by
      ring
    rw [heq] at htri
    linarith [hpt₀ r y hy, hS₀_le r, hQ₀_bdd r y hy]
  let M_lam : ℝ := 2 * B_g₀ / δ
  have hB_g₀_nn : 0 ≤ B_g₀ :=
    add_nonneg (add_nonneg (add_nonneg hB₀ (mul_nonneg hG₀ hD_pos.le))
      (mul_nonneg (by linarith) (sq_nonneg D))) hS₀_pos.le
  have hM_lam_nonneg : 0 ≤ M_lam := div_nonneg (mul_nonneg (by positivity) hB_g₀_nn) hδ.le
  refine ⟨M_lam, hM_lam_nonneg, fun r ↦ ?_⟩
  obtain ⟨lam, hlam0, hcomp, hlag, hvi, hbound⟩ :=
    exists_kkt_multiplier_concave_subproblem hC_conv
      (concaveOn_qQuad_on hC_conv hε (p₀ r) (q₀ r)) (concaveOn_qQuad_on hC_conv hε (p₁ r) (q₁ r))
      (hxHat_mem r) (hxHat_feas r) (hxHat_max r) hx_s_mem (hδ.trans_le (hx_s_slater r))
      (hasGradientAt_qQuad ε (p₀ r) (q₀ r) (xHat r))
      (hasGradientAt_qQuad ε (p₁ r) (q₁ r) (xHat r))
  have h1 := (abs_le.mp (hg₀_bdd r (xHat r) (hxHat_mem r))).2
  have h2 := (abs_le.mp (hg₀_bdd r x_s hx_s_mem)).1
  have hnum_le : qQuad ε (p₀ r) (q₀ r) (xHat r) - qQuad ε (p₀ r) (q₀ r) x_s ≤ 2 * B_g₀ := by
    linarith
  have hnum_nn : 0 ≤ 2 * B_g₀ := by linarith
  have hlam_le : lam ≤ M_lam :=
    hbound.trans (div_le_div₀ hnum_nn hnum_le hδ (hx_s_slater r))
  refine ⟨lam, hlam0, hlam_le, hcomp, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have := hlag y hy; linarith [hcomp]
  · simpa only [gradient_qQuad] using hvi y hy

/-- Subsequential KKT stationarity at a cluster point `xStar` of approximate quadratic-subproblem
KKT points when `‖xHat (φ k) - x (φ k)‖ → 0` and surrogate gradients/values track `(f₀, f₁)`. -/
lemma isKKTStationaryOn_of_subseq_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} {f₀ f₁ : E → ℝ} {L₀ L₁ ε M_lam : ℝ}
    (hf₀_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₀ y - gradient f₀ z‖ ≤ L₀ * ‖y - z‖)
    (hf₁_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₁ y - gradient f₁ z‖ ≤ L₁ * ‖y - z‖)
    (hf₁_diff : ∀ z ∈ C, DifferentiableAt ℝ f₁ z)
    {x xHat p₀ p₁ : ℕ → E} {q₀ q₁ : ℕ → ℝ}
    (hx_mem : ∀ r, x r ∈ C) (hxHat_mem : ∀ r, xHat r ∈ C)
    (hgrad₀_lim :
      Tendsto (fun r ↦ gradient (qQuad ε (p₀ r) (q₀ r)) (x r) - gradient f₀ (x r)) atTop (𝓝 0))
    (hgrad₁_lim :
      Tendsto (fun r ↦ gradient (qQuad ε (p₁ r) (q₁ r)) (x r) - gradient f₁ (x r)) atTop (𝓝 0))
    (hsur₁_unif : Tendsto (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₁ r) (q₁ r) y -
      (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) atTop (𝓝 0))
    (hpt₁ : ∀ r, ∀ y ∈ C, |qQuad ε (p₁ r) (q₁ r) y -
      (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)| ≤
      sSup ((fun z ↦ |qQuad ε (p₁ r) (q₁ r) z -
        (f₁ (x r) + ⟪gradient f₁ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)|) '' C))
    (hKKT_step : ∀ r : ℕ, ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ M_lam ∧
      lam * qQuad ε (p₁ r) (q₁ r) (xHat r) = 0 ∧
      (∀ y ∈ C, ⟪gradient (qQuad ε (p₀ r) (q₀ r)) (xHat r) +
        lam • gradient (qQuad ε (p₁ r) (q₁ r)) (xHat r), y - xHat r⟫_ℝ ≤ 0))
    {xStar : E} (hxStar_mem : xStar ∈ C) (hfeas_star : 0 ≤ f₁ xStar)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hx_lim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar))
    (hstep_lim : Tendsto (fun k ↦ ‖xHat (φ k) - x (φ k)‖) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ x (φ (ψ k))) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ xHat (φ (ψ k))) atTop (𝓝 xStar) ∧
      IsKKTStationaryOn C f₀ f₁ xStar := by
  let L₀' : ℝ := max L₀ 0
  let L₁' : ℝ := max L₁ 0
  have hL₀'_nonneg : 0 ≤ L₀' := le_max_right L₀ 0
  have hL₁'_nonneg : 0 ≤ L₁' := le_max_right L₁ 0
  have hxHat_lim : Tendsto (fun k ↦ xHat (φ k)) atTop (𝓝 xStar) := by
    have hdiff_lim : Tendsto (fun k ↦ xHat (φ k) - x (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hstep_lim
    simpa using hx_lim.add hdiff_lim
  let lam_seq : ℕ → ℝ := fun k ↦ Classical.choose (hKKT_step (φ k))
  have hlam_spec : ∀ k, 0 ≤ lam_seq k ∧ lam_seq k ≤ M_lam ∧
      lam_seq k * qQuad ε (p₁ (φ k)) (q₁ (φ k)) (xHat (φ k)) = 0 ∧
      (∀ y ∈ C, ⟪gradient (qQuad ε (p₀ (φ k)) (q₀ (φ k))) (xHat (φ k)) +
        lam_seq k • gradient (qQuad ε (p₁ (φ k)) (q₁ (φ k))) (xHat (φ k)),
        y - xHat (φ k)⟫_ℝ ≤ 0) := fun k ↦
    Classical.choose_spec (hKKT_step (φ k))
  obtain ⟨lamStar, hlamStar_mem, θ, hθ_mono, hlam_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ ⟨(hlam_spec k).1, (hlam_spec k).2.1⟩)
  let χ : ℕ → ℕ := φ ∘ θ
  have hχ_mono : StrictMono χ := hφ_mono.comp hθ_mono
  have hx_χ : Tendsto (fun k ↦ x (χ k)) atTop (𝓝 xStar) := hx_lim.comp hθ_mono.tendsto_atTop
  have hxHat_χ : Tendsto (fun k ↦ xHat (χ k)) atTop (𝓝 xStar) :=
    hxHat_lim.comp hθ_mono.tendsto_atTop
  have hstep_χ : Tendsto (fun k ↦ ‖xHat (χ k) - x (χ k)‖) atTop (𝓝 0) :=
    hstep_lim.comp hθ_mono.tendsto_atTop
  have hf₁_cont : ContinuousOn f₁ C := fun z hz ↦ (hf₁_diff z hz).continuousAt.continuousWithinAt
  have hf₁_χ : Tendsto (fun k ↦ f₁ (x (χ k))) atTop (𝓝 (f₁ xStar)) :=
    (hf₁_cont xStar hxStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_χ
        (Eventually.of_forall fun k ↦ hx_mem (χ k)))
  have hgrad_lim_of_lip : ∀ {f : E → ℝ} {L' : ℝ}, 0 ≤ L' →
      (∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L' * ‖y - z‖) →
      Tendsto (fun k ↦ gradient f (x (χ k))) atTop (𝓝 (gradient f xStar)) := by
    intro f L' hL' hlip
    refine Metric.tendsto_atTop.mpr fun δ' hδ' ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_χ (δ' / (L' + 1)) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    simp only [dist_eq_norm] at hN ⊢
    have hL1 : 0 < L' + 1 := by linarith
    calc ‖gradient f (x (χ k)) - gradient f xStar‖
        ≤ L' * ‖x (χ k) - xStar‖ := hlip (x (χ k)) (hx_mem (χ k)) xStar hxStar_mem
      _ ≤ L' * (δ' / (L' + 1)) := mul_le_mul_of_nonneg_left (hN k hk).le hL'
      _ < δ' := by
          have h1 : L' * (δ' / (L' + 1)) = (L' / (L' + 1)) * δ' := by field_simp [hL1.ne']
          have h2 : L' / (L' + 1) < 1 := (div_lt_one hL1).mpr (by linarith)
          have h3 : (L' / (L' + 1)) * δ' < 1 * δ' := mul_lt_mul_of_pos_right h2 hδ'
          linarith
  have hgrad₀_base : Tendsto (fun k ↦ gradient f₀ (x (χ k))) atTop (𝓝 (gradient f₀ xStar)) :=
    hgrad_lim_of_lip hL₀'_nonneg fun y hy z hz ↦
      (hf₀_lip y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (norm_nonneg _))
  have hgrad₁_base : Tendsto (fun k ↦ gradient f₁ (x (χ k))) atTop (𝓝 (gradient f₁ xStar)) :=
    hgrad_lim_of_lip hL₁'_nonneg fun y hy z hz ↦
      (hf₁_lip y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L₁ 0) (norm_nonneg _))
  have hg₁_xHat_lim : Tendsto (fun k ↦ qQuad ε (p₁ (χ k)) (q₁ (χ k)) (xHat (χ k))) atTop
      (𝓝 (f₁ xStar)) := by
    have hQ₁_lim : Tendsto (fun k ↦ f₁ (x (χ k)) + ⟪gradient f₁ (x (χ k)), xHat (χ k) - x (χ k)⟫_ℝ +
        ε * ‖xHat (χ k) - x (χ k)‖ ^ 2) atTop (𝓝 (f₁ xStar)) := by
      have hdiff_χ : Tendsto (fun k ↦ xHat (χ k) - x (χ k)) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hstep_χ
      have hin_lim : Tendsto (fun k ↦ ⟪gradient f₁ (x (χ k)), xHat (χ k) - x (χ k)⟫_ℝ) atTop
          (𝓝 0) := by
        simpa only [inner_zero_right] using hgrad₁_base.inner hdiff_χ
      have hsq_lim : Tendsto (fun k ↦ ε * ‖xHat (χ k) - x (χ k)‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hstep_χ.pow 2).const_mul ε
      simpa using (hf₁_χ.add hin_lim).add hsq_lim
    have hdiff0 : Tendsto (fun k ↦ qQuad ε (p₁ (χ k)) (q₁ (χ k)) (xHat (χ k)) -
        (f₁ (x (χ k)) + ⟪gradient f₁ (x (χ k)), xHat (χ k) - x (χ k)⟫_ℝ +
          ε * ‖xHat (χ k) - x (χ k)‖ ^ 2)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (hsur₁_unif.comp hχ_mono.tendsto_atTop))
      rw [Real.norm_eq_abs]
      exact hpt₁ (χ k) (xHat (χ k)) (hxHat_mem (χ k))
    simpa using hQ₁_lim.add hdiff0
  have hcomp_star : lamStar * f₁ xStar = 0 := by
    have hprod_lim : Tendsto (fun k ↦ lam_seq (θ k) * qQuad ε (p₁ (χ k)) (q₁ (χ k)) (xHat (χ k)))
        atTop (𝓝 (lamStar * f₁ xStar)) := hlam_lim.mul hg₁_xHat_lim
    have hzero : (fun k ↦ lam_seq (θ k) * qQuad ε (p₁ (χ k)) (q₁ (χ k)) (xHat (χ k))) =
        fun _ ↦ 0 :=
      funext fun k ↦ (hlam_spec (θ k)).2.2.1
    rw [hzero] at hprod_lim
    exact tendsto_nhds_unique hprod_lim (tendsto_const_nhds (x := (0 : ℝ)))
  have hgrad_quad_lim : ∀ (p : ℕ → E) (q : ℕ → ℝ) (f : E → ℝ),
      Tendsto (fun r ↦ gradient (qQuad ε (p r) (q r)) (x r) - gradient f (x r)) atTop (𝓝 0) →
      Tendsto (fun k ↦ gradient f (x (χ k))) atTop (𝓝 (gradient f xStar)) →
      Tendsto (fun k ↦ gradient (qQuad ε (p (χ k)) (q (χ k))) (xHat (χ k))) atTop
        (𝓝 (gradient f xStar)) := by
    intro p q f hlim_f hbase
    have h1 : Tendsto (fun k ↦ gradient (qQuad ε (p (χ k)) (q (χ k))) (xHat (χ k)) -
        gradient (qQuad ε (p (χ k)) (q (χ k))) (x (χ k))) atTop (𝓝 0) := by
      have hlim_mul : Tendsto (fun k ↦ |2 * ε| * ‖xHat (χ k) - x (χ k)‖) atTop (𝓝 0) := by
        simpa using hstep_χ.const_mul |2 * ε|
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hlim_mul)
      rw [gradient_qQuad, gradient_qQuad]
      have heq : ((2 * ε) • xHat (χ k) + p (χ k)) - ((2 * ε) • x (χ k) + p (χ k)) =
          (2 * ε) • (xHat (χ k) - x (χ k)) := by rw [smul_sub]; abel
      rw [heq, norm_smul, Real.norm_eq_abs]
    have h2 : Tendsto (fun k ↦ gradient (qQuad ε (p (χ k)) (q (χ k))) (x (χ k)) -
        gradient f (x (χ k))) atTop (𝓝 0) := hlim_f.comp hχ_mono.tendsto_atTop
    simpa using (h1.add h2).add hbase
  have hgrad₀_χ := hgrad_quad_lim p₀ q₀ f₀ hgrad₀_lim hgrad₀_base
  have hgrad₁_χ := hgrad_quad_lim p₁ q₁ f₁ hgrad₁_lim hgrad₁_base
  refine ⟨θ, hθ_mono, hx_χ, hxHat_χ, hxStar_mem, hfeas_star, lamStar, hlamStar_mem.1,
    hcomp_star, fun y hy ↦ ?_⟩
  have hvi_lim : Tendsto (fun k ↦
      ⟪gradient (qQuad ε (p₀ (χ k)) (q₀ (χ k))) (xHat (χ k)) +
        lam_seq (θ k) • gradient (qQuad ε (p₁ (χ k)) (q₁ (χ k))) (xHat (χ k)),
        y - xHat (χ k)⟫_ℝ) atTop
      (𝓝 ⟪gradient f₀ xStar + lamStar • gradient f₁ xStar, y - xStar⟫_ℝ) :=
    (hgrad₀_χ.add (hlam_lim.smul hgrad₁_χ)).inner (tendsto_const_nhds.sub hxHat_χ)
  exact le_of_tendsto hvi_lim (Eventually.of_forall fun k ↦ (hlam_spec (θ k)).2.2.2 y hy)

private lemma continuous_cluster_zero_of_summable_step_bound
    {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {g : E → ℝ} (hg_cont : ContinuousOn g C) (hg_nonneg : ∀ y, 0 ≤ g y)
    {x : ℕ → E} {γ : ℕ → ℝ} (hx_mem : ∀ r, x r ∈ C)
    (hγ_nonneg : ∀ r, 0 ≤ γ r) (hγ_ns : ¬ Summable γ)
    (hsum : Summable (fun r ↦ γ r * g (x r)))
    {D : ℝ} (hD : 0 < D) (hx_step : ∀ r, ‖x (r + 1) - x r‖ ≤ D * γ r)
    {xStar : E} (hxStar_mem : xStar ∈ C) (hcl : MapClusterPt xStar atTop x) :
    g xStar = 0 := by
  by_contra hne
  have hg_pos : 0 < g xStar := lt_of_le_of_ne (hg_nonneg xStar) (Ne.symm hne)
  obtain ⟨δ', hδ'_pos, hδ'_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont xStar hxStar_mem) (g xStar / 2) (half_pos hg_pos)
  have hball_lb : ∀ y ∈ C, ‖y - xStar‖ < δ' → g xStar / 2 ≤ g y := by
    intro y hy hdist
    have h1 := hδ'_ball hy (by simpa [dist_eq_norm] using hdist)
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  have hfreq : ∀ N : ℕ, ∃ a ≥ N, ‖x a - xStar‖ < δ' / 2 := by
    intro N
    have := (mapClusterPt_iff_frequently.mp hcl) (Metric.ball xStar (δ' / 2))
      (Metric.ball_mem_nhds xStar (half_pos hδ'_pos))
    obtain ⟨a, haN, ha_ball⟩ := (Filter.frequently_atTop.mp this) N
    rw [Metric.mem_ball, dist_eq_norm] at ha_ball
    exact ⟨a, haN, ha_ball⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → a ≤ b →
      ∑ r ∈ Finset.Ico a b, γ r * g (x r) < (δ' / 2) * (g xStar / 2) / D := by
    have hlim := hsum.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ((δ' / 2) * (g xStar / 2) / (2 * D))
      (by positivity)
    refine ⟨N, fun a b ha hab ↦ ?_⟩
    have hda := hN a ha
    have hdb := hN b (ha.trans hab)
    rw [Real.dist_eq] at hda hdb
    have hsum_eq : ∑ r ∈ Finset.Ico a b, γ r * g (x r) =
        (∑ r ∈ Finset.range b, γ r * g (x r)) - (∑ r ∈ Finset.range a, γ r * g (x r)) :=
      Finset.sum_Ico_eq_sub _ hab
    rw [hsum_eq]
    have habs : |(∑ r ∈ Finset.range b, γ r * g (x r)) - (∑ r ∈ Finset.range a, γ r * g (x r))| ≤
        |(∑ r ∈ Finset.range b, γ r * g (x r)) - ∑' r, γ r * g (x r)| +
          |(∑ r ∈ Finset.range a, γ r * g (x r)) - ∑' r, γ r * g (x r)| := by
      have : (∑ r ∈ Finset.range b, γ r * g (x r)) - (∑ r ∈ Finset.range a, γ r * g (x r)) =
          ((∑ r ∈ Finset.range b, γ r * g (x r)) - ∑' r, γ r * g (x r)) -
            ((∑ r ∈ Finset.range a, γ r * g (x r)) - ∑' r, γ r * g (x r)) := by ring
      rw [this]; exact abs_sub _ _
    have hlt : |(∑ r ∈ Finset.range b, γ r * g (x r)) - (∑ r ∈ Finset.range a, γ r * g (x r))| <
        (δ' / 2) * (g xStar / 2) / (2 * D) + (δ' / 2) * (g xStar / 2) / (2 * D) := by linarith
    have heq2 : (δ' / 2) * (g xStar / 2) / (2 * D) + (δ' / 2) * (g xStar / 2) / (2 * D) =
        (δ' / 2) * (g xStar / 2) / D := by field_simp [hD.ne']; ring
    exact (le_abs_self _).trans_lt (hlt.trans_eq heq2)
  obtain ⟨a, ha_ge, ha_ball⟩ := hfreq N₀
  by_cases hall : ∀ r ≥ a, ‖x r - xStar‖ < δ'
  · have htail_sum : Summable (fun r ↦ γ (r + a)) := by
      refine Summable.of_nonneg_of_le (fun r ↦ hγ_nonneg (r + a)) (fun r ↦ ?_)
        (((summable_nat_add_iff a).mpr hsum).mul_left (2 / g xStar))
      have hgb := hball_lb (x (r + a)) (hx_mem (r + a)) (hall (r + a) (Nat.le_add_left a r))
      have h1 : 1 ≤ (2 / g xStar) * g (x (r + a)) := by
        have : (2 / g xStar) * (g xStar / 2) = 1 := by field_simp [hg_pos.ne']
        nlinarith [hg_pos]
      calc γ (r + a) = γ (r + a) * 1 := (mul_one _).symm
        _ ≤ γ (r + a) * ((2 / g xStar) * g (x (r + a))) :=
            mul_le_mul_of_nonneg_left h1 (hγ_nonneg (r + a))
        _ = (2 / g xStar) * (γ (r + a) * g (x (r + a))) := by ring
    exact hγ_ns ((summable_nat_add_iff a).mp htail_sum)
  · push Not at hall
    obtain ⟨b₀, hb₀_ge, hb₀_out⟩ := hall
    let B_set : Finset ℕ := (Finset.Icc a b₀).filter (fun r ↦ δ' ≤ ‖x r - xStar‖)
    have hB_ne : B_set.Nonempty := ⟨b₀, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb₀_ge, le_rfl⟩, hb₀_out⟩⟩
    let b : ℕ := B_set.min' hB_ne
    have hb_mem : b ∈ B_set := Finset.min'_mem B_set hB_ne
    have hb_icc : b ∈ Finset.Icc a b₀ := (Finset.mem_filter.mp hb_mem).1
    have hb_out : δ' ≤ ‖x b - xStar‖ := (Finset.mem_filter.mp hb_mem).2
    have ha_lt_b : a < b := by
      rcases (Finset.mem_Icc.mp hb_icc).1.eq_or_lt with heq | hlt
      · rw [← heq] at hb_out; linarith
      · exact hlt
    have hin_ico : ∀ r ∈ Finset.Ico a b, ‖x r - xStar‖ < δ' := by
      intro r hr
      by_contra hge
      push Not at hge
      have hr_mem : r ∈ B_set := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hr).1,
          (Finset.mem_Ico.mp hr).2.le.trans (Finset.mem_Icc.mp hb_icc).2⟩, hge⟩
      have := Finset.min'_le B_set r hr_mem
      have := (Finset.mem_Ico.mp hr).2
      omega
    have htele : δ' / 2 < ∑ r ∈ Finset.Ico a b, ‖x (r + 1) - x r‖ := by
      have hdiff_gt : δ' / 2 < ‖x b - x a‖ := by
        have htri := norm_add_le (x b - x a) (x a - xStar)
        have heq : (x b - x a) + (x a - xStar) = x b - xStar := by abel
        rw [heq] at htri
        linarith
      have htele_vec : x b - x a = ∑ r ∈ Finset.Ico a b, (x (r + 1) - x r) := by
        induction b, ha_lt_b.le using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih]; abel
      calc δ' / 2 < ‖x b - x a‖ := hdiff_gt
        _ = ‖∑ r ∈ Finset.Ico a b, (x (r + 1) - x r)‖ := by rw [htele_vec]
        _ ≤ ∑ r ∈ Finset.Ico a b, ‖x (r + 1) - x r‖ := norm_sum_le _ _
    have hsum_step : ∑ r ∈ Finset.Ico a b, ‖x (r + 1) - x r‖ ≤
        (D * (2 / g xStar)) * ∑ r ∈ Finset.Ico a b, γ r * g (x r) := by
      calc ∑ r ∈ Finset.Ico a b, ‖x (r + 1) - x r‖
          ≤ ∑ r ∈ Finset.Ico a b, D * γ r := Finset.sum_le_sum fun r _ ↦ hx_step r
        _ ≤ ∑ r ∈ Finset.Ico a b, (D * (2 / g xStar)) * (γ r * g (x r)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hgb := hball_lb (x r) (hx_mem r) (hin_ico r hr)
            have h1 : γ r ≤ (2 / g xStar) * (γ r * g (x r)) := by
              have h1' : 1 ≤ (2 / g xStar) * g (x r) := by
                have : (2 / g xStar) * (g xStar / 2) = 1 := by field_simp [hg_pos.ne']
                nlinarith [hg_pos]
              calc γ r = γ r * 1 := (mul_one _).symm
                _ ≤ γ r * ((2 / g xStar) * g (x r)) :=
                    mul_le_mul_of_nonneg_left h1' (hγ_nonneg r)
                _ = (2 / g xStar) * (γ r * g (x r)) := by ring
            have := mul_le_mul_of_nonneg_left h1 hD.le
            linarith
        _ = (D * (2 / g xStar)) * ∑ r ∈ Finset.Ico a b, γ r * g (x r) :=
            (Finset.mul_sum _ _ _).symm
    have hsmall := hN₀ a b ha_ge ha_lt_b.le
    have hpos_coef : 0 < D * (2 / g xStar) := by positivity
    have hmul := mul_lt_mul_of_pos_left hsmall hpos_coef
    have hrhs : (D * (2 / g xStar)) * ((δ' / 2) * (g xStar / 2) / D) = δ' / 2 := by
      field_simp [hD.ne', hg_pos.ne']
    linarith

/-- **Pathwise CSSCA merit-function descent and subsequential KKT stationarity**:
for any deterministic trajectory `(x r, xHat r)` in a bounded convex set `C` generated by
two-timescale updates `x (r + 1) = (1 - γ r) • x r + γ r • xHat r` with strongly-concave quadratic
surrogates `qQuad ε (p₀ r) (q₀ r)` and `qQuad ε (p₁ r) (q₁ r)` satisfying uniform Slater
feasibility and surrogate tracking, both `∑ γ r * ‖xHat r - x r‖ ^ 2 < ∞` and
`∑ γ r * max (-f₁ (x r)) 0 < ∞` hold. Moreover, if `C` is compact, there exists a strictly
monotone subsequence `φ` along which `‖xHat (φ k) - x (φ k)‖ → 0` and `x (φ k)` converges to a
KKT stationary point `xStar` satisfying `Optimization.IsKKTStationaryOn C f₀ f₁ xStar`. -/
theorem cssca_pathwise_subseq_stationarity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    {f₀ f₁ : E → ℝ} {L₀ L₁ ε δ : ℝ} (hε : ε < 0) (hδ : 0 < δ)
    (hf₀_diff : ∀ z ∈ C, DifferentiableAt ℝ f₀ z)
    (hf₁_diff : ∀ z ∈ C, DifferentiableAt ℝ f₁ z)
    (hf₀_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₀ y - gradient f₀ z‖ ≤ L₀ * ‖y - z‖)
    (hf₁_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₁ y - gradient f₁ z‖ ≤ L₁ * ‖y - z‖)
    {x xHat p₀ p₁ : ℕ → E} {q₀ q₁ τ γ : ℕ → ℝ}
    (hx_mem : ∀ r, x r ∈ C) (hxHat_mem : ∀ r, xHat r ∈ C)
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1) (hγ_ns : ¬ Summable γ)
    (hγτ_sum : Summable (fun r ↦ γ r ^ 2 / τ r))
    (hx_upd : ∀ r, x (r + 1) = (1 - γ r) • x r + γ r • xHat r)
    (hxHat_feas : ∀ r, 0 ≤ qQuad ε (p₁ r) (q₁ r) (xHat r))
    (hxHat_max : ∀ r, ∀ y ∈ C, 0 ≤ qQuad ε (p₁ r) (q₁ r) y →
      qQuad ε (p₀ r) (q₀ r) y ≤ qQuad ε (p₀ r) (q₀ r) (xHat r))
    (hSlater : ∃ x_s ∈ C, ∀ r, δ ≤ qQuad ε (p₁ r) (q₁ r) x_s)
    (hgrad₀_sum :
      Summable (fun r ↦ τ r * ‖gradient (qQuad ε (p₀ r) (q₀ r)) (x r) - gradient f₀ (x r)‖ ^ 2))
    (hgrad₀_lim :
      Tendsto (fun r ↦ gradient (qQuad ε (p₀ r) (q₀ r)) (x r) - gradient f₀ (x r)) atTop (𝓝 0))
    (hgrad₁_sum :
      Summable (fun r ↦ τ r * ‖gradient (qQuad ε (p₁ r) (q₁ r)) (x r) - gradient f₁ (x r)‖ ^ 2))
    (hgrad₁_lim :
      Tendsto (fun r ↦ gradient (qQuad ε (p₁ r) (q₁ r)) (x r) - gradient f₁ (x r)) atTop (𝓝 0))
    (hval₁_sum : Summable (fun r ↦ τ r * (qQuad ε (p₁ r) (q₁ r) (x r) - f₁ (x r)) ^ 2))
    (hsur₀_unif : Tendsto (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₀ r) (q₀ r) y -
      (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) atTop (𝓝 0))
    (hsur₁_unif : Tendsto (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₁ r) (q₁ r) y -
      (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) atTop (𝓝 0)) :
    Summable (fun r ↦ γ r * ‖xHat r - x r‖ ^ 2) ∧
    Summable (fun r ↦ γ r * max (-f₁ (x r)) 0) ∧
    (IsCompact C → ∃ xStar ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ xHat (φ k)) atTop (𝓝 xStar) ∧
      IsKKTStationaryOn C f₀ f₁ xStar) := by
  obtain ⟨R_c, hR_c⟩ := hC_bdd.exists_norm_le
  let R_b : ℝ := max R_c 0
  have hR_b : 0 ≤ R_b := le_max_right R_c 0
  let D : ℝ := 2 * R_b + 1
  have hD_pos : 0 < D := by positivity
  have hdiff_le_D : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ D := by
    intro y hy z hz
    have := norm_sub_le y z
    have hy' : ‖y‖ ≤ R_b := (hR_c y hy).trans (le_max_left R_c 0)
    have hz' : ‖z‖ ≤ R_b := (hR_c z hz).trans (le_max_left R_c 0)
    dsimp only [D]; linarith
  obtain ⟨G₀, hG₀, B₀, hB₀, hgrad₀_bdd, hf₀_bdd, _⟩ :=
    bdd_and_lip_on_of_gradient_lip hC_conv hC_bdd hf₀_diff hf₀_lip
  obtain ⟨G₁, hG₁, B₁, hB₁, hgrad₁_bdd, hf₁_bdd, _⟩ :=
    bdd_and_lip_on_of_gradient_lip hC_conv hC_bdd hf₁_diff hf₁_lip
  let sup₁ : ℕ → ℝ := fun r ↦ sSup ((fun y ↦ |qQuad ε (p₁ r) (q₁ r) y -
    (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)
  have hQ₁_bdd : ∀ r, ∀ y ∈ C,
      |f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2| ≤
        B₁ + G₁ * D + (-ε) * D ^ 2 := by
    intro r y hy
    have h1 := hf₁_bdd (x r) (hx_mem r)
    have h2 := abs_real_inner_le_norm (gradient f₁ (x r)) (y - x r)
    have h3 := hgrad₁_bdd (x r) (hx_mem r)
    have h4 := hdiff_le_D y hy (x r) (hx_mem r)
    have hsq : ‖y - x r‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have htri1 := abs_add_le (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ) (ε * ‖y - x r‖ ^ 2)
    have htri2 := abs_add_le (f₁ (x r)) ⟪gradient f₁ (x r), y - x r⟫_ℝ
    rw [abs_mul, abs_of_neg hε, abs_of_nonneg (sq_nonneg ‖y - x r‖)] at htri1
    nlinarith [norm_nonneg (y - x r)]
  have hpt₁ : ∀ r, ∀ y ∈ C, |qQuad ε (p₁ r) (q₁ r) y -
      (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)| ≤ sup₁ r := by
    intro r y hy
    have hbdd_ab : BddAbove ((fun z ↦ |qQuad ε (p₁ r) (q₁ r) z -
        (f₁ (x r) + ⟪gradient f₁ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)|) '' C) := by
      refine ⟨(‖p₁ r‖ * R_b + |q₁ r| + (-ε) * R_b ^ 2) + (B₁ + G₁ * D + (-ε) * D ^ 2), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have htri := abs_sub (qQuad ε (p₁ r) (q₁ r) z)
        (f₁ (x r) + ⟪gradient f₁ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)
      have hqz : |qQuad ε (p₁ r) (q₁ r) z| ≤ ‖p₁ r‖ * R_b + |q₁ r| + (-ε) * R_b ^ 2 := by
        rw [qQuad_apply]
        have ht1 := abs_add_le (ε * ‖z‖ ^ 2 + ⟪p₁ r, z⟫_ℝ) (q₁ r)
        have ht2 := abs_add_le (ε * ‖z‖ ^ 2) ⟪p₁ r, z⟫_ℝ
        rw [abs_mul, abs_of_neg hε, abs_of_nonneg (sq_nonneg ‖z‖)] at ht2
        have hcs := abs_real_inner_le_norm (p₁ r) z
        have hzR : ‖z‖ ≤ R_b := (hR_c z hz).trans (le_max_left R_c 0)
        have hzsq : ‖z‖ ^ 2 ≤ R_b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR 2
        nlinarith [norm_nonneg (p₁ r)]
      linarith [hQ₁_bdd r z hz]
    exact le_csSup hbdd_ab (mem_image_of_mem _ hy)
  obtain ⟨M_lam, hM_lam_nonneg, hKKT_step⟩ := exists_uniform_kkt_multiplier_seq hC_conv hC_bdd
    hε hδ hf₀_diff hf₀_lip hx_mem hxHat_mem hxHat_feas hxHat_max hSlater hsur₀_unif
  let ρ : ℝ := M_lam + 1
  have hρ_pos : 0 < ρ := by positivity
  let Φ : E → ℝ := l1Merit (fun y ↦ -f₀ y) Empty.elim (fun _ : Unit ↦ fun y ↦ -f₁ y) ρ
  have hΦ_eq : ∀ y : E, Φ y = -f₀ y + ρ * max (-f₁ y) 0 := by
    intro y; dsimp only [Φ]; simp [l1Merit_apply, l1Violation_apply]
  have hΦ_bdd_below : ∀ y ∈ C, -B₀ ≤ Φ y := by
    intro y hy
    rw [hΦ_eq]
    have h1 := (abs_le.mp (hf₀_bdd y hy)).2
    have h2 : 0 ≤ ρ * max (-f₁ y) 0 := mul_nonneg hρ_pos.le (le_max_right _ _)
    linarith
  let L₀' : ℝ := max L₀ 0
  let L₁' : ℝ := max L₁ 0
  have hL₀'_nonneg : 0 ≤ L₀' := le_max_right L₀ 0
  have hL₁'_nonneg : 0 ≤ L₁' := le_max_right L₁ 0
  obtain ⟨hf₀_neg_diff, hf₀_neg_lip, hf₀_neg_fderiv⟩ :=
    hasFDeriv_neg_bound_of_gradient_lip hf₀_diff fun y hy z hz ↦
      (hf₀_lip y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (norm_nonneg _))
  obtain ⟨hf₁_neg_diff, hf₁_neg_lip, hf₁_neg_fderiv⟩ :=
    hasFDeriv_neg_bound_of_gradient_lip hf₁_diff fun y hy z hz ↦
      (hf₁_lip y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L₁ 0) (norm_nonneg _))
  let C_L : ℝ := ((L₀' + ρ * ((∑ i : Empty, (0 : ℝ)) + ∑ _ : Unit, L₁')) / 2) * D ^ 2
  have hC_L_nonneg : 0 ≤ C_L := by dsimp only [C_L]; positivity
  let e_g₀ : ℕ → E := fun r ↦ gradient (qQuad ε (p₀ r) (q₀ r)) (x r) - gradient f₀ (x r)
  let e_g₁ : ℕ → E := fun r ↦ gradient (qQuad ε (p₁ r) (q₁ r)) (x r) - gradient f₁ (x r)
  let e_v₁ : ℕ → ℝ := fun r ↦ qQuad ε (p₁ r) (q₁ r) (x r) - f₁ (x r)
  let err_seq : ℕ → ℝ := fun r ↦
    ((D + D * ρ + M_lam + ρ) / 2 + C_L) * (γ r ^ 2 / τ r) +
      (D / 2) * (τ r * ‖e_g₀ r‖ ^ 2) +
      ((D * ρ) / 2) * (τ r * ‖e_g₁ r‖ ^ 2) +
      ((M_lam + ρ) / 2) * (τ r * e_v₁ r ^ 2)
  have herr_sum : Summable err_seq := by
    have hs1 := hγτ_sum.mul_left ((D + D * ρ + M_lam + ρ) / 2 + C_L)
    have hs2 := hgrad₀_sum.mul_left (D / 2)
    have hs3 := hgrad₁_sum.mul_left ((D * ρ) / 2)
    have hs4 := hval₁_sum.mul_left ((M_lam + ρ) / 2)
    exact ((hs1.add hs2).add hs3).add hs4
  have hdescent : ∀ r : ℕ,
      Φ (x (r + 1)) - Φ (x r) +
        (3 * (-ε) / 2) * (γ r * ‖xHat r - x r‖ ^ 2) + γ r * max (-f₁ (x r)) 0 ≤ err_seq r := by
    intro r
    let d : E := xHat r - x r
    have hd_norm : ‖d‖ ≤ D := hdiff_le_D (xHat r) (hxHat_mem r) (x r) (hx_mem r)
    have hx_step : x (r + 1) = x r + γ r • d := by
      dsimp only [d]; rw [hx_upd r, sub_smul, one_smul, smul_sub]; abel
    have hseg : ∀ t ∈ Icc (0 : ℝ) (γ r), x r + t • d ∈ C := by
      intro t ht
      have heq : x r + t • d = (1 - t) • x r + t • xHat r := by
        dsimp only [d]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hC_conv (hx_mem r) (hxHat_mem r) (sub_nonneg.mpr (ht.2.trans (hγ_le r))) ht.1
        (sub_add_cancel _ _)
    have hgrad_neg₀ : gradient (fun w ↦ -f₀ w) (x r) = -gradient f₀ (x r) := by
      have hfd : HasGradientAt (fun w ↦ -f₀ w) (-gradient f₀ (x r)) (x r) := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert (hasGradientAt_iff_hasFDerivAt.mp (hf₀_diff (x r) (hx_mem r)).hasGradientAt).neg
          using 1
        ext v; simp
      exact hfd.gradient
    have hremF : |-f₀ (x r + γ r • d) - (-f₀ (x r)) -
        γ r * ⟪gradient (fun w ↦ -f₀ w) (x r), d⟫_ℝ| ≤ (L₀' / 2) * (γ r) ^ 2 * ‖d‖ ^ 2 := by
      have h1 := abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment (hγ_pos r).le hseg
        hf₀_neg_diff hf₀_neg_lip
      rw [hgrad_neg₀, inner_neg_left, ← hf₀_neg_fderiv (x r) (hx_mem r) d]
      exact h1
    have hremIneq : ∀ j : Unit, |-f₁ (x r + γ r • d) - (-f₁ (x r)) -
        γ r * fderiv ℝ (fun w ↦ -f₁ w) (x r) d| ≤ (L₁' / 2) * (γ r) ^ 2 * ‖d‖ ^ 2 := fun _ ↦
      abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment (hγ_pos r).le hseg hf₁_neg_diff hf₁_neg_lip
    let err₁ : ℝ := e_v₁ r + ⟪e_g₁ r, d⟫_ℝ
    have herr₁_abs : |err₁| ≤ |e_v₁ r| + D * ‖e_g₁ r‖ := by
      have ht := abs_add_le (e_v₁ r) ⟪e_g₁ r, d⟫_ℝ
      have hcs := abs_real_inner_le_norm (e_g₁ r) d
      nlinarith [norm_nonneg (e_g₁ r)]
    let qc : ℝ := (-ε) * ‖d‖ ^ 2 - |err₁|
    have hIneq_cond : ∀ j : Unit, -f₁ (x r) + fderiv ℝ (fun w ↦ -f₁ w) (x r) d + qc ≤ 0 := by
      intro _
      rw [hf₁_neg_fderiv (x r) (hx_mem r) d]
      have hexp₁ := qQuad_eq_add_inner_add_sq ε (p₁ r) (q₁ r) (xHat r) (x r)
      have hfeas₁ := hxHat_feas r
      have hident : -f₁ (x r) + (-⟪gradient f₁ (x r), d⟫_ℝ) + ((-ε) * ‖d‖ ^ 2 - |err₁|) =
          -qQuad ε (p₁ r) (q₁ r) (xHat r) + (err₁ - |err₁|) := by
        dsimp only [err₁, e_v₁, e_g₁, d]
        rw [hexp₁, inner_sub_left]
        ring
      rw [hident]
      linarith [le_abs_self err₁]
    have hqc_pos : max (-qc) 0 ≤ |err₁| := by
      refine max_le ?_ (abs_nonneg _)
      dsimp only [qc]
      nlinarith [sq_nonneg ‖d‖]
    let g_dir : E := -gradient (qQuad ε (p₀ r) (q₀ r)) (x r)
    have hmerit := l1Merit_sub_le_of_quad_feasible
      (F := fun w ↦ -f₀ w) (h := Empty.elim) (c := fun _ : Unit ↦ fun w ↦ -f₁ w)
      (qh := Empty.elim) (qc := fun _ : Unit ↦ qc) (LF := L₀') (Mh := Empty.elim)
      (Mc := fun _ : Unit ↦ L₁') (g := g_dir) (x := x r) (d := d) (ρ := ρ) (α := γ r)
      hρ_pos.le (hγ_pos r).le (hγ_le r) hremF (fun i ↦ Empty.elim i) hIneq_cond
      (fun i ↦ Empty.elim i) hremIneq
    rw [← hx_step] at hmerit
    obtain ⟨lam, hlam0, hlam_le, hcomp, hlag, _⟩ := hKKT_step r
    have hsc₀ := strongConcaveOn_qQuad_on hC_conv ε (p₀ r) (q₀ r)
    have hc₁ := concaveOn_qQuad_on hC_conv hε (p₁ r) (q₁ r)
    have hL_sc := strongConcaveOn_add_concaveOn hsc₀ hc₁ hlam0
    have hgrowth := strongConcaveOn_quadratic_growth_of_isMaxOn hL_sc (hxHat_mem r)
      (fun y hy ↦ by dsimp only; rw [hcomp, add_zero]; exact hlag y hy) (x r) (hx_mem r)
    rw [norm_sub_rev, hcomp, add_zero] at hgrowth
    have hexp₀ := qQuad_eq_add_inner_add_sq ε (p₀ r) (q₀ r) (xHat r) (x r)
    have hinner_bound :
        ⟪g_dir, d⟫_ℝ ≤ -(3 * (-ε) / 2) * ‖d‖ ^ 2 - lam * qQuad ε (p₁ r) (q₁ r) (x r) := by
      dsimp only [g_dir, d]
      rw [inner_neg_left]
      have h0 : qQuad ε (p₀ r) (q₀ r) (xHat r) =
          qQuad ε (p₀ r) (q₀ r) (x r) + ⟪gradient (qQuad ε (p₀ r) (q₀ r)) (x r), xHat r - x r⟫_ℝ +
            ε * ‖xHat r - x r‖ ^ 2 := hexp₀
      have hdiff : qQuad ε (p₀ r) (q₀ r) (x r) + lam * qQuad ε (p₁ r) (q₁ r) (x r) +
          (2 * (-ε) / 4) * ‖xHat r - x r‖ ^ 2 ≤ qQuad ε (p₀ r) (q₀ r) (xHat r) := hgrowth
      calc -⟪gradient (qQuad ε (p₀ r) (q₀ r)) (x r), xHat r - x r⟫_ℝ
          = qQuad ε (p₀ r) (q₀ r) (x r) - qQuad ε (p₀ r) (q₀ r) (xHat r) +
              ε * ‖xHat r - x r‖ ^ 2 := by linarith [h0]
        _ ≤ -(lam * qQuad ε (p₁ r) (q₁ r) (x r) + (2 * (-ε) / 4) * ‖xHat r - x r‖ ^ 2) +
              ε * ‖xHat r - x r‖ ^ 2 := by linarith [hdiff]
        _ = -(3 * (-ε) / 2) * ‖xHat r - x r‖ ^ 2 - lam * qQuad ε (p₁ r) (q₁ r) (x r) := by ring
    have hlam_f1 : -lam * qQuad ε (p₁ r) (q₁ r) (x r) ≤
        M_lam * max (-f₁ (x r)) 0 + M_lam * |e_v₁ r| := by
      have hq1_eq : -qQuad ε (p₁ r) (q₁ r) (x r) = -f₁ (x r) - e_v₁ r := by
        dsimp only [e_v₁]; ring
      have hmax_le : -qQuad ε (p₁ r) (q₁ r) (x r) ≤ max (-f₁ (x r)) 0 + |e_v₁ r| := by
        rw [hq1_eq]
        linarith [le_max_left (-f₁ (x r)) 0, neg_le_abs (e_v₁ r)]
      calc -lam * qQuad ε (p₁ r) (q₁ r) (x r)
          = lam * (-qQuad ε (p₁ r) (q₁ r) (x r)) := by ring
        _ ≤ lam * (max (-f₁ (x r)) 0 + |e_v₁ r|) := mul_le_mul_of_nonneg_left hmax_le hlam0
        _ ≤ M_lam * (max (-f₁ (x r)) 0 + |e_v₁ r|) :=
            mul_le_mul_of_nonneg_right hlam_le (add_nonneg (le_max_right _ _) (abs_nonneg _))
        _ = M_lam * max (-f₁ (x r)) 0 + M_lam * |e_v₁ r| := by ring
    have hgrad_err₀ : ⟪gradient (fun w ↦ -f₀ w) (x r) - g_dir, d⟫_ℝ ≤ D * ‖e_g₀ r‖ := by
      rw [hgrad_neg₀]
      have heq : -gradient f₀ (x r) - g_dir = e_g₀ r := by dsimp only [g_dir, e_g₀]; abel
      rw [heq]
      exact ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hd_norm (norm_nonneg _))).trans_eq (mul_comm _ _)
    have hviol_eq : l1Violation Empty.elim (fun _ : Unit ↦ fun w ↦ -f₁ w) (x r) =
        max (-f₁ (x r)) 0 := by
      simp [l1Violation_apply]
    have hsum_L1 : ((∑ i : Empty, (0 : ℝ)) + ∑ _ : Unit, L₁') = L₁' := by simp
    have hquad_C : ((L₀' + ρ * ((∑ i : Empty, (0 : ℝ)) + ∑ _ : Unit, L₁')) / 2) *
        γ r ^ 2 * ‖d‖ ^ 2 ≤ C_L * (γ r ^ 2 / τ r) := by
      have hγ_le_div : γ r ^ 2 ≤ γ r ^ 2 / τ r :=
        le_div_self (sq_nonneg _) (hτ_pos r) (hτ_le r)
      have hd_sq : ‖d‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_norm 2
      have hconst_nn : 0 ≤ (L₀' + ρ * ((∑ i : Empty, (0 : ℝ)) + ∑ _ : Unit, L₁')) / 2 := by
        simp only [Finset.univ_unique, Finset.sum_singleton]
        positivity
      dsimp only [C_L]
      calc ((L₀' + ρ * ((∑ i : Empty, (0 : ℝ)) + ∑ _ : Unit, L₁')) / 2) * γ r ^ 2 * ‖d‖ ^ 2
          = ((L₀' + ρ * ((∑ i : Empty, (0 : ℝ)) + ∑ _ : Unit, L₁')) / 2) *
              (γ r ^ 2 * ‖d‖ ^ 2) := by ring
        _ ≤ ((L₀' + ρ * ((∑ i : Empty, (0 : ℝ)) + ∑ _ : Unit, L₁')) / 2) *
              ((γ r ^ 2 / τ r) * D ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hγ_le_div hd_sq (sq_nonneg _) (div_nonneg (sq_nonneg _) (hτ_pos r).le))
              hconst_nn
        _ = ((L₀' + ρ * ((∑ i : Empty, (0 : ℝ)) + ∑ _ : Unit, L₁')) / 2) * D ^ 2 *
              (γ r ^ 2 / τ r) := by ring
    have ham_g₀ : γ r * ‖e_g₀ r‖ ≤ (1 / 2) * (γ r ^ 2 / τ r) + (1 / 2) * (τ r * ‖e_g₀ r‖ ^ 2) := by
      have hτp := hτ_pos r
      have hdiv := div_nonneg (sq_nonneg (γ r - τ r * ‖e_g₀ r‖)) hτp.le
      have hexp : (γ r - τ r * ‖e_g₀ r‖) ^ 2 / τ r =
          (γ r ^ 2 / τ r) - 2 * (γ r * ‖e_g₀ r‖) + τ r * ‖e_g₀ r‖ ^ 2 := by
        field_simp [hτp.ne']; ring
      linarith
    have ham_g₁ : γ r * ‖e_g₁ r‖ ≤ (1 / 2) * (γ r ^ 2 / τ r) + (1 / 2) * (τ r * ‖e_g₁ r‖ ^ 2) := by
      have hτp := hτ_pos r
      have hdiv := div_nonneg (sq_nonneg (γ r - τ r * ‖e_g₁ r‖)) hτp.le
      have hexp : (γ r - τ r * ‖e_g₁ r‖) ^ 2 / τ r =
          (γ r ^ 2 / τ r) - 2 * (γ r * ‖e_g₁ r‖) + τ r * ‖e_g₁ r‖ ^ 2 := by
        field_simp [hτp.ne']; ring
      linarith
    have ham_v₁ : γ r * |e_v₁ r| ≤ (1 / 2) * (γ r ^ 2 / τ r) + (1 / 2) * (τ r * e_v₁ r ^ 2) := by
      have hτp := hτ_pos r
      have hdiv := div_nonneg (sq_nonneg (γ r - τ r * |e_v₁ r|)) hτp.le
      have hexp : (γ r - τ r * |e_v₁ r|) ^ 2 / τ r =
          (γ r ^ 2 / τ r) - 2 * (γ r * |e_v₁ r|) + τ r * e_v₁ r ^ 2 := by
        field_simp [hτp.ne']; linear_combination τ r ^ 2 * sq_abs (e_v₁ r)
      linarith
    have hsum_empty : (∑ i : Empty, |Empty.elim i|) + ∑ _ : Unit, max (-qc) 0 = max (-qc) 0 := by
      simp
    change Φ (x (r + 1)) - Φ (x r) ≤ _ at hmerit
    rw [hviol_eq, hsum_empty] at hmerit
    have hstep1 : γ r * (⟪g_dir, d⟫_ℝ - ρ * max (-f₁ (x r)) 0 + ρ * max (-qc) 0) ≤
        γ r * (-(3 * (-ε) / 2) * ‖d‖ ^ 2 - max (-f₁ (x r)) 0 +
          (M_lam + ρ) * |e_v₁ r| + (D * ρ) * ‖e_g₁ r‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (hγ_pos r).le
      have hmix : -(lam * qQuad ε (p₁ r) (q₁ r) (x r)) ≤
          M_lam * max (-f₁ (x r)) 0 + M_lam * |e_v₁ r| := by
        linarith [hlam_f1]
      have hqc_mul : ρ * max (-qc) 0 ≤ ρ * |e_v₁ r| + (D * ρ) * ‖e_g₁ r‖ := by
        have h1 := mul_le_mul_of_nonneg_left (hqc_pos.trans herr₁_abs) hρ_pos.le
        linarith
      have hρ_eq : ρ - M_lam = 1 := by dsimp only [ρ]; ring
      linarith [hinner_bound, hmix, hqc_mul, hρ_eq]
    have hstep2 : γ r * ⟪gradient (fun w ↦ -f₀ w) (x r) - g_dir, d⟫_ℝ ≤ D * (γ r * ‖e_g₀ r‖) := by
      calc γ r * ⟪gradient (fun w ↦ -f₀ w) (x r) - g_dir, d⟫_ℝ
          ≤ γ r * (D * ‖e_g₀ r‖) := mul_le_mul_of_nonneg_left hgrad_err₀ (hγ_pos r).le
        _ = D * (γ r * ‖e_g₀ r‖) := by ring
    have hstep3 : γ r * (-(3 * (-ε) / 2) * ‖d‖ ^ 2 - max (-f₁ (x r)) 0 +
        (M_lam + ρ) * |e_v₁ r| + (D * ρ) * ‖e_g₁ r‖) =
        -(3 * (-ε) / 2) * (γ r * ‖d‖ ^ 2) - γ r * max (-f₁ (x r)) 0 +
        (M_lam + ρ) * (γ r * |e_v₁ r|) + (D * ρ) * (γ r * ‖e_g₁ r‖) := by ring
    have hcomb1 : (M_lam + ρ) * (γ r * |e_v₁ r|) ≤
        ((M_lam + ρ) / 2) * (γ r ^ 2 / τ r) + ((M_lam + ρ) / 2) * (τ r * e_v₁ r ^ 2) :=
      (mul_le_mul_of_nonneg_left ham_v₁ (by positivity)).trans_eq (by ring)
    have hcomb2 : (D * ρ) * (γ r * ‖e_g₁ r‖) ≤
        ((D * ρ) / 2) * (γ r ^ 2 / τ r) + ((D * ρ) / 2) * (τ r * ‖e_g₁ r‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left ham_g₁ (by positivity)).trans_eq (by ring)
    have hcomb3 : D * (γ r * ‖e_g₀ r‖) ≤
        (D / 2) * (γ r ^ 2 / τ r) + (D / 2) * (τ r * ‖e_g₀ r‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left ham_g₀ hD_pos.le).trans_eq (by ring)
    dsimp only [err_seq]
    linarith [hmerit, hstep1, hstep2, hstep3, hquad_C, hcomb1, hcomb2, hcomb3]
  have hsum_step : Summable (fun r ↦ γ r * ‖xHat r - x r‖ ^ 2) := by
    refine summable_of_sum_range_le (fun r ↦ mul_nonneg (hγ_pos r).le (sq_nonneg _))
      (c := (Φ (x 0) + B₀ + ∑' r, err_seq r) / (3 * (-ε) / 2)) fun N ↦ ?_
    have htele : Φ (x N) - Φ (x 0) +
        (3 * (-ε) / 2) * ∑ r ∈ Finset.range N, γ r * ‖xHat r - x r‖ ^ 2 +
        ∑ r ∈ Finset.range N, γ r * max (-f₁ (x r)) 0 ≤
        ∑ r ∈ Finset.range N, err_seq r := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [hdescent N]
    have hΦ_N := hΦ_bdd_below (x N) (hx_mem N)
    have hviol_nn : 0 ≤ ∑ r ∈ Finset.range N, γ r * max (-f₁ (x r)) 0 :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hγ_pos r).le (le_max_right _ _)
    have herr_le : ∑ r ∈ Finset.range N, err_seq r ≤ ∑' r, err_seq r :=
      herr_sum.sum_le_tsum (Finset.range N) (fun r _ ↦ by
        dsimp only [err_seq]
        have : 0 ≤ (D + D * ρ + M_lam + ρ) / 2 + C_L := by positivity
        positivity [hγ_pos r, hτ_pos r])
    have h2ε : 0 < 3 * (-ε) / 2 := by linarith
    exact (le_div_iff₀' h2ε).mpr (by linarith)
  have hsum_viol : Summable (fun r ↦ γ r * max (-f₁ (x r)) 0) := by
    refine summable_of_sum_range_le (fun r ↦ mul_nonneg (hγ_pos r).le (le_max_right _ _))
      (c := Φ (x 0) + B₀ + ∑' r, err_seq r) fun N ↦ ?_
    have htele : Φ (x N) - Φ (x 0) +
        (3 * (-ε) / 2) * ∑ r ∈ Finset.range N, γ r * ‖xHat r - x r‖ ^ 2 +
        ∑ r ∈ Finset.range N, γ r * max (-f₁ (x r)) 0 ≤
        ∑ r ∈ Finset.range N, err_seq r := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [hdescent N]
    have hΦ_N := hΦ_bdd_below (x N) (hx_mem N)
    have hstep_nn : 0 ≤ (3 * (-ε) / 2) * ∑ r ∈ Finset.range N, γ r * ‖xHat r - x r‖ ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hγ_pos r).le (sq_nonneg _))
    have herr_le : ∑ r ∈ Finset.range N, err_seq r ≤ ∑' r, err_seq r :=
      herr_sum.sum_le_tsum (Finset.range N) (fun r _ ↦ by
        dsimp only [err_seq]
        have : 0 ≤ (D + D * ρ + M_lam + ρ) / 2 + C_L := by positivity
        positivity [hγ_pos r, hτ_pos r])
    linarith
  refine ⟨hsum_step, hsum_viol, fun hC_comp ↦ ?_⟩
  let comb : ℕ → ℝ := fun r ↦ ‖xHat r - x r‖ ^ 2 + max (-f₁ (x r)) 0
  have hcomb_sum : Summable (fun r ↦ γ r * comb r) := by
    have heq : (fun r ↦ γ r * comb r) =
        fun r ↦ γ r * ‖xHat r - x r‖ ^ 2 + γ r * max (-f₁ (x r)) 0 := by
      ext r; dsimp only [comb]; ring
    rw [heq]; exact hsum_step.add hsum_viol
  obtain ⟨φ₀, hφ₀_mono, hφ₀_lim⟩ := exists_strictMono_tendsto_zero_of_summable_mul
    (fun r ↦ add_nonneg (sq_nonneg _) (le_max_right _ _)) (fun r ↦ (hγ_pos r).le) hγ_ns hcomb_sum
  obtain ⟨xStar, hxStar_mem, ψ, hψ_mono, hx_lim⟩ :=
    hC_comp.tendsto_subseq (fun k ↦ hx_mem (φ₀ k))
  let φ : ℕ → ℕ := φ₀ ∘ ψ
  have hφ_mono : StrictMono φ := hφ₀_mono.comp hψ_mono
  have hcomb_sub : Tendsto (fun k ↦ comb (φ k)) atTop (𝓝 0) :=
    hφ₀_lim.comp hψ_mono.tendsto_atTop
  have hstep_sub : Tendsto (fun k ↦ ‖xHat (φ k) - x (φ k)‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k ↦ ‖xHat (φ k) - x (φ k)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ le_add_of_nonneg_right (le_max_right _ _)) hcomb_sub
    simpa using hsq_lim.sqrt
  have hviol_sub : Tendsto (fun k ↦ max (-f₁ (x (φ k))) 0) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ le_max_right _ _) (fun k ↦ le_add_of_nonneg_left (sq_nonneg _)) hcomb_sub
  have hf₁_cont : ContinuousOn f₁ C := fun z hz ↦ (hf₁_diff z hz).continuousAt.continuousWithinAt
  have hf₁_lim : Tendsto (fun k ↦ f₁ (x (φ k))) atTop (𝓝 (f₁ xStar)) :=
    (hf₁_cont xStar hxStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
        (Eventually.of_forall fun k ↦ hx_mem (φ k)))
  have hfeas_star : 0 ≤ f₁ xStar := by
    have hmax_lim : Tendsto (fun k ↦ max (-f₁ (x (φ k))) 0) atTop (𝓝 (max (-f₁ xStar) 0)) :=
      (continuous_neg.max continuous_const).tendsto _ |>.comp hf₁_lim
    have heq0 : max (-f₁ xStar) 0 = 0 := tendsto_nhds_unique hmax_lim hviol_sub
    linarith [le_max_left (-f₁ xStar) 0]
  obtain ⟨θ, hθ_mono, hx_χ, hxHat_χ, hkkt⟩ := isKKTStationaryOn_of_subseq_tendsto
    hf₀_lip hf₁_lip hf₁_diff hx_mem hxHat_mem hgrad₀_lim hgrad₁_lim hsur₁_unif hpt₁
    (fun r ↦ let ⟨lam, h1, h2, h3, _, h5⟩ := hKKT_step r; ⟨lam, h1, h2, h3, h5⟩)
    hxStar_mem hfeas_star hφ_mono hx_lim hstep_sub
  exact ⟨xStar, hxStar_mem, φ ∘ θ, hφ_mono.comp hθ_mono, hx_χ, hxHat_χ, hkkt⟩

/-- **Pathwise full-sequence CSSCA step vanishing and cluster-point stationarity**:
under the assumptions of `Optimization.cssca_pathwise_subseq_stationarity`, if `γ r → 0` and
there exists a Lipschitz reference map `xStarMap : E → E` on `C` such that
`xHat r - xStarMap (x r) → 0` (for example, the deterministic surrogate subproblem maximizer),
then `‖xHat r - x r‖ → 0` for the entire sequence, every cluster point of `x` is KKT stationary
(`Optimization.IsKKTStationaryOn C f₀ f₁ xStar`), and if `C` is compact and `f₀, f₁` admit a
unique KKT stationary point `xStar` on `C`, then `x r → xStar`. -/
theorem cssca_pathwise_tendsto_of_lipschitz_oracle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    {f₀ f₁ : E → ℝ} {L₀ L₁ ε δ L_s : ℝ} (hε : ε < 0) (hδ : 0 < δ) (hL_s : 0 ≤ L_s)
    (hf₀_diff : ∀ z ∈ C, DifferentiableAt ℝ f₀ z)
    (hf₁_diff : ∀ z ∈ C, DifferentiableAt ℝ f₁ z)
    (hf₀_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₀ y - gradient f₀ z‖ ≤ L₀ * ‖y - z‖)
    (hf₁_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₁ y - gradient f₁ z‖ ≤ L₁ * ‖y - z‖)
    {x xHat p₀ p₁ : ℕ → E} {q₀ q₁ τ γ : ℕ → ℝ} (xStarMap : E → E)
    (hx_mem : ∀ r, x r ∈ C) (hxHat_mem : ∀ r, xHat r ∈ C)
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1) (hγ_ns : ¬ Summable γ)
    (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_sum : Summable (fun r ↦ γ r ^ 2 / τ r))
    (hx_upd : ∀ r, x (r + 1) = (1 - γ r) • x r + γ r • xHat r)
    (hxHat_feas : ∀ r, 0 ≤ qQuad ε (p₁ r) (q₁ r) (xHat r))
    (hxHat_max : ∀ r, ∀ y ∈ C, 0 ≤ qQuad ε (p₁ r) (q₁ r) y →
      qQuad ε (p₀ r) (q₀ r) y ≤ qQuad ε (p₀ r) (q₀ r) (xHat r))
    (hSlater : ∃ x_s ∈ C, ∀ r, δ ≤ qQuad ε (p₁ r) (q₁ r) x_s)
    (hgrad₀_sum :
      Summable (fun r ↦ τ r * ‖gradient (qQuad ε (p₀ r) (q₀ r)) (x r) - gradient f₀ (x r)‖ ^ 2))
    (hgrad₀_lim :
      Tendsto (fun r ↦ gradient (qQuad ε (p₀ r) (q₀ r)) (x r) - gradient f₀ (x r)) atTop (𝓝 0))
    (hgrad₁_sum :
      Summable (fun r ↦ τ r * ‖gradient (qQuad ε (p₁ r) (q₁ r)) (x r) - gradient f₁ (x r)‖ ^ 2))
    (hgrad₁_lim :
      Tendsto (fun r ↦ gradient (qQuad ε (p₁ r) (q₁ r)) (x r) - gradient f₁ (x r)) atTop (𝓝 0))
    (hval₁_sum : Summable (fun r ↦ τ r * (qQuad ε (p₁ r) (q₁ r) (x r) - f₁ (x r)) ^ 2))
    (hsur₀_unif : Tendsto (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₀ r) (q₀ r) y -
      (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) atTop (𝓝 0))
    (hsur₁_unif : Tendsto (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₁ r) (q₁ r) y -
      (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) atTop (𝓝 0))
    (hMap_lip : ∀ y ∈ C, ∀ z ∈ C, ‖xStarMap y - xStarMap z‖ ≤ L_s * ‖y - z‖)
    (hMap_track : Tendsto (fun r ↦ xHat r - xStarMap (x r)) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ‖xHat r - x r‖) atTop (𝓝 0) ∧
    (∀ xStar : E, MapClusterPt xStar atTop x → IsKKTStationaryOn C f₀ f₁ xStar) ∧
    (IsCompact C → ∀ xStar : E, IsKKTStationaryOn C f₀ f₁ xStar →
      (∀ y : E, IsKKTStationaryOn C f₀ f₁ y → y = xStar) →
      Tendsto x atTop (𝓝 xStar)) := by
  obtain ⟨hsum_step, hsum_viol, _⟩ := cssca_pathwise_subseq_stationarity hC_conv hC_bdd
    hε hδ hf₀_diff hf₁_diff hf₀_lip hf₁_lip hx_mem hxHat_mem hτ_pos hτ_le hγ_pos hγ_le hγ_ns
    hγτ_sum hx_upd hxHat_feas hxHat_max hSlater hgrad₀_sum hgrad₀_lim hgrad₁_sum hgrad₁_lim
    hval₁_sum hsur₀_unif hsur₁_unif
  obtain ⟨R_c, hR_c⟩ := hC_bdd.exists_norm_le
  let R_b : ℝ := max R_c 0
  let D : ℝ := 2 * R_b + 1
  have hD_pos : 0 < D := by positivity
  have hdiff_le_D : ∀ r, ‖xHat r - x r‖ ≤ D := fun r ↦ by
    have := norm_sub_le (xHat r) (x r)
    have h1 := (hR_c (xHat r) (hxHat_mem r)).trans (le_max_left R_c 0)
    have h2 := (hR_c (x r) (hx_mem r)).trans (le_max_left R_c 0)
    dsimp only [D]; linarith
  have hx_step_norm : ∀ r, ‖x (r + 1) - x r‖ ≤ D * γ r := by
    intro r
    have h1 : x (r + 1) - x r = γ r • (xHat r - x r) := by
      rw [hx_upd r, sub_smul, one_smul, smul_sub]; abel
    rw [h1, norm_smul, Real.norm_of_nonneg (hγ_pos r).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hdiff_le_D r) (hγ_pos r).le
  let d : ℕ → ℝ := fun r ↦ ‖xStarMap (x r) - x r‖
  let u : ℕ → ℝ := fun r ↦ ‖xHat r - x r‖
  have hdu : Tendsto (fun r ↦ d r - u r) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun r ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hMap_track))
    rw [Real.norm_eq_abs]
    have htri := abs_norm_sub_norm_le (xStarMap (x r) - x r) (xHat r - x r)
    have heq : (xStarMap (x r) - x r) - (xHat r - x r) = -(xHat r - xStarMap (x r)) := by abel
    rwa [heq, norm_neg] at htri
  have hd_lip : ∀ r, |d (r + 1) - d r| ≤ ((1 + L_s) * D) * γ r := by
    intro r
    have htri := abs_norm_sub_norm_le (xStarMap (x (r + 1)) - x (r + 1)) (xStarMap (x r) - x r)
    have heq : (xStarMap (x (r + 1)) - x (r + 1)) - (xStarMap (x r) - x r) =
        (xStarMap (x (r + 1)) - xStarMap (x r)) - (x (r + 1) - x r) := by abel
    have hnorm_diff : ‖(xStarMap (x (r + 1)) - x (r + 1)) - (xStarMap (x r) - x r)‖ ≤
        (1 + L_s) * ‖x (r + 1) - x r‖ := by
      rw [heq]
      have h1 := norm_sub_le (xStarMap (x (r + 1)) - xStarMap (x r)) (x (r + 1) - x r)
      have h2 := hMap_lip (x (r + 1)) (hx_mem (r + 1)) (x r) (hx_mem r)
      linarith
    calc |d (r + 1) - d r|
        ≤ ‖(xStarMap (x (r + 1)) - x (r + 1)) - (xStarMap (x r) - x r)‖ := htri
      _ ≤ (1 + L_s) * ‖x (r + 1) - x r‖ := hnorm_diff
      _ ≤ (1 + L_s) * (D * γ r) := mul_le_mul_of_nonneg_left (hx_step_norm r) (by linarith)
      _ = ((1 + L_s) * D) * γ r := by ring
  have hd_zero : Tendsto d atTop (𝓝 0) :=
    tendsto_zero_of_summable_mul_of_lipschitz (fun _ ↦ norm_nonneg _) (fun r ↦ (hγ_pos r).le)
      hγ_ns hγ_zero hsum_step hdu (by positivity) hd_lip
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have : u = fun r ↦ d r - (d r - u r) := by ext r; ring
    rw [this]
    simpa using hd_zero.sub hdu
  obtain ⟨G₁, _, B₁, _, hgrad₁_bdd, hf₁_bdd, _⟩ :=
    bdd_and_lip_on_of_gradient_lip hC_conv hC_bdd hf₁_diff hf₁_lip
  have hQ₁_bdd : ∀ r, ∀ y ∈ C,
      |f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2| ≤
        B₁ + G₁ * D + (-ε) * D ^ 2 := by
    intro r y hy
    have h1 := hf₁_bdd (x r) (hx_mem r)
    have h2 := abs_real_inner_le_norm (gradient f₁ (x r)) (y - x r)
    have h3 := hgrad₁_bdd (x r) (hx_mem r)
    have h4 : ‖y - x r‖ ≤ D := by
      have := norm_sub_le y (x r)
      have hy' := (hR_c y hy).trans (le_max_left R_c 0)
      have hx' := (hR_c (x r) (hx_mem r)).trans (le_max_left R_c 0)
      dsimp only [D]; linarith
    have hsq : ‖y - x r‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have htri1 := abs_add_le (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ) (ε * ‖y - x r‖ ^ 2)
    have htri2 := abs_add_le (f₁ (x r)) ⟪gradient f₁ (x r), y - x r⟫_ℝ
    rw [abs_mul, abs_of_neg hε, abs_of_nonneg (sq_nonneg ‖y - x r‖)] at htri1
    nlinarith [norm_nonneg (y - x r)]
  have hpt₁ : ∀ r, ∀ y ∈ C, |qQuad ε (p₁ r) (q₁ r) y -
      (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)| ≤
      sSup ((fun z ↦ |qQuad ε (p₁ r) (q₁ r) z -
        (f₁ (x r) + ⟪gradient f₁ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)|) '' C) := by
    intro r y hy
    have hbdd_ab : BddAbove ((fun z ↦ |qQuad ε (p₁ r) (q₁ r) z -
        (f₁ (x r) + ⟪gradient f₁ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)|) '' C) := by
      refine ⟨(‖p₁ r‖ * R_b + |q₁ r| + (-ε) * R_b ^ 2) + (B₁ + G₁ * D + (-ε) * D ^ 2), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have htri := abs_sub (qQuad ε (p₁ r) (q₁ r) z)
        (f₁ (x r) + ⟪gradient f₁ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)
      have hqz : |qQuad ε (p₁ r) (q₁ r) z| ≤ ‖p₁ r‖ * R_b + |q₁ r| + (-ε) * R_b ^ 2 := by
        rw [qQuad_apply]
        have ht1 := abs_add_le (ε * ‖z‖ ^ 2 + ⟪p₁ r, z⟫_ℝ) (q₁ r)
        have ht2 := abs_add_le (ε * ‖z‖ ^ 2) ⟪p₁ r, z⟫_ℝ
        rw [abs_mul, abs_of_neg hε, abs_of_nonneg (sq_nonneg ‖z‖)] at ht2
        have hcs := abs_real_inner_le_norm (p₁ r) z
        have hzR : ‖z‖ ≤ R_b := (hR_c z hz).trans (le_max_left R_c 0)
        have hzsq : ‖z‖ ^ 2 ≤ R_b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR 2
        nlinarith [norm_nonneg (p₁ r)]
      linarith [hQ₁_bdd r z hz]
    exact le_csSup hbdd_ab (mem_image_of_mem _ hy)
  obtain ⟨M_lam, _, hKKT_step⟩ := exists_uniform_kkt_multiplier_seq hC_conv hC_bdd
    hε hδ hf₀_diff hf₀_lip hx_mem hxHat_mem hxHat_feas hxHat_max hSlater hsur₀_unif
  have hf₁_cont : ContinuousOn f₁ C := fun z hz ↦ (hf₁_diff z hz).continuousAt.continuousWithinAt
  have hcluster : ∀ xStar : E, MapClusterPt xStar atTop x → IsKKTStationaryOn C f₀ f₁ xStar := by
    intro xStar hcl
    obtain ⟨φ, hφ_mono, hx_lim⟩ := hcl.tendsto_subseq
    have hxStar_mem : xStar ∈ C :=
      hC_closed.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ hx_mem (φ k))
    have hviol_zero : max (-f₁ xStar) 0 = 0 :=
      continuous_cluster_zero_of_summable_step_bound
        (fun y hy ↦ (continuous_neg.max continuous_const).continuousAt.comp_continuousWithinAt
          (hf₁_cont y hy))
        (fun y ↦ le_max_right _ _) hx_mem (fun r ↦ (hγ_pos r).le) hγ_ns hsum_viol
        hD_pos hx_step_norm hxStar_mem hcl
    have hfeas_star : 0 ≤ f₁ xStar := by linarith [le_max_left (-f₁ xStar) 0]
    obtain ⟨_, _, _, _, hkkt⟩ := isKKTStationaryOn_of_subseq_tendsto
      hf₀_lip hf₁_lip hf₁_diff hx_mem hxHat_mem hgrad₀_lim hgrad₁_lim hsur₁_unif hpt₁
      (fun r ↦ let ⟨lam, h1, h2, h3, _, h5⟩ := hKKT_step r; ⟨lam, h1, h2, h3, h5⟩)
      hxStar_mem hfeas_star hφ_mono hx_lim (hu_zero.comp hφ_mono.tendsto_atTop)
    exact hkkt
  refine ⟨hu_zero, hcluster, fun hC_comp xStar _ huniq ↦
    tendsto_of_isCompact_of_unique_mapClusterPt hC_comp hx_mem fun y hy ↦ huniq y (hcluster y hy)⟩

end CSSCAConvergence

end Optimization

end
