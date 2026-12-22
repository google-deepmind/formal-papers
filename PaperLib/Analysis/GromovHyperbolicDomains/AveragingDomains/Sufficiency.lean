module

public import PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.Basic

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import PaperLib.Analysis.SemigroupMultiplier.WhitneyPartition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.Average

/-!
# Weighted $L^s(\mu)$-Averaging Domains: Whitney Sufficiency and Characterization

This module proves the sufficiency direction and the full Staples (1989) / Liu--Ding (1999) /
Ding--Nolder (2003) characterization of weighted $L^s(\nu)$-averaging domains for Muckenhoupt
weights $\nu = w\,\mathrm{d}\mu$ ($w \in A_r(\mu)$, $1 < r$).

## Main declarations

- `MeasureTheory.isLsAveraging_of_lintegral_quasihyperbolicDist_rpow_lt_top`: sufficiency of
  $\int_\Omega k_\Omega(z, z_0)^s\,\mathrm{d}\nu(z) < \infty$ for `IsLsAveraging (μ.withDensity w)`
  via Whitney decompositions, weighted doubling from $A_r(\mu)$, and a greedy exit-time chain
  along near-optimal piecewise-$C^1$ curves.
- `MeasureTheory.isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top`,
  `MeasureTheory.isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top_haar`: weighted and
  unweighted quasihyperbolic integrability characterizations of $L^s$-averaging domains ($1 \le s$).

## References

* Shusen Ding, Dylan Helliwell, Gavin Pandya, Arya Yae, *Further Study on Domains and
  Quasihyperbolic Distances*, arXiv:2207.08039 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

section Sufficiency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isDoublingMeasureWith_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsDoublingMeasureWith ((2 : ℝ≥0) ^ finrank ℝ E) μ := by
  intro x ρ hρ
  rw [Measure.addHaar_closedBall μ x (by linarith : 0 ≤ 2 * ρ),
    Measure.addHaar_closedBall μ x hρ.le, mul_pow, ENNReal.ofReal_mul (pow_nonneg zero_le_two _),
    mul_assoc, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  norm_cast

private lemma isPolyDoublingMeasure_one_of_isAddHaarMeasure [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    IsPolyDoublingMeasure μ (finrank ℝ E) 1 := by
  refine ⟨Nat.cast_pos.mpr finrank_pos, one_pos, fun x r hr γ hγ ↦ ?_⟩
  rw [one_mul, Real.rpow_natCast, Measure.addHaar_ball μ x (by positivity : 0 ≤ γ * r),
    Measure.addHaar_ball μ x hr.le, mul_pow, ENNReal.ofReal_mul (pow_nonneg (by positivity) _),
    mul_assoc]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma whitney_adjacent_setAverage_sub_le {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {r : ℝ} {w : E → ℝ≥0∞} {C_ν : ℝ≥0}
    (hw : IsMuckenhouptWeight μ r w) (hν_doub : IsDoublingMeasureWith C_ν (μ.withDensity w))
    (W : WhitneyPartition Ω) {u : E → ℝ} {M_s : ℝ≥0∞}
    (hu_meas : ∀ i : W.S, AEStronglyMeasurable u ((μ.withDensity w).restrict
      (ball i.val ((7 / 2 : ℝ) * W.r i.val))))
    (hB'_top : ∀ i : W.S, (μ.withDensity w) (ball i.val ((7 / 2 : ℝ) * W.r i.val)) ≠ ∞)
    (hB'_osc : ∀ i : W.S,
      ⨍⁻ z in ball i.val ((7 / 2 : ℝ) * W.r i.val),
        ‖u z - ⨍ y in ball i.val ((7 / 2 : ℝ) * W.r i.val), u y ∂(μ.withDensity w)‖ₑ
        ∂(μ.withDensity w) ≤ M_s)
    (j₁ j₂ : W.S) (y : E) (hy₁ : y ∈ closedBall j₁.val ((5 / 2 : ℝ) * W.r j₁.val))
    (hy₂ : y ∈ ball j₂.val (2 * W.r j₂.val)) :
    ‖(⨍ z in ball j₁.val ((7 / 2 : ℝ) * W.r j₁.val), u z ∂(μ.withDensity w)) -
        ⨍ z in ball j₂.val ((7 / 2 : ℝ) * W.r j₂.val), u z ∂(μ.withDensity w)‖ₑ ≤
      ((2 * C_ν ^ 6 : ℝ≥0) : ℝ≥0∞) * M_s := by
  let ν := μ.withDensity w
  let B' : W.S → Set E := fun i ↦ ball i.val ((7 / 2 : ℝ) * W.r i.val)
  have hr₁ := W.r_pos j₁.val (W.subset j₁.property)
  have hr₂ := W.r_pos j₂.val (W.subset j₂.property)
  have hbd_lip := abs_boundaryDist_sub_le Ω j₁.val j₂.val
  have hdist_j : dist j₁.val j₂.val < (5 / 2 : ℝ) * W.r j₁.val + 2 * W.r j₂.val := by
    rw [mem_closedBall, dist_comm] at hy₁; rw [mem_ball] at hy₂
    linarith [dist_triangle j₁.val y j₂.val]
  have h10_1 : boundaryDist Ω j₁.val = 10 * W.r j₁.val := by
    rw [W.r_eq j₁.val, boundaryDist_def]; ring
  have h10_2 : boundaryDist Ω j₂.val = 10 * W.r j₂.val := by
    rw [W.r_eq j₂.val, boundaryDist_def]; ring
  have hr₂_le : W.r j₂.val ≤ (25 / 16 : ℝ) * W.r j₁.val := by
    have h' := (le_abs_self (boundaryDist Ω j₂.val - boundaryDist Ω j₁.val)).trans
      (abs_sub_comm (boundaryDist Ω j₁.val) (boundaryDist Ω j₂.val) ▸ hbd_lip)
    rw [h10_1, h10_2] at h'; linarith
  have hr₁_le : W.r j₁.val ≤ (8 / 5 : ℝ) * W.r j₂.val := by
    have h := (le_abs_self (boundaryDist Ω j₁.val - boundaryDist Ω j₂.val)).trans hbd_lip
    rw [h10_1, h10_2] at h; linarith
  let ρ₀ : ℝ := min (W.r j₁.val) (W.r j₂.val) / 2
  have hρ₀_pos : 0 < ρ₀ := half_pos (lt_min hr₁ hr₂)
  have hρ₁ : ρ₀ ≤ W.r j₁.val / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hρ₂ : ρ₀ ≤ W.r j₂.val / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  let B_sm : Set E := ball y ρ₀
  have hB_sm1 : B_sm ⊆ B' j₁ := fun z hz ↦ by
    rw [mem_ball] at hz ⊢; rw [mem_closedBall] at hy₁
    linarith [dist_triangle z y j₁.val, hρ₁]
  have hB_sm2 : B_sm ⊆ B' j₂ := fun z hz ↦ by
    rw [mem_ball] at hz hy₂ ⊢
    linarith [dist_triangle z y j₂.val, hρ₂]
  have hvol_le : ∀ (j : W.S), B' j ⊆ closedBall y (32 * ρ₀) →
      ν (B' j) ≤ (C_ν : ℝ≥0∞) ^ 6 * ν B_sm := fun j hj_sub ↦ by
    calc ν (B' j)
      _ ≤ ν (closedBall y ((2 : ℝ) ^ 5 * ρ₀)) := measure_mono (hj_sub.trans_eq (by norm_num))
      _ ≤ (C_ν : ℝ≥0∞) ^ 5 * ν (closedBall y ρ₀) :=
          hν_doub.measure_closedBall_two_pow_mul_le 5 y hρ₀_pos
      _ ≤ (C_ν : ℝ≥0∞) ^ 5 * ((C_ν : ℝ≥0∞) * ν B_sm) := by
          gcongr; exact hν_doub.measure_closedBall_le_mul_ball y hρ₀_pos
      _ = (C_ν : ℝ≥0∞) ^ 6 * ν B_sm := by ring
  have hsub1 : B' j₁ ⊆ closedBall y (32 * ρ₀) := fun z hz ↦ by
    rw [mem_ball] at hz; rw [mem_closedBall] at hy₁ ⊢
    have h32 : (6 : ℝ) * W.r j₁.val ≤ 32 * ρ₀ := by
      dsimp [ρ₀]; rcases min_cases (W.r j₁.val) (W.r j₂.val) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        [rw [hm]; rw [hm]] <;> linarith
    linarith [dist_triangle_right z y j₁.val]
  have hsub2 : B' j₂ ⊆ closedBall y (32 * ρ₀) := fun z hz ↦ by
    rw [mem_ball] at hz hy₂; rw [dist_comm] at hy₂; rw [mem_closedBall]
    have h32 : (11 / 2 : ℝ) * W.r j₂.val ≤ 32 * ρ₀ := by
      dsimp [ρ₀]; rcases min_cases (W.r j₁.val) (W.r j₂.val) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        [rw [hm]; rw [hm]] <;> linarith
    linarith [dist_triangle z j₂.val y]
  have hBsm_pos : ν B_sm ≠ 0 := (hw.withDensity_ball_pos (measure_ball_pos μ y hρ₀_pos)).ne'
  have hBsm_meas := (hu_meas j₁).mono_measure (Measure.restrict_mono hB_sm1 le_rfl)
  have hd1 : ‖(⨍ z in B_sm, u z ∂ν) - ⨍ z in B' j₁, u z ∂ν‖ₑ ≤ (C_ν : ℝ≥0∞) ^ 6 * M_s :=
    (TauCeti.enorm_setAverage_sub_le_of_subset hB_sm1 hBsm_pos (hB'_top j₁) hBsm_meas _).trans
      (mul_le_mul (ENNReal.div_le_of_le_mul (hvol_le j₁ hsub1)) (hB'_osc j₁) zero_le zero_le)
  have hd2 : ‖(⨍ z in B_sm, u z ∂ν) - ⨍ z in B' j₂, u z ∂ν‖ₑ ≤ (C_ν : ℝ≥0∞) ^ 6 * M_s :=
    (TauCeti.enorm_setAverage_sub_le_of_subset hB_sm2 hBsm_pos (hB'_top j₂) hBsm_meas _).trans
      (mul_le_mul (ENNReal.div_le_of_le_mul (hvol_le j₂ hsub2)) (hB'_osc j₂) zero_le zero_le)
  calc ‖(⨍ z in B' j₁, u z ∂ν) - ⨍ z in B' j₂, u z ∂ν‖ₑ
    _ = ‖((⨍ z in B_sm, u z ∂ν) - ⨍ z in B' j₂, u z ∂ν) -
          ((⨍ z in B_sm, u z ∂ν) - ⨍ z in B' j₁, u z ∂ν)‖ₑ := by congr 1; abel
    _ ≤ _ := eNorm_sub_le
    _ ≤ (C_ν : ℝ≥0∞) ^ 6 * M_s + (C_ν : ℝ≥0∞) ^ 6 * M_s := add_le_add hd2 hd1
    _ = ((2 * C_ν ^ 6 : ℝ≥0) : ℝ≥0∞) * M_s := by push_cast; ring

private noncomputable def whitneyExitStep {Ω : Set E} (W : WhitneyPartition Ω) (γ : ℝ → E)
    (p : ℝ × W.S) : ℝ × W.S := by
  classical
  exact if p.1 ∈ Icc (0 : ℝ) 1 ∧ γ p.1 ∈ ball p.2.val (2 * W.r p.2.val) ∧
      ¬ (∀ τ ∈ Icc p.1 1, γ τ ∈ ball p.2.val ((5 / 2 : ℝ) * W.r p.2.val)) then
    let t' : ℝ := sInf (Icc p.1 1 ∩ γ ⁻¹' (ball p.2.val ((5 / 2 : ℝ) * W.r p.2.val))ᶜ)
    let j' : W.S :=
      if hmem : γ t' ∈ Ω then Classical.choose (mem_iUnion.mp (W.cover hmem)) else p.2
    (t', j')
  else p

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma whitneyExitStep_neg {Ω : Set E} (W : WhitneyPartition Ω) (γ : ℝ → E) (p : ℝ × W.S)
    (h : ¬ (p.1 ∈ Icc (0 : ℝ) 1 ∧ γ p.1 ∈ ball p.2.val (2 * W.r p.2.val) ∧
      ¬ (∀ τ ∈ Icc p.1 1, γ τ ∈ ball p.2.val ((5 / 2 : ℝ) * W.r p.2.val)))) :
    whitneyExitStep W γ p = p := by
  dsimp [whitneyExitStep]; split_ifs with hc <;> first | exact absurd hc h | rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma whitneyExitStep_spec {Ω : Set E} (W : WhitneyPartition Ω) {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω)
    {p : ℝ × W.S} (hp1 : p.1 ∈ Icc (0 : ℝ) 1) (hpb : γ p.1 ∈ ball p.2.val (2 * W.r p.2.val))
    (hns : ¬ (∀ τ ∈ Icc p.1 1, γ τ ∈ ball p.2.val ((5 / 2 : ℝ) * W.r p.2.val))) :
    let q := whitneyExitStep W γ p
    p.1 < q.1 ∧ q.1 ∈ Icc (0 : ℝ) 1 ∧ γ q.1 ∈ ball q.2.val (2 * W.r q.2.val) ∧
      γ q.1 ∈ closedBall p.2.val ((5 / 2 : ℝ) * W.r p.2.val) ∧
      γ q.1 ∉ ball p.2.val ((5 / 2 : ℝ) * W.r p.2.val) := by
  have hcond : p.1 ∈ Icc (0 : ℝ) 1 ∧ γ p.1 ∈ ball p.2.val (2 * W.r p.2.val) ∧
      ¬ (∀ τ ∈ Icc p.1 1, γ τ ∈ ball p.2.val ((5 / 2 : ℝ) * W.r p.2.val)) := ⟨hp1, hpb, hns⟩
  let S : Set ℝ := Icc p.1 1 ∩ γ ⁻¹' (ball p.2.val ((5 / 2 : ℝ) * W.r p.2.val))ᶜ
  let t' : ℝ := sInf S
  have hS_ne : S.Nonempty := by
    push Not at hns; obtain ⟨τ, h1, h2⟩ := hns; exact ⟨τ, h1, h2⟩
  have hS_bdd : BddBelow S := ⟨p.1, fun _ hx ↦ hx.1.1⟩
  have hS_cl : IsClosed S :=
    (hγ_cont.mono (Icc_subset_Icc_left hp1.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isOpen_ball.isClosed_compl
  have ht'_mem : t' ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  have ht'_01 : t' ∈ Icc (0 : ℝ) 1 := ⟨hp1.1.trans ht'_mem.1.1, ht'_mem.1.2⟩
  have ht'_lt : p.1 < t' := lt_of_le_of_ne ht'_mem.1.1 fun heq ↦ ht'_mem.2 <| by
    rw [← heq]
    exact mem_ball.mpr
      ((mem_ball.mp hpb).trans (by linarith [W.r_pos p.2.val (W.subset p.2.property)]))
  have hcl_ball : γ t' ∈ closedBall p.2.val ((5 / 2 : ℝ) * W.r p.2.val) := by
    rw [mem_closedBall]
    let t_seq : ℕ → ℝ := fun n ↦ t' - (t' - p.1) / (n + 2)
    have ht_seq_mem : ∀ n : ℕ, t_seq n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      have hle : (t' - p.1) / (n + 2 : ℝ) ≤ t' - p.1 :=
        div_le_self (sub_pos.mpr ht'_lt).le (by linarith)
      exact ⟨by linarith [hp1.1], by linarith [ht'_01.2, div_pos (sub_pos.mpr ht'_lt) hn2]⟩
    have ht_seq_ball : ∀ n : ℕ, dist (γ (t_seq n)) p.2.val ≤ (5 / 2 : ℝ) * W.r p.2.val := fun n ↦ by
      have hpos : 0 < (t' - p.1) / (n + 2 : ℝ) := div_pos (sub_pos.mpr ht'_lt) (by positivity)
      have hnot_S : t_seq n ∉ S := notMem_of_lt_csInf (by dsimp [t_seq]; linarith) hS_bdd
      by_contra! hgt
      have hle : (t' - p.1) / (n + 2 : ℝ) ≤ t' - p.1 :=
        div_le_self (sub_pos.mpr ht'_lt).le (by linarith)
      exact hnot_S ⟨⟨by dsimp [t_seq]; linarith, (ht_seq_mem n).2⟩, by
        simpa [mem_ball] using hgt.le⟩
    have ht_tend : Tendsto t_seq atTop (𝓝[(Icc (0 : ℝ) 1)] t') := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall ht_seq_mem⟩
      simpa [t_seq] using tendsto_const_nhds.sub
        ((tendsto_const_div_atTop_nhds_zero_nat (t' - p.1)).comp (tendsto_add_atTop_nat 2))
    exact le_of_tendsto (((hγ_cont t' ht'_01).tendsto.comp ht_tend).dist tendsto_const_nhds)
      (.of_forall ht_seq_ball)
  have hmem : γ t' ∈ Ω := hγ_mem t' ht'_01
  dsimp [whitneyExitStep]
  split_ifs <;> first
    | contradiction
    | exact ⟨ht'_lt, ht'_01, (mem_iUnion.mp (W.cover ‹_›)).choose_spec, hcl_ball, ht'_mem.2⟩

omit [FiniteDimensional ℝ E] in
private lemma whitney_chain_setAverage_sub_le {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {r : ℝ} {w : E → ℝ≥0∞} {C_ν : ℝ≥0} {z₀ : E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_compl : Ωᶜ.Nonempty)
    (hw : IsMuckenhouptWeight μ r w) (hν_doub : IsDoublingMeasureWith C_ν (μ.withDensity w))
    (W : WhitneyPartition Ω) (hz₀ : z₀ ∈ Ω) (i₀ : W.S)
    (hi₀ : z₀ ∈ ball i₀.val (2 * W.r i₀.val)) {u : E → ℝ} {M_s : ℝ≥0∞}
    (hu_meas : ∀ i : W.S, AEStronglyMeasurable u ((μ.withDensity w).restrict
      (ball i.val ((7 / 2 : ℝ) * W.r i.val))))
    (hB'_top : ∀ i : W.S, (μ.withDensity w) (ball i.val ((7 / 2 : ℝ) * W.r i.val)) ≠ ∞)
    (hB'_osc : ∀ i : W.S,
      ⨍⁻ z in ball i.val ((7 / 2 : ℝ) * W.r i.val),
        ‖u z - ⨍ y in ball i.val ((7 / 2 : ℝ) * W.r i.val), u y ∂(μ.withDensity w)‖ₑ
        ∂(μ.withDensity w) ≤ M_s)
    (i : W.S) :
    ‖(⨍ z in ball i₀.val ((7 / 2 : ℝ) * W.r i₀.val), u z ∂(μ.withDensity w)) -
        ⨍ z in ball i.val ((7 / 2 : ℝ) * W.r i.val), u z ∂(μ.withDensity w)‖ₑ ≤
      ENNReal.ofReal ((1 + 1 / Real.log (25 / 24)) +
          (1 / Real.log (25 / 24)) * quasihyperbolicDist Ω z₀ i.val) *
        (((2 * C_ν ^ 6 : ℝ≥0) : ℝ≥0∞) * M_s) := by
  classical
  let ν := μ.withDensity w
  let B' : W.S → Set E := fun j ↦ ball j.val ((7 / 2 : ℝ) * W.r j.val)
  let C_chain : ℝ≥0 := 2 * C_ν ^ 6
  let l25 : ℝ := Real.log (25 / 24)
  have hl25_pos : 0 < l25 := Real.log_pos (by norm_num)
  have hadj := fun j₁ j₂ y hy₁ hy₂ ↦
    whitney_adjacent_setAverage_sub_le hw hν_doub W hu_meas hB'_top hB'_osc j₁ j₂ y hy₁ hy₂
  have hlt_ed : quasihyperbolicEDist Ω z₀ i.val <
      ENNReal.ofReal (quasihyperbolicDist Ω z₀ i.val + 1) := by
    have hfin := quasihyperbolicEDist_lt_top hΩ_open hΩ_conn hΩ_compl hz₀ (W.subset i.property)
    rw [← ENNReal.ofReal_toReal hfin.ne, ← quasihyperbolicDist_def]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (by linarith [quasihyperbolicDist_nonneg Ω z₀ i.val])).mpr (by linarith)
  rw [quasihyperbolicEDist_def] at hlt_ed
  simp only [iInf_lt_iff] at hlt_ed
  obtain ⟨γ, hγ0, hγ1, hγ_pc1, hγ_mem, hγ_len⟩ := hlt_ed
  have hγ_len_real : quasihyperbolicLength Ω γ 0 1 < quasihyperbolicDist Ω z₀ i.val + 1 :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [quasihyperbolicDist_nonneg Ω z₀ i.val])).mp hγ_len
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    uIcc_of_le (zero_le_one' ℝ) ▸ hγ_pc1.continuousOn
  have hγ_int := intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hΩ_open hΩ_compl
    hγ_pc1 (uIcc_of_le (zero_le_one' ℝ) ▸ hγ_mem)
  let stays (t : ℝ) (j : W.S) : Prop :=
    ∀ τ ∈ Icc t 1, γ τ ∈ ball j.val ((5 / 2 : ℝ) * W.r j.val)
  let seq : ℕ → ℝ × W.S := Nat.rec (0, i₀) (fun _ p ↦ whitneyExitStep W γ p)
  have hseq_inv : ∀ k : ℕ,
      (seq k).1 ∈ Icc (0 : ℝ) 1 ∧ γ (seq k).1 ∈ ball (seq k).2.val (2 * W.r (seq k).2.val) := by
    intro k; induction k with
    | zero => exact ⟨left_mem_Icc.mpr zero_le_one, by simpa [seq, hγ0] using hi₀⟩
    | succ k ih =>
      by_cases hst : stays (seq k).1 (seq k).2
      · have hnot : ¬ ((seq k).1 ∈ Icc (0 : ℝ) 1 ∧
            γ (seq k).1 ∈ ball (seq k).2.val (2 * W.r (seq k).2.val) ∧
              ¬ stays (seq k).1 (seq k).2) :=
          fun h ↦ h.2.2 hst
        have heq : seq (k + 1) = seq k := whitneyExitStep_neg W γ (seq k) hnot
        rwa [heq]
      · obtain ⟨_, ht1, hb1, _⟩ := whitneyExitStep_spec W hγ_cont hγ_mem ih.1 ih.2 hst
        exact ⟨ht1, hb1⟩
  have hstep_prop : ∀ k : ℕ, ¬ stays (seq k).1 (seq k).2 →
      (seq k).1 < (seq (k + 1)).1 ∧
      l25 ≤ quasihyperbolicLength Ω γ (seq k).1 (seq (k + 1)).1 ∧
      ‖(⨍ z in B' (seq k).2, u z ∂ν) - ⨍ z in B' (seq (k + 1)).2, u z ∂ν‖ₑ ≤
        (C_chain : ℝ≥0∞) * M_s := by
    intro k hns
    obtain ⟨ht_lt, ht1, hb1, hcl_ball, ht_out⟩ :=
      whitneyExitStep_spec W hγ_cont hγ_mem (hseq_inv k).1 (hseq_inv k).2 hns
    change (seq k).1 < (seq (k + 1)).1 at ht_lt
    change (seq (k + 1)).1 ∈ Icc (0 : ℝ) 1 at ht1
    change γ (seq (k + 1)).1 ∈ ball (seq (k + 1)).2.val (2 * W.r (seq (k + 1)).2.val) at hb1
    change γ (seq (k + 1)).1 ∈
      closedBall (seq k).2.val ((5 / 2 : ℝ) * W.r (seq k).2.val) at hcl_ball
    change γ (seq (k + 1)).1 ∉ ball (seq k).2.val ((5 / 2 : ℝ) * W.r (seq k).2.val) at ht_out
    have hdist_lb : (1 / 2 : ℝ) * W.r (seq k).2.val < dist (γ (seq k).1) (γ (seq (k + 1)).1) := by
      have h1 := mem_ball.mp (hseq_inv k).2
      have h2 := not_lt.mp (by simpa [mem_ball] using ht_out)
      have htri := dist_triangle (γ (seq (k + 1)).1) (γ (seq k).1) (seq k).2.val
      rw [dist_comm (γ (seq (k + 1)).1) (γ (seq k).1)] at htri
      linarith
    have hbd_ub : boundaryDist Ω (γ (seq k).1) < 12 * W.r (seq k).2.val := by
      have h10 : boundaryDist Ω (seq k).2.val = 10 * W.r (seq k).2.val := by
        rw [W.r_eq (seq k).2.val, boundaryDist_def]; ring
      have hlip := (le_abs_self _).trans (abs_boundaryDist_sub_le Ω (γ (seq k).1) (seq k).2.val)
      linarith [mem_ball.mp (hseq_inv k).2]
    have hr_k := W.r_pos (seq k).2.val (W.subset (seq k).2.property)
    have hbd_pos := lt_min (boundaryDist_pos_of_isOpen hΩ_open hΩ_compl (hγ_mem _ (hseq_inv k).1))
      (boundaryDist_pos_of_isOpen hΩ_open hΩ_compl (hγ_mem _ ht1))
    have hratio : (25 / 24 : ℝ) ≤ 1 + dist (γ (seq k).1) (γ (seq (k + 1)).1) /
        min (boundaryDist Ω (γ (seq k).1)) (boundaryDist Ω (γ (seq (k + 1)).1)) := by
      have hmin_ub : min (boundaryDist Ω (γ (seq k).1)) (boundaryDist Ω (γ (seq (k + 1)).1)) <
          12 * W.r (seq k).2.val := (min_le_left _ _).trans_lt hbd_ub
      have hdiv : (1 / 24 : ℝ) ≤ dist (γ (seq k).1) (γ (seq (k + 1)).1) /
          min (boundaryDist Ω (γ (seq k).1)) (boundaryDist Ω (γ (seq (k + 1)).1)) := calc
        (1 / 24 : ℝ) = ((1 / 2 : ℝ) * W.r (seq k).2.val) / (12 * W.r (seq k).2.val) := by
              field_simp [hr_k.ne']; norm_num
          _ ≤ _ := div_le_div₀ (by positivity) hdist_lb.le hbd_pos hmin_ub.le
      linarith
    have hl25_le : l25 ≤ quasihyperbolicLength Ω γ (seq k).1 (seq (k + 1)).1 := by
      have hsub_u := uIcc_subset_uIcc (uIcc_of_le (zero_le_one' ℝ) ▸ (hseq_inv k).1)
        (uIcc_of_le (zero_le_one' ℝ) ▸ ht1)
      have hj := distRatio_le_quasihyperbolicLength_of_isPiecewiseC1On hΩ_open hΩ_compl
        (hγ_pc1.mono hsub_u) fun t ht ↦ hγ_mem t (uIcc_of_le (zero_le_one' ℝ) ▸ hsub_u ht)
      rw [distRatio_eq_log] at hj
      exact (Real.log_le_log (by norm_num) hratio).trans hj
    exact ⟨ht_lt, hl25_le, hadj (seq k).2 (seq (k + 1)).2 (γ (seq (k + 1)).1) hcl_ball hb1⟩
  have hlen_acc : ∀ k : ℕ, (∀ m < k, ¬ stays (seq m).1 (seq m).2) →
      (k : ℝ) * l25 ≤ quasihyperbolicLength Ω γ 0 (seq k).1 := fun k hk ↦ by
    induction k with
    | zero => simpa using quasihyperbolicLength_nonneg Ω γ 0 (seq 0).1
    | succ k ih =>
      have hk_prev := ih fun m hm ↦ hk m (Nat.lt_succ_of_lt hm)
      obtain ⟨hlt_k, hstep_len, _⟩ := hstep_prop k (hk k (Nat.lt_succ_self k))
      have h0k : (seq k).1 ∈ uIcc (0 : ℝ) (seq (k + 1)).1 :=
        uIcc_of_le (hseq_inv (k + 1)).1.1 ▸ ⟨(hseq_inv k).1.1, hlt_k.le⟩
      have hadd := quasihyperbolicLength_add h0k (hγ_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (uIcc_of_le (zero_le_one' ℝ) ▸ (hseq_inv (k + 1)).1)))
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← hadd]
      exact add_le_add hk_prev hstep_len
  have hex_stop : ∃ K : ℕ, stays (seq K).1 (seq K).2 := by
    by_contra! hno
    obtain ⟨K, hK⟩ := exists_nat_gt ((quasihyperbolicDist Ω z₀ i.val + 1) / l25)
    have hK_len : quasihyperbolicDist Ω z₀ i.val + 1 < (K : ℝ) * l25 := (div_lt_iff₀ hl25_pos).mp hK
    have hacc := hlen_acc K fun m _ ↦ hno m
    have hrem : 0 ≤ quasihyperbolicLength Ω γ (seq K).1 1 :=
      quasihyperbolicLength_nonneg Ω γ (seq K).1 1
    have h0K : (seq K).1 ∈ uIcc (0 : ℝ) 1 := uIcc_of_le (zero_le_one' ℝ) ▸ (hseq_inv K).1
    have hadd := quasihyperbolicLength_add h0K hγ_int
    linarith
  let K := Nat.find hex_stop
  have hK_stays : stays (seq K).1 (seq K).2 := Nat.find_spec hex_stop
  have hK_min : ∀ m < K, ¬ stays (seq m).1 (seq m).2 := fun m hm ↦ Nat.find_min hex_stop hm
  have hK_len : (K : ℝ) * l25 ≤ quasihyperbolicDist Ω z₀ i.val + 1 := by
    have hacc := hlen_acc K hK_min
    have h0K : (seq K).1 ∈ uIcc (0 : ℝ) 1 := uIcc_of_le (zero_le_one' ℝ) ▸ (hseq_inv K).1
    have hadd := quasihyperbolicLength_add h0K hγ_int
    linarith [quasihyperbolicLength_nonneg Ω γ (seq K).1 1]
  have hchain_K : ‖(⨍ z in B' i₀, u z ∂ν) - ⨍ z in B' (seq K).2, u z ∂ν‖ₑ ≤
      (K : ℝ≥0∞) * ((C_chain : ℝ≥0∞) * M_s) := by
    have hdiff_k : ∀ k ≤ K, ‖(⨍ z in B' (seq 0).2, u z ∂ν) - ⨍ z in B' (seq k).2, u z ∂ν‖ₑ ≤
        (k : ℝ≥0∞) * ((C_chain : ℝ≥0∞) * M_s) := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hprev := ih (Nat.le_of_succ_le hk)
        have hstep := (hstep_prop k (hK_min k hk)).2.2
        calc ‖(⨍ z in B' (seq 0).2, u z ∂ν) - ⨍ z in B' (seq (k + 1)).2, u z ∂ν‖ₑ
          _ = ‖((⨍ z in B' (seq 0).2, u z ∂ν) - ⨍ z in B' (seq k).2, u z ∂ν) +
                ((⨍ z in B' (seq k).2, u z ∂ν) - ⨍ z in B' (seq (k + 1)).2, u z ∂ν)‖ₑ := by
              congr 1; ring
          _ ≤ _ := eNorm_add_le _ _
          _ ≤ (k : ℝ≥0∞) * ((C_chain : ℝ≥0∞) * M_s) + (C_chain : ℝ≥0∞) * M_s :=
              add_le_add hprev hstep
          _ = ((k + 1 : ℕ) : ℝ≥0∞) * ((C_chain : ℝ≥0∞) * M_s) := by push_cast; ring
    simpa [seq] using hdiff_k K le_rfl
  have hlast : ‖(⨍ z in B' (seq K).2, u z ∂ν) - ⨍ z in B' i, u z ∂ν‖ₑ ≤
      (C_chain : ℝ≥0∞) * M_s := by
    have h1_stay := hK_stays 1 ⟨(hseq_inv K).1.2, le_rfl⟩
    rw [hγ1] at h1_stay
    exact hadj (seq K).2 i i.val (ball_subset_closedBall h1_stay)
      (mem_ball_self (by linarith [W.r_pos i.val (W.subset i.property)]))
  have hK1_le : ((K + 1 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 1 / l25) + (1 / l25) * quasihyperbolicDist Ω z₀ i.val) := by
    have hreal : (K + 1 : ℝ) ≤ (1 + 1 / l25) + (1 / l25) * quasihyperbolicDist Ω z₀ i.val := by
      have hK_div : (K : ℝ) ≤ (quasihyperbolicDist Ω z₀ i.val + 1) / l25 :=
        (le_div_iff₀ hl25_pos).mpr hK_len
      linarith [show (quasihyperbolicDist Ω z₀ i.val + 1) / l25 =
        1 / l25 + (1 / l25) * quasihyperbolicDist Ω z₀ i.val by ring]
    rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
    exact ENNReal.ofReal_le_ofReal hreal
  calc ‖(⨍ z in B' i₀, u z ∂ν) - ⨍ z in B' i, u z ∂ν‖ₑ
    _ = ‖((⨍ z in B' i₀, u z ∂ν) - ⨍ z in B' (seq K).2, u z ∂ν) +
          ((⨍ z in B' (seq K).2, u z ∂ν) - ⨍ z in B' i, u z ∂ν)‖ₑ := by congr 1; ring
    _ ≤ _ := eNorm_add_le _ _
    _ ≤ (K : ℝ≥0∞) * ((C_chain : ℝ≥0∞) * M_s) + (C_chain : ℝ≥0∞) * M_s :=
        add_le_add hchain_K hlast
    _ = ((K + 1 : ℕ) : ℝ≥0∞) * ((C_chain : ℝ≥0∞) * M_s) := by push_cast; ring
    _ ≤ _ := by gcongr

/-- **Sufficiency of quasihyperbolic integrability**: if $\Omega \subsetneq E$ is a bounded
connected open proper domain, $1 \le s$, $w \in A_r(\mu)$ ($1 < r$), $\nu = w\,\mathrm{d}\mu$,
and $\int_\Omega k_\Omega(z, z_0)^s\,\mathrm{d}\nu(z) < \infty$ for some $z_0 \in \Omega$, then
$\Omega$ is an $L^s(\nu)$-averaging domain. -/
theorem isLsAveraging_of_lintegral_quasihyperbolicDist_rpow_lt_top {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Set E} {s r : ℝ} {w : E → ℝ≥0∞} {z₀ : E} (hs : 1 ≤ s)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_compl : Ωᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w) (hz₀ : z₀ ∈ Ω)
    (hk_int : ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂(μ.withDensity w) < ⊤) :
    IsLsAveraging (μ.withDensity w) Ω s := by
  have : Nontrivial E := nontrivial_of_nonempty_of_compl_nonempty ⟨z₀, hz₀⟩ hΩ_compl
  have : IsLocallyFiniteMeasure (μ.withDensity w) :=
    isLocallyFiniteMeasure_withDensity_of_isMuckenhouptWeight hr hw
  let ν := μ.withDensity w
  obtain ⟨hνΩ_pos, hνΩ_top⟩ :=
    set_ball_subset_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_compl hr hw hz₀
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hball_meas : ∀ (x : E) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞ :=
    fun x {ρ} hρ ↦ ⟨measure_ball_pos μ x hρ, measure_ball_lt_top⟩
  obtain ⟨W, _⟩ := exists_whitneyPartition (isPolyDoublingMeasure_one_of_isAddHaarMeasure μ)
    (fun x ρ hρ ↦ hball_meas x hρ) hΩ_open hΩ_compl
  let C_ν : ℝ≥0 := (muckenhouptConst μ r w).toNNReal * ((2 : ℝ≥0) ^ finrank ℝ E) ^ (3 * r)
  have hν_doub : IsDoublingMeasureWith C_ν ν :=
    hw.isDoublingMeasureWith_withDensity (isDoublingMeasureWith_of_isAddHaarMeasure μ) hball_meas hr
  let B' : W.S → Set E := fun i ↦ ball i.val ((7 / 2 : ℝ) * W.r i.val)
  have hB'_sub : ∀ i : W.S, B' i ⊆ Ω := fun i ↦
    (ball_subset_ball (by linarith [W.r_pos i.val (W.subset i.property)])).trans
      (W.four_ball_subset i)
  have hB'_top : ∀ i : W.S, ν (B' i) ≠ ∞ := fun i ↦
    (hw.withDensity_ball_lt_top hr (by linarith [W.r_pos i.val (W.subset i.property)])
      measure_ball_lt_top).ne
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (W.cover hz₀)
  have hk_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s)
      (ν.restrict Ω) := by
    have haes : AEStronglyMeasurable (fun z ↦ quasihyperbolicDist Ω z z₀) (ν.restrict Ω) :=
      (continuousOn_quasihyperbolicDist_right hΩ_open hΩ_conn hΩ_compl
        hz₀).aestronglyMeasurable (μ := ν) hΩ_open.measurableSet
    exact haes.aemeasurable.ennreal_ofReal.pow_const s
  let l25 : ℝ := Real.log (25 / 24)
  have hl25_pos : 0 < l25 := Real.log_pos (by norm_num)
  let c₀ : ℝ := 1 + 1 / l25
  let c₁ : ℝ := 1 + 2 / l25
  let c₂ : ℝ := 1 / l25
  let C_chain : ℝ≥0 := 2 * C_ν ^ 6
  let I_k : ℝ≥0∞ := ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂ν
  let A_sum : ℝ≥0∞ := (2 : ℝ≥0∞) ^ s * (W.overlap : ℝ≥0∞) *
    (1 + (2 : ℝ≥0∞) ^ s * (C_chain : ℝ≥0∞) ^ s *
      ((ENNReal.ofReal c₁) ^ s + (ENNReal.ofReal c₂) ^ s * (I_k / ν Ω)))
  have hA_sum_top : A_sum < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofNat_ne_top)
      (ENNReal.natCast_lt_top W.overlap))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofNat_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.coe_ne_top))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofReal_ne_top,
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofReal_ne_top)
          (ENNReal.div_lt_top hk_int.ne hνΩ_pos.ne')⟩)⟩)
  let C_final : ℝ≥0 := 2 * (A_sum ^ (1 / s)).toNNReal + 1
  refine ⟨hs, hνΩ_top.ne, C_final, add_pos_of_nonneg_of_pos zero_le one_pos, fun u hu_loc ↦ ?_⟩
  let M_s : ℝ≥0∞ := ⨆ (c : E) (ρ : ℝ) (_ : 0 < ρ) (_ : ball c ρ ⊆ Ω),
    (⨍⁻ z in ball c ρ, ‖u z - ⨍ y in ball c ρ, u y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s)
  change (⨍⁻ z in Ω, ‖u z - ⨍ y in Ω, u y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) ≤ (C_final : ℝ≥0∞) * M_s
  rcases eq_or_ne M_s ⊤ with hM_top | hM_fin
  · rw [hM_top, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (add_pos_of_nonneg_of_pos zero_le
      one_pos).ne')]
    exact le_top
  have hu_Ω_meas : AEStronglyMeasurable u (ν.restrict Ω) := hu_loc.aestronglyMeasurable
  have hu_B'_meas : ∀ i : W.S, AEStronglyMeasurable u (ν.restrict (B' i)) := fun i ↦
    hu_Ω_meas.mono_measure (Measure.restrict_mono (hB'_sub i) le_rfl)
  have hB'_osc : ∀ i : W.S, ⨍⁻ z in B' i, ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ ∂ν ≤ M_s := fun i ↦ by
    have hrpow := TauCeti.rpow_laverage_le_laverage_rpow (μ := ν.restrict (B' i))
      (u := fun z ↦ ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ) hs
    have hjens : (⨍⁻ z in B' i, ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ ∂ν) ≤
        (⨍⁻ z in B' i, ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) := by
      calc ⨍⁻ z in B' i, ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ ∂ν
        _ = ((⨍⁻ z in B' i, ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ ∂ν) ^ s) ^ (1 / s) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
        _ ≤ _ := ENNReal.rpow_le_rpow hrpow (by positivity)
    exact hjens.trans (le_iSup_of_le i.val (le_iSup_of_le ((7 / 2 : ℝ) * W.r i.val)
      (le_iSup_of_le (by linarith [W.r_pos i.val (W.subset i.property)])
        (le_iSup_of_le (hB'_sub i) le_rfl))))
  have hchain : ∀ i : W.S,
      ‖(⨍ z in B' i₀, u z ∂ν) - ⨍ z in B' i, u z ∂ν‖ₑ ≤
        ENNReal.ofReal (c₀ + c₂ * quasihyperbolicDist Ω z₀ i.val) * ((C_chain : ℝ≥0∞) * M_s) :=
    fun i ↦ whitney_chain_setAverage_sub_le hΩ_open hΩ_conn hΩ_compl hw hν_doub W hz₀ i₀ hi₀
      hu_B'_meas hB'_top hB'_osc i
  have hk_ball_shift : ∀ i : W.S, ∀ z ∈ B' i,
      quasihyperbolicDist Ω z₀ i.val ≤ quasihyperbolicDist Ω z z₀ + 1 := fun i z hz ↦ by
    have h10 : boundaryDist Ω i.val = 10 * W.r i.val := by
      rw [W.r_eq i.val, boundaryDist_def]; ring
    have hri := W.r_pos i.val (W.subset i.property)
    have hz_lt : dist i.val z < boundaryDist Ω i.val := by rw [mem_ball, dist_comm] at hz; linarith
    have hden : (13 / 2 : ℝ) * W.r i.val ≤ boundaryDist Ω i.val - dist i.val z := by
      rw [mem_ball, dist_comm] at hz; linarith
    have hk_iz : quasihyperbolicDist Ω i.val z ≤ 1 := by
      calc quasihyperbolicDist Ω i.val z ≤ dist i.val z / (boundaryDist Ω i.val - dist i.val z) :=
            quasihyperbolicDist_le_div_of_dist_lt_boundaryDist hΩ_open hΩ_compl
              (W.subset i.property) hz_lt
        _ ≤ ((7 / 2 : ℝ) * W.r i.val) / ((13 / 2 : ℝ) * W.r i.val) :=
            div_le_div₀ (by positivity) (by rw [mem_ball, dist_comm] at hz; exact hz.le)
              (by linarith) hden
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have htri := quasihyperbolicDist_triangle hΩ_open hΩ_conn hΩ_compl hz₀ (hB'_sub i hz)
      (W.subset i.property)
    rw [quasihyperbolicDist_comm Ω z₀ z, quasihyperbolicDist_comm Ω z i.val] at htri
    linarith
  have hpiece : ∀ i : W.S,
      ∫⁻ z in B' i, ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν ≤
        (2 : ℝ≥0∞) ^ s * (ν (B' i) * M_s ^ s +
          (2 : ℝ≥0∞) ^ s * ((C_chain : ℝ≥0∞) * M_s) ^ s *
            ((ENNReal.ofReal c₁) ^ s * ν (B' i) +
              (ENNReal.ofReal c₂) ^ s *
                ∫⁻ z in B' i, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂ν)) := fun i ↦ by
    have hri := W.r_pos i.val (W.subset i.property)
    have hfirst : ∫⁻ z in B' i, ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ ^ s ∂ν ≤ ν (B' i) * M_s ^ s := by
      have hosc : (⨍⁻ z in B' i, ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) ≤ M_s := by
        dsimp only [B']
        exact le_iSup_of_le i.val (le_iSup_of_le ((7 / 2 : ℝ) * W.r i.val)
          (le_iSup_of_le (by linarith) (le_iSup_of_le (hB'_sub i) le_rfl)))
      have h1 := ENNReal.rpow_le_rpow hosc hs0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one, setLAverage_eq] at h1
      have hpos : ν (B' i) ≠ 0 :=
        (hw.withDensity_ball_pos (measure_ball_pos μ i.val (by linarith))).ne'
      exact (ENNReal.div_le_iff_le_mul (.inl hpos) (.inl (hB'_top i))).mp h1 |>.trans_eq
        (mul_comm _ _)
    have hsecond : ∫⁻ z in B' i, ‖(⨍ y in B' i, u y ∂ν) - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν ≤
        (2 : ℝ≥0∞) ^ s * ((C_chain : ℝ≥0∞) * M_s) ^ s *
          ((ENNReal.ofReal c₁) ^ s * ν (B' i) +
            (ENNReal.ofReal c₂) ^ s *
              ∫⁻ z in B' i, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂ν) := by
      have hpt : ∀ z ∈ B' i, ‖(⨍ y in B' i, u y ∂ν) - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ≤
          (2 : ℝ≥0∞) ^ s * ((C_chain : ℝ≥0∞) * M_s) ^ s * ((ENNReal.ofReal c₁) ^ s +
            (ENNReal.ofReal c₂) ^ s * ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s) := by
        intro z hz
        have hch := hchain i; rw [eNorm_sub_rev] at hch
        have hc_le : c₀ + c₂ * quasihyperbolicDist Ω z₀ i.val ≤
            c₁ + c₂ * quasihyperbolicDist Ω z z₀ := by
          have hk_le := hk_ball_shift i z hz
          have heq : c₀ + c₂ * (quasihyperbolicDist Ω z z₀ + 1) =
              c₁ + c₂ * quasihyperbolicDist Ω z z₀ := by dsimp [c₀, c₁, c₂]; ring
          rw [← heq]; gcongr
        have hstep_a : ‖(⨍ y in B' i, u y ∂ν) - ⨍ y in B' i₀, u y ∂ν‖ₑ ≤
            (ENNReal.ofReal c₁ + ENNReal.ofReal c₂ * ENNReal.ofReal (quasihyperbolicDist Ω z z₀)) *
              ((C_chain : ℝ≥0∞) * M_s) := by
          refine hch.trans ?_; gcongr
          refine (ENNReal.ofReal_le_ofReal hc_le).trans ?_
          have hc₁_nn : 0 ≤ c₁ := add_nonneg zero_le_one (div_nonneg zero_le_two hl25_pos.le)
          have hc₂_nn : 0 ≤ c₂ := div_nonneg zero_le_one hl25_pos.le
          rw [ENNReal.ofReal_add hc₁_nn (mul_nonneg hc₂_nn (quasihyperbolicDist_nonneg _ _ _)),
            ENNReal.ofReal_mul hc₂_nn]
        calc ‖(⨍ y in B' i, u y ∂ν) - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s
          _ ≤ ((ENNReal.ofReal c₁ +
                  ENNReal.ofReal c₂ * ENNReal.ofReal (quasihyperbolicDist Ω z z₀)) *
                ((C_chain : ℝ≥0∞) * M_s)) ^ s := ENNReal.rpow_le_rpow hstep_a hs0.le
          _ = (ENNReal.ofReal c₁ +
                  ENNReal.ofReal c₂ * ENNReal.ofReal (quasihyperbolicDist Ω z z₀)) ^ s *
                ((C_chain : ℝ≥0∞) * M_s) ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs0.le
          _ ≤ ((2 : ℝ≥0∞) ^ s * ((ENNReal.ofReal c₁) ^ s +
                  (ENNReal.ofReal c₂ * ENNReal.ofReal (quasihyperbolicDist Ω z z₀)) ^ s)) *
                ((C_chain : ℝ≥0∞) * M_s) ^ s := by
              gcongr; exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hs0.le
          _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le]; ring
      have hctop : (2 : ℝ≥0∞) ^ s * ((C_chain : ℝ≥0∞) * M_s) ^ s ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg hs0.le (ENNReal.mul_ne_top ENNReal.coe_ne_top hM_fin))
      calc ∫⁻ z in B' i, ‖(⨍ y in B' i, u y ∂ν) - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν
        _ ≤ ∫⁻ z in B' i, (2 : ℝ≥0∞) ^ s * ((C_chain : ℝ≥0∞) * M_s) ^ s *
              ((ENNReal.ofReal c₁) ^ s +
                (ENNReal.ofReal c₂) ^ s * ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s) ∂ν :=
            setLIntegral_mono_ae' measurableSet_ball (.of_forall hpt)
        _ = _ := by
            rw [lintegral_const_mul' _ _ hctop, lintegral_add_left' aemeasurable_const,
              setLIntegral_const, lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top)]
    calc ∫⁻ z in B' i, ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν
      _ ≤ ∫⁻ z in B' i, (2 : ℝ≥0∞) ^ s * (‖u z - ⨍ y in B' i, u y ∂ν‖ₑ ^ s +
            ‖(⨍ y in B' i, u y ∂ν) - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s) ∂ν := by
          refine setLIntegral_mono_ae' measurableSet_ball (.of_forall fun z _ ↦ ?_)
          have htri : ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ≤
              ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ +
                ‖(⨍ y in B' i, u y ∂ν) - ⨍ y in B' i₀, u y ∂ν‖ₑ := by
            calc ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ
              _ = ‖(u z - ⨍ y in B' i, u y ∂ν) +
                    ((⨍ y in B' i, u y ∂ν) - ⨍ y in B' i₀, u y ∂ν)‖ₑ := by congr 1; ring
              _ ≤ _ := eNorm_add_le _ _
          exact (ENNReal.rpow_le_rpow htri hs0.le).trans
            (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hs0.le)
      _ = (2 : ℝ≥0∞) ^ s * (∫⁻ z in B' i, ‖u z - ⨍ y in B' i, u y ∂ν‖ₑ ^ s ∂ν +
            ∫⁻ z in B' i, ‖(⨍ y in B' i, u y ∂ν) - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top),
            lintegral_add_right _ measurable_const]
      _ ≤ _ := by gcongr
  have hoverlap : ∀ g : E → ℝ≥0∞, AEMeasurable g (ν.restrict Ω) →
      (∑' i : W.S, ∫⁻ z in B' i, g z ∂ν) ≤ (W.overlap : ℝ≥0∞) * ∫⁻ z in Ω, g z ∂ν := fun g hg ↦ by
    have : Countable W.S := W.countable.to_subtype
    have hstep1 : ∀ i : W.S, ∫⁻ z in B' i, g z ∂ν ≤
        ∫⁻ z in Ω, (ball i.val (4 * W.r i.val)).indicator g z ∂ν := fun i ↦ by
      have hsub_4 : B' i ⊆ ball i.val (4 * W.r i.val) :=
        ball_subset_ball (by linarith [W.r_pos i.val (W.subset i.property)])
      refine (lintegral_mono_set hsub_4).trans_eq ?_
      rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.mpr (W.four_ball_subset i)]
    calc ∑' i : W.S, ∫⁻ z in B' i, g z ∂ν
      _ ≤ ∑' i : W.S, ∫⁻ z in Ω, (ball i.val (4 * W.r i.val)).indicator g z ∂ν :=
          tsum_le_tsum hstep1
      _ = ∫⁻ z in Ω, ∑' i : W.S, (ball i.val (4 * W.r i.val)).indicator g z ∂ν :=
          (lintegral_tsum fun i ↦ hg.indicator measurableSet_ball).symm
      _ ≤ ∫⁻ z in Ω, (W.overlap : ℝ≥0∞) * g z ∂ν := by
          refine lintegral_mono fun z ↦ ?_
          have hfin := W.finite_four_ball z
          calc ∑' i : W.S, (ball i.val (4 * W.r i.val)).indicator g z
            _ = ∑ i ∈ hfin.toFinset, (ball i.val (4 * W.r i.val)).indicator g z :=
                tsum_eq_sum fun i hi ↦ by
                  rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hi
                  exact indicator_of_notMem hi g
            _ = ∑ _i ∈ hfin.toFinset, g z := Finset.sum_congr rfl fun i hi ↦ by
                rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hi
                exact indicator_of_mem hi g
            _ ≤ (W.overlap : ℝ≥0∞) * g z := by
                rw [Finset.sum_const, nsmul_eq_mul]
                gcongr
                exact_mod_cast (Set.ncard_eq_toFinset_card _ hfin ▸ W.ncard_four_ball_le z)
      _ = (W.overlap : ℝ≥0∞) * ∫⁻ z in Ω, g z ∂ν :=
          lintegral_const_mul' _ _ (ENNReal.natCast_ne_top W.overlap)
  have hB'_vol_sum : (∑' i : W.S, ν (B' i)) ≤ (W.overlap : ℝ≥0∞) * ν Ω := by
    simpa only [setLIntegral_one] using hoverlap (fun _ ↦ 1) aemeasurable_const
  have hB'_k_sum := hoverlap _ hk_meas
  have hcov_B' : Ω ⊆ ⋃ i : W.S, B' i := W.cover.trans fun z hz ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr
      ⟨i, ball_subset_ball (by linarith [W.r_pos i.val (W.subset i.property)]) hi⟩
  have : Countable W.S := W.countable.to_subtype
  have hΩ_diff_int : ∫⁻ z in Ω, ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν ≤ A_sum * ν Ω * M_s ^ s := by
    calc ∫⁻ z in Ω, ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν
      _ ≤ ∫⁻ z in ⋃ i : W.S, B' i, ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν :=
          lintegral_mono_set hcov_B'
      _ ≤ ∑' i : W.S, ∫⁻ z in B' i, ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν := lintegral_iUnion_le _ _
      _ ≤ ∑' i : W.S, (2 : ℝ≥0∞) ^ s * (ν (B' i) * M_s ^ s +
            (2 : ℝ≥0∞) ^ s * ((C_chain : ℝ≥0∞) * M_s) ^ s *
              ((ENNReal.ofReal c₁) ^ s * ν (B' i) +
                (ENNReal.ofReal c₂) ^ s *
                  ∫⁻ z in B' i, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂ν)) :=
          tsum_le_tsum hpiece
      _ = (2 : ℝ≥0∞) ^ s * ((∑' i : W.S, ν (B' i)) * M_s ^ s +
            (2 : ℝ≥0∞) ^ s * ((C_chain : ℝ≥0∞) * M_s) ^ s *
              ((ENNReal.ofReal c₁) ^ s * (∑' i : W.S, ν (B' i)) +
                (ENNReal.ofReal c₂) ^ s * ∑' i : W.S,
                  ∫⁻ z in B' i, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂ν)) := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
            CompleteLattice.summable.tsum_add CompleteLattice.summable]
      _ ≤ (2 : ℝ≥0∞) ^ s * (((W.overlap : ℝ≥0∞) * ν Ω) * M_s ^ s +
            (2 : ℝ≥0∞) ^ s * ((C_chain : ℝ≥0∞) * M_s) ^ s *
              ((ENNReal.ofReal c₁) ^ s * ((W.overlap : ℝ≥0∞) * ν Ω) +
                (ENNReal.ofReal c₂) ^ s * ((W.overlap : ℝ≥0∞) * I_k))) := by gcongr
      _ = A_sum * ν Ω * M_s ^ s := by
          have hIk : I_k = ν Ω * (I_k / ν Ω) :=
            (ENNReal.mul_div_cancel' (fun h ↦ absurd h hνΩ_pos.ne')
              (fun h ↦ absurd h hνΩ_top.ne)).symm
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
          conv_lhs => enter [2, 2, 2, 2, 2]; rw [hIk]
          dsimp [A_sum]; ring
  have havg_B' : (⨍⁻ z in Ω, ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) ≤
      A_sum ^ (1 / s) * M_s := by
    have hdiv : ⨍⁻ z in Ω, ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν ≤ A_sum * M_s ^ s := by
      rw [setLAverage_eq]; exact ENNReal.div_le_of_le_mul (hΩ_diff_int.trans_eq (by ring))
    calc (⨍⁻ z in Ω, ‖u z - ⨍ y in B' i₀, u y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s)
      _ ≤ (A_sum * M_s ^ s) ^ (1 / s) := ENNReal.rpow_le_rpow hdiv (by positivity)
      _ = A_sum ^ (1 / s) * M_s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
  refine ((rpow_setLAverage_sub_setAverage_le ν Ω hνΩ_top.ne hs u hu_Ω_meas
    (⨍ y in B' i₀, u y ∂ν)).trans (mul_le_mul_right havg_B' 2)).trans ?_
  rw [← mul_assoc]
  gcongr
  have hAsum_rpow : A_sum ^ (1 / s) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_sum_top.ne).ne
  rw [← ENNReal.coe_toNNReal hAsum_rpow]
  dsimp [C_final]; exact le_self_add

/-- **Characterization of weighted $L^s(\nu)$-averaging domains** (Staples 1989; Liu--Ding 1999;
Ding--Nolder 2003): for a bounded connected open proper domain $\Omega \subsetneq E$, $1 \le s$,
$w \in A_r(\mu)$ ($1 < r$), $\nu = w\,\mathrm{d}\mu$, and $z_0 \in \Omega$, $\Omega$ is an
$L^s(\nu)$-averaging domain iff $\int_\Omega k_\Omega(z, z_0)^s\,\mathrm{d}\nu(z) < \infty$. -/
theorem isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {s r : ℝ} {w : E → ℝ≥0∞} {z₀ : E} (hs : 1 ≤ s) (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_compl : Ωᶜ.Nonempty)
    (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w) (hz₀ : z₀ ∈ Ω) :
    IsLsAveraging (μ.withDensity w) Ω s ↔
      ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂(μ.withDensity w) < ⊤ :=
  ⟨lintegral_quasihyperbolicDist_rpow_lt_top_of_isLsAveraging hs hΩ_open hΩ_conn hΩ_bdd hΩ_compl
      hr hw hz₀,
    isLsAveraging_of_lintegral_quasihyperbolicDist_rpow_lt_top hs hΩ_open hΩ_conn hΩ_bdd hΩ_compl
      hr hw hz₀⟩

/-- **Characterization of unweighted $L^s(\mu)$-averaging domains** (Staples 1989): specializing to
$w \equiv 1$, a bounded connected open proper domain $\Omega \subsetneq E$ is $L^s(\mu)$-averaging
($1 \le s$) if and only if $\int_\Omega k_\Omega(z, z_0)^s\,\mathrm{d}\mu(z) < \infty$. -/
theorem isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top_haar (μ : Measure E)
    [μ.IsAddHaarMeasure] {Ω : Set E} {s : ℝ} {z₀ : E} (hs : 1 ≤ s) (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_compl : Ωᶜ.Nonempty)
    (hz₀ : z₀ ∈ Ω) :
    IsLsAveraging μ Ω s ↔ ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂μ < ⊤ := by
  have hw := isMuckenhouptWeight_const μ one_lt_two one_pos ENNReal.one_lt_top
  have h1 : (fun _ : E ↦ (1 : ℝ≥0∞)) = 1 := rfl
  simpa only [h1, withDensity_one] using isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top
    hs hΩ_open hΩ_conn hΩ_bdd hΩ_compl one_lt_two hw hz₀

end Sufficiency

end MeasureTheory
