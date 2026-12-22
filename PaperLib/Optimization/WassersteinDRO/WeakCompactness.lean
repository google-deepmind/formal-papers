/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Weak Compactness, Tightness, and Convexity of Wasserstein Ambiguity Balls

Reusable topological and convex-analytic foundations for Wasserstein distributionally robust
optimization (following Pichler and Xu, 2018), built directly on
`ChanceConstrained.wassersteinAmbiguityBall`, `TauCeti.wassersteinEDist`,
`MeasureTheory.ProbabilityMeasure`, and Mathlib's Portmanteau and Prokhorov theorems:

1. **Convexity of 1-Wasserstein ambiguity balls**: two-point and finite convex combinations of
   measures in `ChanceConstrained.wassersteinAmbiguityBall 1 S μ₀ δ` (and its empirical
   specialization) remain inside the ball.
2. **Dirac-mixture feasibility for positive radius**: for any reference probability law `μ₀` with
   finite first moment supported on `S`, any `x₀ ∈ S`, and any `δ > 0`, a strictly positive convex
   mixture `(1 - θ) • μ₀ + θ • δ_{x₀}` lies in the 1-Wasserstein ball of radius `δ` around `μ₀`,
   with specialization to empirical centers.
3. **Uniform metric-ball tail bounds and tightness**: for every `0 < p < ∞`, coupling-level
   triangle and Markov inequalities yield a uniform bound on `P (Metric.closedBall x₀ (2 * R))ᶜ`
   across `ChanceConstrained.wassersteinAmbiguityBall p S μ₀ δ`; on a proper metric space this
   yields `MeasureTheory.IsTightMeasureSet` for every nonzero exponent `p` (including `p = ∞`).
4. **Weak closedness and weak compactness (Pichler–Xu 2018)**: on a Polish Borel pseudometric
   space, `Optimization.wassersteinAmbiguityBallProb p S μ₀ δ` is weakly closed whenever `S` is
   closed; on a proper Borel metric space it is weakly compact for every `p ≠ 0`, with
   specialization to empirical centers.
5. **Non-degenerate and sharpness witnesses**: a concrete compact empirical 1-Wasserstein ball on
   `ℝ` containing a shifted Dirac measure distinct from the empirical center, and a sharpness
   witness showing that omitting closedness of `S` (`S = Set.Ioo (0 : ℝ) 1`) destroys both weak
   closedness and weak compactness.

## Main declarations

- `Optimization.mem_wassersteinAmbiguityBall_one_convexComb`,
  `Optimization.mem_empiricalWassersteinBall_one_convexComb`,
  `Optimization.finset_convexComb_mem_wassersteinAmbiguityBall_one`.
- `Optimization.diracMixture_mem_wassersteinAmbiguityBall_one`,
  `Optimization.exists_diracMixture_mem_empiricalWassersteinBall`.
- `Optimization.wassersteinAmbiguityBall_compl_closedBall_le`,
  `Optimization.isTightMeasureSet_wassersteinAmbiguityBall`.
- `Optimization.wassersteinAmbiguityBallProb`,
  `Optimization.wassersteinAmbiguityBallProb_def`,
  `Optimization.mem_wassersteinAmbiguityBallProb_iff`,
  `Optimization.empiricalWassersteinBallProb`,
  `Optimization.empiricalWassersteinBallProb_def`,
  `Optimization.mem_empiricalWassersteinBallProb_iff`,
  `Optimization.isClosed_wassersteinAmbiguityBallProb`,
  `Optimization.isCompact_wassersteinAmbiguityBallProb`,
  `Optimization.isCompact_empiricalWassersteinBallProb`.
- `Optimization.empiricalWassersteinBallProb_fin2_witness`,
  `Optimization.not_isClosed_wassersteinAmbiguityBallProb_Ioo_witness`.

## References

* Yining Gu, Yanjun Wang, *Distributionally Robust Joint Chance-Constrained Programming with
  Wasserstein Metric*, arXiv:2103.04790 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Optimization

/-! ### 1. Convexity of 1-Wasserstein ambiguity balls -/

section Convexity

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E]

/-- Any two-point convex combination of measures in a 1-Wasserstein ambiguity ball remains in the
same 1-Wasserstein ambiguity ball. -/
theorem mem_wassersteinAmbiguityBall_one_convexComb {S : Set E} {μ₀ P₁ P₂ : Measure E} {δ θ : ℝ}
    (hP₁ : P₁ ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S μ₀ δ)
    (hP₂ : P₂ ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S μ₀ δ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ENNReal.ofReal (1 - θ) • P₁ + ENNReal.ofReal θ • P₂ ∈
      ChanceConstrained.wassersteinAmbiguityBall 1 S μ₀ δ := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hab : ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ = 1 := by
    rw [← ENNReal.ofReal_add h1θ hθ₀, sub_add_cancel, ENNReal.ofReal_one]
  have hprob₁ : IsProbabilityMeasure P₁ := hP₁.1
  have hprob₂ : IsProbabilityMeasure P₂ := hP₂.1
  have hQ_prob : IsProbabilityMeasure (ENNReal.ofReal (1 - θ) • P₁ + ENNReal.ofReal θ • P₂) :=
    ⟨by simp [hab]⟩
  have hQ_supp : (ENNReal.ofReal (1 - θ) • P₁ + ENNReal.ofReal θ • P₂) Sᶜ = 0 := by
    simp [hP₁.2.1, hP₂.2.1]
  refine ⟨hQ_prob, hQ_supp, ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  have hmix := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := (1 : ℝ≥0∞))
    measurable_edist hab μ₀ P₁ P₂
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hmix
  refine hmix.trans ?_
  calc ENNReal.ofReal (1 - θ) * TauCeti.wassersteinEDist 1 μ₀ P₁ +
        ENNReal.ofReal θ * TauCeti.wassersteinEDist 1 μ₀ P₂
      ≤ ENNReal.ofReal (1 - θ) * ENNReal.ofReal δ + ENNReal.ofReal θ * ENNReal.ofReal δ := by
        gcongr
        · rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hP₁.2.2
        · rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hP₂.2.2
    _ = ENNReal.ofReal δ := by rw [← add_mul, hab, one_mul]

/-- Any two-point convex combination of measures in an empirical 1-Wasserstein ambiguity ball
remains in the same empirical 1-Wasserstein ambiguity ball. -/
theorem mem_empiricalWassersteinBall_one_convexComb {N : ℕ} {S : Set E} {ζ : Fin N → E}
    {P₁ P₂ : Measure E} {δ θ : ℝ}
    (hP₁ : P₁ ∈ ChanceConstrained.empiricalWassersteinBall 1 S ζ δ)
    (hP₂ : P₂ ∈ ChanceConstrained.empiricalWassersteinBall 1 S ζ δ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ENNReal.ofReal (1 - θ) • P₁ + ENNReal.ofReal θ • P₂ ∈
      ChanceConstrained.empiricalWassersteinBall 1 S ζ δ :=
  mem_wassersteinAmbiguityBall_one_convexComb hP₁ hP₂ hθ₀ hθ₁

/-- Any finite convex combination of measures in a 1-Wasserstein ambiguity ball remains in the same
1-Wasserstein ambiguity ball. -/
theorem finset_convexComb_mem_wassersteinAmbiguityBall_one {k : ℕ} {S : Set E} {μ₀ : Measure E}
    {δ : ℝ} {w : Fin k → ℝ} {P : Fin k → Measure E}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    (hP : ∀ j, P j ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S μ₀ δ) :
    (∑ j : Fin k, ENNReal.ofReal (w j) • P j) ∈
      ChanceConstrained.wassersteinAmbiguityBall 1 S μ₀ δ := by
  have hsum_enn : ∑ j : Fin k, ENNReal.ofReal (w j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw_nonneg j), hw_sum, ENNReal.ofReal_one]
  have hQ_prob : IsProbabilityMeasure (∑ j : Fin k, ENNReal.ofReal (w j) • P j) := ⟨by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin k, ENNReal.ofReal (w j) * P j univ = ENNReal.ofReal (w j) := fun j ↦ by
      have := (hP j).1; simp
    simp_rw [hterm]
    exact hsum_enn⟩
  have hQ_supp : (∑ j : Fin k, ENNReal.ofReal (w j) • P j) Sᶜ = 0 := by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [(hP j).2.1, mul_zero]
  refine ⟨hQ_prob, hQ_supp, ?_⟩
  have hμ₀_sum : μ₀ = ∑ j : Fin k, ENNReal.ofReal (w j) • μ₀ := by
    rw [← Finset.sum_smul, hsum_enn, one_smul]
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  conv_lhs => rw [hμ₀_sum]
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (p := (1 : ℝ≥0∞))
    measurable_edist one_ne_zero ENNReal.one_ne_top (Finset.univ : Finset (Fin k))
    (a := fun j ↦ ENNReal.ofReal (w j)) (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ μ₀) P
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hmix
  refine hmix.trans ?_
  calc ∑ j : Fin k, ENNReal.ofReal (w j) * TauCeti.wassersteinEDist 1 μ₀ (P j)
      ≤ ∑ j : Fin k, ENNReal.ofReal (w j) * ENNReal.ofReal δ := by
        gcongr with j
        rw [TauCeti.wassersteinEDist_comm measurable_edist]
        exact (hP j).2.2
    _ = ENNReal.ofReal δ := by rw [← Finset.sum_mul, hsum_enn, one_mul]

end Convexity

/-! ### 2. Dirac-mixture feasibility for positive radius -/

section DiracMixture

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] [MeasurableSingletonClass E]

/-- Given a probability measure `μ₀` supported on `S` with finite first moment, a point `x₀ ∈ S`,
and a strictly positive radius `δ > 0`, there exists `θ ∈ (0, 1]` such that the mixture
`(1 - θ) • μ₀ + θ • δ_{x₀}` lies in `ChanceConstrained.wassersteinAmbiguityBall 1 S μ₀ δ`. -/
theorem diracMixture_mem_wassersteinAmbiguityBall_one {S : Set E} {μ₀ : Measure E}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Sᶜ = 0) (hmom : TauCeti.HasFiniteMoment 1 μ₀)
    {x₀ : E} (hx₀ : x₀ ∈ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ENNReal.ofReal (1 - θ) • μ₀ + ENNReal.ofReal θ • Measure.dirac x₀ ∈
        ChanceConstrained.wassersteinAmbiguityBall 1 S μ₀ δ := by
  have hmemLp : MemLp (fun y ↦ edist x₀ y) 1 μ₀ :=
    hmom.memLp measurable_edist_right.aestronglyMeasurable
  have hM_ne_top : TauCeti.wassersteinEDist 1 (Measure.dirac x₀) μ₀ ≠ ⊤ :=
    (TauCeti.memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ μ₀).mp hmemLp
  set M : ℝ≥0∞ := TauCeti.wassersteinEDist 1 (Measure.dirac x₀) μ₀
  set m : ℝ := M.toReal
  have hm_nonneg : 0 ≤ m := ENNReal.toReal_nonneg
  set θ : ℝ := min 1 (δ / (m + 1))
  have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos hδ (by linarith))
  have hθ_le : θ ≤ 1 := min_le_left _ _
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le
  have hab : ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ = 1 := by
    rw [← ENNReal.ofReal_add h1θ hθ_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  refine ⟨θ, hθ_pos, hθ_le, ?_⟩
  have hQ_prob :
      IsProbabilityMeasure (ENNReal.ofReal (1 - θ) • μ₀ + ENNReal.ofReal θ • Measure.dirac x₀) :=
    ⟨by simp [hab]⟩
  have hdirac_supp : Measure.dirac x₀ Sᶜ = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₀)]
  have hQ_supp : (ENNReal.ofReal (1 - θ) • μ₀ + ENNReal.ofReal θ • Measure.dirac x₀) Sᶜ = 0 := by
    simp [hμ₀, hdirac_supp]
  refine ⟨hQ_prob, hQ_supp, ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  have hmix := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := (1 : ℝ≥0∞))
    measurable_edist hab μ₀ μ₀ (Measure.dirac x₀)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one,
    TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist, mul_zero, zero_add] at hmix
  refine hmix.trans ?_
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  change ENNReal.ofReal θ * M ≤ ENNReal.ofReal δ
  rw [← ENNReal.ofReal_toReal hM_ne_top, ← ENNReal.ofReal_mul hθ_pos.le]
  apply ENNReal.ofReal_le_ofReal
  have hm1_pos : 0 < m + 1 := by linarith
  calc θ * m ≤ θ * (m + 1) := by nlinarith
    _ ≤ (δ / (m + 1)) * (m + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hm1_pos.le
    _ = δ := div_mul_cancel₀ δ hm1_pos.ne'

/-- For a nonempty sample `ζ : Fin N → E` contained in `S`, any point `x₀ ∈ S`, and any radius
`δ > 0`, there exists `θ ∈ Set.Ioc (0 : ℝ) 1` such that the Dirac mixture
`(1 - θ) • μ̂_ζ + θ • δ_{x₀}` lies in `ChanceConstrained.empiricalWassersteinBall 1 S ζ δ`. -/
theorem exists_diracMixture_mem_empiricalWassersteinBall {N : ℕ} [NeZero N] {S : Set E}
    {ζ : Fin N → E} (hζ : ∀ i, ζ i ∈ S) {x₀ : E} (hx₀ : x₀ ∈ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (1 - θ) • (TauCeti.Probability.empiricalFiniteMeasure ζ : Measure E) +
        ENNReal.ofReal θ • Measure.dirac x₀ ∈
        ChanceConstrained.empiricalWassersteinBall 1 S ζ δ := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  have hsupp : (TauCeti.Probability.empiricalFiniteMeasure ζ : Measure E) Sᶜ = 0 :=
    (ChanceConstrained.empiricalMeasure_mem_empiricalWassersteinBall 1 S ζ δ hN_pos hζ).2.1
  have hmom : TauCeti.HasFiniteMoment 1
      (TauCeti.Probability.empiricalFiniteMeasure ζ : Measure E) := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top x₀]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one]
    rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure measurable_edist_right]
    refine ENNReal.mul_ne_top ?_ (ENNReal.sum_ne_top.mpr fun i _ ↦ edist_ne_top x₀ (ζ i))
    simp [Fintype.card_fin, NeZero.ne N]
  obtain ⟨θ, hθ₀, hθ₁, hmem⟩ :=
    diracMixture_mem_wassersteinAmbiguityBall_one hsupp hmom hx₀ hδ
  exact ⟨θ, ⟨hθ₀, hθ₁⟩, hmem⟩

end DiracMixture

/-! ### 3. Uniform metric-ball tail bounds and tightness -/

section TailAndTightness

/-- For any coupling `γ` of `P` and `μ₀`, the tail probability `P (Metric.closedBall x₀ (2 * R))ᶜ`
is bounded by `(∫⁻ z, edist z.1 z.2 ^ p.toReal ∂γ) / ENNReal.ofReal R ^ p.toReal` plus
`μ₀ (Metric.closedBall x₀ R)ᶜ`. -/
private lemma compl_closedBall_le_of_isCoupling {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {μ₀ P : Measure E} {γ : Measure (E × E)}
    (hγ : TauCeti.IsCoupling γ P μ₀) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    P (Metric.closedBall x₀ (2 * R))ᶜ ≤
      (∫⁻ z, edist z.1 z.2 ^ p.toReal ∂γ) / ENNReal.ofReal R ^ p.toReal +
        μ₀ (Metric.closedBall x₀ R)ᶜ := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hR_pos : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR
  have hRp_ne_zero : ENNReal.ofReal R ^ p.toReal ≠ 0 := by
    exact (ENNReal.rpow_pos hR_pos ENNReal.ofReal_ne_top).ne'
  have hRp_ne_top : ENNReal.ofReal R ^ p.toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top
  have hm2 : MeasurableSet (Metric.closedBall x₀ (2 * R))ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hm1 : MeasurableSet (Metric.closedBall x₀ R)ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hsub : Prod.fst ⁻¹' (Metric.closedBall x₀ (2 * R))ᶜ ⊆
      {z : E × E | ENNReal.ofReal R ^ p.toReal ≤ edist z.1 z.2 ^ p.toReal} ∪
        Prod.snd ⁻¹' (Metric.closedBall x₀ R)ᶜ := by
    intro z hz
    simp only [mem_preimage, mem_compl_iff, Metric.mem_closedBall, not_le] at hz
    by_cases hy : dist z.2 x₀ ≤ R
    · left
      have hdist : R ≤ dist z.1 z.2 := by linarith [dist_triangle z.1 z.2 x₀]
      have hedist : ENNReal.ofReal R ≤ edist z.1 z.2 := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hdist
      exact ENNReal.rpow_le_rpow hedist hr_pos.le
    · right
      simpa only [mem_preimage, mem_compl_iff, Metric.mem_closedBall] using hy
  have hfst : P (Metric.closedBall x₀ (2 * R))ᶜ =
      γ (Prod.fst ⁻¹' (Metric.closedBall x₀ (2 * R))ᶜ) := by
    rw [← hγ.fst_eq, Measure.fst_apply hm2]
  have hsnd : μ₀ (Metric.closedBall x₀ R)ᶜ =
      γ (Prod.snd ⁻¹' (Metric.closedBall x₀ R)ᶜ) := by
    rw [← hγ.snd_eq, Measure.snd_apply hm1]
  have hmarkov : γ {z : E × E | ENNReal.ofReal R ^ p.toReal ≤ edist z.1 z.2 ^ p.toReal} ≤
      (∫⁻ z, edist z.1 z.2 ^ p.toReal ∂γ) / ENNReal.ofReal R ^ p.toReal := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hRp_ne_zero) (Or.inl hRp_ne_top), mul_comm]
    exact mul_meas_ge_le_lintegral₀ (measurable_edist.pow_const p.toReal).aemeasurable _
  rw [hfst, hsnd]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hmarkov le_rfl))

/-- **Uniform metric-ball tail bound** for `p`-Wasserstein ambiguity balls (`0 < p < ∞`): every
measure `P` in `ChanceConstrained.wassersteinAmbiguityBall p S μ₀ δ` satisfies
`P (Metric.closedBall x₀ (2 * R))ᶜ ≤ (ENNReal.ofReal δ / ENNReal.ofReal R) ^ p.toReal +`
`μ₀ (Metric.closedBall x₀ R)ᶜ` for every basepoint `x₀` and every `R > 0`. -/
theorem wassersteinAmbiguityBall_compl_closedBall_le {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {S : Set E} {μ₀ P : Measure E} {δ : ℝ}
    (hP : P ∈ ChanceConstrained.wassersteinAmbiguityBall p S μ₀ δ) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    P (Metric.closedBall x₀ (2 * R))ᶜ ≤
      (ENNReal.ofReal δ / ENNReal.ofReal R) ^ p.toReal + μ₀ (Metric.closedBall x₀ R)ᶜ := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hR_pos : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR
  have hRp_pos : 0 < ENNReal.ofReal R ^ p.toReal :=
    ENNReal.rpow_pos hR_pos ENNReal.ofReal_ne_top
  have hRp_ne_top : ENNReal.ofReal R ^ p.toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top
  have hcost_le :
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) P μ₀ ≤
        ENNReal.ofReal δ ^ p.toReal := by
    rw [← TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp P μ₀]
    exact ENNReal.rpow_le_rpow hP.2.2 hr_pos.le
  have hcost_ne_top :
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) P μ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top) hcost_le
  have hbound : P (Metric.closedBall x₀ (2 * R))ᶜ ≤
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) P μ₀ /
          ENNReal.ofReal R ^ p.toReal +
        μ₀ (Metric.closedBall x₀ R)ᶜ := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεR_pos : 0 < (ε : ℝ≥0∞) * ENNReal.ofReal R ^ p.toReal :=
      ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne' hRp_pos.ne'
    have hlt : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) P μ₀ <
        TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) P μ₀ +
          (ε : ℝ≥0∞) * ENNReal.ofReal R ^ p.toReal :=
      ENNReal.lt_add_right hcost_ne_top hεR_pos.ne'
    obtain ⟨γ, hγ, hγ_lt⟩ := TauCeti.transportCost_lt_iff.mp hlt
    calc P (Metric.closedBall x₀ (2 * R))ᶜ
        ≤ (∫⁻ z, edist z.1 z.2 ^ p.toReal ∂γ) / ENNReal.ofReal R ^ p.toReal +
            μ₀ (Metric.closedBall x₀ R)ᶜ :=
          compl_closedBall_le_of_isCoupling hp0 hp hγ x₀ hR
      _ ≤ (TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) P μ₀ +
            (ε : ℝ≥0∞) * ENNReal.ofReal R ^ p.toReal) / ENNReal.ofReal R ^ p.toReal +
            μ₀ (Metric.closedBall x₀ R)ᶜ := by gcongr
      _ = TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) P μ₀ /
            ENNReal.ofReal R ^ p.toReal + μ₀ (Metric.closedBall x₀ R)ᶜ + ε := by
          rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hRp_pos.ne' hRp_ne_top]
          abel
  refine hbound.trans ?_
  rw [ENNReal.div_rpow_of_nonneg _ _ hr_pos.le]
  gcongr

private lemma isTightMeasureSet_wassersteinAmbiguityBall_finite {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [ProperSpace E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (S : Set E) (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    (δ : ℝ) :
    MeasureTheory.IsTightMeasureSet (ChanceConstrained.wassersteinAmbiguityBall p S μ₀ δ) := by
  rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨x₀⟩ : Nonempty E := μ₀.toProbabilityMeasure.nonempty
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hhalf_pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hμ₀_tendsto :
      Tendsto (fun n : ℕ ↦ μ₀ (Metric.closedBall x₀ (n : ℝ))ᶜ) atTop (𝓝 0) := by
    have hInter : (⋂ n : ℕ, (Metric.closedBall x₀ (n : ℝ))ᶜ) = ∅ := by
      ext y
      simp only [mem_iInter, mem_compl_iff, Metric.mem_closedBall, mem_empty_iff_false, iff_false,
        not_forall, not_not]
      exact exists_nat_ge (dist y x₀)
    have hanti : Antitone (fun n : ℕ ↦ (Metric.closedBall x₀ (n : ℝ))ᶜ) := fun m n hmn ↦
      Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
    simpa [hInter, Function.comp_def] using MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (Metric.isClosed_closedBall.measurableSet.compl).nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ₀ _⟩
  have hdiv_tendsto :
      Tendsto (fun n : ℕ ↦ (ENNReal.ofReal δ / ENNReal.ofReal (n : ℝ)) ^ p.toReal) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop
    have hq : Tendsto (fun n : ℕ ↦ ENNReal.ofReal δ / ENNReal.ofReal (n : ℝ)) atTop (𝓝 0) := by
      simpa [ENNReal.div_top] using
        ENNReal.Tendsto.const_div hnat (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal δ)
    have hpow := (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp hq
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hr_pos] using hpow
  have hev1 : ∀ᶠ n : ℕ in atTop, μ₀ (Metric.closedBall x₀ (n : ℝ))ᶜ < ε / 2 :=
    hμ₀_tendsto.eventually (Iio_mem_nhds hhalf_pos)
  have hev2 : ∀ᶠ n : ℕ in atTop,
      (ENNReal.ofReal δ / ENNReal.ofReal (n : ℝ)) ^ p.toReal < ε / 2 :=
    hdiv_tendsto.eventually (Iio_mem_nhds hhalf_pos)
  have hev3 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ := ((hev1.and hev2).and hev3).exists
  refine ⟨Metric.closedBall x₀ (2 * (N : ℝ)), isCompact_closedBall x₀ (2 * (N : ℝ)), fun P hP ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN3)
  calc P (Metric.closedBall x₀ (2 * (N : ℝ)))ᶜ
      ≤ (ENNReal.ofReal δ / ENNReal.ofReal (N : ℝ)) ^ p.toReal +
          μ₀ (Metric.closedBall x₀ (N : ℝ))ᶜ :=
        wassersteinAmbiguityBall_compl_closedBall_le hp0 hp hP x₀ hN_pos
    _ ≤ ε / 2 + ε / 2 := add_le_add hN2.le hN1.le
    _ = ε := ENNReal.add_halves ε

/-- **Tightness of `p`-Wasserstein ambiguity balls** on a proper pseudometric space for every
nonzero exponent `p` (including `p = ∞`) and any reference probability measure `μ₀`. -/
theorem isTightMeasureSet_wassersteinAmbiguityBall {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [ProperSpace E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (S : Set E) (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (δ : ℝ) :
    MeasureTheory.IsTightMeasureSet (ChanceConstrained.wassersteinAmbiguityBall p S μ₀ δ) := by
  by_cases hp : p = ⊤
  · subst hp
    refine (isTightMeasureSet_wassersteinAmbiguityBall_finite one_ne_zero ENNReal.one_ne_top
      S μ₀ δ).subset fun P hP ↦ ?_
    have : IsProbabilityMeasure P := hP.1
    exact ⟨hP.1, hP.2.1, (TauCeti.wassersteinEDist_mono_exponent le_top P μ₀).trans hP.2.2⟩
  · exact isTightMeasureSet_wassersteinAmbiguityBall_finite hp0 hp S μ₀ δ

end TailAndTightness

/-! ### 4. Weak compactness of `p`-Wasserstein ambiguity balls -/

section WeakCompactness

/-- The `p`-Wasserstein ambiguity ball of radius `δ` centered at `μ₀` and supported on `S`,
regarded as a subset of `MeasureTheory.ProbabilityMeasure E`. -/
def wassersteinAmbiguityBallProb {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (p : ℝ≥0∞) (S : Set E) (μ₀ : Measure E) (δ : ℝ) : Set (ProbabilityMeasure E) :=
  {P : ProbabilityMeasure E |
    (P : Measure E) ∈ ChanceConstrained.wassersteinAmbiguityBall p S μ₀ δ}

/-- Definitional unfolding of `Optimization.wassersteinAmbiguityBallProb`. -/
theorem wassersteinAmbiguityBallProb_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (p : ℝ≥0∞) (S : Set E) (μ₀ : Measure E) (δ : ℝ) :
    wassersteinAmbiguityBallProb p S μ₀ δ =
      {P : ProbabilityMeasure E |
        (P : Measure E) ∈ ChanceConstrained.wassersteinAmbiguityBall p S μ₀ δ} := by
  rfl

/-- Membership characterization for `Optimization.wassersteinAmbiguityBallProb`. -/
@[simp, grind =]
theorem mem_wassersteinAmbiguityBallProb_iff {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {p : ℝ≥0∞} {S : Set E} {μ₀ : Measure E} {δ : ℝ}
    {P : ProbabilityMeasure E} :
    P ∈ wassersteinAmbiguityBallProb p S μ₀ δ ↔
      (P : Measure E) Sᶜ = 0 ∧
        TauCeti.wassersteinEDist p (P : Measure E) μ₀ ≤ ENNReal.ofReal δ := by
  rw [wassersteinAmbiguityBallProb_def, mem_ofPred_eq,
    ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨P.prop, h⟩⟩

/-- The empirical `p`-Wasserstein ambiguity ball of radius `δ` centered at the empirical measure
of `ζ : Fin N → E` and supported on `S`, regarded as a subset of
`MeasureTheory.ProbabilityMeasure E`. -/
def empiricalWassersteinBallProb {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {N : ℕ}
    (p : ℝ≥0∞) (S : Set E) (ζ : Fin N → E) (δ : ℝ) : Set (ProbabilityMeasure E) :=
  {P : ProbabilityMeasure E |
    (P : Measure E) ∈ ChanceConstrained.empiricalWassersteinBall p S ζ δ}

/-- Definitional unfolding of `Optimization.empiricalWassersteinBallProb`. -/
theorem empiricalWassersteinBallProb_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {N : ℕ} (p : ℝ≥0∞) (S : Set E) (ζ : Fin N → E) (δ : ℝ) :
    empiricalWassersteinBallProb p S ζ δ =
      {P : ProbabilityMeasure E |
        (P : Measure E) ∈ ChanceConstrained.empiricalWassersteinBall p S ζ δ} := by
  rfl

/-- Membership characterization for `Optimization.empiricalWassersteinBallProb`. -/
@[simp, grind =]
theorem mem_empiricalWassersteinBallProb_iff {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {N : ℕ} {p : ℝ≥0∞} {S : Set E} {ζ : Fin N → E} {δ : ℝ}
    {P : ProbabilityMeasure E} :
    P ∈ empiricalWassersteinBallProb p S ζ δ ↔
      (P : Measure E) Sᶜ = 0 ∧
        TauCeti.wassersteinEDist p (P : Measure E)
          (TauCeti.Probability.empiricalFiniteMeasure ζ : Measure E) ≤ ENNReal.ofReal δ := by
  rw [empiricalWassersteinBallProb_def, mem_ofPred_eq,
    ChanceConstrained.mem_empiricalWassersteinBall_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨P.prop, h⟩⟩

private lemma isClosed_support_zero {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {S : Set E} (hS : IsClosed S) :
    IsClosed {P : ProbabilityMeasure E | (P : Measure E) Sᶜ = 0} := by
  let A : Set (ProbabilityMeasure E) := {P : ProbabilityMeasure E | (P : Measure E) Sᶜ = 0}
  change IsClosed A
  rw [← closure_subset_iff_isClosed]
  intro P hP
  have : (𝓝[A] P).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hP
  have htend : Tendsto (id : ProbabilityMeasure E → ProbabilityMeasure E) (𝓝[A] P) (𝓝 P) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend hS.isOpen_compl
  have hev : ∀ᶠ (Q : ProbabilityMeasure E) in 𝓝[A] P, (Q : Measure E) Sᶜ = 0 :=
    self_mem_nhdsWithin
  have hlim0 : liminf (fun Q : ProbabilityMeasure E ↦ (Q : Measure E) Sᶜ) (𝓝[A] P) = 0 := by
    rw [liminf_congr hev, liminf_const]
  exact nonpos_iff_eq_zero.mp (hlim.trans_eq hlim0)

/-- **Weak closedness of `p`-Wasserstein ambiguity balls**: on a Polish Borel pseudometric space,
whenever `S` is closed and `μ₀` is a probability measure, `wassersteinAmbiguityBallProb p S μ₀ δ`
is closed in the topology of weak convergence for every exponent `p : ℝ≥0∞`. -/
theorem isClosed_wassersteinAmbiguityBallProb {E : Type*} [PseudoMetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (p : ℝ≥0∞) {S : Set E} (hS : IsClosed S)
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (δ : ℝ) :
    IsClosed (wassersteinAmbiguityBallProb p S μ₀ δ) := by
  have heq : wassersteinAmbiguityBallProb p S μ₀ δ =
      {P : ProbabilityMeasure E | (P : Measure E) Sᶜ = 0} ∩
        ((fun P : ProbabilityMeasure E ↦ TauCeti.wassersteinEDist p (P : Measure E) μ₀) ⁻¹'
          Set.Iic (ENNReal.ofReal δ)) := by
    ext P
    simp
  rw [heq]
  refine (isClosed_support_zero hS).inter ?_
  have hlsc : LowerSemicontinuous
      (fun P : ProbabilityMeasure E ↦ TauCeti.wassersteinEDist p (P : Measure E) μ₀) := by
    have hcomp := (TauCeti.lowerSemicontinuous_wassersteinEDist (X := E) p).comp
      (continuous_id.prodMk (continuous_const (y := μ₀.toProbabilityMeasure)))
    simpa [Function.comp_def, Measure.coe_toProbabilityMeasure] using hcomp
  exact lowerSemicontinuous_iff_isClosed_preimage.mp hlsc (ENNReal.ofReal δ)

/-- **Weak compactness of `p`-Wasserstein ambiguity balls**: on a proper Borel metric space, for
any closed support set `S`, any nonzero exponent `p : ℝ≥0∞` (including `p = ∞`), any reference
probability measure `μ₀`, and any radius `δ : ℝ`, the ambiguity ball
`wassersteinAmbiguityBallProb p S μ₀ δ` is compact in the weak topology on
`MeasureTheory.ProbabilityMeasure E`. -/
theorem isCompact_wassersteinAmbiguityBallProb {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [ProperSpace E] {p : ℝ≥0∞} (hp0 : p ≠ 0) {S : Set E} (hS : IsClosed S)
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (δ : ℝ) :
    IsCompact (wassersteinAmbiguityBallProb p S μ₀ δ) := by
  have hclosed : IsClosed (wassersteinAmbiguityBallProb p S μ₀ δ) :=
    isClosed_wassersteinAmbiguityBallProb p hS μ₀ δ
  have htight : MeasureTheory.IsTightMeasureSet
      {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ wassersteinAmbiguityBallProb p S μ₀ δ} :=
    (isTightMeasureSet_wassersteinAmbiguityBall hp0 S μ₀ δ).subset (by
      rintro _ ⟨P, hP, rfl⟩
      exact ⟨P.prop, (mem_wassersteinAmbiguityBallProb_iff.mp hP).1,
        (mem_wassersteinAmbiguityBallProb_iff.mp hP).2⟩)
  simpa [hclosed.closure_eq] using isCompact_closure_of_isTightMeasureSet htight

/-- **Weak compactness of empirical `p`-Wasserstein ambiguity balls**: on a proper Borel metric
space, for a nonempty sample `ζ : Fin N → E`, any closed support set `S`, any nonzero exponent
`p : ℝ≥0∞`, and any radius `δ : ℝ`, `empiricalWassersteinBallProb p S ζ δ` is weakly compact. -/
theorem isCompact_empiricalWassersteinBallProb {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [ProperSpace E] {N : ℕ} [NeZero N] {p : ℝ≥0∞} (hp0 : p ≠ 0) {S : Set E}
    (hS : IsClosed S) (ζ : Fin N → E) (δ : ℝ) :
    IsCompact (empiricalWassersteinBallProb p S ζ δ) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne N))
  exact isCompact_wassersteinAmbiguityBallProb hp0 hS
    (TauCeti.Probability.empiricalFiniteMeasure ζ : Measure E) δ

end WeakCompactness

/-! ### 5. Non-degenerate and sharpness witnesses -/

section Witnesses

/-- **Non-degenerate witness**: for the two-point sample `ζ = ![0, 1]` on `ℝ`, the empirical
1-Wasserstein ball of radius `1` supported on `Set.univ` is weakly compact and contains the
Dirac measure at `1 / 2`, which is distinct from the empirical center. -/
theorem empiricalWassersteinBallProb_fin2_witness :
    let ζ : Fin 2 → ℝ := ![(0 : ℝ), 1]
    IsCompact (empiricalWassersteinBallProb 1 Set.univ ζ 1) ∧
      (Measure.dirac (1 / 2 : ℝ)).toProbabilityMeasure ∈
        empiricalWassersteinBallProb 1 Set.univ ζ 1 ∧
      (Measure.dirac (1 / 2 : ℝ) : Measure ℝ) ≠
        (TauCeti.Probability.empiricalFiniteMeasure ζ : Measure ℝ) := by
  intro ζ
  refine ⟨isCompact_empiricalWassersteinBallProb one_ne_zero isClosed_univ ζ 1, ?_, ?_⟩
  · rw [mem_empiricalWassersteinBallProb_iff, Measure.coe_toProbabilityMeasure]
    refine ⟨by simp, ?_⟩
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1 (1 / 2 : ℝ),
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure measurable_edist_right,
      Fintype.card_fin, Fin.sum_univ_two]
    have h0 : edist (1 / 2 : ℝ) (ζ 0) = ENNReal.ofReal (1 / 2 : ℝ) := by
      simp [ζ, edist_dist]
    have h1 : edist (1 / 2 : ℝ) (ζ 1) = ENNReal.ofReal (1 / 2 : ℝ) := by
      simp only [ζ, Matrix.cons_val_one, Matrix.cons_val_zero, edist_dist, Real.dist_eq]
      norm_num
    rw [h0, h1, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · intro heq
    have hval := congrArg (fun μ : Measure ℝ ↦ μ ({(1 / 2 : ℝ)} : Set ℝ)) heq
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      TauCeti.Probability.empiricalFiniteMeasure_apply (measurableSet_singleton _),
      Fintype.card_fin, Fin.sum_univ_two] at hval
    have hne0 : ζ 0 ≠ (1 / 2 : ℝ) := by simp [ζ]
    have hne1 : ζ 1 ≠ (1 / 2 : ℝ) := by
      simp only [ζ, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
    rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hne0,
      Set.indicator_of_notMem hne1] at hval
    simp at hval

/-- **Sharpness witness (necessity of closedness of `S`)**: for the non-closed open interval
`S = Set.Ioo (0 : ℝ) 1`, the 1-Wasserstein ambiguity ball of radius `1` around `δ_{1/2}` is
neither weakly closed nor weakly compact (witnessed by `δ_{1 / (n + 2)} ⇀ δ_0 ∉ ball`). -/
theorem not_isClosed_wassersteinAmbiguityBallProb_Ioo_witness :
    let S : Set ℝ := Set.Ioo (0 : ℝ) 1
    let B := wassersteinAmbiguityBallProb 1 S (Measure.dirac (1 / 2 : ℝ)) 1
    ¬ IsClosed B ∧ ¬ IsCompact B := by
  intro S B
  let x : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  let P : ℕ → ProbabilityMeasure ℝ := fun n ↦ (Measure.dirac (x n)).toProbabilityMeasure
  let P₀ : ProbabilityMeasure ℝ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure
  have hmem : ∀ n : ℕ, P n ∈ B := by
    intro n
    rw [mem_wassersteinAmbiguityBallProb_iff]
    simp only [P, Measure.coe_toProbabilityMeasure]
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hx_pos : 0 < x n := div_pos one_pos hden
    have hx_lt : x n < 1 := by
      rw [div_lt_one hden]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · rw [Measure.dirac_apply, Set.indicator_of_notMem]
      simp [S, hx_pos, hx_lt]
    · rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_le]
      constructor <;> linarith
  have hx_tendsto : Tendsto x atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hP_tendsto : Tendsto P atTop (𝓝 P₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simp only [P, P₀, Measure.coe_toProbabilityMeasure, integral_dirac]
    exact (f.continuous.tendsto 0).comp hx_tendsto
  have hP₀_notMem : P₀ ∉ B := by
    intro h0
    have hsupp : (Measure.dirac (0 : ℝ)) Sᶜ = 0 := by
      simpa [P₀] using (mem_wassersteinAmbiguityBallProb_iff.mp h0).1
    rw [Measure.dirac_apply, Set.indicator_of_mem (by simp [S])] at hsupp
    simp at hsupp
  have hnot_closed : ¬ IsClosed B := fun hclosed ↦
    hP₀_notMem (hclosed.mem_of_tendsto hP_tendsto (Eventually.of_forall hmem))
  exact ⟨hnot_closed, fun hcomp ↦ hnot_closed hcomp.isClosed⟩

end Witnesses

end Optimization
