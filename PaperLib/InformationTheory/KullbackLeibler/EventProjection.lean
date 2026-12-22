module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Kullback–Leibler Event-Ball and Two-Point Projections

This module develops scalar binary Kullback–Leibler projections, measure-theoretic KL-ball event
probability minimization, the Hu–Hong exponential dual representation, and scaled two-point
(Bernoulli) KL-ball expectation minimization.

## Main declarations

* `InformationTheory.binaryKLMin`, `InformationTheory.binaryKLMin_def`: minimum Bernoulli parameter
  `q ∈ [0, 1]` whose binary KL divergence to `p₀` is at most `δ`.
* `InformationTheory.binaryKLMin_nonneg`, `InformationTheory.binaryKLMin_le_one`,
  `InformationTheory.binaryKLMin_le_self`, `InformationTheory.binaryKLMin_zero_right`,
  `InformationTheory.binaryKLMin_eq_zero_of_le_zero`, `InformationTheory.binaryKLMin_one_left`,
  `InformationTheory.binaryKLMin_eq_zero_of_neg_log_le`,
  `InformationTheory.existsUnique_binaryKL_eq_of_lt_neg_log`,
  `InformationTheory.binaryKL_binaryKLMin_eq`, `InformationTheory.binaryKLMin_pos`,
  `InformationTheory.binaryKLMin_lt_self`, `InformationTheory.strictAntiOn_binaryKLMin_right`,
  `InformationTheory.strictMonoOn_binaryKLMin_left`,
  `InformationTheory.continuousOn_binaryKLMin_left`,
  `InformationTheory.tendsto_binaryKLMin_left_nhdsLT_one`,
  `InformationTheory.hasDerivAt_binaryKLMin_left`: boundary values, uniqueness, monotonicity,
  continuity, left-limit at `1`, and implicit derivative of `binaryKLMin`.
* `InformationTheory.klEventMin`, `InformationTheory.klEventMin_def`,
  `InformationTheory.klEventMin_eq_binaryKLMin`,
  `InformationTheory.exists_isProbabilityMeasure_klEventMin`,
  `InformationTheory.klEventMin_eq_iSup_neg`: minimum event probability over a KL ball of
  probability measures, attainment via two-piece likelihood reweighting, and the Hu–Hong dual
  representation.
* `InformationTheory.klDiv_bernoulliMeasure_scaled`,
  `InformationTheory.exists_eq_bernoulliMeasure_of_klDiv_le`,
  `InformationTheory.sInf_integral_bernoulliMeasure_klBall`,
  `InformationTheory.exists_isProbabilityMeasure_min_integral_bernoulliMeasure`: scaled Bernoulli
  KL divergence invariance and worst-case expectation minimization over two-point KL balls.

## References

* Yanlin Qu, Ravi Kant, Yan Chen, Brendan Kitts, San Gultekin, et al., *Double Distributionally
  Robust Bid Shading for First Price Auctions*, arXiv:2410.14864 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Scalar binary KL projection -/

section BinaryKLMin

private noncomputable def binaryKLReal (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

private lemma binaryKLReal_eq_mul_log {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (q : ℝ) :
    binaryKLReal q p =
      q * Real.log q + (1 - q) * Real.log (1 - q) -
        q * Real.log p - (1 - q) * Real.log (1 - p) := by
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [binaryKLReal]
  by_cases hq0 : q = 0
  · subst hq0
    simp
  · by_cases hq1 : 1 - q = 0
    · have hq_eq : q = 1 := by linarith
      subst hq_eq
      simp
    · rw [Real.log_div hq0 hp_ne, Real.log_div hq1 h1p_ne]
      ring

private lemma binaryKL_eq_ofReal_binaryKLReal {q p : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    binaryKL ⟨q, hq⟩ ⟨p, hp0.le, hp1.le⟩ = ENNReal.ofReal (binaryKLReal q p) := by
  rcases hq.1.eq_or_lt with rfl | hq0
  · rw [show (⟨0, hq⟩ : unitInterval) = 0 from rfl, binaryKL_zero_left hp1, binaryKLReal]
    simp
  · rcases hq.2.eq_or_lt with rfl | hq1
    · rw [show (⟨1, hq⟩ : unitInterval) = 1 from rfl, binaryKL_one_left hp0, binaryKLReal]
      simp
    · exact binaryKL_of_pos_of_lt_one ⟨q, hq⟩ hp0 hp1

private lemma binaryKLReal_nonneg {q p : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ binaryKLReal q p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1 := mul_le_mul_of_nonneg_left
    (Real.self_sub_one_le_mul_log (div_nonneg hq.1 hp0.le)) hp0.le
  have h2 := mul_le_mul_of_nonneg_left
    (Real.self_sub_one_le_mul_log (div_nonneg (sub_nonneg.mpr hq.2) h1p.le)) h1p.le
  have h1' : p * (q / p - 1) = q - p := by field_simp
  have h2' : (1 - p) * ((1 - q) / (1 - p) - 1) = (1 - q) - (1 - p) := by field_simp
  have h1'' : p * ((q / p) * Real.log (q / p)) = q * Real.log (q / p) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hp0.ne']
  have h2'' : (1 - p) * (((1 - q) / (1 - p)) * Real.log ((1 - q) / (1 - p))) =
      (1 - q) * Real.log ((1 - q) / (1 - p)) := by
    rw [← mul_assoc, mul_div_cancel₀ _ h1p.ne']
  rw [binaryKLReal]
  linarith

private lemma continuous_binaryKLReal_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Continuous (fun q ↦ binaryKLReal q p) := by
  simp_rw [binaryKLReal_eq_mul_log hp0 hp1]
  fun_prop

private lemma hasDerivAt_binaryKLReal_left {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x ↦ binaryKLReal x p)
      (Real.log q - Real.log (1 - q) - Real.log p + Real.log (1 - p)) q := by
  have heq : (fun x ↦ binaryKLReal x p) =
      fun x ↦ x * Real.log x + (1 - x) * Real.log (1 - x) -
        x * Real.log p - (1 - x) * Real.log (1 - p) :=
    funext (binaryKLReal_eq_mul_log hp0 hp1)
  rw [heq]
  have d1 := Real.hasDerivAt_mul_log hq0.ne'
  have d2 := (Real.hasDerivAt_mul_log (sub_pos.mpr hq1).ne').comp q
    ((hasDerivAt_id q).const_sub 1)
  have d3 := (hasDerivAt_id q).mul_const (Real.log p)
  have d4 := ((hasDerivAt_id q).const_sub 1).mul_const (Real.log (1 - p))
  have h1 : HasDerivAt (fun x ↦ x * Real.log x + (1 - x) * Real.log (1 - x) -
      x * Real.log p - (1 - x) * Real.log (1 - p))
      ((Real.log q + 1) + (Real.log (1 - q) + 1) * -1 - 1 * Real.log p - (-1) * Real.log (1 - p))
      q := ((d1.add d2).sub d3).sub d4
  convert h1 using 1
  ring

private lemma strictAntiOn_binaryKLReal_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (fun q ↦ binaryKLReal q p) (Set.Icc 0 p) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 p)
    (continuous_binaryKLReal_left hp0 hp1).continuousOn fun q hq ↦ ?_
  rw [interior_Icc] at hq
  have hq1 : q < 1 := hq.2.trans hp1
  rw [(hasDerivAt_binaryKLReal_left hq.1 hq1 hp0 hp1).deriv]
  have hlog1 : Real.log q < Real.log p := Real.log_lt_log hq.1 hq.2
  have hlog2 : Real.log (1 - p) < Real.log (1 - q) :=
    Real.log_lt_log (sub_pos.mpr hp1) (sub_lt_sub_left hq.2 1)
  linarith

private lemma hasDerivAt_binaryKLReal_right {q p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x ↦ binaryKLReal q x) ((p - q) / (p * (1 - p))) p := by
  have heq : (fun x ↦ binaryKLReal q x) =ᶠ[𝓝 p]
      fun x ↦ q * Real.log q + (1 - q) * Real.log (1 - q) -
        q * Real.log x - (1 - q) * Real.log (1 - x) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    exact binaryKLReal_eq_mul_log hx.1 hx.2 q
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have d1 := ((Real.hasDerivAt_log hp0.ne').const_mul q)
  have d2 := (((Real.hasDerivAt_log (sub_pos.mpr hp1).ne').comp p
    ((hasDerivAt_id p).const_sub 1)).const_mul (1 - q))
  have h1 : HasDerivAt (fun x ↦ q * Real.log q + (1 - q) * Real.log (1 - q) -
      q * Real.log x - (1 - q) * Real.log (1 - x))
      (0 - q * p⁻¹ - (1 - q) * ((1 - p)⁻¹ * -1)) p :=
    ((hasDerivAt_const p _).sub d1).sub d2
  convert h1 using 1
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp
  ring

private lemma strictMonoOn_binaryKLReal_right {q : ℝ} (hq0 : 0 < q) :
    StrictMonoOn (fun p ↦ binaryKLReal q p) (Set.Ico q 1) := by
  have hcont : ContinuousOn (fun p ↦ binaryKLReal q p) (Set.Ico q 1) := by
    have hlog1 : ContinuousOn Real.log (Set.Ico q 1) :=
      continuousOn_log.mono fun p hp ↦ (hq0.trans_le hp.1).ne'
    have hlog2 : ContinuousOn (fun p ↦ Real.log (1 - p)) (Set.Ico q 1) :=
      continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        fun p hp ↦ (sub_pos.mpr hp.2).ne'
    have hcont' : ContinuousOn (fun p ↦ q * Real.log q + (1 - q) * Real.log (1 - q) -
        q * Real.log p - (1 - q) * Real.log (1 - p)) (Set.Ico q 1) :=
      (continuousOn_const.sub (continuousOn_const.mul hlog1)).sub (continuousOn_const.mul hlog2)
    exact hcont'.congr fun p hp ↦ binaryKLReal_eq_mul_log (hq0.trans_le hp.1) hp.2 q
  refine strictMonoOn_of_deriv_pos (convex_Ico q 1) hcont fun p hp ↦ ?_
  rw [interior_Ico] at hp
  have hp0 : 0 < p := hq0.trans hp.1
  rw [(hasDerivAt_binaryKLReal_right hp0 hp.2).deriv]
  exact div_pos (sub_pos.mpr hp.1) (mul_pos hp0 (sub_pos.mpr hp.2))

/-- The scalar binary Kullback–Leibler projection `binaryKLMin p₀ δ`, defined as the infimum of
all parameters `q ∈ [0, 1]` satisfying `binaryKL q p₀ ≤ ENNReal.ofReal δ` when `p₀ ∈ [0, 1]`, and
`0` otherwise. -/
noncomputable def binaryKLMin (p₀ δ : ℝ) : ℝ :=
  if hp : p₀ ∈ Set.Icc (0 : ℝ) 1 then
    sInf {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1,
      binaryKL ⟨q, hq⟩ ⟨p₀, hp⟩ ≤ ENNReal.ofReal δ}
  else 0

/-- Definitional unfolding of `InformationTheory.binaryKLMin`. -/
theorem binaryKLMin_def (p₀ δ : ℝ) :
    binaryKLMin p₀ δ =
      if hp : p₀ ∈ Set.Icc (0 : ℝ) 1 then
        sInf {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1,
          binaryKL ⟨q, hq⟩ ⟨p₀, hp⟩ ≤ ENNReal.ofReal δ}
      else 0 := by rfl

private lemma binaryKLMin_of_mem_Icc {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) :
    binaryKLMin p₀ δ =
      sInf {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1,
        binaryKL ⟨q, hq⟩ ⟨p₀, hp⟩ ≤ ENNReal.ofReal δ} := by
  rw [binaryKLMin_def]
  split_ifs
  rfl

private lemma binaryKLMin_set_nonempty {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) :
    ({q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1,
      binaryKL ⟨q, hq⟩ ⟨p₀, hp⟩ ≤ ENNReal.ofReal δ}).Nonempty :=
  ⟨p₀, hp, by simp⟩

private lemma binaryKLMin_set_bddBelow {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) :
    BddBelow {q : ℝ | ∃ hq : q ∈ Set.Icc (0 : ℝ) 1,
      binaryKL ⟨q, hq⟩ ⟨p₀, hp⟩ ≤ ENNReal.ofReal δ} :=
  ⟨0, fun _ hq ↦ hq.1.1⟩

/-- `binaryKLMin p₀ δ` is always nonnegative. -/
theorem binaryKLMin_nonneg (p₀ δ : ℝ) : 0 ≤ binaryKLMin p₀ δ := by
  rw [binaryKLMin_def]
  split_ifs with hp
  · exact le_csInf (binaryKLMin_set_nonempty hp δ) fun _ hq ↦ hq.1.1
  · exact le_rfl

/-- `binaryKLMin p₀ δ` is always at most `1`. -/
theorem binaryKLMin_le_one (p₀ δ : ℝ) : binaryKLMin p₀ δ ≤ 1 := by
  rw [binaryKLMin_def]
  split_ifs with hp
  · exact (csInf_le (binaryKLMin_set_bddBelow hp δ) ⟨hp, by simp⟩).trans hp.2
  · exact zero_le_one

/-- For `p₀ ∈ [0, 1]` and every `δ : ℝ`, `binaryKLMin p₀ δ ≤ p₀`. -/
theorem binaryKLMin_le_self {p₀ δ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) :
    binaryKLMin p₀ δ ≤ p₀ := by
  have hp : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  rw [binaryKLMin_of_mem_Icc hp δ]
  exact csInf_le (binaryKLMin_set_bddBelow hp δ) ⟨hp, by simp⟩

/-- At radius `δ = 0`, the binary KL projection fixes every `p₀ ∈ [0, 1]`. -/
@[simp, grind =]
theorem binaryKLMin_zero_right {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) :
    binaryKLMin p₀ 0 = p₀ := by
  have hp : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  rw [binaryKLMin_of_mem_Icc hp 0]
  refine le_antisymm (csInf_le (binaryKLMin_set_bddBelow hp 0) ⟨hp, by simp⟩)
    (le_csInf (binaryKLMin_set_nonempty hp 0) fun q ⟨hq, hkl⟩ ↦ ?_)
  simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero, binaryKL_eq_zero_iff] at hkl
  exact (congrArg Subtype.val hkl).ge

/-- For `p₀ ≤ 0`, `binaryKLMin p₀ δ = 0`. -/
theorem binaryKLMin_eq_zero_of_le_zero {p₀ δ : ℝ} (hp : p₀ ≤ 0) :
    binaryKLMin p₀ δ = 0 := by
  rcases hp.eq_or_lt with rfl | hp_lt
  · refine le_antisymm ?_ (binaryKLMin_nonneg 0 δ)
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [binaryKLMin_of_mem_Icc h0 δ]
    exact csInf_le (binaryKLMin_set_bddBelow h0 δ) ⟨h0, by simp⟩
  · rw [binaryKLMin_def]
    split_ifs with h
    · exact absurd h.1 (not_le.mpr hp_lt)
    · rfl

/-- At `p₀ = 1`, `binaryKLMin 1 δ = 1` for every `δ : ℝ`. -/
@[simp, grind =]
theorem binaryKLMin_one_left (δ : ℝ) : binaryKLMin 1 δ = 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine le_antisymm (binaryKLMin_le_one 1 δ) ?_
  rw [binaryKLMin_of_mem_Icc h1 δ]
  refine le_csInf (binaryKLMin_set_nonempty h1 δ) fun q ⟨hq, hkl⟩ ↦ ?_
  have hq1 : (⟨q, hq⟩ : unitInterval) = 1 := by
    by_contra hne
    have htop := binaryKL_one_right ⟨q, hq⟩
    rw [ite_eq_right hne] at htop
    rw [show (⟨1, h1⟩ : unitInterval) = 1 from rfl, htop] at hkl
    exact absurd hkl (not_le.mpr ENNReal.ofReal_lt_top)
  exact (congrArg Subtype.val hq1).ge

/-- When `0 ≤ p₀ < 1` and `-Real.log (1 - p₀) ≤ δ`, the point `0` lies inside the KL ball, so
`binaryKLMin p₀ δ = 0`. -/
theorem binaryKLMin_eq_zero_of_neg_log_le {p₀ δ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ < 1)
    (hδ : -Real.log (1 - p₀) ≤ δ) : binaryKLMin p₀ δ = 0 := by
  refine le_antisymm ?_ (binaryKLMin_nonneg p₀ δ)
  have hp : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [binaryKLMin_of_mem_Icc hp δ]
  refine csInf_le (binaryKLMin_set_bddBelow hp δ) ⟨h0, ?_⟩
  rw [show (⟨0, h0⟩ : unitInterval) = 0 from rfl, binaryKL_zero_left hp1]
  exact ENNReal.ofReal_le_ofReal hδ

/-- For `0 < p₀ < 1` and `0 ≤ δ < -Real.log (1 - p₀)`, there is a unique `q ∈ [0, p₀]` solving
`binaryKL q p₀ = ENNReal.ofReal δ`. -/
theorem existsUnique_binaryKL_eq_of_lt_neg_log {p₀ δ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < -Real.log (1 - p₀)) :
    ∃! q : ℝ, ∃ hq : q ∈ Set.Icc (0 : ℝ) p₀,
      binaryKL ⟨q, hq.1, hq.2.trans hp1.le⟩ ⟨p₀, hp0.le, hp1.le⟩ = ENNReal.ofReal δ := by
  have hf_cont : ContinuousOn (fun q ↦ binaryKLReal q p₀) (Set.Icc 0 p₀) :=
    (continuous_binaryKLReal_left hp0 hp1).continuousOn
  have hf0 : binaryKLReal 0 p₀ = -Real.log (1 - p₀) := by simp [binaryKLReal]
  have hfp : binaryKLReal p₀ p₀ = 0 := by
    simp [binaryKLReal, div_self hp0.ne', div_self (sub_pos.mpr hp1).ne']
  have hivt : δ ∈ Set.Icc (binaryKLReal p₀ p₀) (binaryKLReal 0 p₀) := by
    rw [hf0, hfp]; exact ⟨hδ0, hδ1.le⟩
  obtain ⟨q, hq, hfq⟩ := intermediate_value_Icc' hp0.le hf_cont hivt
  dsimp only at hfq
  refine ⟨q, ⟨hq, ?_⟩, fun q' ⟨hq', hkl'⟩ ↦ ?_⟩
  · rw [binaryKL_eq_ofReal_binaryKLReal ⟨hq.1, hq.2.trans hp1.le⟩ hp0 hp1, hfq]
  · have hq'_Icc : q' ∈ Set.Icc (0 : ℝ) 1 := ⟨hq'.1, hq'.2.trans hp1.le⟩
    rw [binaryKL_eq_ofReal_binaryKLReal hq'_Icc hp0 hp1] at hkl'
    have hfq' : binaryKLReal q' p₀ = δ :=
      (ENNReal.ofReal_eq_ofReal_iff (binaryKLReal_nonneg hq'_Icc hp0 hp1) hδ0).mp hkl'
    exact (strictAntiOn_binaryKLReal_left hp0 hp1).injOn hq' hq (hfq'.trans hfq.symm)

private lemma binaryKLMin_eq_of_lt_neg_log {p₀ δ q : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (hδ0 : 0 ≤ δ) (hq : q ∈ Set.Icc (0 : ℝ) p₀)
    (hkl : binaryKL ⟨q, hq.1, hq.2.trans hp1.le⟩ ⟨p₀, hp0.le, hp1.le⟩ = ENNReal.ofReal δ) :
    binaryKLMin p₀ δ = q := by
  have hp : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hq_Icc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans hp1.le⟩
  rw [binaryKLMin_of_mem_Icc hp δ]
  refine le_antisymm (csInf_le (binaryKLMin_set_bddBelow hp δ) ⟨hq_Icc, hkl.le⟩)
    (le_csInf (binaryKLMin_set_nonempty hp δ) fun x ⟨hx_Icc, hx_le⟩ ↦ ?_)
  rcases le_or_gt x p₀ with hxp | hpx
  · rw [binaryKL_eq_ofReal_binaryKLReal hq_Icc hp0 hp1] at hkl
    rw [binaryKL_eq_ofReal_binaryKLReal hx_Icc hp0 hp1] at hx_le
    have hfx_le : binaryKLReal x p₀ ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ0).mp hx_le
    have hfq_eq : binaryKLReal q p₀ = δ :=
      (ENNReal.ofReal_eq_ofReal_iff (binaryKLReal_nonneg hq_Icc hp0 hp1) hδ0).mp hkl
    exact (strictAntiOn_binaryKLReal_left hp0 hp1).le_iff_ge ⟨hx_Icc.1, hxp⟩ hq |>.mp
      (hfx_le.trans_eq hfq_eq.symm)
  · exact hq.2.trans hpx.le

/-- In the interior regime `0 < p₀ < 1` and `0 ≤ δ < -Real.log (1 - p₀)`, `binaryKLMin p₀ δ`
attains `binaryKL (binaryKLMin p₀ δ) p₀ = ENNReal.ofReal δ`. -/
theorem binaryKL_binaryKLMin_eq {p₀ δ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < -Real.log (1 - p₀)) :
    binaryKL ⟨binaryKLMin p₀ δ, binaryKLMin_nonneg p₀ δ, binaryKLMin_le_one p₀ δ⟩
      ⟨p₀, hp0.le, hp1.le⟩ = ENNReal.ofReal δ := by
  obtain ⟨q, ⟨hq, hkl⟩, _⟩ := existsUnique_binaryKL_eq_of_lt_neg_log hp0 hp1 hδ0 hδ1
  have hmin : binaryKLMin p₀ δ = q := binaryKLMin_eq_of_lt_neg_log hp0 hp1 hδ0 hq hkl
  simpa only [hmin] using hkl

private lemma binaryKL_binaryKLMin_le {p₀ δ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hδ : 0 ≤ δ) :
    binaryKL ⟨binaryKLMin p₀ δ, binaryKLMin_nonneg p₀ δ, binaryKLMin_le_one p₀ δ⟩
      ⟨p₀, hp0, hp1⟩ ≤ ENNReal.ofReal δ := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · simp only [binaryKLMin_eq_zero_of_le_zero le_rfl]
    rw [show (⟨0, le_rfl, zero_le_one⟩ : unitInterval) = 0 from rfl, binaryKL_self]
    exact bot_le
  · rcases hp1.eq_or_lt with rfl | hp1'
    · simp only [binaryKLMin_one_left]
      rw [show (⟨1, zero_le_one, le_rfl⟩ : unitInterval) = 1 from rfl, binaryKL_self]
      exact bot_le
    · rcases le_or_gt (-Real.log (1 - p₀)) δ with hlog | hlog
      · simp only [binaryKLMin_eq_zero_of_neg_log_le hp0 hp1' hlog]
        rw [show (⟨0, le_rfl, zero_le_one⟩ : unitInterval) = 0 from rfl,
          binaryKL_zero_left hp1']
        exact ENNReal.ofReal_le_ofReal hlog
      · exact (binaryKL_binaryKLMin_eq hp0' hp1' hδ hlog).le

/-- When `0 < p₀ < 1` and `0 ≤ δ < -Real.log (1 - p₀)`, `0 < binaryKLMin p₀ δ`. -/
theorem binaryKLMin_pos {p₀ δ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < -Real.log (1 - p₀)) : 0 < binaryKLMin p₀ δ := by
  refine lt_of_le_of_ne (binaryKLMin_nonneg p₀ δ) fun h0 ↦ ?_
  have heq := binaryKL_binaryKLMin_eq hp0 hp1 hδ0 hδ1
  have hsub : (⟨binaryKLMin p₀ δ, binaryKLMin_nonneg p₀ δ, binaryKLMin_le_one p₀ δ⟩ :
      unitInterval) = 0 := Subtype.ext h0.symm
  rw [hsub, binaryKL_zero_left hp1] at heq
  have hlog : -Real.log (1 - p₀) = δ :=
    (ENNReal.ofReal_eq_ofReal_iff (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith)))
      hδ0).mp heq
  linarith

/-- For `0 < p₀ < 1` and `0 < δ`, `binaryKLMin p₀ δ < p₀`. -/
theorem binaryKLMin_lt_self {p₀ δ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hδ : 0 < δ) :
    binaryKLMin p₀ δ < p₀ := by
  rcases le_or_gt (-Real.log (1 - p₀)) δ with hlog | hlog
  · rw [binaryKLMin_eq_zero_of_neg_log_le hp0.le hp1 hlog]
    exact hp0
  · refine lt_of_le_of_ne (binaryKLMin_le_self hp0.le hp1.le) fun heq ↦ ?_
    have hkl := binaryKL_binaryKLMin_eq hp0 hp1 hδ.le hlog
    have hsub : (⟨binaryKLMin p₀ δ, binaryKLMin_nonneg p₀ δ, binaryKLMin_le_one p₀ δ⟩ :
        unitInterval) = ⟨p₀, hp0.le, hp1.le⟩ := Subtype.ext heq
    rw [hsub, binaryKL_self] at hkl
    have hδ0 : δ = 0 := (ENNReal.ofReal_eq_zero.mp hkl.symm).antisymm hδ.le
    linarith

/-- For fixed `p₀ ∈ (0, 1)`, `δ ↦ binaryKLMin p₀ δ` is strictly decreasing on
`[0, -Real.log (1 - p₀)]`. -/
theorem strictAntiOn_binaryKLMin_right {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    StrictAntiOn (binaryKLMin p₀) (Set.Icc 0 (-Real.log (1 - p₀))) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  set q₁ := binaryKLMin p₀ δ₁
  set q₂ := binaryKLMin p₀ δ₂
  have hq₁_Icc : q₁ ∈ Set.Icc (0 : ℝ) p₀ :=
    ⟨binaryKLMin_nonneg p₀ δ₁, binaryKLMin_le_self hp0.le hp1.le⟩
  have hq₂_Icc : q₂ ∈ Set.Icc (0 : ℝ) p₀ :=
    ⟨binaryKLMin_nonneg p₀ δ₂, binaryKLMin_le_self hp0.le hp1.le⟩
  have h1 : binaryKLReal q₁ p₀ = δ₁ := by
    have hkl := binaryKL_binaryKLMin_eq hp0 hp1 hδ₁.1 (hlt.trans_le hδ₂.2)
    rw [binaryKL_eq_ofReal_binaryKLReal ⟨hq₁_Icc.1, hq₁_Icc.2.trans hp1.le⟩ hp0 hp1] at hkl
    exact (ENNReal.ofReal_eq_ofReal_iff
      (binaryKLReal_nonneg ⟨hq₁_Icc.1, hq₁_Icc.2.trans hp1.le⟩ hp0 hp1) hδ₁.1).mp hkl
  have h2 : binaryKLReal q₂ p₀ = δ₂ := by
    rcases hδ₂.2.eq_or_lt with hδ2_eq | hδ2_lt
    · have hq2_0 : q₂ = 0 := binaryKLMin_eq_zero_of_neg_log_le hp0.le hp1 hδ2_eq.ge
      rw [hq2_0, hδ2_eq, binaryKLReal]
      simp
    · have hkl := binaryKL_binaryKLMin_eq hp0 hp1 hδ₂.1 hδ2_lt
      rw [binaryKL_eq_ofReal_binaryKLReal ⟨hq₂_Icc.1, hq₂_Icc.2.trans hp1.le⟩ hp0 hp1] at hkl
      exact (ENNReal.ofReal_eq_ofReal_iff
        (binaryKLReal_nonneg ⟨hq₂_Icc.1, hq₂_Icc.2.trans hp1.le⟩ hp0 hp1) hδ₂.1).mp hkl
  by_contra hle
  push Not at hle
  have hle_kl := (strictAntiOn_binaryKLReal_left hp0 hp1).le_iff_ge hq₂_Icc hq₁_Icc |>.mpr hle
  linarith

private lemma lt_neg_log_one_sub_iff {p₀ δ : ℝ} (hp1 : p₀ < 1) :
    δ < -Real.log (1 - p₀) ↔ 1 - Real.exp (-δ) < p₀ := by
  have h1p : 0 < 1 - p₀ := sub_pos.mpr hp1
  rw [lt_neg]
  calc Real.log (1 - p₀) < -δ ↔ Real.log (1 - p₀) < Real.log (Real.exp (-δ)) := by
        rw [Real.log_exp]
    _ ↔ 1 - p₀ < Real.exp (-δ) := Real.log_lt_log_iff h1p (Real.exp_pos _)
    _ ↔ 1 - Real.exp (-δ) < p₀ := sub_lt_comm

/-- For fixed `δ > 0`, `p₀ ↦ binaryKLMin p₀ δ` is strictly increasing on
`[1 - Real.exp (-δ), 1)`. -/
theorem strictMonoOn_binaryKLMin_left {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (fun p₀ ↦ binaryKLMin p₀ δ) (Set.Ico (1 - Real.exp (-δ)) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hc_pos : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have hp₁_pos : 0 < p₁ := hc_pos.trans_le hp₁.1
  have hp₂_pos : 0 < p₂ := hp₁_pos.trans hlt
  have hδ₂_lt : δ < -Real.log (1 - p₂) :=
    (lt_neg_log_one_sub_iff hp₂.2).mpr (hp₁.1.trans_lt hlt)
  dsimp only
  rcases hp₁.1.eq_or_lt with hp1_eq | hp1_lt
  · have hlog1 : -Real.log (1 - p₁) ≤ δ := by
      rw [← hp1_eq, sub_sub_cancel, Real.log_exp, neg_neg]
    rw [binaryKLMin_eq_zero_of_neg_log_le hp₁_pos.le hp₁.2 hlog1]
    exact binaryKLMin_pos hp₂_pos hp₂.2 hδ.le hδ₂_lt
  · have hδ₁_lt : δ < -Real.log (1 - p₁) := (lt_neg_log_one_sub_iff hp₁.2).mpr hp1_lt
    set q₁ := binaryKLMin p₁ δ
    set q₂ := binaryKLMin p₂ δ
    have hq₁_pos : 0 < q₁ := binaryKLMin_pos hp₁_pos hp₁.2 hδ.le hδ₁_lt
    have hq₁_lt : q₁ < p₁ := binaryKLMin_lt_self hp₁_pos hp₁.2 hδ
    have hq₁_lt1 : q₁ < 1 := hq₁_lt.trans hp₁.2
    have hq₂_le : q₂ ≤ p₂ := binaryKLMin_le_self hp₂_pos.le hp₂.2.le
    have h1 : binaryKLReal q₁ p₁ = δ := by
      have hkl := binaryKL_binaryKLMin_eq hp₁_pos hp₁.2 hδ.le hδ₁_lt
      rw [binaryKL_eq_ofReal_binaryKLReal ⟨hq₁_pos.le, hq₁_lt1.le⟩ hp₁_pos hp₁.2] at hkl
      exact (ENNReal.ofReal_eq_ofReal_iff
        (binaryKLReal_nonneg ⟨hq₁_pos.le, hq₁_lt1.le⟩ hp₁_pos hp₁.2) hδ.le).mp hkl
    have h2 : binaryKLReal q₂ p₂ = δ := by
      have hkl := binaryKL_binaryKLMin_eq hp₂_pos hp₂.2 hδ.le hδ₂_lt
      rw [binaryKL_eq_ofReal_binaryKLReal ⟨binaryKLMin_nonneg p₂ δ, binaryKLMin_le_one p₂ δ⟩
        hp₂_pos hp₂.2] at hkl
      exact (ENNReal.ofReal_eq_ofReal_iff
        (binaryKLReal_nonneg ⟨binaryKLMin_nonneg p₂ δ, binaryKLMin_le_one p₂ δ⟩
          hp₂_pos hp₂.2) hδ.le).mp hkl
    have hmono_r := strictMonoOn_binaryKLReal_right hq₁_pos
      ⟨hq₁_lt.le, hp₁.2⟩ ⟨(hq₁_lt.trans hlt).le, hp₂.2⟩ hlt
    have hq₁_Icc : q₁ ∈ Set.Icc (0 : ℝ) p₂ := ⟨hq₁_pos.le, (hq₁_lt.trans hlt).le⟩
    have hq₂_Icc : q₂ ∈ Set.Icc (0 : ℝ) p₂ := ⟨binaryKLMin_nonneg p₂ δ, hq₂_le⟩
    by_contra hle
    push Not at hle
    have hle_kl : binaryKLReal q₁ p₂ ≤ binaryKLReal q₂ p₂ :=
      (strictAntiOn_binaryKLReal_left hp₂_pos hp₂.2).le_iff_ge hq₁_Icc hq₂_Icc |>.mpr hle
    dsimp only at hmono_r
    linarith

private lemma surjOn_binaryKLMin_left {δ : ℝ} (hδ : 0 < δ) :
    SurjOn (fun p₀ ↦ binaryKLMin p₀ δ) (Set.Ico (1 - Real.exp (-δ)) 1) (Set.Ico 0 1) := by
  set c := 1 - Real.exp (-δ)
  have hc_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have hc_lt1 : c < 1 := sub_lt_self 1 (Real.exp_pos (-δ))
  intro q hq
  rcases hq.1.eq_or_lt with rfl | hq_pos
  · refine ⟨c, ⟨le_rfl, hc_lt1⟩, binaryKLMin_eq_zero_of_neg_log_le hc_pos.le hc_lt1 ?_⟩
    simp [c]
  · have hlim : Tendsto (fun p ↦ binaryKLReal q p) (𝓝[<] 1) atTop := by
      have heq : (fun p ↦ binaryKLReal q p) =ᶠ[𝓝[<] 1]
          fun p ↦ (q * Real.log q + (1 - q) * Real.log (1 - q) - q * Real.log p) +
            (-(1 - q) * Real.log (1 - p)) := by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with p hp
        rw [binaryKLReal_eq_mul_log hp.1 hp.2 q]
        ring
      refine Tendsto.congr' heq.symm ?_
      have ht1 : Tendsto (fun p ↦ q * Real.log q + (1 - q) * Real.log (1 - q) - q * Real.log p)
          (𝓝[<] 1) (𝓝 (q * Real.log q + (1 - q) * Real.log (1 - q) - q * Real.log 1)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_log one_ne_zero).tendsto))
      have ht2 : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝 (1 - 1)) :=
            tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.sub continuous_id).continuousAt
          simpa using hsub
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact sub_pos.mpr hp
      have ht3 : Tendsto (fun p ↦ (1 - q) * Real.log (1 - p)) (𝓝[<] 1) atBot :=
        Tendsto.const_mul_atBot (sub_pos.mpr hq.2) (Real.tendsto_log_nhdsGT_zero.comp ht2)
      have ht4 : Tendsto (fun p ↦ -(1 - q) * Real.log (1 - p)) (𝓝[<] 1) atTop := by
        simp_rw [neg_mul]
        exact tendsto_neg_atBot_atTop.comp ht3
      exact ht1.add_atTop ht4
    obtain ⟨p_hi, hp_hi_gt, hp_hi_mem⟩ :=
      ((hlim.eventually (eventually_gt_atTop δ)).and
        (Ioo_mem_nhdsLT (b := (1 : ℝ)) hq.2)).exists
    have hp_hi_lt1 : p_hi < 1 := hp_hi_mem.2
    have hcont : ContinuousOn (fun p ↦ binaryKLReal q p) (Set.Icc q p_hi) := by
      have hsub : Set.Icc q p_hi ⊆ Set.Ioo 0 1 := fun p hp ↦
        ⟨hq_pos.trans_le hp.1, hp.2.trans_lt hp_hi_lt1⟩
      have hlog1 : ContinuousOn Real.log (Set.Icc q p_hi) :=
        continuousOn_log.mono fun p hp ↦ (hsub hp).1.ne'
      have hlog2 : ContinuousOn (fun p ↦ Real.log (1 - p)) (Set.Icc q p_hi) :=
        continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
          fun p hp ↦ (sub_pos.mpr (hsub hp).2).ne'
      have hcont' : ContinuousOn (fun p ↦ q * Real.log q + (1 - q) * Real.log (1 - q) -
          q * Real.log p - (1 - q) * Real.log (1 - p)) (Set.Icc q p_hi) :=
        (continuousOn_const.sub (continuousOn_const.mul hlog1)).sub (continuousOn_const.mul hlog2)
      exact hcont'.congr fun p hp ↦ binaryKLReal_eq_mul_log (hsub hp).1 (hsub hp).2 q
    have hfq : binaryKLReal q q = 0 := by
      simp [binaryKLReal, div_self hq_pos.ne', div_self (sub_pos.mpr hq.2).ne']
    obtain ⟨p₀, hp₀_Icc, hfp₀⟩ :=
      intermediate_value_Icc hp_hi_mem.1.le hcont ⟨hfq.symm ▸ hδ.le, hp_hi_gt.le⟩
    dsimp only at hfp₀
    have hp₀_pos : 0 < p₀ := hq_pos.trans_le hp₀_Icc.1
    have hp₀_lt1 : p₀ < 1 := hp₀_Icc.2.trans_lt hp_hi_lt1
    have hδ_lt : δ < -Real.log (1 - p₀) := by
      have hlt0 := (strictAntiOn_binaryKLReal_left hp₀_pos hp₀_lt1)
        ⟨le_rfl, hp₀_pos.le⟩ ⟨hq_pos.le, hp₀_Icc.1⟩ hq_pos
      have hf0 : binaryKLReal 0 p₀ = -Real.log (1 - p₀) := by simp [binaryKLReal]
      linarith
    refine ⟨p₀, ⟨((lt_neg_log_one_sub_iff hp₀_lt1).mp hδ_lt).le, hp₀_lt1⟩, ?_⟩
    have hmin : binaryKLMin p₀ δ = q :=
      binaryKLMin_eq_of_lt_neg_log hp₀_pos hp₀_lt1 hδ.le ⟨hq_pos.le, hp₀_Icc.1⟩
        (by rw [binaryKL_eq_ofReal_binaryKLReal ⟨hq_pos.le, hq.2.le⟩ hp₀_pos hp₀_lt1, hfp₀])
    exact hmin

/-- For every `δ ≥ 0`, `p₀ ↦ binaryKLMin p₀ δ` is continuous on `[0, 1)`. -/
theorem continuousOn_binaryKLMin_left {δ : ℝ} (hδ : 0 ≤ δ) :
    ContinuousOn (fun p₀ ↦ binaryKLMin p₀ δ) (Set.Ico 0 1) := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · exact continuousOn_id.congr fun p₀ hp₀ ↦ binaryKLMin_zero_right hp₀.1 hp₀.2.le
  · set c := 1 - Real.exp (-δ)
    have hc_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ_pos))
    have hc_lt1 : c < 1 := sub_lt_self 1 (Real.exp_pos (-δ))
    have hzero : ∀ p₀ ≤ c, binaryKLMin p₀ δ = 0 := by
      intro p₀ hp₀
      rcases le_or_gt p₀ 0 with hp₀_le | hp₀_pos
      · exact binaryKLMin_eq_zero_of_le_zero hp₀_le
      · have hp₀_lt1 : p₀ < 1 := hp₀.trans_lt hc_lt1
        have hlog : -Real.log (1 - p₀) ≤ δ := by
          have h1 : 1 - c ≤ 1 - p₀ := sub_le_sub_left hp₀ 1
          have h2 : 1 - c = Real.exp (-δ) := by simp [c]
          rw [h2] at h1
          have h3 := Real.log_le_log (Real.exp_pos (-δ)) h1
          rw [Real.log_exp] at h3
          linarith
        exact binaryKLMin_eq_zero_of_neg_log_le hp₀_pos.le hp₀_lt1 hlog
    have hmono := strictMonoOn_binaryKLMin_left hδ_pos
    have hsurj := surjOn_binaryKLMin_left hδ_pos
    intro p₀ hp₀
    rcases lt_trichotomy p₀ c with hlt | rfl | hgt
    · have hcont_at : ContinuousAt (fun x ↦ binaryKLMin x δ) p₀ := by
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds hlt] with x hx
        exact (hzero x hx.le).symm
      exact hcont_at.continuousWithinAt
    · have hleft : ContinuousWithinAt (fun x ↦ binaryKLMin x δ) (Set.Iic c) c :=
        (continuousWithinAt_const (b := (0 : ℝ))).congr (fun x hx ↦ hzero x hx) (hzero c le_rfl)
      have hright : ContinuousWithinAt (fun x ↦ binaryKLMin x δ) (Set.Ici c) c := by
        refine hmono.continuousWithinAt_right_of_exists_between (Ico_mem_nhdsGE hc_lt1)
          fun b hb ↦ ?_
        rw [hzero c le_rfl] at hb
        set y := min b (2⁻¹ : ℝ)
        have hy_pos : 0 < y := lt_min hb (by norm_num)
        have hy_lt1 : y < 1 := (min_le_right b (2⁻¹ : ℝ)).trans_lt (by norm_num)
        obtain ⟨x, hx_mem, hx_eq⟩ := hsurj ⟨hy_pos.le, hy_lt1⟩
        have hx_eq' : binaryKLMin x δ = y := hx_eq
        refine ⟨x, hx_mem, ?_, ?_⟩
        · rw [hx_eq', hzero c le_rfl]
          exact hy_pos
        · rw [hx_eq']
          exact min_le_left b (2⁻¹ : ℝ)
      exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
    · have hcont_at : ContinuousAt (fun x ↦ binaryKLMin x δ) p₀ := by
        refine hmono.continuousAt_of_image_mem_nhds (Ico_mem_nhds hgt hp₀.2) ?_
        have himg_eq : (fun x ↦ binaryKLMin x δ) '' Set.Ico c 1 = Set.Ico 0 1 := by
          refine Set.Subset.antisymm ?_ hsurj
          rintro y ⟨x, hx, rfl⟩
          dsimp only
          rcases hx.1.eq_or_lt with rfl | hx_lt
          · rw [hzero c le_rfl]
            exact ⟨le_rfl, zero_lt_one⟩
          · have hx_pos : 0 < x := hc_pos.trans hx_lt
            exact ⟨binaryKLMin_nonneg x δ,
              (binaryKLMin_lt_self hx_pos hx.2 hδ_pos).trans hx.2⟩
        rw [himg_eq]
        exact Ico_mem_nhds (binaryKLMin_pos (hc_pos.trans hgt) hp₀.2 hδ_pos.le
          ((lt_neg_log_one_sub_iff hp₀.2).mpr hgt))
          ((binaryKLMin_lt_self (hc_pos.trans hgt) hp₀.2 hδ_pos).trans hp₀.2)
      exact hcont_at.continuousWithinAt

/-- For every `δ ≥ 0`, `binaryKLMin p₀ δ → 1` as `p₀ → 1⁻`. -/
theorem tendsto_binaryKLMin_left_nhdsLT_one {δ : ℝ} (hδ : 0 ≤ δ) :
    Filter.Tendsto (fun p₀ ↦ binaryKLMin p₀ δ) (𝓝[<] 1) (𝓝 1) := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have heq : (fun p₀ ↦ binaryKLMin p₀ 0) =ᶠ[𝓝[<] 1] id := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with p₀ hp₀
      exact binaryKLMin_zero_right hp₀.1.le hp₀.2.le
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' heq.symm
  · refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · rcases lt_or_ge b 0 with hb0 | hb0
      · exact Eventually.of_forall fun p₀ ↦ hb0.trans_le (binaryKLMin_nonneg p₀ δ)
      · obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := surjOn_binaryKLMin_left hδ_pos ⟨hb0, hb⟩
        filter_upwards [Ioo_mem_nhdsLT hp₁_mem.2] with p₀ hp₀
        have hp₀_mem : p₀ ∈ Set.Ico (1 - Real.exp (-δ)) 1 :=
          ⟨hp₁_mem.1.trans hp₀.1.le, hp₀.2⟩
        rw [← hp₁_eq]
        exact strictMonoOn_binaryKLMin_left hδ_pos hp₁_mem hp₀_mem hp₀.1
    · exact Eventually.of_forall fun p₀ ↦ (binaryKLMin_le_one p₀ δ).trans_lt hb

/-- Implicit derivative of `x ↦ binaryKLMin x δ` at `p₀ ∈ (1 - Real.exp (-δ), 1)` for `δ > 0`. -/
theorem hasDerivAt_binaryKLMin_left {p₀ δ : ℝ} (hδ : 0 < δ)
    (hp0 : 1 - Real.exp (-δ) < p₀) (hp1 : p₀ < 1) :
    HasDerivAt (fun x ↦ binaryKLMin x δ)
      ((p₀ - binaryKLMin p₀ δ) /
        (p₀ * (1 - p₀) *
          Real.log (((1 - binaryKLMin p₀ δ) * p₀) / (binaryKLMin p₀ δ * (1 - p₀)))))
      p₀ := by
  set c := 1 - Real.exp (-δ)
  have hc_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have hp₀_pos : 0 < p₀ := hc_pos.trans hp0
  have hδ_lt : δ < -Real.log (1 - p₀) := (lt_neg_log_one_sub_iff hp1).mpr hp0
  set g : ℝ → ℝ := fun x ↦ binaryKLMin x δ
  set q₀ : ℝ := g p₀
  have hq₀_pos : 0 < q₀ := binaryKLMin_pos hp₀_pos hp1 hδ.le hδ_lt
  have hq₀_lt : q₀ < p₀ := binaryKLMin_lt_self hp₀_pos hp1 hδ
  have hq₀_lt1 : q₀ < 1 := hq₀_lt.trans hp1
  have hkl₀ : binaryKLReal q₀ p₀ = δ := by
    have hkl := binaryKL_binaryKLMin_eq hp₀_pos hp1 hδ.le hδ_lt
    rw [binaryKL_eq_ofReal_binaryKLReal ⟨hq₀_pos.le, hq₀_lt1.le⟩ hp₀_pos hp1] at hkl
    exact (ENNReal.ofReal_eq_ofReal_iff
      (binaryKLReal_nonneg ⟨hq₀_pos.le, hq₀_lt1.le⟩ hp₀_pos hp1) hδ.le).mp hkl
  set H : ℝ → ℝ := fun y ↦ y * Real.log y + (1 - y) * Real.log (1 - y)
  have hH_deriv : HasDerivAt H (Real.log q₀ - Real.log (1 - q₀)) q₀ := by
    have d1 := Real.hasDerivAt_mul_log hq₀_pos.ne'
    have d2 := (Real.hasDerivAt_mul_log (sub_pos.mpr hq₀_lt1).ne').comp q₀
      ((hasDerivAt_id q₀).const_sub 1)
    have h1 : HasDerivAt H ((Real.log q₀ + 1) + (Real.log (1 - q₀) + 1) * -1) q₀ :=
      d1.add d2
    convert h1 using 1
    ring
  have hH_slope : Tendsto (slope H q₀) (𝓝[≠] q₀) (𝓝 (Real.log q₀ - Real.log (1 - q₀))) :=
    hasDerivAt_iff_tendsto_slope.mp hH_deriv
  have hg_cont : ContinuousAt g p₀ :=
    (continuousOn_binaryKLMin_left hδ.le).continuousAt (Ico_mem_nhds hp₀_pos hp1)
  have hg_nhds : Tendsto g (𝓝[≠] p₀) (𝓝[≠] q₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hg_cont.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds hp0 hp1)] with x hx_ne hx_Ioo
    exact (strictMonoOn_binaryKLMin_left hδ).injOn.ne
      ⟨hx_Ioo.1.le, hx_Ioo.2⟩ ⟨hp0.le, hp1⟩ hx_ne
  have hslope_comp : Tendsto (fun x ↦ slope H q₀ (g x)) (𝓝[≠] p₀)
      (𝓝 (Real.log q₀ - Real.log (1 - q₀))) := hH_slope.comp hg_nhds
  set D : ℝ → ℝ := fun x ↦ Real.log x - Real.log (1 - x) - slope H q₀ (g x)
  set L : ℝ := Real.log (((1 - q₀) * p₀) / (q₀ * (1 - p₀)))
  have hL_eq : L = (Real.log p₀ - Real.log (1 - p₀)) - (Real.log q₀ - Real.log (1 - q₀)) := by
    have hnum : (1 - q₀) * p₀ ≠ 0 := (mul_pos (sub_pos.mpr hq₀_lt1) hp₀_pos).ne'
    have hden : q₀ * (1 - p₀) ≠ 0 := (mul_pos hq₀_pos (sub_pos.mpr hp1)).ne'
    dsimp only [L]
    rw [Real.log_div hnum hden, Real.log_mul (sub_pos.mpr hq₀_lt1).ne' hp₀_pos.ne',
      Real.log_mul hq₀_pos.ne' (sub_pos.mpr hp1).ne']
    ring
  have hL_pos : 0 < L := by
    dsimp only [L]
    refine Real.log_pos ((one_lt_div (mul_pos hq₀_pos (sub_pos.mpr hp1))).mpr ?_)
    nlinarith
  have hD_lim : Tendsto D (𝓝[≠] p₀) (𝓝 L) := by
    rw [hL_eq]
    have hlog1 : Tendsto Real.log (𝓝[≠] p₀) (𝓝 (Real.log p₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_log hp₀_pos.ne').tendsto
    have hlog2 : Tendsto (fun x ↦ Real.log (1 - x)) (𝓝[≠] p₀) (𝓝 (Real.log (1 - p₀))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuousAt_log (sub_pos.mpr hp1).ne').comp
          (continuous_const.sub continuous_id).continuousAt).tendsto
    exact (hlog1.sub hlog2).sub hslope_comp
  have hN_deriv : HasDerivAt (fun t ↦ binaryKLReal q₀ t) ((p₀ - q₀) / (p₀ * (1 - p₀))) p₀ :=
    hasDerivAt_binaryKLReal_right hp₀_pos hp1
  have hN_slope : Tendsto (slope (fun t ↦ binaryKLReal q₀ t) p₀) (𝓝[≠] p₀)
      (𝓝 ((p₀ - q₀) / (p₀ * (1 - p₀)))) :=
    hasDerivAt_iff_tendsto_slope.mp hN_deriv
  have hdiv_lim : Tendsto (fun x ↦ slope (fun t ↦ binaryKLReal q₀ t) p₀ x / D x) (𝓝[≠] p₀)
      (𝓝 (((p₀ - q₀) / (p₀ * (1 - p₀))) / L)) :=
    hN_slope.div hD_lim hL_pos.ne'
  have hslope_eq : slope g p₀ =ᶠ[𝓝[≠] p₀]
      fun x ↦ slope (fun t ↦ binaryKLReal q₀ t) p₀ x / D x := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hp0 hp1),
      hD_lim.eventually_ne hL_pos.ne'] with x hx_Ioo hDx
    have hx_pos : 0 < x := hc_pos.trans hx_Ioo.1
    have hδx_lt : δ < -Real.log (1 - x) := (lt_neg_log_one_sub_iff hx_Ioo.2).mpr hx_Ioo.1
    have hgx_pos : 0 < g x := binaryKLMin_pos hx_pos hx_Ioo.2 hδ.le hδx_lt
    have hgx_lt1 : g x < 1 := (binaryKLMin_lt_self hx_pos hx_Ioo.2 hδ).trans hx_Ioo.2
    have hklx : binaryKLReal (g x) x = δ := by
      have hkl := binaryKL_binaryKLMin_eq hx_pos hx_Ioo.2 hδ.le hδx_lt
      rw [binaryKL_eq_ofReal_binaryKLReal ⟨hgx_pos.le, hgx_lt1.le⟩ hx_pos hx_Ioo.2] at hkl
      exact (ENNReal.ofReal_eq_ofReal_iff
        (binaryKLReal_nonneg ⟨hgx_pos.le, hgx_lt1.le⟩ hx_pos hx_Ioo.2) hδ.le).mp hkl
    have hH_mul : (g x - q₀) * slope H q₀ (g x) = H (g x) - H q₀ := by
      rw [slope_def_field]
      rcases eq_or_ne (g x) q₀ with hgx_eq | hgx_ne
      · simp [hgx_eq]
      · exact mul_div_cancel₀ _ (sub_ne_zero.mpr hgx_ne)
    have hident : (g x - q₀) * D x = binaryKLReal q₀ x - binaryKLReal q₀ p₀ := by
      have hsub_kl : binaryKLReal (g x) x - binaryKLReal q₀ x =
          (H (g x) - H q₀) - (g x - q₀) * (Real.log x - Real.log (1 - x)) := by
        rw [binaryKLReal_eq_mul_log hx_pos hx_Ioo.2 (g x),
          binaryKLReal_eq_mul_log hx_pos hx_Ioo.2 q₀]
        dsimp [H]
        ring
      have hcalc : (g x - q₀) * D x =
          (g x - q₀) * (Real.log x - Real.log (1 - x)) - (H (g x) - H q₀) := by
        dsimp [D]
        rw [mul_sub, hH_mul]
      linarith
    rw [eq_div_iff hDx, slope_def_field, slope_def_field]
    calc ((g x - q₀) / (x - p₀)) * D x
        = ((g x - q₀) * D x) / (x - p₀) := by ring
      _ = (binaryKLReal q₀ x - binaryKLReal q₀ p₀) / (x - p₀) := by rw [hident]
  have hfinal := hdiv_lim.congr' hslope_eq.symm
  rw [div_div] at hfinal
  exact hasDerivAt_iff_tendsto_slope.mpr hfinal

end BinaryKLMin

/-! ### Measure-theoretic KL-ball event probability minimization and Hu–Hong duality -/

section EventBall

variable {α : Type*} [MeasurableSpace α]

/-- The minimum probability of a measurable event `s` over all probability measures `Q` within
Kullback–Leibler divergence `δ` of a reference measure `Qbar`. -/
noncomputable def klEventMin (Qbar : Measure α) (s : Set α) (δ : ℝ) : ℝ :=
  sInf {u : ℝ | ∃ Q : Measure α, IsProbabilityMeasure Q ∧
    klDiv Q Qbar ≤ ENNReal.ofReal δ ∧ u = Q.real s}

/-- Definitional unfolding of `InformationTheory.klEventMin`. -/
theorem klEventMin_def (Qbar : Measure α) (s : Set α) (δ : ℝ) :
    klEventMin Qbar s δ =
      sInf {u : ℝ | ∃ Q : Measure α, IsProbabilityMeasure Q ∧
        klDiv Q Qbar ≤ ENNReal.ofReal δ ∧ u = Q.real s} := by rfl

private lemma klEventMin_set_nonempty (Qbar : Measure α) [IsProbabilityMeasure Qbar]
    (s : Set α) (δ : ℝ) :
    ({u : ℝ | ∃ Q : Measure α, IsProbabilityMeasure Q ∧
      klDiv Q Qbar ≤ ENNReal.ofReal δ ∧ u = Q.real s}).Nonempty :=
  ⟨Qbar.real s, Qbar, inferInstance, by simp, rfl⟩

private lemma klEventMin_set_bddBelow (Qbar : Measure α) (s : Set α) (δ : ℝ) :
    BddBelow {u : ℝ | ∃ Q : Measure α, IsProbabilityMeasure Q ∧
      klDiv Q Qbar ≤ ENNReal.ofReal δ ∧ u = Q.real s} :=
  ⟨0, fun _ ⟨_, _, _, hu⟩ ↦ hu ▸ measureReal_nonneg⟩

private lemma two_piece_klFun_eq {q p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    p₀ * klFun (q / p₀) + (1 - p₀) * klFun ((1 - q) / (1 - p₀)) = binaryKLReal q p₀ := by
  have h1p : 0 < 1 - p₀ := sub_pos.mpr hp1
  rw [klFun_apply, klFun_apply, binaryKLReal]
  by_cases hq0 : q = 0 <;> by_cases hq1 : 1 - q = 0
  · linarith
  · simp only [hq0, zero_div, Real.log_zero, mul_zero, sub_zero]
    field_simp [h1p.ne']
    ring
  · have hq_eq : q = 1 := by linarith
    subst hq_eq
    simp only [sub_self, zero_div, Real.log_zero, mul_zero, add_zero, sub_zero]
    field_simp [hp0.ne']
    ring
  · field_simp [hp0.ne', h1p.ne']
    ring

private lemma exists_isProbabilityMeasure_binaryKLMin (Qbar : Measure α)
    [IsProbabilityMeasure Qbar] {s : Set α} (hs : MeasurableSet s) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ Q : Measure α, IsProbabilityMeasure Q ∧
      klDiv Q Qbar ≤ ENNReal.ofReal δ ∧ Q.real s = binaryKLMin (Qbar.real s) δ := by
  set p₀ := Qbar.real s
  have hp0 : 0 ≤ p₀ := measureReal_nonneg
  have hp1 : p₀ ≤ 1 := measureReal_le_one
  rcases hp0.eq_or_lt with hp0_eq | hp0_pos
  · refine ⟨Qbar, inferInstance, by simp, ?_⟩
    have hp0_eq' : p₀ = 0 := hp0_eq.symm
    rw [hp0_eq', binaryKLMin_eq_zero_of_le_zero le_rfl]
    exact hp0_eq'
  · rcases hp1.eq_or_lt with hp1_eq | hp1_lt
    · refine ⟨Qbar, inferInstance, by simp, ?_⟩
      have hp1_eq' : p₀ = 1 := hp1_eq
      rw [hp1_eq', binaryKLMin_one_left]
      exact hp1_eq'
    · set q := binaryKLMin p₀ δ
      have hq0 : 0 ≤ q := binaryKLMin_nonneg p₀ δ
      have hq1 : q ≤ 1 := binaryKLMin_le_one p₀ δ
      have h1p : 0 < 1 - p₀ := sub_pos.mpr hp1_lt
      let w : α → ℝ := fun x ↦
        s.indicator (fun _ ↦ q / p₀) x + sᶜ.indicator (fun _ ↦ (1 - q) / (1 - p₀)) x
      let f : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x)
      have hw_meas : Measurable w :=
        (measurable_const.indicator hs).add (measurable_const.indicator hs.compl)
      have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp hw_meas
      have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ by
        by_cases hx : x ∈ s
        · simp [w, hx, div_nonneg hq0 hp0_pos.le]
        · simp [w, hx, div_nonneg (sub_nonneg.mpr hq1) h1p.le]
      have hQbar_s : Qbar s = ENNReal.ofReal p₀ :=
        (ENNReal.ofReal_toReal (measure_ne_top Qbar s)).symm
      have hQbar_sc : Qbar sᶜ = ENNReal.ofReal (1 - p₀) := by
        rw [← probReal_compl_eq_one_sub hs]
        exact (ENNReal.ofReal_toReal (measure_ne_top Qbar sᶜ)).symm
      have hQs_lint : ∫⁻ x in s, f x ∂Qbar = ENNReal.ofReal q := by
        have hcongr : Set.EqOn f (fun _ ↦ ENNReal.ofReal (q / p₀)) s := fun x hx ↦ by
          simp [f, w, hx]
        rw [setLIntegral_congr_fun hs hcongr, setLIntegral_const, hQbar_s,
          ← ENNReal.ofReal_mul (div_nonneg hq0 hp0_pos.le), div_mul_cancel₀ q hp0_pos.ne']
      have hQsc_lint : ∫⁻ x in sᶜ, f x ∂Qbar = ENNReal.ofReal (1 - q) := by
        have hcongr : Set.EqOn f (fun _ ↦ ENNReal.ofReal ((1 - q) / (1 - p₀))) sᶜ :=
          fun x hx ↦ by
            have hx' : x ∉ s := hx
            simp [f, w, hx, hx']
        rw [setLIntegral_congr_fun hs.compl hcongr, setLIntegral_const, hQbar_sc,
          ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hq1) h1p.le),
          div_mul_cancel₀ (1 - q) h1p.ne']
      let Q : Measure α := Qbar.withDensity f
      have hQ_prob : IsProbabilityMeasure Q := by
        constructor
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← lintegral_add_compl f hs, hQs_lint, hQsc_lint,
          ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)]
        norm_num
      have hQ_real : Q.real s = q := by
        rw [measureReal_def, withDensity_apply f hs, hQs_lint, ENNReal.toReal_ofReal hq0]
      have hkl : klDiv Q Qbar ≤ ENNReal.ofReal δ := by
        have hQQbar : Q ≪ Qbar := withDensity_absolutelyContinuous Qbar f
        have hrn : Q.rnDeriv Qbar =ᵐ[Qbar] f := Measure.rnDeriv_withDensity Qbar hf_meas
        have hae : (fun x ↦ ENNReal.ofReal (klFun (Q.rnDeriv Qbar x).toReal)) =ᵐ[Qbar]
            fun x ↦ ENNReal.ofReal (klFun (w x)) := by
          filter_upwards [hrn] with x hx
          rw [hx, ENNReal.toReal_ofReal (hw_nonneg x)]
        have hs_kl : ∫⁻ x in s, ENNReal.ofReal (klFun (w x)) ∂Qbar =
            ENNReal.ofReal (p₀ * klFun (q / p₀)) := by
          have hcongr : Set.EqOn (fun x ↦ ENNReal.ofReal (klFun (w x)))
              (fun _ ↦ ENNReal.ofReal (klFun (q / p₀))) s := fun x hx ↦ by
            simp [w, hx]
          rw [setLIntegral_congr_fun hs hcongr, setLIntegral_const, hQbar_s,
            ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg hq0 hp0_pos.le)), mul_comm]
        have hsc_kl : ∫⁻ x in sᶜ, ENNReal.ofReal (klFun (w x)) ∂Qbar =
            ENNReal.ofReal ((1 - p₀) * klFun ((1 - q) / (1 - p₀))) := by
          have hcongr : Set.EqOn (fun x ↦ ENNReal.ofReal (klFun (w x)))
              (fun _ ↦ ENNReal.ofReal (klFun ((1 - q) / (1 - p₀)))) sᶜ := fun x hx ↦ by
            have hx' : x ∉ s := hx
            simp [w, hx, hx']
          rw [setLIntegral_congr_fun hs.compl hcongr, setLIntegral_const, hQbar_sc,
            ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg (sub_nonneg.mpr hq1) h1p.le)),
            mul_comm]
        rw [klDiv_eq_lintegral_klFun_of_ac hQQbar, lintegral_congr_ae hae,
          ← lintegral_add_compl _ hs, hs_kl, hsc_kl,
          ← ENNReal.ofReal_add (mul_nonneg hp0_pos.le (klFun_nonneg (div_nonneg hq0 hp0_pos.le)))
            (mul_nonneg h1p.le (klFun_nonneg (div_nonneg (sub_nonneg.mpr hq1) h1p.le))),
          two_piece_klFun_eq hp0_pos hp1_lt,
          ← binaryKL_eq_ofReal_binaryKLReal ⟨hq0, hq1⟩ hp0_pos hp1_lt]
        exact binaryKL_binaryKLMin_le hp0 hp1 hδ
      exact ⟨Q, hQ_prob, hkl, hQ_real⟩

/-- Reduction of the measure-theoretic KL-ball event probability minimization `klEventMin Qbar s δ`
to the scalar binary KL projection `binaryKLMin (Qbar.real s) δ`. -/
theorem klEventMin_eq_binaryKLMin (Qbar : Measure α) [IsProbabilityMeasure Qbar]
    {s : Set α} (hs : MeasurableSet s) {δ : ℝ} (hδ : 0 ≤ δ) :
    klEventMin Qbar s δ = binaryKLMin (Qbar.real s) δ := by
  have hp : Qbar.real s ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hle : binaryKLMin (Qbar.real s) δ ≤ klEventMin Qbar s δ := by
    rw [klEventMin_def]
    refine le_csInf (klEventMin_set_nonempty Qbar s δ) fun u ⟨Q, hQ, hkl, hu⟩ ↦ ?_
    subst hu
    have hq : Q.real s ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    rw [binaryKLMin_of_mem_Icc hp δ]
    exact csInf_le (binaryKLMin_set_bddBelow hp δ)
      ⟨hq, (binaryKL_measureReal_le_klDiv Q Qbar hs).trans hkl⟩
  obtain ⟨Q, hQ, hkl, hQs⟩ := exists_isProbabilityMeasure_binaryKLMin Qbar hs hδ
  have hge : klEventMin Qbar s δ ≤ binaryKLMin (Qbar.real s) δ := by
    rw [klEventMin_def]
    exact csInf_le (klEventMin_set_bddBelow Qbar s δ) ⟨Q, hQ, hkl, hQs.symm⟩
  exact le_antisymm hge hle

/-- Attainment of `klEventMin Qbar s δ` by a probability measure `Q` in the KL ball. -/
theorem exists_isProbabilityMeasure_klEventMin (Qbar : Measure α) [IsProbabilityMeasure Qbar]
    {s : Set α} (hs : MeasurableSet s) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ Q : Measure α, IsProbabilityMeasure Q ∧
      klDiv Q Qbar ≤ ENNReal.ofReal δ ∧ Q.real s = klEventMin Qbar s δ := by
  obtain ⟨Q, hQ, hkl, hQs⟩ := exists_isProbabilityMeasure_binaryKLMin Qbar hs hδ
  exact ⟨Q, hQ, hkl, hQs.trans (klEventMin_eq_binaryKLMin Qbar hs hδ).symm⟩

private lemma huHong_weak_duality (Qbar Q : Measure α) [IsProbabilityMeasure Qbar]
    [IsProbabilityMeasure Q] {s : Set α} (hs : MeasurableSet s) {δ : ℝ} (hδ : 0 < δ)
    (hkl : klDiv Q Qbar ≤ ENNReal.ofReal δ) (lam : ℝ) (hlam : lam < 0) :
    lam * (δ + Real.log (1 + Qbar.real s * (Real.exp (1 / lam) - 1))) ≤ Q.real s := by
  set p := Qbar.real s
  set q := Q.real s
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  have hkl' : binaryKL ⟨q, hq0, hq1⟩ ⟨p, hp0, hp1⟩ ≤ ENNReal.ofReal δ :=
    (binaryKL_measureReal_le_klDiv Q Qbar hs).trans hkl
  rcases hp0.eq_or_lt with hp0_eq | hp0_pos
  · have hp_zero : p = 0 := hp0_eq.symm
    rw [hp_zero, zero_mul, add_zero, Real.log_one, add_zero]
    have hneg : lam * δ < 0 := mul_neg_of_neg_of_pos hlam hδ
    linarith
  · rcases hp1.eq_or_lt with hp1_eq | hp1_lt
    · have hq_eq : (⟨q, hq0, hq1⟩ : unitInterval) = 1 := by
        by_contra hne
        have htop := binaryKL_one_right ⟨q, hq0, hq1⟩
        rw [ite_eq_right hne] at htop
        have hp_one : (⟨p, hp0, hp1⟩ : unitInterval) = 1 := Subtype.ext hp1_eq
        rw [hp_one, htop] at hkl'
        exact absurd hkl' (not_le.mpr ENNReal.ofReal_lt_top)
      have hq_one : q = 1 := congrArg Subtype.val hq_eq
      have harg : 1 + 1 * (Real.exp (1 / lam) - 1) = Real.exp (1 / lam) := by ring
      rw [hp1_eq, hq_one, harg, Real.log_exp, mul_add, mul_div_cancel₀ (1 : ℝ) hlam.ne]
      have hneg : lam * δ < 0 := mul_neg_of_neg_of_pos hlam hδ
      linarith
    · set t := 1 / lam
      set Z := 1 + p * (Real.exp t - 1)
      have h1p : 0 < 1 - p := sub_pos.mpr hp1_lt
      have hexp : 0 < Real.exp t := Real.exp_pos t
      have hZ_eq : Z = p * Real.exp t + (1 - p) := by dsimp [Z]; ring
      have hZ_pos : 0 < Z := by rw [hZ_eq]; positivity
      set r := p * Real.exp t / Z
      have hr0 : 0 < r := div_pos (mul_pos hp0_pos hexp) hZ_pos
      have hr1 : r < 1 := by
        rw [div_lt_one hZ_pos, hZ_eq]
        linarith
      have h1r : 1 - r = (1 - p) / Z := by
        rw [eq_div_iff hZ_pos.ne', sub_mul, one_mul]
        dsimp [r]
        rw [div_mul_cancel₀ _ hZ_pos.ne', hZ_eq]
        ring
      have hlog_r : Real.log r = Real.log p + t - Real.log Z := by
        dsimp [r]
        rw [Real.log_div (mul_pos hp0_pos hexp).ne' hZ_pos.ne',
          Real.log_mul hp0_pos.ne' hexp.ne', Real.log_exp]
      have hlog_1r : Real.log (1 - r) = Real.log (1 - p) - Real.log Z := by
        rw [h1r, Real.log_div h1p.ne' hZ_pos.ne']
      have hdiff : binaryKLReal q p - binaryKLReal q r = q * t - Real.log Z := by
        rw [binaryKLReal_eq_mul_log hp0_pos hp1_lt q,
          binaryKLReal_eq_mul_log hr0 hr1 q, hlog_r, hlog_1r]
        ring
      have hkl_le : binaryKLReal q p ≤ δ := by
        rw [binaryKL_eq_ofReal_binaryKLReal ⟨hq0, hq1⟩ hp0_pos hp1_lt] at hkl'
        exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hkl'
      have hkl_r_nonneg : 0 ≤ binaryKLReal q r := binaryKLReal_nonneg ⟨hq0, hq1⟩ hr0 hr1
      have hineq : q * t ≤ δ + Real.log Z := by linarith
      have hmul : lam * (δ + Real.log Z) ≤ lam * (q * t) :=
        mul_le_mul_of_nonpos_left hineq hlam.le
      have hcancel : lam * (q * t) = q := by
        dsimp [t]
        field_simp [hlam.ne]
      linarith

/-- **Hu–Hong (2012) exponential dual representation** for the minimum probability of a measurable
event `s` over a KL ball of radius `δ > 0`. -/
theorem klEventMin_eq_iSup_neg (Qbar : Measure α) [IsProbabilityMeasure Qbar]
    {s : Set α} (hs : MeasurableSet s) {δ : ℝ} (hδ : 0 < δ) (hQ1 : Qbar.real s < 1) :
    klEventMin Qbar s δ =
      ⨆ lam : {t : ℝ // t < 0},
        lam.val * (δ + Real.log (1 + Qbar.real s * (Real.exp (1 / lam.val) - 1))) := by
  let dualObj : {t : ℝ // t < 0} → ℝ := fun lam ↦
    lam.val * (δ + Real.log (1 + Qbar.real s * (Real.exp (1 / lam.val) - 1)))
  change klEventMin Qbar s δ = ⨆ lam : {t : ℝ // t < 0}, dualObj lam
  obtain ⟨Q, hQ, hkl, hQs⟩ := exists_isProbabilityMeasure_klEventMin Qbar hs hδ.le
  have hweak : ∀ lam : {t : ℝ // t < 0}, dualObj lam ≤ klEventMin Qbar s δ := fun lam ↦
    hQs ▸ huHong_weak_duality Qbar Q hs hδ hkl lam.val lam.property
  have hbdd : BddAbove (Set.range dualObj) :=
    ⟨klEventMin Qbar s δ, fun _ ⟨lam, hlam⟩ ↦ hlam ▸ hweak lam⟩
  refine le_antisymm ?_ (ciSup_le hweak)
  rw [klEventMin_eq_binaryKLMin Qbar hs hδ.le]
  set p₀ := Qbar.real s
  have hp0 : 0 ≤ p₀ := measureReal_nonneg
  rcases le_or_gt (-Real.log (1 - p₀)) δ with hlog | hlog
  · rw [binaryKLMin_eq_zero_of_neg_log_le hp0 hQ1 hlog]
    by_contra hlt
    push Not at hlt
    have hsup_neg : ⨆ lam : {t : ℝ // t < 0}, dualObj lam < 0 := hlt
    set b := ⨆ lam : {t : ℝ // t < 0}, dualObj lam
    set t₀ := b / (2 * δ)
    have ht₀ : t₀ < 0 := div_neg_of_neg_of_pos hsup_neg (by positivity)
    have harg_le : 1 + p₀ * (Real.exp (1 / t₀) - 1) ≤ 1 := by
      have hexp_le : Real.exp (1 / t₀) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one ht₀.le)
      nlinarith
    have harg_pos : 0 < 1 + p₀ * (Real.exp (1 / t₀) - 1) := by
      have h1p : 0 < 1 - p₀ := sub_pos.mpr hQ1
      have hexp_pos : 0 < Real.exp (1 / t₀) := Real.exp_pos _
      nlinarith
    have hlog_le : Real.log (1 + p₀ * (Real.exp (1 / t₀) - 1)) ≤ 0 :=
      Real.log_nonpos harg_pos.le harg_le
    have hdual_ge : t₀ * δ ≤ dualObj ⟨t₀, ht₀⟩ := by
      dsimp [dualObj]
      nlinarith
    have ht₀δ : b < t₀ * δ := by
      have hmul : t₀ * δ = b / 2 := by
        dsimp [t₀]; field_simp [hδ.ne']
      linarith
    exact absurd (ht₀δ.trans_le (hdual_ge.trans (le_ciSup hbdd ⟨t₀, ht₀⟩))) (lt_irrefl b)
  · have hp0_pos : 0 < p₀ := by
      by_contra hle
      have hp0_zero : p₀ = 0 := le_antisymm (not_lt.mp hle) hp0
      rw [hp0_zero, sub_zero, Real.log_one, neg_zero] at hlog
      linarith
    set q := binaryKLMin p₀ δ
    have hq0 : 0 < q := binaryKLMin_pos hp0_pos hQ1 hδ.le hlog
    have hqp : q < p₀ := binaryKLMin_lt_self hp0_pos hQ1 hδ
    have hq1 : q < 1 := hqp.trans hQ1
    have hkl_eq : binaryKLReal q p₀ = δ := by
      have hkl' := binaryKL_binaryKLMin_eq hp0_pos hQ1 hδ.le hlog
      rw [binaryKL_eq_ofReal_binaryKLReal ⟨hq0.le, hq1.le⟩ hp0_pos hQ1] at hkl'
      exact (ENNReal.ofReal_eq_ofReal_iff
        (binaryKLReal_nonneg ⟨hq0.le, hq1.le⟩ hp0_pos hQ1) hδ.le).mp hkl'
    set ratio := (q * (1 - p₀)) / ((1 - q) * p₀)
    have hratio_pos : 0 < ratio :=
      div_pos (mul_pos hq0 (sub_pos.mpr hQ1)) (mul_pos (sub_pos.mpr hq1) hp0_pos)
    have hratio_lt1 : ratio < 1 := by
      rw [div_lt_one (mul_pos (sub_pos.mpr hq1) hp0_pos)]
      nlinarith
    have hlog_neg : Real.log ratio < 0 := Real.log_neg hratio_pos hratio_lt1
    set lam₀ : ℝ := (Real.log ratio)⁻¹
    have hlam₀ : lam₀ < 0 := inv_neg_iff.mpr hlog_neg
    refine le_trans ?_ (le_ciSup hbdd ⟨lam₀, hlam₀⟩)
    dsimp [dualObj]
    have hinv_lam : 1 / lam₀ = Real.log ratio := by simp [lam₀]
    have hexp_lam : Real.exp (1 / lam₀) = ratio := by rw [hinv_lam, Real.exp_log hratio_pos]
    have h1p_eq : 1 + p₀ * (Real.exp (1 / lam₀) - 1) = (1 - p₀) / (1 - q) := by
      rw [hexp_lam]
      dsimp [ratio]
      have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
      have hp0_ne : p₀ ≠ 0 := hp0_pos.ne'
      field_simp
      ring
    have hlog_1p : Real.log (1 + p₀ * (Real.exp (1 / lam₀) - 1)) =
        -Real.log ((1 - q) / (1 - p₀)) := by
      rw [h1p_eq, ← Real.log_inv, inv_div]
    have hsum_eq : δ + Real.log (1 + p₀ * (Real.exp (1 / lam₀) - 1)) = q * Real.log ratio := by
      rw [← hkl_eq, binaryKLReal, hlog_1p]
      have hratio_div : ratio = (q / p₀) / ((1 - q) / (1 - p₀)) := by
        dsimp [ratio]
        have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
        have hp0_ne : p₀ ≠ 0 := hp0_pos.ne'
        have h1p_ne : 1 - p₀ ≠ 0 := (sub_pos.mpr hQ1).ne'
        field_simp
      rw [hratio_div, Real.log_div (div_pos hq0 hp0_pos).ne'
        (div_pos (sub_pos.mpr hq1) (sub_pos.mpr hQ1)).ne']
      ring
    rw [hsum_eq]
    dsimp only [lam₀]
    have hlog_ne : Real.log ratio ≠ 0 := hlog_neg.ne
    field_simp
    exact le_rfl

end EventBall

/-! ### Scaled two-point (Bernoulli) KL-ball expectation minimization -/

section BernoulliBall

/-- Scaling the support `{true, false}` of a Bernoulli measure to `{a, 0}` with `a ≠ 0`
preserves Kullback–Leibler divergence. -/
theorem klDiv_bernoulliMeasure_scaled {a : ℝ} (ha : a ≠ 0) (p q : unitInterval) :
    klDiv (ProbabilityTheory.bernoulliMeasure a 0 p)
      (ProbabilityTheory.bernoulliMeasure a 0 q) = binaryKL p q := by
  let f : Bool → ℝ := fun b ↦ if b then a else 0
  let g : ℝ → Bool := fun x ↦ if x = a then true else false
  have hf : Measurable f := fun _ _ ↦ trivial
  have hg : Measurable g :=
    Measurable.ite (measurableSet_singleton a) measurable_const measurable_const
  have hmap_f (r : unitInterval) :
      (ProbabilityTheory.bernoulliMeasure true false r).map f =
        ProbabilityTheory.bernoulliMeasure a 0 r := by
    rw [ProbabilityTheory.map_bernoulliMeasure' true false hf r]
    simp [f]
  have hmap_g (r : unitInterval) :
      (ProbabilityTheory.bernoulliMeasure a 0 r).map g =
        ProbabilityTheory.bernoulliMeasure true false r := by
    rw [ProbabilityTheory.map_bernoulliMeasure' a 0 hg r]
    simp [g, ha.symm]
  refine le_antisymm ?_ ?_
  · rw [← hmap_f p, ← hmap_f q, binaryKL_def]
    exact klDiv_map_le _ _ hf
  · rw [binaryKL_def, ← hmap_g p, ← hmap_g q]
    exact klDiv_map_le _ _ hg

/-- Any probability measure `P` on `ℝ` within finite KL divergence `δ` of
`bernoulliMeasure a 0 pbar` (for `a > 0` and any `pbar : unitInterval`) is itself a scaled
Bernoulli measure `bernoulliMeasure a 0 p` with `binaryKL p pbar ≤ ENNReal.ofReal δ`. -/
theorem exists_eq_bernoulliMeasure_of_klDiv_le {a : ℝ} (ha : 0 < a) {pbar : unitInterval}
    {P : Measure ℝ} [IsProbabilityMeasure P]
    {δ : ℝ} (hP : klDiv P (ProbabilityTheory.bernoulliMeasure a 0 pbar) ≤ ENNReal.ofReal δ) :
    ∃ p : unitInterval, P = ProbabilityTheory.bernoulliMeasure a 0 p ∧
      binaryKL p pbar ≤ ENNReal.ofReal δ := by
  set Qbar := ProbabilityTheory.bernoulliMeasure a 0 pbar
  have hfin : klDiv P Qbar ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP
  obtain ⟨hPQ, -⟩ := klDiv_ne_top_iff.mp hfin
  set supp : Set ℝ := {a, 0}
  have hsupp_meas : MeasurableSet supp :=
    (measurableSet_singleton a).union (measurableSet_singleton 0)
  have hQbar_compl : Qbar suppᶜ = 0 := by
    refine ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem pbar hsupp_meas.compl ?_ ?_
    · simp [supp]
    · simp [supp]
  have hP_compl : P suppᶜ = 0 := hPQ hQbar_compl
  have hP_sub_compl : ∀ {t : Set ℝ}, t ⊆ suppᶜ → P t = 0 := fun ht ↦
    measure_mono_null ht hP_compl
  let p : unitInterval := ⟨P.real {a}, measureReal_nonneg, measureReal_le_one⟩
  have hP_eq_a : ∀ {t : Set ℝ}, MeasurableSet t → a ∈ t → (0 : ℝ) ∉ t → P t = P {a} := by
    intro t ht hat h0t
    have hsub : t \ {a} ⊆ suppᶜ := by
      intro x ⟨hxt, hxa⟩
      simp only [supp, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨hxa, fun hx0 ↦ h0t (hx0 ▸ hxt)⟩
    have hdiff0 : P (t \ {a}) = 0 := hP_sub_compl hsub
    have hinter : t ∩ {a} = {a} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hat)
    rw [← measure_inter_add_sdiff t (measurableSet_singleton a), hinter, hdiff0, add_zero]
  have hp_coe : (unitInterval.toNNReal p : ℝ≥0∞) = P {a} := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (P.real {a}) = P {a}
    exact ENNReal.ofReal_toReal (measure_ne_top P {a})
  have hP_eq : P = ProbabilityTheory.bernoulliMeasure a 0 p := by
    refine ProbabilityTheory.eq_bernoulliMeasure ?_ ?_ ?_ ?_
    · intro t ht hat h0t
      have htc_sub : tᶜ ⊆ suppᶜ := by
        intro x hxt
        simp only [supp, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun hxa ↦ hxt (hxa ▸ hat), fun hx0 ↦ hxt (hx0 ▸ h0t)⟩
      have htc0 : P tᶜ = 0 := hP_sub_compl htc_sub
      have huniv : P t + P tᶜ = 1 := by
        rw [← measure_union disjoint_compl_right ht.compl, Set.union_compl_self, measure_univ]
      rw [htc0, add_zero] at huniv
      exact huniv
    · intro t ht hat h0t
      rw [hP_eq_a ht hat h0t, hp_coe]
    · intro t ht hat h0t
      have htc : P tᶜ = (unitInterval.toNNReal p : ℝ≥0∞) := by
        rw [hP_eq_a ht.compl hat (not_not.mpr h0t), hp_coe]
      have huniv : P t + P tᶜ = 1 := by
        rw [← measure_union disjoint_compl_right ht.compl, Set.union_compl_self, measure_univ]
      have hunit : (unitInterval.toNNReal p : ℝ≥0∞) +
          (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]
      rw [htc, add_comm] at huniv
      exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp (huniv.trans hunit.symm)
    · intro t _ hat h0t
      refine hP_sub_compl fun x hxt ↦ ?_
      simp only [supp, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun hxa ↦ hat (hxa ▸ hxt), fun hx0 ↦ h0t (hx0 ▸ hxt)⟩
  refine ⟨p, hP_eq, ?_⟩
  rw [← klDiv_bernoulliMeasure_scaled ha.ne' p pbar, ← hP_eq]
  exact hP

private lemma integral_id_bernoulliMeasure (a : ℝ) (p : unitInterval) :
    ∫ x, x ∂(ProbabilityTheory.bernoulliMeasure a 0 p) = a * (p : ℝ) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure a 0 p (fun x : ℝ ↦ x)]
  simp [mul_comm]

/-- Attainment of the minimum expectation `a * binaryKLMin (pbar : ℝ) δ` over the KL ball around
`bernoulliMeasure a 0 pbar`. -/
theorem exists_isProbabilityMeasure_min_integral_bernoulliMeasure {a : ℝ} (ha : 0 < a)
    (pbar : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      klDiv P (ProbabilityTheory.bernoulliMeasure a 0 pbar) ≤ ENNReal.ofReal δ ∧
      ∫ x, x ∂P = a * binaryKLMin (pbar : ℝ) δ := by
  let p : unitInterval :=
    ⟨binaryKLMin (pbar : ℝ) δ, binaryKLMin_nonneg _ _, binaryKLMin_le_one _ _⟩
  refine ⟨ProbabilityTheory.bernoulliMeasure a 0 p, inferInstance, ?_, ?_⟩
  · rw [klDiv_bernoulliMeasure_scaled ha.ne' p pbar]
    exact binaryKL_binaryKLMin_le (unitInterval.nonneg pbar) (unitInterval.le_one pbar) hδ
  · rw [integral_id_bernoulliMeasure]

/-- Minimum expectation `sInf {∫ x ∂P | klDiv P (bernoulliMeasure a 0 pbar) ≤ ENNReal.ofReal δ}`
equals `a * binaryKLMin (pbar : ℝ) δ`. -/
theorem sInf_integral_bernoulliMeasure_klBall {a : ℝ} (ha : 0 < a) (pbar : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    sInf {u : ℝ | ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      klDiv P (ProbabilityTheory.bernoulliMeasure a 0 pbar) ≤ ENNReal.ofReal δ ∧
      u = ∫ x, x ∂P} = a * binaryKLMin (pbar : ℝ) δ := by
  set S := {u : ℝ | ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
    klDiv P (ProbabilityTheory.bernoulliMeasure a 0 pbar) ≤ ENNReal.ofReal δ ∧
    u = ∫ x, x ∂P}
  obtain ⟨P_min, hP_min, hkl_min, hint_min⟩ :=
    exists_isProbabilityMeasure_min_integral_bernoulliMeasure ha pbar hδ
  have hmem : a * binaryKLMin (pbar : ℝ) δ ∈ S := ⟨P_min, hP_min, hkl_min, hint_min.symm⟩
  have hlow : a * binaryKLMin (pbar : ℝ) δ ∈ lowerBounds S := by
    intro u ⟨P, hP, hkl, hu⟩
    obtain ⟨p, rfl, hbp⟩ := exists_eq_bernoulliMeasure_of_klDiv_le ha hkl
    rw [hu, integral_id_bernoulliMeasure]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    have hpbar : (pbar : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨unitInterval.nonneg pbar, unitInterval.le_one pbar⟩
    rw [binaryKLMin_of_mem_Icc hpbar δ]
    exact csInf_le (binaryKLMin_set_bddBelow hpbar δ)
      ⟨⟨unitInterval.nonneg p, unitInterval.le_one p⟩, hbp⟩
  exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

end BernoulliBall

end InformationTheory
