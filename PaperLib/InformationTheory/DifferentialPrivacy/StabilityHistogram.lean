module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalProbability

/-!
# Stability-Based Differentially Private Histograms

This module formalizes the stability-based private histogram mechanism over countable collections of
pairwise disjoint measurable bins on an arbitrary domain, using thresholded truncated Laplace
perturbation on nonzero bins and zero-suppression of empty or unit-count bins.

## Main declarations

- `InformationTheory.empiricalBinCount`, `InformationTheory.empiricalBinFreq`: empirical bin counts
  and normalized bin frequencies for a sequence of bins `h : K → Set X` and a dataset
  `S : Fin n → X`.
- `InformationTheory.stabilityHistogramScale`, `InformationTheory.stabilityHistogramRadius`,
  `InformationTheory.stabilityHistogramThreshold`,
  `InformationTheory.stabilityHistogramActiveBins`, `InformationTheory.stabilityHistogramCoord`,
  `InformationTheory.stabilityHistogram`: explicit stability-based histogram mechanism returning
  a probability measure on `K → ℝ`.
- `InformationTheory.empiricalBinCount_zero`, `InformationTheory.empiricalBinFreq_zero`,
  `InformationTheory.stabilityHistogramActiveBins_zero`,
  `InformationTheory.stabilityHistogramCoord_zero`,
  `InformationTheory.stabilityHistogram_zero_of_lt`: empty-sample `@[simp]` normal forms.
- `InformationTheory.isProbabilityMeasure_stabilityHistogram`: probability-measure normalization.
- `InformationTheory.measurable_stabilityHistogram`: Giry measurability of the histogram kernel
  for countable measurable bin families.
- `InformationTheory.isDifferentiallyPrivate_stabilityHistogram`: $(\varepsilon, \delta)$-DP via
  `InformationTheory.IsApproxIndistinguishable.pi_of_isProbabilityMeasure` over the union of
  active bins of adjacent datasets (only two coordinates can change, avoiding any union bound
  over `K`).
- `InformationTheory.stabilityHistogram_accuracy_ge`: simultaneous $\ell_\infty$ accuracy bound
  $\forall k, |f_k - c_k(S)| \le \alpha$ with probability at least $1 - \beta$ whenever
  $n \ge \max\{1, \lceil 18 \ln(1 / (\beta \delta)) / (\alpha \varepsilon) \rceil\}$.
- `InformationTheory.exists_stabilityHistogram_witness` and
  `InformationTheory.not_isDifferentiallyPrivate_empiricalBinFreq`: positive non-vacuity and
  negative empirical-histogram privacy witnesses.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Empirical bin counts, parameters, and stability histogram mechanism -/

section Definitions

variable {X K : Type*}

/-- Empirical count of samples in `S : Fin n → X` falling into bin `h k`. -/
@[expose] noncomputable def empiricalBinCount (h : K → Set X) {n : ℕ} (S : Fin n → X) (k : K) :
    ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun i : Fin n ↦ S i ∈ h k).card

/-- Unfolding formula for `InformationTheory.empiricalBinCount`. -/
lemma empiricalBinCount_def (h : K → Set X) {n : ℕ} (S : Fin n → X) (k : K) :
    empiricalBinCount h S k =
      let _ := Classical.propDecidable
      (Finset.univ.filter fun i : Fin n ↦ S i ∈ h k).card :=
  rfl

/-- Normalized empirical bin frequency $|\{i : S_i \in h_k\}| / n$. -/
@[expose] noncomputable def empiricalBinFreq (h : K → Set X) {n : ℕ} (S : Fin n → X) (k : K) :
    ℝ :=
  (empiricalBinCount h S k : ℝ) / (n : ℝ)

/-- Unfolding formula for `InformationTheory.empiricalBinFreq`. -/
lemma empiricalBinFreq_def (h : K → Set X) {n : ℕ} (S : Fin n → X) (k : K) :
    empiricalBinFreq h S k = (empiricalBinCount h S k : ℝ) / (n : ℝ) :=
  rfl

/-- Truncated Laplace scale `2 / (ε * n)` for the $(\varepsilon, \delta)$-private stability
histogram on `n` samples. -/
@[expose] noncomputable def stabilityHistogramScale (ε : ℝ) (n : ℕ) : ℝ :=
  2 / (ε * (n : ℝ))

/-- Unfolding formula for `InformationTheory.stabilityHistogramScale`. -/
lemma stabilityHistogramScale_def (ε : ℝ) (n : ℕ) :
    stabilityHistogramScale ε n = 2 / (ε * (n : ℝ)) :=
  rfl

/-- Truncated Laplace truncation radius
`(2 / (ε * n)) * Real.log (2 * (Real.exp (ε / 2) - 1) / δ + 1)` calibrated for composition across
up to two differing active bins. -/
@[expose] noncomputable def stabilityHistogramRadius (ε δ : ℝ) (n : ℕ) : ℝ :=
  stabilityHistogramScale ε n * Real.log (2 * (Real.exp (ε / 2) - 1) / δ + 1)

/-- Unfolding formula for `InformationTheory.stabilityHistogramRadius`. -/
lemma stabilityHistogramRadius_def (ε δ : ℝ) (n : ℕ) :
    stabilityHistogramRadius ε δ n =
      stabilityHistogramScale ε n * Real.log (2 * (Real.exp (ε / 2) - 1) / δ + 1) :=
  rfl

/-- Release threshold `1 / n + s` suppressing bins of empirical count `0` or `1` with probability
`1`. -/
@[expose] noncomputable def stabilityHistogramThreshold (ε δ : ℝ) (n : ℕ) : ℝ :=
  1 / (n : ℝ) + stabilityHistogramRadius ε δ n

/-- Unfolding formula for `InformationTheory.stabilityHistogramThreshold`. -/
lemma stabilityHistogramThreshold_def (ε δ : ℝ) (n : ℕ) :
    stabilityHistogramThreshold ε δ n = 1 / (n : ℝ) + stabilityHistogramRadius ε δ n :=
  rfl

/-- Finite set of active bin indices selected from the dataset `S : Fin n → X`. -/
@[expose] noncomputable def stabilityHistogramActiveBins (h : K → Set X) {n : ℕ}
    (S : Fin n → X) : Finset K :=
  let _ := Classical.propDecidable
  let _ := Classical.decEq K
  (Finset.univ : Finset (Fin n)).biUnion fun i ↦
    if hex : ∃ k : K, S i ∈ h k then {Classical.choose hex} else ∅

/-- Unfolding formula for `InformationTheory.stabilityHistogramActiveBins`. -/
lemma stabilityHistogramActiveBins_def (h : K → Set X) {n : ℕ} (S : Fin n → X) :
    stabilityHistogramActiveBins h S =
      let _ := Classical.propDecidable
      let _ := Classical.decEq K
      (Finset.univ : Finset (Fin n)).biUnion fun i ↦
        if hex : ∃ k : K, S i ∈ h k then {Classical.choose hex} else ∅ :=
  rfl

/-- Single-bin coordinate distribution of the thresholded truncated Laplace histogram mechanism. -/
@[expose] noncomputable def stabilityHistogramCoord (h : K → Set X) {n : ℕ} (ε δ : ℝ)
    (S : Fin n → X) (k : K) : Measure ℝ :=
  if 0 < empiricalBinCount h S k then
    (ProbabilityTheory.cond
      (TauCeti.Probability.laplaceMeasure (empiricalBinFreq h S k)
        (stabilityHistogramScale ε n))
      (Set.Icc (empiricalBinFreq h S k - stabilityHistogramRadius ε δ n)
        (empiricalBinFreq h S k + stabilityHistogramRadius ε δ n))).map
      (fun y ↦ if y ≤ stabilityHistogramThreshold ε δ n then 0 else y)
  else
    Measure.dirac 0

/-- Unfolding formula for `InformationTheory.stabilityHistogramCoord`. -/
lemma stabilityHistogramCoord_def (h : K → Set X) {n : ℕ} (ε δ : ℝ) (S : Fin n → X) (k : K) :
    stabilityHistogramCoord h ε δ S k =
      if 0 < empiricalBinCount h S k then
        (ProbabilityTheory.cond
          (TauCeti.Probability.laplaceMeasure (empiricalBinFreq h S k)
            (stabilityHistogramScale ε n))
          (Set.Icc (empiricalBinFreq h S k - stabilityHistogramRadius ε δ n)
            (empiricalBinFreq h S k + stabilityHistogramRadius ε δ n))).map
          (fun y ↦ if y ≤ stabilityHistogramThreshold ε δ n then 0 else y)
      else
        Measure.dirac 0 :=
  rfl

/-- Stability-based differentially private histogram mechanism on `K → ℝ`, using thresholded
truncated Laplace noise on active bins when `β + δ < 1` and a Bernoulli mixture of empirical and
zero vectors when `β + δ ≥ 1`. -/
@[expose] noncomputable def stabilityHistogram (h : K → Set X) {n : ℕ} (β ε δ : ℝ)
    (S : Fin n → X) : Measure (K → ℝ) :=
  if β + δ < 1 then
    let G := stabilityHistogramActiveBins h S
    (Measure.pi fun k : ↑G ↦ stabilityHistogramCoord h ε δ S k.val).map
      (fun v k ↦ let _ := Classical.propDecidable; if hk : k ∈ G then v ⟨k, hk⟩ else 0)
  else
    ENNReal.ofReal (1 - β) • Measure.dirac (empiricalBinFreq h S) +
      ENNReal.ofReal β • Measure.dirac 0

/-- Unfolding formula for `InformationTheory.stabilityHistogram`. -/
lemma stabilityHistogram_def (h : K → Set X) {n : ℕ} (β ε δ : ℝ) (S : Fin n → X) :
    stabilityHistogram h β ε δ S =
      if β + δ < 1 then
        let G := stabilityHistogramActiveBins h S
        (Measure.pi fun k : ↑G ↦ stabilityHistogramCoord h ε δ S k.val).map
          (fun v k ↦ let _ := Classical.propDecidable; if hk : k ∈ G then v ⟨k, hk⟩ else 0)
      else
        ENNReal.ofReal (1 - β) • Measure.dirac (empiricalBinFreq h S) +
          ENNReal.ofReal β • Measure.dirac 0 :=
  rfl

/-- Empirical bin counts vanish on the empty sample `Fin 0 → X`. -/
@[simp]
lemma empiricalBinCount_zero (h : K → Set X) (S : Fin 0 → X) (k : K) :
    empiricalBinCount h S k = 0 := by
  unfold empiricalBinCount
  simp

/-- Empirical bin frequencies vanish on the empty sample `Fin 0 → X`. -/
@[simp]
lemma empiricalBinFreq_zero (h : K → Set X) (S : Fin 0 → X) (k : K) :
    empiricalBinFreq h S k = 0 := by
  simp [empiricalBinFreq_def]

/-- Active bins are empty on the empty sample `Fin 0 → X`. -/
@[simp]
lemma stabilityHistogramActiveBins_zero (h : K → Set X) (S : Fin 0 → X) :
    stabilityHistogramActiveBins h S = ∅ := by
  unfold stabilityHistogramActiveBins
  simp

/-- Coordinate distribution collapses to `Measure.dirac 0` on the empty sample `Fin 0 → X`. -/
@[simp]
lemma stabilityHistogramCoord_zero (h : K → Set X) (ε δ : ℝ) (S : Fin 0 → X) (k : K) :
    stabilityHistogramCoord h ε δ S k = Measure.dirac 0 := by
  unfold stabilityHistogramCoord
  simp

/-- On the empty sample `Fin 0 → X` with `β + δ < 1`, `stabilityHistogram` equals
`Measure.dirac 0`. -/
@[simp]
lemma stabilityHistogram_zero_of_lt (h : K → Set X) {β ε δ : ℝ} (hsum : β + δ < 1)
    (S : Fin 0 → X) :
    stabilityHistogram h β ε δ S = Measure.dirac 0 := by
  unfold stabilityHistogram
  simp only [hsum, ↓reduceIte]
  have hfn : (fun (v : ↑(stabilityHistogramActiveBins h S) → ℝ) (k : K) ↦
      let _ := Classical.propDecidable
      if hk : k ∈ stabilityHistogramActiveBins h S then v ⟨k, hk⟩ else 0) =
      fun _ ↦ (0 : K → ℝ) := by
    ext v k
    simp [stabilityHistogramActiveBins_zero]
  have _ : IsEmpty ↑(stabilityHistogramActiveBins h S) := by
    rw [stabilityHistogramActiveBins_zero]
    exact Finset.isEmpty_coe_sort.mpr rfl
  have _ : ∀ k : ↑(stabilityHistogramActiveBins h S),
      IsProbabilityMeasure (stabilityHistogramCoord h ε δ S k.val) := fun k ↦ isEmptyElim k
  rw [hfn, Measure.map_const, measure_univ, one_smul]

end Definitions

/-! ### Private combinatorial and analytic helpers -/

section Helpers

variable {X K : Type*}

section CondLaplaceHelpers

open TauCeti.Probability

private lemma sensitivity_le_calibratedRadius {ε δ k m : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hk : 0 < k) (hm : 1 ≤ m) :
    k ≤ (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1) := by
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hterm : Real.exp ε - 1 ≤ m * (Real.exp ε - 1) / δ := by
    rw [show m * (Real.exp ε - 1) / δ = (m / δ) * (Real.exp ε - 1) by ring]
    exact le_mul_of_one_le_left hexp.le ((one_le_div hδ0).mpr (hδ1.trans hm))
  have hlog : ε ≤ Real.log (m * (Real.exp ε - 1) / δ + 1) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos ε) (by linarith)
  calc
    k = (k / ε) * ε := by field_simp [hε.ne']
    _ ≤ (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1) :=
      mul_le_mul_of_nonneg_left hlog (div_pos hk hε).le

private lemma sensitivity_le_radius {ε δ : ℝ} {n : ℕ}
    (hn : 0 < n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 / (n : ℝ) ≤ stabilityHistogramRadius ε δ n := by
  have hle := sensitivity_le_calibratedRadius (half_pos hε) hδ0 hδ1
    (by positivity : (0 : ℝ) < 1 / (n : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
  refine hle.trans_eq ?_
  unfold stabilityHistogramRadius stabilityHistogramScale; ring

private lemma integral_Icc_laplacePDFReal {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (μ : ℝ) :
    ∫ y in Icc (μ - s) (μ + s), laplacePDFReal μ b y = 1 - Real.exp (-s / b) := by
  have hint := integrable_laplacePDFReal (b := b) μ
  have hcompl_set : (Icc (μ - s) (μ + s))ᶜ = Iio (μ - s) ∪ Ioi (μ + s) := by
    ext y; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hdisj : Disjoint (Iio (μ - s)) (Ioi (μ + s)) :=
    disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [mem_Iio.mp hy1, mem_Ioi.mp hy2]
  have hcompl : ∫ y in (Icc (μ - s) (μ + s))ᶜ, laplacePDFReal μ b y = Real.exp (-s / b) := by
    rw [hcompl_set, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
      setIntegral_congr_set Iio_ae_eq_Iic, integral_laplacePDFReal_Iic hb (by linarith),
      integral_laplacePDFReal_Ioi hb (by linarith),
      show (μ - s - μ) / b = -s / b by ring, show -(μ + s - μ) / b = -s / b by ring]
    ring
  have hsum := integral_add_compl (s := Icc (μ - s) (μ + s)) measurableSet_Icc hint
  rw [hcompl, integral_laplacePDFReal hb μ] at hsum; linarith

private lemma laplaceMeasure_Icc_eq {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (μ : ℝ) :
    laplaceMeasure μ b (Icc (μ - s) (μ + s)) = ENNReal.ofReal (1 - Real.exp (-s / b)) := by
  rw [laplaceMeasure_eq_withDensity, withDensity_apply _ measurableSet_Icc,
    funext (laplacePDF_eq_ofReal μ b), ← ofReal_integral_eq_lintegral_ofReal
      (integrable_laplacePDFReal μ).integrableOn (ae_of_all _ (laplacePDFReal_nonneg μ b)),
    integral_Icc_laplacePDFReal hb hs μ]

private lemma laplaceMeasure_real_eq {μ b : ℝ} {S : Set ℝ} (hS : MeasurableSet S) :
    (laplaceMeasure μ b).real S = ∫ y in S, laplacePDFReal μ b y := by
  rw [measureReal_def, laplaceMeasure_eq_withDensity, withDensity_apply _ hS,
    funext (laplacePDF_eq_ofReal μ b), ← ofReal_integral_eq_lintegral_ofReal
      (integrable_laplacePDFReal μ).integrableOn (ae_of_all _ (laplacePDFReal_nonneg μ b)),
    ENNReal.toReal_ofReal (integral_nonneg (laplacePDFReal_nonneg μ b))]

private lemma laplaceMeasure_real_Icc_eq {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (μ : ℝ) :
    (laplaceMeasure μ b).real (Icc (μ - s) (μ + s)) = 1 - Real.exp (-s / b) :=
  (laplaceMeasure_real_eq measurableSet_Icc).trans (integral_Icc_laplacePDFReal hb hs μ)

private lemma cond_real_of_subset {P : Measure ℝ} {A S : Set ℝ}
    (hA : MeasurableSet A) (hSA : S ⊆ A) :
    (cond P A).real S = P.real S / P.real A := by
  rw [measureReal_def, cond_apply hA, inter_eq_right.mpr hSA, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private lemma isProbabilityMeasure_cond_laplace {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (μ : ℝ) :
    IsProbabilityMeasure (cond (laplaceMeasure μ b) (Icc (μ - s) (μ + s))) := by
  have _ := isProbabilityMeasure_laplaceMeasure hb μ
  refine cond_isProbabilityMeasure ?_
  rw [laplaceMeasure_Icc_eq hb hs.le μ]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hb))))

private lemma ae_mem_Icc_cond_laplace (μ b s : ℝ) :
    ∀ᵐ y ∂(cond (laplaceMeasure μ b) (Icc (μ - s) (μ + s))), y ∈ Icc (μ - s) (μ + s) :=
  ae_cond_mem measurableSet_Icc

private lemma cond_laplace_absolutelyContinuous (μ b s : ℝ) :
    cond (laplaceMeasure μ b) (Icc (μ - s) (μ + s)) ≪ volume := by
  refine cond_absolutelyContinuous.trans ?_
  rw [laplaceMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private lemma exp_tail_ratio_eq {b s k : ℝ} (hb : 0 < b) (hs : 0 < s) :
    (Real.exp ((k - s) / b) / 2 - Real.exp (-s / b) / 2) / (1 - Real.exp (-s / b)) =
      (Real.exp (k / b) - 1) / (2 * (Real.exp (s / b) - 1)) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hden1 : Real.exp (s / b) ≠ 0 := (Real.exp_pos _).ne'
  have hden2 : Real.exp (s / b) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (div_pos hs hb)).ne'
  rw [show (k - s) / b = k / b + -(s / b) by field_simp; ring, show -s / b = -(s / b) by ring,
    Real.exp_add, Real.exp_neg]
  field_simp

private lemma cond_laplace_real_Ico_left {b s k : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hk0 : 0 ≤ k) (hks : k ≤ s) (μ : ℝ) :
    (cond (laplaceMeasure μ b) (Icc (μ - s) (μ + s))).real (Ico (μ - s) (μ - s + k)) =
      (Real.exp (k / b) - 1) / (2 * (Real.exp (s / b) - 1)) := by
  have hsub : Ico (μ - s) (μ - s + k) ⊆ Icc (μ - s) (μ + s) :=
    fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  rw [cond_real_of_subset measurableSet_Icc hsub, laplaceMeasure_real_Icc_eq hb hs.le μ,
    laplaceMeasure_real_eq measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc, ← Iic_sdiff_Iic,
    setIntegral_sdiff measurableSet_Iic (integrable_laplacePDFReal μ).integrableOn
      (Iic_subset_Iic.mpr (by linarith)),
    integral_laplacePDFReal_Iic hb (by linarith), integral_laplacePDFReal_Iic hb (by linarith),
    show (μ - s + k - μ) / b = (k - s) / b by ring, show (μ - s - μ) / b = -s / b by ring]
  exact exp_tail_ratio_eq hb hs

private lemma cond_laplace_real_Ioc_right {b s k : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hk0 : 0 ≤ k) (hks : k ≤ s) (μ : ℝ) :
    (cond (laplaceMeasure μ b) (Icc (μ - s) (μ + s))).real (Ioc (μ + s - k) (μ + s)) =
      (Real.exp (k / b) - 1) / (2 * (Real.exp (s / b) - 1)) := by
  have hsub : Ioc (μ + s - k) (μ + s) ⊆ Icc (μ - s) (μ + s) :=
    fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  rw [cond_real_of_subset measurableSet_Icc hsub, laplaceMeasure_real_Icc_eq hb hs.le μ,
    laplaceMeasure_real_eq measurableSet_Ioc, ← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi (integrable_laplacePDFReal μ).integrableOn
      (Ioi_subset_Ioi (by linarith)),
    integral_laplacePDFReal_Ioi hb (by linarith), integral_laplacePDFReal_Ioi hb (by linarith),
    show -(μ + s - k - μ) / b = (k - s) / b by ring, show -(μ + s - μ) / b = -s / b by ring]
  exact exp_tail_ratio_eq hb hs

private lemma cond_laplace_real_le {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {μ₁ μ₂ : ℝ} (hdist : |μ₁ - μ₂| ≤ s) {E : Set ℝ} (hE : MeasurableSet E) :
    (cond (laplaceMeasure μ₁ σ) (Icc (μ₁ - s) (μ₁ + s))).real E ≤
      Real.exp (|μ₁ - μ₂| / σ) *
        (cond (laplaceMeasure μ₂ σ) (Icc (μ₂ - s) (μ₂ + s))).real E +
        (Real.exp (|μ₁ - μ₂| / σ) - 1) / (2 * (Real.exp (s / σ) - 1)) := by
  let I₁ : Set ℝ := Icc (μ₁ - s) (μ₁ + s)
  let I₂ : Set ℝ := Icc (μ₂ - s) (μ₂ + s)
  let P₁ := cond (laplaceMeasure μ₁ σ) I₁
  let P₂ := cond (laplaceMeasure μ₂ σ) I₂
  let S : Set ℝ := E ∩ (I₁ ∩ I₂)
  have _ : IsProbabilityMeasure P₁ := isProbabilityMeasure_cond_laplace hσ hs μ₁
  have _ : IsProbabilityMeasure P₂ := isProbabilityMeasure_cond_laplace hσ hs μ₂
  have hinter : P₁.real S ≤ Real.exp (|μ₁ - μ₂| / σ) * P₂.real E := by
    have hS : MeasurableSet S := hE.inter (measurableSet_Icc.inter measurableSet_Icc)
    have hpt : ∀ y : ℝ, laplacePDF μ₁ σ y ≤
        ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / σ)) * laplacePDF μ₂ σ y := fun y ↦ by
      rw [laplacePDF_eq_ofReal, laplacePDF_eq_ofReal, laplacePDFReal_of_pos hσ,
        laplacePDFReal_of_pos hσ, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : -|y - μ₁| / σ ≤ |μ₁ - μ₂| / σ + (-|y - μ₂| / σ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [abs_sub_le y μ₁ μ₂]) hσ.le
      calc (2 * σ)⁻¹ * Real.exp (-|y - μ₁| / σ)
          ≤ (2 * σ)⁻¹ * Real.exp (|μ₁ - μ₂| / σ + (-|y - μ₂| / σ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
        _ = Real.exp (|μ₁ - μ₂| / σ) * ((2 * σ)⁻¹ * Real.exp (-|y - μ₂| / σ)) := by
            rw [Real.exp_add]; ring
    have hlapS : laplaceMeasure μ₁ σ S ≤
        ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / σ)) * laplaceMeasure μ₂ σ S := by
      rw [laplaceMeasure_eq_withDensity, laplaceMeasure_eq_withDensity, withDensity_apply _ hS,
        withDensity_apply _ hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono hpt
    have hsub₁ : S ⊆ I₁ := fun _ hy ↦ hy.2.1
    have hsub₂ : S ⊆ I₂ := fun _ hy ↦ hy.2.2
    have hcond_le : P₁ S ≤ ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / σ)) * P₂ S := by
      dsimp only [P₁, P₂]
      rw [cond_apply measurableSet_Icc, cond_apply measurableSet_Icc,
        inter_eq_right.mpr hsub₁, inter_eq_right.mpr hsub₂,
        laplaceMeasure_Icc_eq hσ hs.le μ₁, laplaceMeasure_Icc_eq hσ hs.le μ₂, mul_left_comm]
      exact mul_le_mul' le_rfl hlapS
    have hfin : ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / σ)) * P₂ S ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ S)
    have hreal := ENNReal.toReal_mono hfin hcond_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def,
      ← measureReal_def] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono inter_subset_left) (Real.exp_nonneg _))
  have hsdiff : P₁.real (E ∩ (I₁ \ I₂)) ≤
      (Real.exp (|μ₁ - μ₂| / σ) - 1) / (2 * (Real.exp (s / σ) - 1)) := by
    rcases le_total μ₁ μ₂ with hle | hge
    · have hsub : E ∩ (I₁ \ I₂) ⊆ Ico (μ₁ - s) (μ₁ - s + |μ₁ - μ₂|) := by
        rintro y ⟨_, ⟨hy1, hy2⟩, hnot⟩
        have hlt : y < μ₂ - s := by by_contra! hge'; exact hnot ⟨hge', hy2.trans (by linarith)⟩
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨hy1, by linarith⟩
      exact (measureReal_mono hsub).trans_eq
        (cond_laplace_real_Ico_left hσ hs (abs_nonneg _) hdist μ₁)
    · have hsub : E ∩ (I₁ \ I₂) ⊆ Ioc (μ₁ + s - |μ₁ - μ₂|) (μ₁ + s) := by
        rintro y ⟨_, ⟨hy1, hy2⟩, hnot⟩
        have hgt : μ₂ + s < y := by
          by_contra! hle'; exact hnot ⟨(by linarith : μ₂ - s ≤ μ₁ - s).trans hy1, hle'⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        exact ⟨by linarith, hy2⟩
      exact (measureReal_mono hsub).trans_eq
        (cond_laplace_real_Ioc_right hσ hs (abs_nonneg _) hdist μ₁)
  have hE_eq : P₁.real E = P₁.real (E ∩ I₁) := by
    refine le_antisymm ?_ (measureReal_mono inter_subset_left)
    have hsub : E ⊆ (E ∩ I₁) ∪ I₁ᶜ := fun y hy ↦ by
      by_cases hy1 : y ∈ I₁ <;> [exact Or.inl ⟨hy, hy1⟩; exact Or.inr hy1]
    have hcompl0 : P₁ I₁ᶜ = 0 := ae_iff.mp (ae_mem_Icc_cond_laplace μ₁ σ s)
    have hnull : P₁.real I₁ᶜ = 0 := by rw [measureReal_def, hcompl0, ENNReal.toReal_zero]
    linarith [measureReal_mono (μ := P₁) hsub, measureReal_union_le (μ := P₁) (E ∩ I₁) I₁ᶜ]
  have hsplit : E ∩ I₁ = S ∪ (E ∩ (I₁ \ I₂)) := by
    ext y; simp only [S, mem_inter_iff, Set.mem_sdiff, mem_union]; tauto
  have hdisj : Disjoint S (E ∩ (I₁ \ I₂)) :=
    disjoint_left.mpr fun _ ⟨_, _, hy2⟩ ⟨_, _, hnot⟩ ↦ hnot hy2
  rw [hE_eq, hsplit, measureReal_union hdisj (hE.inter (measurableSet_Icc.diff measurableSet_Icc))]
  exact add_le_add hinter hsdiff

private lemma isApproxIndistinguishable_cond_laplace_of_params_div
    {ε δ k m : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 0 < k) (hm : 1 ≤ m)
    {μ₁ μ₂ : ℝ} (hdist : |μ₁ - μ₂| ≤ k) :
    IsApproxIndistinguishable ε (δ / m)
      (cond (laplaceMeasure μ₁ (k / ε))
        (Icc (μ₁ - (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1))
          (μ₁ + (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1))))
      (cond (laplaceMeasure μ₂ (k / ε))
        (Icc (μ₂ - (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1))
          (μ₂ + (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1)))) := by
  set σ : ℝ := k / ε
  set s : ℝ := σ * Real.log (m * (Real.exp ε - 1) / δ + 1)
  have hσ : 0 < σ := div_pos hk hε
  have hk_s : k ≤ s := sensitivity_le_calibratedRadius hε hδ0 hδ1 hk hm
  have hs : 0 < s := hk.trans_le hk_s
  have hα : |μ₁ - μ₂| / σ ≤ ε :=
    (div_le_iff₀ hσ).mpr (hdist.trans_eq (by dsimp only [σ]; field_simp [hε.ne']))
  have hm_pos : 0 < m := by linarith
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_ge : m * (Real.exp ε - 1) / δ ≤ Real.exp (s / σ) - 1 := by
    have hlog_le : Real.log (m * (Real.exp ε - 1) / δ + 1) ≤ s / σ := by
      dsimp only [s]; rw [mul_div_cancel_left₀ _ hσ.ne']
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity)] at hexp; linarith
  have hβ : (Real.exp (|μ₁ - μ₂| / σ) - 1) / (2 * (Real.exp (s / σ) - 1)) ≤ δ / m := by
    have hle1 : (Real.exp (|μ₁ - μ₂| / σ) - 1) / (2 * (Real.exp (s / σ) - 1)) ≤
        (Real.exp ε - 1) / (2 * (m * (Real.exp ε - 1) / δ)) :=
      div_le_div₀ hexp_pos.le (by linarith [Real.exp_le_exp.mpr hα]) (by positivity) (by linarith)
    have heq2 : (Real.exp ε - 1) / (2 * (m * (Real.exp ε - 1) / δ)) = δ / (2 * m) := by
      field_simp [hexp_pos.ne', hδ0.ne', hm_pos.ne']
    exact (hle1.trans_eq heq2).trans (div_le_div_of_nonneg_left hδ0.le hm_pos (by linarith))
  have _ := isProbabilityMeasure_cond_laplace hσ hs μ₁
  have _ := isProbabilityMeasure_cond_laplace hσ hs μ₂
  have hbase : IsApproxIndistinguishable (|μ₁ - μ₂| / σ)
      ((Real.exp (|μ₁ - μ₂| / σ) - 1) / (2 * (Real.exp (s / σ) - 1)))
      (cond (laplaceMeasure μ₁ σ) (Icc (μ₁ - s) (μ₁ + s)))
      (cond (laplaceMeasure μ₂ σ) (Icc (μ₂ - s) (μ₂ + s))) := by
    rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    refine ⟨cond_laplace_real_le hσ hs (hdist.trans hk_s) hE, ?_⟩
    simpa [abs_sub_comm] using cond_laplace_real_le hσ hs (μ₁ := μ₂) (μ₂ := μ₁)
      (by simpa [abs_sub_comm] using hdist.trans hk_s) hE
  exact hbase.mono hα hβ

end CondLaplaceHelpers

private lemma stabilityHistogramScale_pos {ε : ℝ} {n : ℕ} (hn : 0 < n) (hε : 0 < ε) :
    0 < stabilityHistogramScale ε n := by
  unfold stabilityHistogramScale; positivity

private lemma stabilityHistogramRadius_pos {ε δ : ℝ} {n : ℕ}
    (hn : 0 < n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < stabilityHistogramRadius ε δ n :=
  lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (n : ℝ)) (sensitivity_le_radius hn hε hδ0 hδ1)

private lemma measurable_thresh (c : ℝ) : Measurable (fun y : ℝ ↦ if y ≤ c then (0 : ℝ) else y) :=
  measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_id

private lemma isProbabilityMeasure_stabilityHistogramCoord (h : K → Set X) {n : ℕ}
    (hn : 0 < n) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (S : Fin n → X) (k : K) :
    IsProbabilityMeasure (stabilityHistogramCoord h ε δ S k) := by
  unfold stabilityHistogramCoord
  split_ifs with hpos
  · have _ := isProbabilityMeasure_cond_laplace (stabilityHistogramScale_pos hn hε)
      (stabilityHistogramRadius_pos hn hε hδ0 hδ1) (empiricalBinFreq h S k)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_thresh _).aemeasurable).mpr inferInstance
  · infer_instance

private lemma measurable_extendFinset {K : Type*} (G : Finset K) :
    Measurable (fun (v : ↑G → ℝ) (k : K) ↦
      let _ := Classical.propDecidable; if hk : k ∈ G then v ⟨k, hk⟩ else 0) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k ∈ G
  · simpa [hk] using measurable_pi_apply (⟨k, hk⟩ : ↑G)
  · simp [hk, measurable_const]

private lemma mem_activeBins_iff_pos_count {h : K → Set X} (hdisj : Pairwise (Disjoint on h))
    {n : ℕ} (S : Fin n → X) (k : K) :
    k ∈ stabilityHistogramActiveBins h S ↔ 0 < empiricalBinCount h S k := by
  classical
  unfold stabilityHistogramActiveBins empiricalBinCount
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.card_pos, Finset.Nonempty,
    Finset.mem_filter]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hex
    · rw [Finset.mem_singleton] at hi
      exact ⟨i, hi ▸ Classical.choose_spec hex⟩
    · simp at hi
  · rintro ⟨i, hik⟩
    refine ⟨i, ?_⟩
    have hex : ∃ k' : K, S i ∈ h k' := ⟨k, hik⟩
    simp only [hex, ↓reduceDIte, Finset.mem_singleton]
    by_contra hne
    exact (hdisj hne).le_bot ⟨hik, Classical.choose_spec hex⟩

private lemma empiricalBinCount_le {h : K → Set X} {n : ℕ} (S : Fin n → X) (k : K) :
    empiricalBinCount h S k ≤ n := by
  classical
  unfold empiricalBinCount
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ S i ∈ h k)

private lemma empiricalBinCount_eq_zero_of_notMem {h : K → Set X}
    (hdisj : Pairwise (Disjoint on h)) {n : ℕ} {S : Fin n → X} {k : K}
    (hk : k ∉ stabilityHistogramActiveBins h S) :
    empiricalBinCount h S k = 0 :=
  Nat.eq_zero_of_not_pos (fun hpos ↦ hk ((mem_activeBins_iff_pos_count hdisj S k).mpr hpos))

private lemma empiricalBinFreq_sub_abs_le_of_adjacent {h : K → Set X} {n : ℕ} (hn : 0 < n)
    {S S' : Fin n → X} (hAdj : AdjacentDatasets S S') (k : K) :
    |empiricalBinFreq h S k - empiricalBinFreq h S' k| ≤ 1 / (n : ℝ) := by
  classical
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff S S').mp hAdj
  let f : Fin n → ℕ := fun i ↦ if S i ∈ h k then 1 else 0
  let f' : Fin n → ℕ := fun i ↦ if S' i ∈ h k then 1 else 0
  have hc : empiricalBinCount h S k = ∑ i : Fin n, f i := by
    unfold empiricalBinCount
    rw [Finset.card_filter]
  have hc' : empiricalBinCount h S' k = ∑ i : Fin n, f' i := by
    unfold empiricalBinCount
    rw [Finset.card_filter]
  have hdiff : ∑ i : Fin n, ((f i : ℝ) - (f' i : ℝ)) = (f i₀ : ℝ) - (f' i₀ : ℝ) := by
    refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun hni ↦ absurd (Finset.mem_univ i₀) hni)
    simp [f, f', hi₀ i hi]
  have hcast : (empiricalBinCount h S k : ℝ) - (empiricalBinCount h S' k : ℝ) =
      (f i₀ : ℝ) - (f' i₀ : ℝ) := by
    rw [hc, hc', Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, hdiff]
  have hf_bound : |(f i₀ : ℝ) - (f' i₀ : ℝ)| ≤ 1 := by
    dsimp [f, f']
    split_ifs <;> norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [empiricalBinFreq_def, empiricalBinFreq_def, ← sub_div, hcast, abs_div,
    abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right hf_bound hn_pos.le

private lemma stabilityHistogramCoord_eq_dirac_of_count_eq_zero (h : K → Set X) {n : ℕ}
    (ε δ : ℝ) {S : Fin n → X} {k : K} (hc : empiricalBinCount h S k = 0) :
    stabilityHistogramCoord h ε δ S k = Measure.dirac 0 := by
  unfold stabilityHistogramCoord
  simp [hc]

private lemma stabilityHistogramCoord_eq_dirac_of_count_eq_one (h : K → Set X) {n : ℕ}
    (hn : 0 < n) (ε δ : ℝ) {S : Fin n → X} {k : K} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : empiricalBinCount h S k = 1) :
    stabilityHistogramCoord h ε δ S k = Measure.dirac 0 := by
  unfold stabilityHistogramCoord
  have hcpos : 0 < empiricalBinCount h S k := hc ▸ Nat.one_pos
  simp only [hcpos, ↓reduceIte]
  have hμ : empiricalBinFreq h S k = 1 / (n : ℝ) := by
    rw [empiricalBinFreq_def, hc, Nat.cast_one]
  have hae : ∀ᵐ y ∂(cond
      (TauCeti.Probability.laplaceMeasure (empiricalBinFreq h S k) (stabilityHistogramScale ε n))
      (Icc (empiricalBinFreq h S k - stabilityHistogramRadius ε δ n)
        (empiricalBinFreq h S k + stabilityHistogramRadius ε δ n))),
      (fun y ↦ if y ≤ stabilityHistogramThreshold ε δ n then (0 : ℝ) else y) y = 0 := by
    filter_upwards [ae_mem_Icc_cond_laplace (empiricalBinFreq h S k)
      (stabilityHistogramScale ε n) (stabilityHistogramRadius ε δ n)] with y hy
    have hle : y ≤ stabilityHistogramThreshold ε δ n := by
      unfold stabilityHistogramThreshold; linarith [hy.2, hμ]
    simp only [hle, ↓reduceIte]
  have _ := isProbabilityMeasure_cond_laplace (stabilityHistogramScale_pos hn hε)
    (stabilityHistogramRadius_pos hn hε hδ0 hδ1) (empiricalBinFreq h S k)
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

private noncomputable def extendSubFinset {K : Type*} (G U : Finset K)
    (v : ↑G → ℝ) (k : ↑U) : ℝ :=
  let _ := Classical.propDecidable
  if hk : k.val ∈ G then v ⟨k.val, hk⟩ else 0

private lemma measurable_extendSubFinset {K : Type*} (G U : Finset K) :
    Measurable (extendSubFinset G U) := by
  classical
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k.val ∈ G
  · simpa [extendSubFinset, hk] using measurable_pi_apply (⟨k.val, hk⟩ : ↑G)
  · simp [extendSubFinset, hk, measurable_const]

private lemma measure_pi_map_extendSubFinset {G U : Finset K} (hGU : G ⊆ U)
    (P : K → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)]
    (hzero : ∀ k ∈ U, k ∉ G → P k = Measure.dirac 0) :
    (Measure.pi fun k : ↑G ↦ P k.val).map (extendSubFinset G U) =
      Measure.pi fun k : ↑U ↦ P k.val := by
  classical
  have hφm : Measurable (extendSubFinset G U) := measurable_extendSubFinset G U
  have hprobG : IsProbabilityMeasure (Measure.pi fun k : ↑G ↦ P k.val) := inferInstance
  have hprobMap :
      IsProbabilityMeasure ((Measure.pi fun k : ↑G ↦ P k.val).map (extendSubFinset G U)) :=
    (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).mpr inferInstance
  refine (Measure.pi_eq (fun s hs ↦ ?_)).symm
  rw [Measure.map_apply hφm (MeasurableSet.univ_pi hs)]
  have hpre : extendSubFinset G U ⁻¹' Set.univ.pi s =
      if h0 : ∀ k : ↑U, k.val ∉ G → (0 : ℝ) ∈ s k then
        Set.univ.pi fun k : ↑G ↦ s ⟨k.val, hGU k.property⟩
      else ∅ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, extendSubFinset]
    split_ifs with h0
    · constructor
      · intro hv k
        simpa [k.property] using hv ⟨k.val, hGU k.property⟩
      · intro hv k
        by_cases hk : k.val ∈ G
        · simpa [hk] using hv ⟨k.val, hk⟩
        · simpa [hk] using h0 k hk
    · simp only [not_forall] at h0
      constructor
      · intro hv
        obtain ⟨k, hkG, hk0⟩ := h0
        exact hk0 (by simpa [hkG] using hv k)
      · exact False.elim
  rw [hpre]
  split_ifs with h0
  · rw [Measure.pi_pi]
    have hsplit : (∏ k : ↑U, P k.val (s k)) =
        (∏ k ∈ U.attach with k.val ∈ G, P k.val (s k)) *
          (∏ k ∈ U.attach with k.val ∉ G, P k.val (s k)) := by
      simpa using (Finset.prod_filter_mul_prod_filter_not U.attach (fun k : ↑U ↦ k.val ∈ G)
        (fun k : ↑U ↦ P k.val (s k))).symm
    have hones : (∏ k ∈ U.attach with k.val ∉ G, P k.val (s k)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      rw [hzero k.val k.property hk.2, Measure.dirac_apply' _ (hs k),
        Set.indicator_of_mem (h0 k hk.2), Pi.one_apply]
    have hG_eq : (∏ k ∈ U.attach with k.val ∈ G, P k.val (s k)) =
        ∏ k : ↑G, P k.val (s ⟨k.val, hGU k.property⟩) := by
      refine Finset.prod_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↑G → K) h))
        (fun k _ ↦ ⟨⟨k.val, hGU k.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            k.property⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit, hones, mul_one, hG_eq]
  · rw [measure_empty]
    simp only [not_forall] at h0
    obtain ⟨k, hkG, hk0⟩ := h0
    refine (Finset.prod_eq_zero (Finset.mem_univ k) ?_).symm
    rw [hzero k.val k.property hkG, Measure.dirac_apply' _ (hs k), Set.indicator_of_notMem hk0]

private lemma measure_pi_map_extend_eq_union {G U : Finset K} (hGU : G ⊆ U)
    (P : K → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)]
    (hzero : ∀ k ∈ U, k ∉ G → P k = Measure.dirac 0) :
    (Measure.pi fun k : ↑G ↦ P k.val).map
        (fun (v : ↑G → ℝ) (k : K) ↦
          let _ := Classical.propDecidable; if hk : k ∈ G then v ⟨k, hk⟩ else 0) =
      (Measure.pi fun k : ↑U ↦ P k.val).map
        (fun (v : ↑U → ℝ) (k : K) ↦
          let _ := Classical.propDecidable; if hk : k ∈ U then v ⟨k, hk⟩ else 0) := by
  classical
  have hcomp :
      (fun (v : ↑G → ℝ) (k : K) ↦
          let _ := Classical.propDecidable; if hk : k ∈ G then v ⟨k, hk⟩ else 0) =
        (fun (v : ↑U → ℝ) (k : K) ↦
          let _ := Classical.propDecidable; if hk : k ∈ U then v ⟨k, hk⟩ else 0) ∘
          extendSubFinset G U := by
    ext v k
    by_cases hkG : k ∈ G
    · simp [extendSubFinset, hkG, hGU hkG]
    · by_cases hkU : k ∈ U <;> simp [extendSubFinset, hkG, hkU]
  rw [hcomp, ← Measure.map_map (measurable_extendFinset U) (measurable_extendSubFinset G U),
    measure_pi_map_extendSubFinset hGU P hzero]

private noncomputable def binIndex (h : K → Set X) (x : X) : Option K :=
  let _ := Classical.propDecidable
  if hex : ∃ k : K, x ∈ h k then some (Classical.choose hex) else none

private lemma binIndex_eq_some_iff {h : K → Set X} (hdisj : Pairwise (Disjoint on h))
    (x : X) (k : K) : binIndex h x = some k ↔ x ∈ h k := by
  classical
  unfold binIndex
  constructor
  · intro hsome
    split_ifs at hsome with hex
    exact Option.some.inj hsome ▸ Classical.choose_spec hex
  · intro hx
    have hex : ∃ k' : K, x ∈ h k' := ⟨k, hx⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    by_contra hne
    exact (hdisj hne).le_bot ⟨Classical.choose_spec hex, hx⟩

private lemma binIndex_eq_none_iff (h : K → Set X) (x : X) :
    binIndex h x = none ↔ ∀ k : K, x ∉ h k := by
  classical
  unfold binIndex
  split_ifs with hex
  · simp [hex]
  · simpa using hex

private noncomputable def histFromBins {n : ℕ} (β ε δ : ℝ)
    (b : Fin n → Option K) : Measure (K → ℝ) :=
  let _ := Classical.decEq K
  let count : K → ℕ := fun k ↦ (Finset.univ.filter fun i : Fin n ↦ b i = some k).card
  let freq : K → ℝ := fun k ↦ (count k : ℝ) / (n : ℝ)
  let coord : K → Measure ℝ := fun k ↦
    if 0 < count k then
      (ProbabilityTheory.cond
        (TauCeti.Probability.laplaceMeasure (freq k) (stabilityHistogramScale ε n))
        (Set.Icc (freq k - stabilityHistogramRadius ε δ n)
          (freq k + stabilityHistogramRadius ε δ n))).map
        (fun y ↦ if y ≤ stabilityHistogramThreshold ε δ n then 0 else y)
    else Measure.dirac 0
  if β + δ < 1 then
    let G : Finset K := Finset.univ.biUnion fun i : Fin n ↦ (b i).toFinset
    (Measure.pi fun k : ↑G ↦ coord k.val).map
      (fun v k ↦ let _ := Classical.propDecidable; if hk : k ∈ G then v ⟨k, hk⟩ else 0)
  else
    ENNReal.ofReal (1 - β) • Measure.dirac freq + ENNReal.ofReal β • Measure.dirac 0

private lemma stabilityHistogram_eq_histFromBins {h : K → Set X}
    (hdisj : Pairwise (Disjoint on h)) {n : ℕ} (β ε δ : ℝ) (S : Fin n → X) :
    stabilityHistogram h β ε δ S = histFromBins β ε δ (fun i ↦ binIndex h (S i)) := by
  classical
  have hcount : ∀ k : K,
      empiricalBinCount h S k =
        (Finset.univ.filter fun i : Fin n ↦ binIndex h (S i) = some k).card := by
    intro k
    unfold empiricalBinCount
    dsimp only
    congr 1
    ext i
    simp [binIndex_eq_some_iff hdisj]
  have hfreq : empiricalBinFreq h S =
      fun k ↦ ((Finset.univ.filter fun i : Fin n ↦ binIndex h (S i) = some k).card : ℝ) /
        (n : ℝ) := by
    ext k
    rw [empiricalBinFreq_def, hcount k]
  have hG : stabilityHistogramActiveBins h S =
      Finset.univ.biUnion fun i : Fin n ↦ (binIndex h (S i)).toFinset := by
    ext k
    simp only [stabilityHistogramActiveBins, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Option.mem_toFinset]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hex
      · rw [Finset.mem_singleton] at hi
        refine ⟨i, (binIndex_eq_some_iff hdisj (S i) k).mpr (hi ▸ Classical.choose_spec hex)⟩
      · simp at hi
    · rintro ⟨i, hi⟩
      have hx : S i ∈ h k := (binIndex_eq_some_iff hdisj (S i) k).mp hi
      have hex : ∃ k' : K, S i ∈ h k' := ⟨k, hx⟩
      refine ⟨i, ?_⟩
      simp only [hex, ↓reduceDIte, Finset.mem_singleton]
      by_contra hne
      exact (hdisj hne).le_bot ⟨hx, Classical.choose_spec hex⟩
  unfold stabilityHistogram histFromBins
  split_ifs
  · dsimp only
    rw [hG]
    congr 1
    congr 1
    ext1 k
    unfold stabilityHistogramCoord
    rw [hcount k.val, congrFun hfreq k.val]
  · simp_rw [hfreq]

private lemma radius_bound_of_params {α β ε δ : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hsum : β + δ < 1)
    (hn : max 1 ⌈18 * Real.log (1 / (β * δ)) / (α * ε)⌉₊ ≤ n) :
    1 / (n : ℝ) + 2 * stabilityHistogramRadius ε δ n ≤ α := by
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnceil : ⌈18 * Real.log (1 / (β * δ)) / (α * ε)⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hβδ_pos : 0 < β * δ := mul_pos hβ0 hδ0
  have h4βδ_lt : 4 * (β * δ) < 1 := by
    have hsq : 4 * (β * δ) ≤ (β + δ) ^ 2 := by nlinarith [sq_nonneg (β - δ)]
    have hsum_sq : (β + δ) ^ 2 < 1 := by nlinarith [add_pos hβ0 hδ0]
    exact hsq.trans_lt hsum_sq
  have h4_lt_inv : (4 : ℝ) < 1 / (β * δ) := (lt_div_iff₀ hβδ_pos).mpr h4βδ_lt
  have hexp1_lt4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h1_lt_log4 : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt4
  have hlog4_lt : Real.log 4 < Real.log (1 / (β * δ)) := Real.log_lt_log (by norm_num) h4_lt_inv
  have h1_lt_log : 1 < Real.log (1 / (β * δ)) := h1_lt_log4.trans hlog4_lt
  have hexp_half_lt2 : Real.exp (ε / 2) < 2 := by
    have hsq : (Real.exp (ε / 2)) ^ 2 < 2 ^ 2 := by
      calc
        (Real.exp (ε / 2)) ^ 2 = Real.exp (2 * (ε / 2)) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ = Real.exp ε := by ring_nf
        _ < Real.exp 1 := Real.exp_lt_exp.mpr hε1
        _ < 4 := hexp1_lt4
        _ = 2 ^ 2 := by norm_num
    nlinarith [Real.exp_pos (ε / 2)]
  have harg_lt : 2 * (Real.exp (ε / 2) - 1) / δ + 1 < 3 / (β * δ) := by
    have h1 : 2 * (Real.exp (ε / 2) - 1) / δ + 1 < 3 / δ := by
      have hnum : 2 * (Real.exp (ε / 2) - 1) + δ < 3 := by linarith
      calc
        2 * (Real.exp (ε / 2) - 1) / δ + 1 = (2 * (Real.exp (ε / 2) - 1) + δ) / δ := by
          field_simp [hδ0.ne']
        _ < 3 / δ := div_lt_div_of_pos_right hnum hδ0
    have h2 : 3 / δ < 3 / (β * δ) := by
      rw [div_lt_div_iff₀ hδ0 hβδ_pos]
      nlinarith
    exact h1.trans h2
  have harg_pos : 0 < 2 * (Real.exp (ε / 2) - 1) / δ + 1 := by
    have hsub : 0 < Real.exp (ε / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hε0))
    positivity
  have hlog_arg : Real.log (2 * (Real.exp (ε / 2) - 1) / δ + 1) ≤ 2 * Real.log (1 / (β * δ)) := by
    have h1 : Real.log (2 * (Real.exp (ε / 2) - 1) / δ + 1) ≤ Real.log (3 / (β * δ)) :=
      (Real.log_lt_log harg_pos harg_lt).le
    have h2 : Real.log (3 / (β * δ)) = Real.log 3 + Real.log (1 / (β * δ)) := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_pos.mpr hβδ_pos).ne', div_eq_mul_inv,
        one_mul]
    have h3 : Real.log 3 < Real.log (1 / (β * δ)) :=
      (Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 4)).trans hlog4_lt
    linarith
  have h2s : 2 * stabilityHistogramRadius ε δ n ≤
      8 * Real.log (1 / (β * δ)) / (ε * (n : ℝ)) := by
    unfold stabilityHistogramRadius stabilityHistogramScale
    have hmul := mul_le_mul_of_nonneg_left hlog_arg (by positivity : 0 ≤ 2 * (2 / (ε * (n : ℝ))))
    calc
      2 * (2 / (ε * (n : ℝ)) * Real.log (2 * (Real.exp (ε / 2) - 1) / δ + 1))
          = 2 * (2 / (ε * (n : ℝ))) * Real.log (2 * (Real.exp (ε / 2) - 1) / δ + 1) := by ring
      _ ≤ 2 * (2 / (ε * (n : ℝ))) * (2 * Real.log (1 / (β * δ))) := hmul
      _ = 8 * Real.log (1 / (β * δ)) / (ε * (n : ℝ)) := by ring
  have h1n : 1 / (n : ℝ) ≤ Real.log (1 / (β * δ)) / (ε * (n : ℝ)) := by
    have hεn : ε * (n : ℝ) ≤ Real.log (1 / (β * δ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (hε1.le.trans h1_lt_log.le) hn_pos.le
    rw [div_le_div_iff₀ hn_pos (mul_pos hε0 hn_pos)]
    linarith
  have hn_ge : 18 * Real.log (1 / (β * δ)) / (α * ε) ≤ (n : ℝ) := Nat.le_of_ceil_le hnceil
  have h18n : 18 * Real.log (1 / (β * δ)) / (ε * (n : ℝ)) ≤ α := by
    rw [div_le_iff₀ (mul_pos hε0 hn_pos)]
    have h' := (div_le_iff₀ (mul_pos hα0 hε0)).mp hn_ge
    linarith
  have hpos : 0 ≤ Real.log (1 / (β * δ)) / (ε * (n : ℝ)) :=
    div_nonneg (zero_le_one.trans h1_lt_log.le) (mul_pos hε0 hn_pos).le
  have h9n : 9 * Real.log (1 / (β * δ)) / (ε * (n : ℝ)) ≤ α := by
    have hhalf : 9 * Real.log (1 / (β * δ)) / (ε * (n : ℝ)) =
        (1 / 2 : ℝ) * (18 * Real.log (1 / (β * δ)) / (ε * (n : ℝ))) := by ring
    rw [hhalf]
    linarith [mul_le_mul_of_nonneg_left h18n (by norm_num : (0 : ℝ) ≤ 1 / 2), hα0]
  have hcomb : 1 / (n : ℝ) + 2 * stabilityHistogramRadius ε δ n ≤
      9 * Real.log (1 / (β * δ)) / (ε * (n : ℝ)) := by
    have hsum_le := add_le_add h1n h2s
    have hring : Real.log (1 / (β * δ)) / (ε * (n : ℝ)) +
        8 * Real.log (1 / (β * δ)) / (ε * (n : ℝ)) =
        9 * Real.log (1 / (β * δ)) / (ε * (n : ℝ)) := by ring
    exact hsum_le.trans_eq hring
  exact hcomb.trans h9n

end Helpers

/-! ### Main theorems: normalization, measurability, privacy, accuracy, and witnesses -/

section MainTheorems

variable {X K : Type*}

/-- `InformationTheory.stabilityHistogram` is always a probability measure when `0 ≤ β ≤ 1`,
`0 < ε`, and `0 < δ ≤ 1` (including the empty-sample case `n = 0`). -/
theorem isProbabilityMeasure_stabilityHistogram (h : K → Set X) {n : ℕ} {β ε δ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (S : Fin n → X) :
    IsProbabilityMeasure (stabilityHistogram h β ε δ S) := by
  unfold stabilityHistogram
  split_ifs with hsum
  · by_cases hn : 0 < n
    · have _ : ∀ k : ↑(stabilityHistogramActiveBins h S),
          IsProbabilityMeasure (stabilityHistogramCoord h ε δ S k.val) :=
        fun k ↦ isProbabilityMeasure_stabilityHistogramCoord h hn hε hδ0 hδ1 S k.val
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_extendFinset _).aemeasurable).mpr inferInstance
    · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
      have hempty : stabilityHistogramActiveBins h S = ∅ := by
        unfold stabilityHistogramActiveBins
        simp
      have _ : IsEmpty ↑(stabilityHistogramActiveBins h S) := by
        rw [hempty]
        exact Finset.isEmpty_coe_sort.mpr rfl
      have _ : ∀ k : ↑(stabilityHistogramActiveBins h S),
          IsProbabilityMeasure (stabilityHistogramCoord h ε δ S k.val) := fun k ↦ isEmptyElim k
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_extendFinset _).aemeasurable).mpr inferInstance
  · refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hβ1) hβ0, sub_add_cancel, ENNReal.ofReal_one]

/-- Giry measurability of `InformationTheory.stabilityHistogram` for countable collections of
pairwise disjoint measurable bins. -/
theorem measurable_stabilityHistogram [MeasurableSpace X] [Countable K] {h : K → Set X}
    (hm : ∀ k, MeasurableSet (h k)) (hdisj : Pairwise (Disjoint on h)) (n : ℕ) (β ε δ : ℝ) :
    Measurable (stabilityHistogram h (n := n) β ε δ) := by
  classical
  have hfactor : stabilityHistogram h (n := n) β ε δ =
      fun S ↦ histFromBins β ε δ (fun i ↦ binIndex h (S i)) :=
    funext (stabilityHistogram_eq_histFromBins hdisj β ε δ)
  rw [hfactor]
  let mBin : MeasurableSpace (Fin n → Option K) := ⊤
  have hbin : @Measurable (Fin n → X) (Fin n → Option K) _ mBin
      (fun S i ↦ binIndex h (S i)) := by
    intro E _
    have hpre : (fun (S : Fin n → X) (i : Fin n) ↦ binIndex h (S i)) ⁻¹' E =
        ⋃ b : Fin n → Option K,
          if b ∈ E then ⋂ i : Fin n, {S : Fin n → X | binIndex h (S i) = b i} else ∅ := by
      ext S
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hS
        refine ⟨fun i ↦ binIndex h (S i), ?_⟩
        simp only [hS, ↓reduceIte, Set.mem_iInter, Set.mem_ofPred_eq, implies_true]
      · rintro ⟨b, hb⟩
        split_ifs at hb with hbE
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hb
          have heq : (fun i ↦ binIndex h (S i)) = b := funext hb
          simpa [heq] using hbE
        · simp at hb
    rw [hpre]
    refine MeasurableSet.iUnion fun b ↦ ?_
    split_ifs
    · refine MeasurableSet.iInter fun i ↦ ?_
      cases hbi : b i with
      | some k =>
        have hset : {S : Fin n → X | binIndex h (S i) = some k} = (fun S ↦ S i) ⁻¹' h k := by
          ext S
          exact binIndex_eq_some_iff hdisj (S i) k
        rw [hset]
        exact (hm k).preimage (measurable_pi_apply i)
      | none =>
        have hset : {S : Fin n → X | binIndex h (S i) = none} =
            (fun S ↦ S i) ⁻¹' (⋃ k : K, h k)ᶜ := by
          ext S
          simp [binIndex_eq_none_iff]
        rw [hset]
        exact (MeasurableSet.iUnion hm).compl.preimage (measurable_pi_apply i)
    · exact MeasurableSet.empty
  have hhist : @Measurable (Fin n → Option K) (Measure (K → ℝ)) mBin _
      (histFromBins (K := K) (n := n) β ε δ) := fun _ _ ↦ trivial
  exact hhist.comp hbin

/-- **Differential privacy of the stability histogram.** For pairwise disjoint bins `h`,
`0 ≤ β ≤ 1`, `0 < ε`, and `0 < δ ≤ 1`, `stabilityHistogram h β ε δ` is
`(ε, δ)`-differentially private. -/
theorem isDifferentiallyPrivate_stabilityHistogram {h : K → Set X}
    (hdisj : Pairwise (Disjoint on h)) {n : ℕ} {β ε δ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsDifferentiallyPrivate (stabilityHistogram h (n := n) β ε δ) ε δ := by
  classical
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  by_cases hsum : β + δ < 1
  · have hn : 0 < n := by
      obtain ⟨i₀, _⟩ := (adjacentDatasets_iff S S').mp hAdj
      exact Fin.pos i₀
    obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff S S').mp hAdj
    let G := stabilityHistogramActiveBins h S
    let G' := stabilityHistogramActiveBins h S'
    let U := G ∪ G'
    have _ : ∀ k, IsProbabilityMeasure (stabilityHistogramCoord h ε δ S k) :=
      isProbabilityMeasure_stabilityHistogramCoord h hn hε hδ0 hδ1 S
    have _ : ∀ k, IsProbabilityMeasure (stabilityHistogramCoord h ε δ S' k) :=
      isProbabilityMeasure_stabilityHistogramCoord h hn hε hδ0 hδ1 S'
    have hEqS : stabilityHistogram h β ε δ S =
        (Measure.pi fun k : ↑U ↦ stabilityHistogramCoord h ε δ S k.val).map
          (fun v k ↦ let _ := Classical.propDecidable; if hk : k ∈ U then v ⟨k, hk⟩ else 0) := by
      unfold stabilityHistogram
      simp only [hsum, ↓reduceIte]
      convert measure_pi_map_extend_eq_union Finset.subset_union_left
        (stabilityHistogramCoord h ε δ S) fun k _ hkG ↦
          stabilityHistogramCoord_eq_dirac_of_count_eq_zero h ε δ
            (empiricalBinCount_eq_zero_of_notMem hdisj hkG)
    have hEqS' : stabilityHistogram h β ε δ S' =
        (Measure.pi fun k : ↑U ↦ stabilityHistogramCoord h ε δ S' k.val).map
          (fun v k ↦ let _ := Classical.propDecidable; if hk : k ∈ U then v ⟨k, hk⟩ else 0) := by
      unfold stabilityHistogram
      simp only [hsum, ↓reduceIte]
      convert measure_pi_map_extend_eq_union Finset.subset_union_right
        (stabilityHistogramCoord h ε δ S') fun k _ hkG' ↦
          stabilityHistogramCoord_eq_dirac_of_count_eq_zero h ε δ
            (empiricalBinCount_eq_zero_of_notMem hdisj hkG')
    let αfn : ↑U → ℝ := fun k ↦
      (if S i₀ ∈ h k.val then ε / 2 else 0) + (if S' i₀ ∈ h k.val then ε / 2 else 0)
    let βfn : ↑U → ℝ := fun k ↦
      (if S i₀ ∈ h k.val then δ / 2 else 0) + (if S' i₀ ∈ h k.val then δ / 2 else 0)
    have hcoord : ∀ k : ↑U,
        IsApproxIndistinguishable (αfn k) (βfn k)
          (stabilityHistogramCoord h ε δ S k.val) (stabilityHistogramCoord h ε δ S' k.val) := by
      intro k
      by_cases hkdiff : S i₀ ∈ h k.val ∨ S' i₀ ∈ h k.val
      · have hαk : ε / 2 ≤ αfn k := by
          dsimp only [αfn]
          rcases hkdiff with h1 | h2
          · simp only [h1, ↓reduceIte]; split_ifs <;> linarith [hε]
          · simp only [h2, ↓reduceIte]; split_ifs <;> linarith [hε]
        have hβk : δ / 2 ≤ βfn k := by
          dsimp only [βfn]
          rcases hkdiff with h1 | h2
          · simp only [h1, ↓reduceIte]; split_ifs <;> linarith [hδ0]
          · simp only [h2, ↓reduceIte]; split_ifs <;> linarith [hδ0]
        have hbase : IsApproxIndistinguishable (ε / 2) (δ / 2)
            (stabilityHistogramCoord h ε δ S k.val)
            (stabilityHistogramCoord h ε δ S' k.val) := by
          by_cases hc0 : empiricalBinCount h S k.val = 0
          · have hc'1 : empiricalBinCount h S' k.val ≤ 1 := by
              have hdiff : |(empiricalBinCount h S k.val : ℝ) -
                  (empiricalBinCount h S' k.val : ℝ)| ≤ 1 := by
                have h := empiricalBinFreq_sub_abs_le_of_adjacent (h := h) hn hAdj k.val
                rw [empiricalBinFreq_def, empiricalBinFreq_def, ← sub_div, abs_div,
                  abs_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)] at h
                exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp h
              rw [hc0, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at hdiff
              exact_mod_cast hdiff
            have hcoordS : stabilityHistogramCoord h ε δ S k.val = Measure.dirac 0 :=
              stabilityHistogramCoord_eq_dirac_of_count_eq_zero h ε δ hc0
            have hcoordS' : stabilityHistogramCoord h ε δ S' k.val = Measure.dirac 0 := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc'1 with h0' | h1'
              · exact stabilityHistogramCoord_eq_dirac_of_count_eq_zero h ε δ h0'
              · exact stabilityHistogramCoord_eq_dirac_of_count_eq_one h hn ε δ hε hδ0 hδ1 h1'
            rw [hcoordS, hcoordS']
            exact isApproxIndistinguishable_refl _ (half_pos hε).le (half_pos hδ0).le
          · by_cases hc'0 : empiricalBinCount h S' k.val = 0
            · have hc1 : empiricalBinCount h S k.val ≤ 1 := by
                have hdiff : |(empiricalBinCount h S k.val : ℝ) -
                    (empiricalBinCount h S' k.val : ℝ)| ≤ 1 := by
                  have h := empiricalBinFreq_sub_abs_le_of_adjacent (h := h) hn hAdj k.val
                  rw [empiricalBinFreq_def, empiricalBinFreq_def, ← sub_div, abs_div,
                    abs_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)] at h
                  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp h
                rw [hc'0, Nat.cast_zero, sub_zero, Nat.abs_cast] at hdiff
                exact_mod_cast hdiff
              have hcoordS : stabilityHistogramCoord h ε δ S k.val = Measure.dirac 0 := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1
                · exact stabilityHistogramCoord_eq_dirac_of_count_eq_zero h ε δ h0
                · exact stabilityHistogramCoord_eq_dirac_of_count_eq_one h hn ε δ hε hδ0 hδ1 h1
              have hcoordS' : stabilityHistogramCoord h ε δ S' k.val = Measure.dirac 0 :=
                stabilityHistogramCoord_eq_dirac_of_count_eq_zero h ε δ hc'0
              rw [hcoordS, hcoordS']
              exact isApproxIndistinguishable_refl _ (half_pos hε).le (half_pos hδ0).le
            · unfold stabilityHistogramCoord
              simp only [Nat.pos_of_ne_zero hc0, Nat.pos_of_ne_zero hc'0, ↓reduceIte]
              refine IsApproxIndistinguishable.map ?_ (measurable_thresh _)
              have hlap := isApproxIndistinguishable_cond_laplace_of_params_div
                (half_pos hε) hδ0 hδ1 (by positivity : (0 : ℝ) < 1 / (n : ℝ))
                (by norm_num : (1 : ℝ) ≤ 2)
                (empiricalBinFreq_sub_abs_le_of_adjacent (h := h) hn hAdj k.val)
              have hscale : (1 / (n : ℝ)) / (ε / 2) = stabilityHistogramScale ε n := by
                unfold stabilityHistogramScale
                ring
              rwa [hscale, ← stabilityHistogramRadius_def] at hlap
        exact hbase.mono hαk hβk
      · rw [not_or] at hkdiff
        have hcount_eq : empiricalBinCount h S k.val = empiricalBinCount h S' k.val := by
          unfold empiricalBinCount
          dsimp only
          congr 1
          ext i
          by_cases hi : i = i₀
          · subst hi
            simp [hkdiff.1, hkdiff.2]
          · simp [hi₀ i hi]
        have hcoord_eq : stabilityHistogramCoord h ε δ S k.val =
            stabilityHistogramCoord h ε δ S' k.val := by
          unfold stabilityHistogramCoord
          rw [hcount_eq, empiricalBinFreq_def, empiricalBinFreq_def, hcount_eq]
        have hα0 : αfn k = 0 := by simp [αfn, hkdiff.1, hkdiff.2]
        have hβ0 : βfn k = 0 := by simp [βfn, hkdiff.1, hkdiff.2]
        rw [hcoord_eq, hα0, hβ0]
        exact isApproxIndistinguishable_zero_zero_refl _
    have hpi := IsApproxIndistinguishable.pi_of_isProbabilityMeasure
      (fun k : ↑U ↦ inferInstance) (fun k : ↑U ↦ inferInstance) hcoord
    have hsum_single : ∀ (x : X) {c : ℝ}, 0 ≤ c →
        (∑ k : ↑U, if x ∈ h k.val then c else 0) ≤ c := by
      intro x c hc
      rw [← Finset.sum_filter]
      have hle1 : (Finset.univ.filter fun k : ↑U ↦ x ∈ h k.val).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro k₁ hk₁ k₂ hk₂
        rw [Finset.mem_filter] at hk₁ hk₂
        by_contra hne
        exact (hdisj (fun heq ↦ hne (Subtype.ext heq))).le_bot ⟨hk₁.2, hk₂.2⟩
      calc
        ∑ _ ∈ Finset.univ.filter fun k : ↑U ↦ x ∈ h k.val, c
            = ((Finset.univ.filter fun k : ↑U ↦ x ∈ h k.val).card : ℝ) * c := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) hc
        _ = c := one_mul c
    have hsum_alpha : ∑ k : ↑U, αfn k ≤ ε := by
      rw [Finset.sum_add_distrib]
      linarith [hsum_single (S i₀) (half_pos hε).le, hsum_single (S' i₀) (half_pos hε).le]
    have hsum_beta : ∑ k : ↑U, βfn k ≤ δ := by
      rw [Finset.sum_add_distrib]
      linarith [hsum_single (S i₀) (half_pos hδ0).le, hsum_single (S' i₀) (half_pos hδ0).le]
    rw [hEqS, hEqS']
    exact (hpi.map (measurable_extendFinset U)).mono hsum_alpha hsum_beta
  · have hP : IsProbabilityMeasure (stabilityHistogram h β ε δ S) :=
      isProbabilityMeasure_stabilityHistogram h hβ0 hβ1 hε hδ0 hδ1 S
    have hQ : IsProbabilityMeasure (stabilityHistogram h β ε δ S') :=
      isProbabilityMeasure_stabilityHistogram h hβ0 hβ1 hε hδ0 hδ1 S'
    rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    have hdelta : 1 - β ≤ δ := by linarith
    have hbound : ∀ A B : Fin n → X,
        (stabilityHistogram h β ε δ A).real E ≤
          Real.exp ε * (stabilityHistogram h β ε δ B).real E + δ := by
      intro A B
      have hreal : ∀ C : Fin n → X, (stabilityHistogram h β ε δ C).real E =
          (1 - β) * (Measure.dirac (empiricalBinFreq h C)).real E +
            β * (Measure.dirac (0 : K → ℝ)).real E := by
        intro C
        unfold stabilityHistogram
        simp only [hsum, ↓reduceIte, measureReal_def, add_apply, smul_apply, smul_eq_mul]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hβ1),
          ENNReal.toReal_ofReal hβ0, ← measureReal_def, ← measureReal_def]
      rw [hreal A, hreal B]
      have hA1 : (Measure.dirac (empiricalBinFreq h A)).real E ≤ 1 :=
        (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
      have hB0 : 0 ≤ (Measure.dirac (empiricalBinFreq h B)).real E := measureReal_nonneg
      have hZ0 : 0 ≤ (Measure.dirac (0 : K → ℝ)).real E := measureReal_nonneg
      have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
      have h1 : (1 - β) * (Measure.dirac (empiricalBinFreq h A)).real E ≤ δ :=
        (mul_le_of_le_one_right (sub_nonneg.mpr hβ1) hA1).trans hdelta
      have h2 : 0 ≤ Real.exp ε * ((1 - β) * (Measure.dirac (empiricalBinFreq h B)).real E) :=
        mul_nonneg (Real.exp_pos ε).le (mul_nonneg (sub_nonneg.mpr hβ1) hB0)
      have h3 : β * (Measure.dirac (0 : K → ℝ)).real E ≤
          Real.exp ε * (β * (Measure.dirac (0 : K → ℝ)).real E) :=
        le_mul_of_one_le_left (mul_nonneg hβ0 hZ0) hexp1
      linarith
    exact (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨hbound S S', hbound S' S⟩

/-- **Simultaneous $\ell_\infty$ accuracy of the stability histogram.** For every $\alpha > 0$,
$(\beta, \varepsilon, \delta) \in (0, 1)^3$, and sample size
$n \ge \max\{1, \lceil 18 \ln(1 / (\beta \delta)) / (\alpha \varepsilon) \rceil\}$, with
probability at least $1 - \beta$, every bin estimate `f k` lies within `α` of
`empiricalBinFreq h S k`. -/
theorem stabilityHistogram_accuracy_ge (h : K → Set X) (hdisj : Pairwise (Disjoint on h))
    {n : ℕ} {α β ε δ : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hn : max 1 ⌈18 * Real.log (1 / (β * δ)) / (α * ε)⌉₊ ≤ n) (S : Fin n → X) :
    1 - β ≤ (stabilityHistogram h β ε δ S).real
      {f : K → ℝ | ∀ k : K, |f k - empiricalBinFreq h S k| ≤ α} := by
  classical
  let E : Set (K → ℝ) := {f : K → ℝ | ∀ k : K, |f k - empiricalBinFreq h S k| ≤ α}
  have _ : IsProbabilityMeasure (stabilityHistogram h β ε δ S) :=
    isProbabilityMeasure_stabilityHistogram h hβ0.le hβ1.le hε0 hδ0 hδ1.le S
  by_cases hsum : β + δ < 1
  · have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
    have hrad := radius_bound_of_params hα0 hβ0 hβ1 hε0 hε1 hδ0 hsum hn
    let G := stabilityHistogramActiveBins h S
    let ext : (↑G → ℝ) → (K → ℝ) := fun v k ↦
      let _ := Classical.propDecidable; if hk : k ∈ G then v ⟨k, hk⟩ else 0
    have hcoord_ae : ∀ k : ↑G, ∀ᵐ y ∂stabilityHistogramCoord h ε δ S k.val,
        |y - empiricalBinFreq h S k.val| ≤ α := by
      intro k
      unfold stabilityHistogramCoord
      have hkpos : 0 < empiricalBinCount h S k.val :=
        (mem_activeBins_iff_pos_count hdisj S k.val).mp k.property
      simp only [hkpos, ↓reduceIte]
      have _ := isProbabilityMeasure_cond_laplace
        (stabilityHistogramScale_pos hn_pos hε0)
        (stabilityHistogramRadius_pos hn_pos hε0 hδ0 hδ1.le) (empiricalBinFreq h S k.val)
      rw [ae_map_iff (measurable_thresh _).aemeasurable]
      · filter_upwards [ae_mem_Icc_cond_laplace (empiricalBinFreq h S k.val)
          (stabilityHistogramScale ε n) (stabilityHistogramRadius ε δ n)] with y hy
        have hdist : |y - empiricalBinFreq h S k.val| ≤ stabilityHistogramRadius ε δ n :=
          abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hrad_nn : 0 ≤ stabilityHistogramRadius ε δ n :=
          (stabilityHistogramRadius_pos hn_pos hε0 hδ0 hδ1.le).le
        have hthresh : stabilityHistogramThreshold ε δ n =
            1 / (n : ℝ) + stabilityHistogramRadius ε δ n := rfl
        split_ifs with hyth
        · have hfreq_nn : 0 ≤ empiricalBinFreq h S k.val := by
            unfold empiricalBinFreq; positivity
          have hfreq_le : empiricalBinFreq h S k.val ≤
              1 / (n : ℝ) + 2 * stabilityHistogramRadius ε δ n := by
            linarith [hy.1, hyth, hthresh]
          rw [zero_sub, abs_neg, abs_of_nonneg hfreq_nn]
          exact hfreq_le.trans hrad
        · exact hdist.trans (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])
      · exact measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub_const _))
          measurable_const
    let E' : Set (↑G → ℝ) := {v : ↑G → ℝ | ∀ k : ↑G, |v k - empiricalBinFreq h S k.val| ≤ α}
    have hE'_meas : MeasurableSet E' := by
      have heq : E' = ⋂ k : ↑G, {v : ↑G → ℝ | |v k - empiricalBinFreq h S k.val| ≤ α} := by
        ext v; simp [E']
      rw [heq]
      refine MeasurableSet.iInter fun k ↦ measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply k).sub_const _)) measurable_const
    have hE'_sub : E' ⊆ ext ⁻¹' E := by
      intro v hv k
      by_cases hk : k ∈ G
      · simpa [ext, hk] using hv ⟨k, hk⟩
      · have hc0 : empiricalBinCount h S k = 0 := empiricalBinCount_eq_zero_of_notMem hdisj hk
        have hfreq0 : empiricalBinFreq h S k = 0 := by
          rw [empiricalBinFreq_def, hc0, Nat.cast_zero, zero_div]
        simpa [ext, hk, hfreq0] using hα0.le
    have hpi_ae : ∀ᵐ v ∂(Measure.pi fun k : ↑G ↦ stabilityHistogramCoord h ε δ S k.val),
        v ∈ E' := by
      change ∀ᵐ (v : ↑G → ℝ) ∂_, ∀ k : ↑G, |v k - empiricalBinFreq h S k.val| ≤ α
      rw [Filter.eventually_all]
      intro k
      have _ : ∀ j : ↑G, IsProbabilityMeasure (stabilityHistogramCoord h ε δ S j.val) :=
        fun j ↦ isProbabilityMeasure_stabilityHistogramCoord h hn_pos hε0 hδ0 hδ1.le S j.val
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun j : ↑G ↦ stabilityHistogramCoord h ε δ S j.val) (i := k)).eventually
          (hcoord_ae k)
    have hpi_one :
        (Measure.pi fun k : ↑G ↦ stabilityHistogramCoord h ε δ S k.val) (ext ⁻¹' E) = 1 := by
      have _ : ∀ j : ↑G, IsProbabilityMeasure (stabilityHistogramCoord h ε δ S j.val) :=
        fun j ↦ isProbabilityMeasure_stabilityHistogramCoord h hn_pos hε0 hδ0 hδ1.le S j.val
      have hE'_one : (Measure.pi fun k : ↑G ↦ stabilityHistogramCoord h ε δ S k.val) E' = 1 :=
        (prob_compl_eq_zero_iff hE'_meas).mp (ae_iff.mp hpi_ae)
      exact le_antisymm prob_le_one (hE'_one ▸ measure_mono hE'_sub)
    have hstab_one : (stabilityHistogram h β ε δ S) E = 1 := by
      have _ : ∀ j : ↑G, IsProbabilityMeasure (stabilityHistogramCoord h ε δ S j.val) :=
        fun j ↦ isProbabilityMeasure_stabilityHistogramCoord h hn_pos hε0 hδ0 hδ1.le S j.val
      have _ : IsProbabilityMeasure ((Measure.pi fun k : ↑G ↦
          stabilityHistogramCoord h ε δ S k.val).map ext) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_extendFinset _).aemeasurable).mpr inferInstance
      unfold stabilityHistogram
      simp only [hsum, ↓reduceIte]
      refine le_antisymm prob_le_one ?_
      rw [← hpi_one]
      exact Measure.le_map_apply (measurable_extendFinset G).aemeasurable E
    have hreal_one : (stabilityHistogram h β ε δ S).real E = 1 := by
      rw [measureReal_def, hstab_one, ENNReal.toReal_one]
    linarith [hβ0]
  · have hmem : empiricalBinFreq h S ∈ E := fun k ↦ by
      rw [sub_self, abs_zero]
      exact hα0.le
    have hle : ENNReal.ofReal (1 - β) ≤ (stabilityHistogram h β ε δ S) E := by
      unfold stabilityHistogram
      simp only [hsum, ↓reduceIte, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem hmem, mul_one]
      exact le_self_add
    have hreal : 1 - β ≤ (stabilityHistogram h β ε δ S).real E := by
      have hne : (stabilityHistogram h β ε δ S) E ≠ ⊤ := measure_ne_top _ E
      have := ENNReal.toReal_mono hne hle
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hβ1.le), ← measureReal_def] at this
    exact hreal

/-- Positive non-vacuity witness for `InformationTheory.stabilityHistogram` on `Bool` exercising the
truncated Laplace branch (`β + δ = 3/4 < 1`) and showing non-degeneracy relative to the empirical
histogram. -/
theorem exists_stabilityHistogram_witness :
    ∃ (n : ℕ) (S : Fin n → Bool),
      0 < n ∧
      IsProbabilityMeasure
        (stabilityHistogram (fun b ↦ ({b} : Set Bool)) (1 / 2) (1 / 2) (1 / 4) S) ∧
      IsDifferentiallyPrivate
        (stabilityHistogram (fun b : Bool ↦ ({b} : Set Bool)) (n := n)
          (1 / 2) (1 / 2) (1 / 4)) (1 / 2) (1 / 4) ∧
      1 - (1 / 2 : ℝ) ≤
        (stabilityHistogram (fun b ↦ ({b} : Set Bool)) (1 / 2) (1 / 2) (1 / 4) S).real
          {f | ∀ k, |f k - empiricalBinFreq (fun b ↦ ({b} : Set Bool)) S k| ≤ 1 / 2} ∧
      stabilityHistogram (fun b ↦ ({b} : Set Bool)) (1 / 2) (1 / 2) (1 / 4) S ≠
        Measure.dirac (empiricalBinFreq (fun b ↦ ({b} : Set Bool)) S) := by
  let h : Bool → Set Bool := fun b ↦ {b}
  have hdisj : Pairwise (Disjoint on h) := by
    intro a b hab
    simp [h, hab]
  let n : ℕ := max 1 ⌈18 * Real.log (1 / ((1 / 2 : ℝ) * (1 / 4 : ℝ))) /
    ((1 / 2 : ℝ) * (1 / 2 : ℝ))⌉₊
  let S : Fin n → Bool := fun _ ↦ true
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hprob := isProbabilityMeasure_stabilityHistogram h (β := 1 / 2)
    (ε := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) S
  have hdp := isDifferentiallyPrivate_stabilityHistogram (n := n) hdisj (β := 1 / 2)
    (ε := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hacc := stabilityHistogram_accuracy_ge h hdisj (n := n) (α := 1 / 2) (β := 1 / 2)
    (ε := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl S
  have hne : stabilityHistogram h (1 / 2) (1 / 2) (1 / 4) S ≠
      Measure.dirac (empiricalBinFreq h S) := by
    intro heq
    have hset : MeasurableSet ({f : Bool → ℝ | f true = 1}) :=
      (measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply true)
    have hdirac1 : (Measure.dirac (empiricalBinFreq h S)) {f : Bool → ℝ | f true = 1} = 1 := by
      refine Measure.dirac_apply_of_mem ?_
      change empiricalBinFreq h S true = 1
      rw [empiricalBinFreq_def]
      have hc : empiricalBinCount h S true = n := by
        unfold empiricalBinCount h S
        simp
      rw [hc, div_self (Nat.cast_ne_zero.mpr hn_pos.ne')]
    have hstab0 : (stabilityHistogram h (1 / 2) (1 / 2) (1 / 4) S)
        {f : Bool → ℝ | f true = 1} = 0 := by
      have hG : true ∈ stabilityHistogramActiveBins h S := by
        rw [mem_activeBins_iff_pos_count hdisj]
        unfold empiricalBinCount h S
        simpa using hn_pos
      have hsum : (1 / 2 : ℝ) + 1 / 4 < 1 := by norm_num
      unfold stabilityHistogram
      simp only [hsum, ↓reduceIte]
      rw [Measure.map_apply (measurable_extendFinset _) hset]
      have hpre_sub : (fun (v : ↑(stabilityHistogramActiveBins h S) → ℝ) (k : Bool) ↦
          let _ := Classical.propDecidable
          if hk : k ∈ stabilityHistogramActiveBins h S then v ⟨k, hk⟩ else 0) ⁻¹'
            {f : Bool → ℝ | f true = 1} ⊆
          {v : ↑(stabilityHistogramActiveBins h S) → ℝ | v ⟨true, hG⟩ = 1} := by
        intro v hv
        change v ⟨true, hG⟩ = 1
        simpa [hG] using hv
      refine measure_mono_null hpre_sub ?_
      have _ : ∀ k : ↑(stabilityHistogramActiveBins h S),
          IsProbabilityMeasure (stabilityHistogramCoord h (1 / 2) (1 / 4) S k.val) :=
        fun k ↦ isProbabilityMeasure_stabilityHistogramCoord h hn_pos
          (by norm_num) (by norm_num) (by norm_num) S k.val
      have hpre_eval : {v : ↑(stabilityHistogramActiveBins h S) → ℝ | v ⟨true, hG⟩ = 1} =
          (Function.eval (⟨true, hG⟩ : ↑(stabilityHistogramActiveBins h S)) :
            (↑(stabilityHistogramActiveBins h S) → ℝ) → ℝ) ⁻¹' {(1 : ℝ)} := rfl
      let μG := fun k : ↑(stabilityHistogramActiveBins h S) ↦
        stabilityHistogramCoord h (1 / 2) (1 / 4) S k.val
      rw [hpre_eval, ← Measure.map_apply
          (measurable_pi_apply (⟨true, hG⟩ : ↑(stabilityHistogramActiveBins h S)))
          (measurableSet_singleton (1 : ℝ)),
        (measurePreserving_eval μG ⟨true, hG⟩).map_eq]
      dsimp only [μG]
      unfold stabilityHistogramCoord
      have hcpos : 0 < empiricalBinCount h S true :=
        (mem_activeBins_iff_pos_count hdisj S true).mp hG
      simp only [hcpos, ↓reduceIte]
      rw [Measure.map_apply (measurable_thresh _) (measurableSet_singleton (1 : ℝ))]
      have hpre_thresh :
          (fun y : ℝ ↦
              if y ≤ stabilityHistogramThreshold (1 / 2) (1 / 4) n then 0 else y) ⁻¹'
            {(1 : ℝ)} ⊆ {(1 : ℝ)} := by
        intro y hy
        change (if y ≤ stabilityHistogramThreshold (1 / 2) (1 / 4) n then 0 else y) = 1 at hy
        split_ifs at hy
        · norm_num at hy
        · exact hy
      refine measure_mono_null hpre_thresh ?_
      exact cond_laplace_absolutelyContinuous _ _ _ (measure_singleton 1)
    rw [heq] at hstab0
    rw [hdirac1] at hstab0
    exact zero_ne_one hstab0.symm
  exact ⟨n, S, hn_pos, hprob, hdp, hacc, hne⟩

/-- Sharpness witness: the unperturbed empirical bin-frequency map on `Bool` fails
`(ε, δ)`-differential privacy for every `n ≥ 1`, `ε : ℝ`, and `δ < 1`. -/
theorem not_isDifferentiallyPrivate_empiricalBinFreq {n : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hδ : δ < 1) :
    ¬ IsDifferentiallyPrivate (fun S : Fin n → Bool ↦
      Measure.dirac (empiricalBinFreq (fun b ↦ ({b} : Set Bool)) S)) ε δ := by
  classical
  let h : Bool → Set Bool := fun b ↦ {b}
  intro hdp
  let i₀ : Fin n := ⟨0, hn⟩
  let S : Fin n → Bool := fun _ ↦ true
  let S' : Fin n → Bool := Function.update S i₀ false
  have hAdj : AdjacentDatasets S S' := adjacentDatasets_update S i₀ false
  have hind := (isDifferentiallyPrivate_iff _ _ _).mp hdp S S' hAdj
  let E : Set (Bool → ℝ) := {f : Bool → ℝ | f true = 1}
  have hEm : MeasurableSet E :=
    (measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply true)
  have h1 := (hind.approxIndistinguishableReal hEm).1
  have hS : (Measure.dirac (empiricalBinFreq h S)).real E = 1 := by
    have hmem : empiricalBinFreq h S ∈ E := by
      change empiricalBinFreq h S true = 1
      rw [empiricalBinFreq_def]
      have hc : empiricalBinCount h S true = n := by
        unfold empiricalBinCount h S
        simp
      rw [hc, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    rw [measureReal_def, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one]
  have hS' : (Measure.dirac (empiricalBinFreq h S')).real E = 0 := by
    have hnot : empiricalBinFreq h S' ∉ E := by
      intro hmem
      change empiricalBinFreq h S' true = 1 at hmem
      rw [empiricalBinFreq_def, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hn.ne')] at hmem
      have hlt : empiricalBinCount h S' true < n := by
        unfold empiricalBinCount h
        have hi₀_not : S' i₀ ∉ ({true} : Set Bool) := by simp [S']
        have hsub_le : (Finset.univ.filter fun i : Fin n ↦ S' i ∈ ({true} : Set Bool)) ⊆
            Finset.univ := Finset.filter_subset _ _
        convert (Finset.card_lt_card ⟨hsub_le, ?_⟩).trans_eq (Fintype.card_fin n)
        intro hsub
        have hmem_i₀ :
            i₀ ∈ Finset.univ.filter (fun i : Fin n ↦ S' i ∈ ({true} : Set Bool)) :=
          hsub (Finset.mem_univ i₀)
        rw [Finset.mem_filter] at hmem_i₀
        exact hi₀_not hmem_i₀.2
      have hcast : (empiricalBinCount h S' true : ℕ) = n := by exact_mod_cast hmem
      omega
    rw [measureReal_def, Measure.dirac_apply' _ hEm, Set.indicator_of_notMem hnot,
      ENNReal.toReal_zero]
  rw [hS, hS', mul_zero, zero_add] at h1
  linarith

end MainTheorems

end InformationTheory
