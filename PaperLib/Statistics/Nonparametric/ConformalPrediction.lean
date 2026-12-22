module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.SteinMethod.MultivariatePoisson

/-!
# Weighted and Split Conformal Prediction Beyond Exchangeability

Distribution-free finite-sample marginal coverage theory for split and weighted conformal
prediction under standard Lean axioms, following V. Vovk, A. Gammerman, and G. Shafer,
*Algorithmic Learning in a Random World*, Springer, 2005, and R. F. Barber, E. J. Candès,
A. Ramdas, and R. J. Tibshirani, *Conformal prediction beyond exchangeability*, The Annals of
Statistics 51(2), 816–845, 2023.

## Main declarations (`Statistics.*`)

- `conformalNormWeight`, `conformalTestWeight`, `sum_conformalNormWeight_add_test_eq_one`,
  `conformalNormWeight_le_conformalTestWeight`: normalized calibration and test weights.
- `weightedConformalMeasure`, `weightedConformalCdf`, `weightedConformalQuantile`,
  `weightedConformalQuantile_le_iff`, `weightedConformalQuantile_lt_top_iff`,
  `coe_le_weightedConformalQuantile_iff`, `measurableSet_le_weightedConformalQuantile`,
  `weightedConformalQuantileReal`, `weightedConformalQuantileReal_eq_quantile`: weighted score
  measure, CDF closed forms, Galois connection, measurability, and `Measure.quantile` bridge.
- `conformalPredictionSet`, `conformalPredictionSetReal`, `conformalPredictionSet_coe_eq`:
  extended-real and real-threshold conformal prediction sets.
- `jointScoreLaw`, `swappedJointScoreLaw`, `weighted_conformal_coverage_ge`,
  `weighted_conformal_coverage_real_ge`, `weighted_conformal_predictionSet_coverage_ge`,
  `exchangeable_conformal_coverage_ge`, `split_conformal_coverage_ge`,
  `probTvDist_swappedJointScoreLaw_le_two_mul_marginal`, `weighted_conformal_coverage_indep_ge`,
  `exists_weight_cap_violation_undercoverage`: nonexchangeable, exchangeable, split, and
  independent marginal coverage bounds and sharpness of $\forall i,\; w_i \le w_{\mathrm{test}}$.

## References

* Anutam Srinivasan, Antoine Leeman, Glen Chou, *Safety Beyond the Training Data: Robust
  Out-of-Distribution MPC via Conformalized System Level Synthesis*, arXiv:2602.12047 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Statistics

/-! ### Normalized Conformal Weights -/

section NormalizedWeights
variable {n : ℕ}

/-- Normalized calibration weight $w_i / (1 + \sum_{j=0}^{n-1} w_j)$ from unnormalized weights. -/
@[expose] noncomputable def conformalNormWeight (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  w i / (1 + ∑ j, w j)

theorem conformalNormWeight_def (w : Fin n → ℝ) (i : Fin n) :
    conformalNormWeight w i = w i / (1 + ∑ j, w j) := rfl

/-- Normalized conformal test weight $1 / (1 + \sum_{j=0}^{n-1} w_j)$ placed at $+\infty$. -/
@[expose] noncomputable def conformalTestWeight (w : Fin n → ℝ) : ℝ := 1 / (1 + ∑ j, w j)

theorem conformalTestWeight_def (w : Fin n → ℝ) : conformalTestWeight w = 1 / (1 + ∑ j, w j) := rfl

private lemma one_add_sum_pos_of_nonneg {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 < 1 + ∑ j, w j := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hw j]

/-- Nonnegativity of normalized calibration weights when unnormalized weights are nonnegative. -/
theorem conformalNormWeight_nonneg {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    0 ≤ conformalNormWeight w i := div_nonneg (hw i) (one_add_sum_pos_of_nonneg hw).le

/-- Strict positivity of the normalized test weight when unnormalized weights are nonnegative. -/
theorem conformalTestWeight_pos {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 < conformalTestWeight w := div_pos one_pos (one_add_sum_pos_of_nonneg hw)

/-- Nonnegativity of the normalized test weight when unnormalized weights are nonnegative. -/
theorem conformalTestWeight_nonneg {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ conformalTestWeight w := (conformalTestWeight_pos hw).le

/-- Normalized calibration weights and test weight sum to $1$. -/
theorem sum_conformalNormWeight_add_test_eq_one {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ i, conformalNormWeight w i) + conformalTestWeight w = 1 := by
  simp only [conformalNormWeight_def, conformalTestWeight_def, ← Finset.sum_div]
  rw [← add_div, add_comm]; exact div_self (one_add_sum_pos_of_nonneg hw).ne'

/-- The total normalized calibration mass is strictly less than $1$. -/
theorem sum_conformalNormWeight_lt_one {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i, conformalNormWeight w i < 1 := by
  linarith [sum_conformalNormWeight_add_test_eq_one hw, conformalTestWeight_pos hw]

/-- The total normalized calibration mass is at most $1$. -/
theorem sum_conformalNormWeight_le_one {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i, conformalNormWeight w i ≤ 1 := (sum_conformalNormWeight_lt_one hw).le

/-- For weights in $[0, 1]$, each normalized calibration weight is at most the test weight. -/
theorem conformalNormWeight_le_conformalTestWeight {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (i : Fin n) :
    conformalNormWeight w i ≤ conformalTestWeight w :=
  div_le_div_of_nonneg_right (hw1 i) (one_add_sum_pos_of_nonneg hw).le

/-- Uniform unnormalized weights $w \equiv 1$ yield calibration weights $1 / (n + 1)$. -/
@[simp, grind =] theorem conformalNormWeight_const_one (i : Fin n) :
    conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ)) i = 1 / ((n : ℝ) + 1) := by
  simp [conformalNormWeight_def, add_comm (1 : ℝ)]

/-- Uniform unnormalized weights $w \equiv 1$ yield test weight $1 / (n + 1)$. -/
@[simp, grind =] theorem conformalTestWeight_const_one (n : ℕ) :
    conformalTestWeight (fun _ : Fin n ↦ (1 : ℝ)) = 1 / ((n : ℝ) + 1) := by
  simp [conformalTestWeight_def, add_comm (1 : ℝ)]

end NormalizedWeights

/-! ### Weighted Empirical Score Distribution on `EReal` and Calibrated Quantile -/

private lemma finset_sum_measure_apply {ι E : Type*} [MeasurableSpace E] (s : Finset ι)
    (μ : ι → Measure E) (A : Set E) : (∑ a ∈ s, μ a) A = ∑ a ∈ s, μ a A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

section WeightedQuantile
variable {n : ℕ}

/-- Weighted empirical conformal score measure
$\sum_{i=0}^{n-1} w_i \delta_{s_i} + w_{\mathrm{test}} \delta_{+\infty}$ on `EReal`. -/
@[expose] noncomputable def weightedConformalMeasure (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) : Measure EReal :=
  (∑ i : Fin n, ENNReal.ofReal (wCalib i) • Measure.dirac (s i : EReal)) +
    ENNReal.ofReal wTest • Measure.dirac ⊤

theorem weightedConformalMeasure_def (wCalib : Fin n → ℝ) (wTest : ℝ) (s : Fin n → ℝ) :
    weightedConformalMeasure wCalib wTest s =
      (∑ i : Fin n, ENNReal.ofReal (wCalib i) • Measure.dirac (s i : EReal)) +
        ENNReal.ofReal wTest • Measure.dirac ⊤ := rfl

private lemma weightedConformalMeasure_apply (wCalib : Fin n → ℝ) (wTest : ℝ) (s : Fin n → ℝ)
    {A : Set EReal} (hA : MeasurableSet A) :
    weightedConformalMeasure wCalib wTest s A =
      (∑ i : Fin n, ENNReal.ofReal (wCalib i) * A.indicator 1 (s i : EReal)) +
        ENNReal.ofReal wTest * A.indicator 1 ⊤ := by
  rw [weightedConformalMeasure_def, add_apply, finset_sum_measure_apply]
  simp [Measure.dirac_apply' _ hA, smul_eq_mul]

/-- `weightedConformalMeasure wCalib wTest s` is always a finite measure on `EReal`. -/
instance instIsFiniteMeasureWeightedConformalMeasure (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) : IsFiniteMeasure (weightedConformalMeasure wCalib wTest s) := by
  refine ⟨?_⟩; rw [weightedConformalMeasure_apply wCalib wTest s MeasurableSet.univ]
  simp [ENNReal.add_lt_top, ENNReal.sum_lt_top]

/-- Nonnegative calibration and test weights summing to $1$ define a probability measure. -/
theorem isProbabilityMeasure_weightedConformalMeasure {wCalib : Fin n → ℝ} {wTest : ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (hwTest : 0 ≤ wTest) (hsum : (∑ i, wCalib i) + wTest = 1)
    (s : Fin n → ℝ) : IsProbabilityMeasure (weightedConformalMeasure wCalib wTest s) := by
  refine ⟨?_⟩; rw [weightedConformalMeasure_apply wCalib wTest s MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ hw i) hwTest, hsum, ENNReal.ofReal_one]

/-- Cumulative distribution function $t \mapsto \mu((-\infty, t])$ of `weightedConformalMeasure`. -/
@[expose] noncomputable def weightedConformalCdf (wCalib : Fin n → ℝ) (wTest : ℝ) (s : Fin n → ℝ)
    (t : EReal) : ℝ := (weightedConformalMeasure wCalib wTest s).real (Set.Iic t)

theorem weightedConformalCdf_def (wCalib : Fin n → ℝ) (wTest : ℝ) (s : Fin n → ℝ) (t : EReal) :
    weightedConformalCdf wCalib wTest s t =
      (weightedConformalMeasure wCalib wTest s).real (Set.Iic t) := rfl

/-- Nonnegativity of `weightedConformalCdf`. -/
theorem weightedConformalCdf_nonneg (wCalib : Fin n → ℝ) (wTest : ℝ) (s : Fin n → ℝ) (t : EReal) :
    0 ≤ weightedConformalCdf wCalib wTest s t := measureReal_nonneg

/-- Monotonicity of `weightedConformalCdf` on `EReal`. -/
theorem weightedConformalCdf_mono {wCalib : Fin n → ℝ} {wTest : ℝ} {s : Fin n → ℝ}
    {t₁ t₂ : EReal} (h : t₁ ≤ t₂) :
    weightedConformalCdf wCalib wTest s t₁ ≤ weightedConformalCdf wCalib wTest s t₂ :=
  measureReal_mono (Set.Iic_subset_Iic.mpr h)

/-- At $\bot = -\infty$, `weightedConformalCdf` vanishes. -/
@[simp, grind =] theorem weightedConformalCdf_bot (wCalib : Fin n → ℝ) (wTest : ℝ) (s : Fin n → ℝ) :
    weightedConformalCdf wCalib wTest s ⊥ = 0 := by
  rw [weightedConformalCdf_def, measureReal_def,
    weightedConformalMeasure_apply wCalib wTest s measurableSet_Iic]; simp [EReal.coe_ne_bot]

/-- At any finite $x \in \mathbb{R}$, `weightedConformalCdf` sums weights with $s_i \le x$. -/
@[simp, grind =] theorem weightedConformalCdf_coe {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (wTest : ℝ) (s : Fin n → ℝ) (x : ℝ) : weightedConformalCdf wCalib wTest s (x : EReal) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ s i ≤ x), wCalib i := by
  rw [weightedConformalCdf_def, measureReal_def,
    weightedConformalMeasure_apply wCalib wTest s measurableSet_Iic,
    Set.indicator_of_notMem (by simp : (⊤ : EReal) ∉ Set.Iic (x : EReal)), mul_zero, add_zero,
    ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by by_cases h : (s i : EReal) ≤ (x : EReal) <;> simp [Set.mem_Iic, h]), Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hle : s i ≤ x <;>
      simp [Set.mem_Iic, EReal.coe_le_coe_iff, hle, ENNReal.toReal_ofReal (hw i)]

/-- At $\top = +\infty$, `weightedConformalCdf` equals $(\sum_i w_i) + w_{\mathrm{test}}$. -/
@[simp, grind =] theorem weightedConformalCdf_top {wCalib : Fin n → ℝ} {wTest : ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (hwTest : 0 ≤ wTest) (s : Fin n → ℝ) :
    weightedConformalCdf wCalib wTest s ⊤ = (∑ i, wCalib i) + wTest := by
  rw [weightedConformalCdf_def, Set.Iic_top, measureReal_def,
    weightedConformalMeasure_apply wCalib wTest s MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hwTest]
  exact congrArg (· + wTest) (Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hw i))

/-- Lower quantile $\inf \{t \mid \mathrm{level} \le F(t)\}$ on `EReal`. -/
@[expose] noncomputable def weightedConformalQuantile (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) (level : ℝ) : EReal :=
  sInf {t : EReal | level ≤ weightedConformalCdf wCalib wTest s t}

theorem weightedConformalQuantile_def (wCalib : Fin n → ℝ) (wTest : ℝ) (s : Fin n → ℝ) (level : ℝ) :
    weightedConformalQuantile wCalib wTest s level =
      sInf {t : EReal | level ≤ weightedConformalCdf wCalib wTest s t} := rfl

/-- Monotonicity of `weightedConformalQuantile` in the target level. -/
theorem weightedConformalQuantile_mono_level (wCalib : Fin n → ℝ) (wTest : ℝ) (s : Fin n → ℝ)
    {level₁ level₂ : ℝ} (h : level₁ ≤ level₂) :
    weightedConformalQuantile wCalib wTest s level₁ ≤
      weightedConformalQuantile wCalib wTest s level₂ := sInf_le_sInf fun _ ht ↦ h.trans ht

/-- Any threshold $t$ with cumulative mass at least `level` bounds `weightedConformalQuantile`. -/
theorem weightedConformalQuantile_le_of_le_cdf {wCalib : Fin n → ℝ} {wTest : ℝ} {s : Fin n → ℝ}
    {level : ℝ} {t : EReal} (h : level ≤ weightedConformalCdf wCalib wTest s t) :
    weightedConformalQuantile wCalib wTest s level ≤ t := sInf_le h

/-- At any positive level, `weightedConformalQuantile` is strictly above $\bot = -\infty$. -/
theorem weightedConformalQuantile_ne_bot {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (wTest : ℝ) (s : Fin n → ℝ) {level : ℝ} (hlevel0 : 0 < level) :
    weightedConformalQuantile wCalib wTest s level ≠ ⊥ := by
  have hm_ne_bot : (Finset.univ.inf fun i : Fin n ↦ (s i : EReal)) ≠ ⊥ := by
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with hemp | hne
    · simp [hemp]
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne fun i : Fin n ↦ (s i : EReal)
      rw [← Finset.inf'_eq_inf hne, hi₀]; exact EReal.coe_ne_bot (s i₀)
  have hm_le : (Finset.univ.inf fun i : Fin n ↦ (s i : EReal)) ≤
      weightedConformalQuantile wCalib wTest s level := le_sInf fun t ht ↦ by
    induction t using EReal.rec with
    | bot => rw [mem_ofPred_eq, weightedConformalCdf_bot] at ht; linarith
    | coe x =>
      rw [mem_ofPred_eq, weightedConformalCdf_coe hw wTest s x] at ht
      obtain ⟨i, hi⟩ : (Finset.univ.filter (fun i : Fin n ↦ s i ≤ x)).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at ht
        linarith
      exact (Finset.inf_le (Finset.mem_univ i)).trans
        (EReal.coe_le_coe_iff.mpr (Finset.mem_filter.mp hi).2)
    | top => exact le_top
  intro hbot; rw [hbot, le_bot_iff] at hm_le; exact hm_ne_bot hm_le

private lemma le_weightedConformalCdf_of_eq_coe {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (wTest : ℝ) (s : Fin n → ℝ) {level x : ℝ}
    (hq : weightedConformalQuantile wCalib wTest s level = (x : EReal)) :
    level ≤ weightedConformalCdf wCalib wTest s (x : EReal) := by
  let J := Finset.univ.filter (fun i : Fin n ↦ x < s i)
  obtain ⟨u, hxu, hfilter⟩ : ∃ u : ℝ, x < u ∧
      Finset.univ.filter (fun i ↦ s i ≤ u) = Finset.univ.filter (fun i ↦ s i ≤ x) := by
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · refine ⟨x + 1, by linarith, Finset.ext fun i ↦ ?_⟩
      have hsi : s i ≤ x := by
        by_contra hgt; have hi : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hgt⟩
        rw [hJ] at hi; exact Finset.notMem_empty i hi
      simp [hsi, show s i ≤ x + 1 by linarith]
    · let m := J.inf' hJ s
      have hxm : x < m := (Finset.lt_inf'_iff hJ).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
      refine ⟨(x + m) / 2, by linarith, Finset.ext fun i ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hiu ↦ ?_, fun _ ↦ by linarith⟩
      by_contra hgt; have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hgt⟩
      linarith [Finset.inf'_le s hiJ]
  have hlt : weightedConformalQuantile wCalib wTest s level < (u : EReal) :=
    hq ▸ EReal.coe_lt_coe_iff.mpr hxu
  obtain ⟨t, ht, htu⟩ : ∃ t : EReal, level ≤ weightedConformalCdf wCalib wTest s t ∧
      t < (u : EReal) := by
    by_contra hno; push Not at hno; exact not_le_of_gt hlt (le_sInf fun t ht ↦ hno t ht)
  exact (ht.trans (weightedConformalCdf_mono htu.le)).trans_eq
    ((weightedConformalCdf_coe hw wTest s u).trans
      ((congrArg (∑ i ∈ ·, wCalib i) hfilter).trans (weightedConformalCdf_coe hw wTest s x).symm))

/-- Right-continuity attainment: $F(q(\mathrm{level})) \ge \mathrm{level}$ when admissible. -/
theorem le_weightedConformalCdf_quantile {wCalib : Fin n → ℝ} {wTest : ℝ} {s : Fin n → ℝ}
    {level : ℝ} (hw : ∀ i, 0 ≤ wCalib i) (hwTest : 0 ≤ wTest)
    (hlevel : level ≤ (∑ i, wCalib i) + wTest) :
    level ≤ weightedConformalCdf wCalib wTest s
      (weightedConformalQuantile wCalib wTest s level) := by
  rcases eq_bot_or_bot_lt (weightedConformalQuantile wCalib wTest s level) with hbot | hbot
  · rw [hbot, weightedConformalCdf_bot]
    by_contra hpos; exact weightedConformalQuantile_ne_bot hw wTest s (not_le.mp hpos) hbot
  · rcases eq_top_or_lt_top (weightedConformalQuantile wCalib wTest s level) with htop | htop
    · rw [htop, weightedConformalCdf_top hw hwTest s]; exact hlevel
    · lift weightedConformalQuantile wCalib wTest s level to ℝ using ⟨htop.ne, hbot.ne'⟩ with x hx
      exact le_weightedConformalCdf_of_eq_coe hw wTest s hx.symm

/-- Exact Galois connection between `weightedConformalQuantile` and `weightedConformalCdf`. -/
theorem weightedConformalQuantile_le_iff {wCalib : Fin n → ℝ} {wTest : ℝ} {s : Fin n → ℝ}
    {level : ℝ} {t : EReal} (hw : ∀ i, 0 ≤ wCalib i) (hwTest : 0 ≤ wTest)
    (hlevel : level ≤ (∑ i, wCalib i) + wTest) :
    weightedConformalQuantile wCalib wTest s level ≤ t ↔
      level ≤ weightedConformalCdf wCalib wTest s t :=
  ⟨fun h ↦ (le_weightedConformalCdf_quantile hw hwTest hlevel).trans
    (weightedConformalCdf_mono h), weightedConformalQuantile_le_of_le_cdf⟩

/-- `weightedConformalQuantile` is strictly less than $\top$ iff $\mathrm{level} \le \sum_i w_i$. -/
theorem weightedConformalQuantile_lt_top_iff {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (wTest : ℝ) (s : Fin n → ℝ) (level : ℝ) :
    weightedConformalQuantile wCalib wTest s level < ⊤ ↔ level ≤ ∑ i, wCalib i := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨t, ht, httop⟩ : ∃ t : EReal, level ≤ weightedConformalCdf wCalib wTest s t ∧ t < ⊤ := by
      by_contra hno; push Not at hno
      exact not_le_of_gt hlt (le_sInf fun t ht ↦ top_le_iff.mp (hno t ht) ▸ le_rfl)
    induction t using EReal.rec with
    | bot => rw [weightedConformalCdf_bot] at ht; exact ht.trans (Finset.sum_nonneg fun i _ ↦ hw i)
    | coe x =>
      rw [weightedConformalCdf_coe hw wTest s x] at ht
      exact ht.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ ↦ hw i)
    | top => exact (lt_irrefl ⊤ httop).elim
  · rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with hemp | hne
    · exact (weightedConformalQuantile_le_of_le_cdf ((hle.trans_eq (by simp [hemp])).trans
        (weightedConformalCdf_nonneg wCalib wTest s 0))).trans_lt (EReal.coe_lt_top 0)
    · let M : ℝ := Finset.univ.sup' hne s
      have hM : level ≤ weightedConformalCdf wCalib wTest s (M : EReal) := by
        rw [weightedConformalCdf_coe hw wTest s M,
          Finset.filter_eq_self.mpr fun i hi ↦ Finset.le_sup' s hi]; exact hle
      exact (weightedConformalQuantile_le_of_le_cdf hM).trans_lt (EReal.coe_lt_top M)

/-- When $\sum_i w_i < \mathrm{level}$, `weightedConformalQuantile` equals $\top$. -/
theorem weightedConformalQuantile_eq_top_of_gt {wCalib : Fin n → ℝ} {wTest : ℝ} {s : Fin n → ℝ}
    {level : ℝ} (hw : ∀ i, 0 ≤ wCalib i) (hgt : ∑ i, wCalib i < level) :
    weightedConformalQuantile wCalib wTest s level = ⊤ := by
  rw [← not_lt_top_iff, weightedConformalQuantile_lt_top_iff hw, not_le]; exact hgt

/-- Single-score evaluation ($n = 1$) when $0 < \mathrm{level} \le w_0$. -/
theorem weightedConformalQuantile_fin_one {wCalib : Fin 1 → ℝ} {wTest : ℝ} {s : Fin 1 → ℝ}
    {level : ℝ} (hlevel0 : 0 < level) (hlevel1 : level ≤ wCalib 0) :
    weightedConformalQuantile wCalib wTest s level = (s 0 : EReal) := by
  have hw : ∀ i : Fin 1, 0 ≤ wCalib i := fun i ↦ by fin_cases i; exact hlevel0.le.trans hlevel1
  refine le_antisymm (weightedConformalQuantile_le_of_le_cdf ?_) (le_sInf fun t ht ↦ ?_)
  · have hmem : Finset.univ.filter (fun i : Fin 1 ↦ s i ≤ s 0) = {0} := by ext i; fin_cases i; simp
    rw [weightedConformalCdf_coe hw wTest s (s 0), hmem, Finset.sum_singleton]; exact hlevel1
  · induction t using EReal.rec with
    | bot => rw [mem_ofPred_eq, weightedConformalCdf_bot] at ht; linarith
    | coe x =>
      rw [mem_ofPred_eq, weightedConformalCdf_coe hw wTest s x] at ht; by_contra hlt
      have hemp : Finset.univ.filter (fun i : Fin 1 ↦ s i ≤ x) = ∅ := by
        ext i; fin_cases i; simp [not_le_of_gt (not_le.mp (mt EReal.coe_le_coe_iff.mpr hlt))]
      rw [hemp, Finset.sum_empty] at ht; linarith
    | top => exact le_top

/-- Finite-subset characterization of $(y : \mathbb{R}) \le q$ when $\mathrm{level} > 0$. -/
theorem coe_le_weightedConformalQuantile_iff {wCalib : Fin n → ℝ} {wTest : ℝ} {s : Fin n → ℝ}
    {level y : ℝ} (hw : ∀ i, 0 ≤ wCalib i) (hlevel0 : 0 < level) :
    (y : EReal) ≤ weightedConformalQuantile wCalib wTest s level ↔
      ∀ I : Finset (Fin n), level ≤ (∑ i ∈ I, wCalib i) → ∃ i ∈ I, y ≤ s i := by
  rw [weightedConformalQuantile_def, le_sInf_iff]; refine ⟨fun h I hI ↦ ?_, fun h t ht ↦ ?_⟩
  · have hne : I.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hI
      linarith
    let x : ℝ := I.sup' hne s
    have hcdf : level ≤ weightedConformalCdf wCalib wTest s (x : EReal) := by
      rw [weightedConformalCdf_coe hw wTest s x]
      exact hI.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.le_sup' s hi⟩)
        fun i _ _ ↦ hw i)
    obtain ⟨i, hi, hsi⟩ := Finset.exists_mem_eq_sup' hne s
    exact ⟨i, hi, (EReal.coe_le_coe_iff.mp (h (x : EReal) hcdf)).trans_eq hsi⟩
  · induction t using EReal.rec with
    | bot => rw [mem_ofPred_eq, weightedConformalCdf_bot] at ht; linarith
    | coe x =>
      rw [mem_ofPred_eq, weightedConformalCdf_coe hw wTest s x] at ht
      obtain ⟨i, hi, hyi⟩ := h (Finset.univ.filter fun i ↦ s i ≤ x) ht
      exact EReal.coe_le_coe_iff.mpr (hyi.trans (Finset.mem_filter.mp hi).2)
    | top => exact le_top

/-- Measurability of the weighted conformal coverage event for measurable scores. -/
theorem measurableSet_le_weightedConformalQuantile {Ω : Type*} [MeasurableSpace Ω]
    {wCalib : Fin n → ℝ} {wTest : ℝ} {sCalib : Fin n → Ω → ℝ} {sTest : Ω → ℝ} {level : ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (hlevel0 : 0 < level)
    (hsCalib : ∀ i, Measurable (sCalib i)) (hsTest : Measurable sTest) :
    MeasurableSet {ω : Ω | (sTest ω : EReal) ≤
      weightedConformalQuantile wCalib wTest (fun i ↦ sCalib i ω) level} := by
  have heq : {ω : Ω | (sTest ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ sCalib i ω) level} =
      ⋂ (I : Finset (Fin n)) (_ : level ≤ ∑ i ∈ I, wCalib i),
        ⋃ i ∈ I, {ω : Ω | sTest ω ≤ sCalib i ω} := by
    ext ω; simp [coe_le_weightedConformalQuantile_iff hw hlevel0]
  rw [heq]; exact MeasurableSet.iInter fun I ↦ MeasurableSet.iInter fun _ ↦
    I.measurableSet_biUnion fun i _ ↦ measurableSet_le hsTest (hsCalib i)

/-- Real-valued projection `(weightedConformalQuantile wCalib wTest s level).toReal`. -/
@[expose] noncomputable def weightedConformalQuantileReal (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) (level : ℝ) : ℝ :=
  (weightedConformalQuantile wCalib wTest s level).toReal

theorem weightedConformalQuantileReal_def (wCalib : Fin n → ℝ) (wTest : ℝ) (s : Fin n → ℝ)
    (level : ℝ) : weightedConformalQuantileReal wCalib wTest s level =
      (weightedConformalQuantile wCalib wTest s level).toReal := rfl

/-- Coercing `weightedConformalQuantileReal` to `EReal` recovers `weightedConformalQuantile` when
$0 < \mathrm{level} \le \sum_i w_i$. -/
theorem coe_weightedConformalQuantileReal {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (wTest : ℝ) (s : Fin n → ℝ) {level : ℝ} (hlevel0 : 0 < level) (hlevel : level ≤ ∑ i, wCalib i) :
    (weightedConformalQuantileReal wCalib wTest s level : EReal) =
      weightedConformalQuantile wCalib wTest s level :=
  EReal.coe_toReal ((weightedConformalQuantile_lt_top_iff hw wTest s level).mpr hlevel).ne
    (weightedConformalQuantile_ne_bot hw wTest s hlevel0)

/-- Real-threshold Galois connection when $0 < \mathrm{level} \le \sum_i w_i$. -/
theorem weightedConformalQuantileReal_le_iff {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (wTest : ℝ) (s : Fin n → ℝ) {level x : ℝ} (hlevel0 : 0 < level)
    (hlevel : level ≤ ∑ i, wCalib i) :
    weightedConformalQuantileReal wCalib wTest s level ≤ x ↔
      level ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ s i ≤ x), wCalib i := by
  rw [← EReal.coe_le_coe_iff, coe_weightedConformalQuantileReal hw wTest s hlevel0 hlevel]
  refine ⟨fun h ↦ ?_, fun h ↦ weightedConformalQuantile_le_of_le_cdf
      (by rwa [weightedConformalCdf_coe hw wTest s x])⟩
  have hq := le_weightedConformalCdf_of_eq_coe hw wTest s
    (coe_weightedConformalQuantileReal hw wTest s hlevel0 hlevel).symm
  rw [← coe_weightedConformalQuantileReal hw wTest s hlevel0 hlevel] at h
  exact (hq.trans (weightedConformalCdf_mono h)).trans_eq (weightedConformalCdf_coe hw wTest s x)

/-- Nonnegativity of `weightedConformalQuantileReal` for nonnegative weights and scores. -/
theorem weightedConformalQuantileReal_nonneg {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (wTest : ℝ) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (level : ℝ) :
    0 ≤ weightedConformalQuantileReal wCalib wTest s level := by
  rcases le_or_gt level 0 with hle0 | hgt0
  · simp [weightedConformalQuantileReal_def,
      le_bot_iff.mp (weightedConformalQuantile_le_of_le_cdf (by simpa using hle0))]
  · rcases le_or_gt level (∑ i, wCalib i) with hle | hgt
    · by_contra hneg
      have hcdf := (weightedConformalQuantileReal_le_iff hw wTest s hgt0 hle).mp le_rfl
      have hemp : Finset.univ.filter (fun i : Fin n ↦
          s i ≤ weightedConformalQuantileReal wCalib wTest s level) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ by linarith [hs i, not_le.mp hneg]
      rw [hemp, Finset.sum_empty] at hcdf; linarith
    · simp [weightedConformalQuantileReal_def, weightedConformalQuantile_eq_top_of_gt hw hgt]

/-- Bridge to `MeasureTheory.Measure.quantile` when $\sum_i w_i = 1$ and $\mathrm{level} \in
(0, 1)$. -/
theorem weightedConformalQuantileReal_eq_quantile {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (hsum : ∑ i, wCalib i = 1) (wTest : ℝ) (s : Fin n → ℝ) {level : ℝ}
    (hlevel : level ∈ Set.Ioo (0 : ℝ) 1) :
    weightedConformalQuantileReal wCalib wTest s level =
      (∑ i : Fin n, ENNReal.ofReal (wCalib i) • Measure.dirac (s i)).quantile level := by
  let ν : Measure ℝ := ∑ i : Fin n, ENNReal.ofReal (wCalib i) • Measure.dirac (s i)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩; rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, hsum,
      ENNReal.ofReal_one]
  have hcdf_eq : ∀ x : ℝ, ProbabilityTheory.cdf ν x =
      ∑ i ∈ Finset.univ.filter (fun i ↦ s i ≤ x), wCalib i := fun x ↦ by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by by_cases h : s i ≤ x <;> simp [Set.mem_Iic, h]), Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hle : s i ≤ x <;> simp [Set.mem_Iic, hle, ENNReal.toReal_ofReal (hw i)]
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [weightedConformalQuantileReal_le_iff hw wTest s hlevel.1 (hlevel.2.le.trans_eq hsum.symm),
    ν.quantile_le_iff hlevel.1 hlevel.2, hcdf_eq]

end WeightedQuantile

/-! ### Conformal Prediction Sets -/

section ConformalPredictionSet
variable {X Y : Type*}

/-- Conformal prediction set $\{y \in Y_{\mathrm{set}} \mid (\mathrm{score}(x, y) :
\overline{\mathbb{R}}) \le q\}$ at an extended-real threshold $q \in \overline{\mathbb{R}}$. -/
@[expose] def conformalPredictionSet (Yset : Set Y) (score : X → Y → ℝ) (q : EReal)
    (x : X) : Set Y :=
  {y ∈ Yset | (score x y : EReal) ≤ q}

theorem conformalPredictionSet_def (Yset : Set Y) (score : X → Y → ℝ) (q : EReal) (x : X) :
    conformalPredictionSet Yset score q x = {y ∈ Yset | (score x y : EReal) ≤ q} := rfl

@[simp, grind =] theorem mem_conformalPredictionSet_iff {Yset : Set Y} {score : X → Y → ℝ}
    {q : EReal} {x : X} {y : Y} :
    y ∈ conformalPredictionSet Yset score q x ↔ y ∈ Yset ∧ (score x y : EReal) ≤ q := Iff.rfl

/-- Conformal prediction set $\{y \in Y_{\mathrm{set}} \mid \mathrm{score}(x, y) \le q\}$ at a
real threshold $q \in \mathbb{R}$. -/
@[expose] def conformalPredictionSetReal (Yset : Set Y) (score : X → Y → ℝ) (q : ℝ)
    (x : X) : Set Y :=
  {y ∈ Yset | score x y ≤ q}

theorem conformalPredictionSetReal_def (Yset : Set Y) (score : X → Y → ℝ) (q : ℝ) (x : X) :
    conformalPredictionSetReal Yset score q x = {y ∈ Yset | score x y ≤ q} := rfl

@[simp, grind =] theorem mem_conformalPredictionSetReal_iff {Yset : Set Y} {score : X → Y → ℝ}
    {q : ℝ} {x : X} {y : Y} :
    y ∈ conformalPredictionSetReal Yset score q x ↔ y ∈ Yset ∧ score x y ≤ q := Iff.rfl

/-- Coercing $q \in \mathbb{R}$ bridges extended-real and real conformal prediction sets. -/
@[simp, grind =] theorem conformalPredictionSet_coe_eq (Yset : Set Y) (score : X → Y → ℝ)
    (q : ℝ) (x : X) : conformalPredictionSet Yset score (q : EReal) x =
      conformalPredictionSetReal Yset score q x := by ext y; simp [EReal.coe_le_coe_iff]

/-- At threshold $\top$, `conformalPredictionSet` returns `Yset`. -/
@[simp, grind =] theorem conformalPredictionSet_top (Yset : Set Y) (score : X → Y → ℝ) (x : X) :
    conformalPredictionSet Yset score ⊤ x = Yset := by ext y; simp

/-- Every conformal prediction set is contained in `Yset`. -/
theorem conformalPredictionSet_subset (Yset : Set Y) (score : X → Y → ℝ) (q : EReal) (x : X) :
    conformalPredictionSet Yset score q x ⊆ Yset := fun _ hy ↦ hy.1

/-- Monotonicity of `conformalPredictionSet` in $q \in \overline{\mathbb{R}}$. -/
theorem conformalPredictionSet_mono (Yset : Set Y) (score : X → Y → ℝ) {q₁ q₂ : EReal}
    (hq : q₁ ≤ q₂) (x : X) :
    conformalPredictionSet Yset score q₁ x ⊆ conformalPredictionSet Yset score q₂ x :=
  fun _ hy ↦ ⟨hy.1, hy.2.trans hq⟩

/-- Monotonicity of `conformalPredictionSetReal` in $q \in \mathbb{R}$. -/
theorem conformalPredictionSetReal_mono (Yset : Set Y) (score : X → Y → ℝ) {q₁ q₂ : ℝ}
    (hq : q₁ ≤ q₂) (x : X) :
    conformalPredictionSetReal Yset score q₁ x ⊆ conformalPredictionSetReal Yset score q₂ x :=
  fun _ hy ↦ ⟨hy.1, hy.2.trans hq⟩

/-- Bridge from `conformalPredictionSet` at `weightedConformalQuantile` to
`conformalPredictionSetReal` when $0 < \mathrm{level} \le \sum_i w_i$. -/
theorem conformalPredictionSet_weightedConformalQuantile_eq_real {n : ℕ} {wCalib : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (wTest : ℝ) (s : Fin n → ℝ) {level : ℝ} (hlevel0 : 0 < level)
    (hlevel : level ≤ ∑ i, wCalib i) (Yset : Set Y) (score : X → Y → ℝ) (x : X) :
    conformalPredictionSet Yset score (weightedConformalQuantile wCalib wTest s level) x =
      conformalPredictionSetReal Yset score
        (weightedConformalQuantileReal wCalib wTest s level) x := by
  rw [← coe_weightedConformalQuantileReal hw wTest s hlevel0 hlevel, conformalPredictionSet_coe_eq]

end ConformalPredictionSet

/-! ### Nonexchangeable Weighted Conformal Coverage and Independent TV Bounds -/

section CoverageBounds
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Joint law of the calibration and test nonconformity scores $(S_0, \dots, S_n)$ under $P$. -/
@[expose] noncomputable def jointScoreLaw (P : Measure Ω) (S : Fin (n + 1) → Ω → ℝ) :
    Measure (Fin (n + 1) → ℝ) := P.map (fun ω j ↦ S j ω)

theorem jointScoreLaw_def (P : Measure Ω) (S : Fin (n + 1) → Ω → ℝ) :
    jointScoreLaw P S = P.map (fun ω j ↦ S j ω) := rfl

/-- Joint law of the score vector after swapping calibration coordinate $i$ with test index $n$. -/
@[expose] noncomputable def swappedJointScoreLaw (P : Measure Ω) (S : Fin (n + 1) → Ω → ℝ)
    (i : Fin n) : Measure (Fin (n + 1) → ℝ) :=
  P.map (fun ω j ↦ S (Equiv.swap i.castSucc (Fin.last n) j) ω)

theorem swappedJointScoreLaw_def (P : Measure Ω) (S : Fin (n + 1) → Ω → ℝ) (i : Fin n) :
    swappedJointScoreLaw P S i =
      P.map (fun ω j ↦ S (Equiv.swap i.castSucc (Fin.last n) j) ω) := rfl

/-- `jointScoreLaw P S` is a probability measure for measurable scores on a probability space. -/
theorem isProbabilityMeasure_jointScoreLaw (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} (hS : ∀ j, Measurable (S j)) :
    IsProbabilityMeasure (jointScoreLaw P S) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval hS).aemeasurable).mpr inferInstance

/-- `swappedJointScoreLaw P S i` is a probability measure for measurable scores. -/
theorem isProbabilityMeasure_swappedJointScoreLaw (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (i : Fin n) :
    IsProbabilityMeasure (swappedJointScoreLaw P S i) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun _ ↦ hS _).aemeasurable).mpr inferInstance

/-- `swappedJointScoreLaw P S i` is the pushforward of `jointScoreLaw P S` by coordinate swap. -/
theorem swappedJointScoreLaw_eq_map_jointScoreLaw (P : Measure Ω) {S : Fin (n + 1) → Ω → ℝ}
    (hS : ∀ j, Measurable (S j)) (i : Fin n) :
    swappedJointScoreLaw P S i =
      (jointScoreLaw P S).map (fun r j ↦ r (Equiv.swap i.castSucc (Fin.last n) j)) := by
  rw [swappedJointScoreLaw_def, jointScoreLaw_def,
    Measure.map_map (Measurable.of_eval fun _ ↦ measurable_pi_apply _) (Measurable.of_eval hS)]
  rfl

private def fullWeight (wCalib : Fin n → ℝ) (wTest : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) wCalib wTest

private lemma fullWeight_nonneg {wCalib : Fin n → ℝ} {wTest : ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (hw_le : ∀ i, wCalib i ≤ wTest) (hsum : (∑ i, wCalib i) + wTest = 1) (j : Fin (n + 1)) :
    0 ≤ fullWeight wCalib wTest j := by
  have hwTest : 0 ≤ wTest := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hsum; linarith
    · exact (hw ⟨0, hn⟩).trans (hw_le ⟨0, hn⟩)
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> [simpa [fullWeight] using hwTest;
    simpa [fullWeight] using hw _]

private lemma sum_fullWeight {wCalib : Fin n → ℝ} {wTest : ℝ}
    (hsum : (∑ i, wCalib i) + wTest = 1) : ∑ j : Fin (n + 1), fullWeight wCalib wTest j = 1 := by
  rw [Fin.sum_univ_castSucc]; simpa [fullWeight] using hsum

private lemma deterministic_swap_quantile_le {wCalib : Fin n → ℝ} {wTest level : ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest) (hsum : (∑ i, wCalib i) + wTest = 1)
    (hlevel0 : 0 < level) (hlevel1 : level < 1) (r : Fin (n + 1) → ℝ) (k : Fin (n + 1))
    (hrk : r k ≤ weightedConformalQuantileReal (fullWeight wCalib wTest) 0 r level) :
    (r k : EReal) ≤ weightedConformalQuantile wCalib wTest
      (fun m : Fin n ↦ r (Equiv.swap k (Fin.last n) m.castSucc)) level := by
  have hwFull := fullWeight_nonneg hw hw_le hsum; have hsumFull := sum_fullWeight hsum
  have hw_dom : ∀ m : Fin n,
      wCalib m ≤ fullWeight wCalib wTest (Equiv.swap k (Fin.last n) m.castSucc) := fun m ↦ by
    refine Fin.lastCases (by simp [fullWeight]) (fun i ↦ ?_) k
    rcases eq_or_ne m i with rfl | hne
    · simpa [fullWeight] using hw_le m
    · simp [fullWeight,
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hne) (Fin.castSucc_ne_last m)]
  let σ := Equiv.swap k (Fin.last n); let r' : Fin n → ℝ := fun m ↦ r (σ m.castSucc)
  refine le_sInf fun t ht ↦ ?_
  induction t using EReal.rec with
  | bot => rw [mem_ofPred_eq, weightedConformalCdf_bot] at ht; linarith
  | coe x =>
    rw [mem_ofPred_eq, weightedConformalCdf_coe hw wTest r' x] at ht; by_contra hlt
    have hxr : x < r k := not_le.mp (mt EReal.coe_le_coe_iff.mpr hlt)
    have hcdf_lt :
        ∑ j ∈ Finset.univ.filter (fun j ↦ r j ≤ x), fullWeight wCalib wTest j < level :=
      not_le.mp (mt (weightedConformalQuantileReal_le_iff hwFull 0 r hlevel0
        (hlevel1.le.trans_eq hsumFull.symm)).mpr (not_le_of_gt (hxr.trans_le hrk)))
    have hcmp : ∑ m ∈ Finset.univ.filter (fun m ↦ r' m ≤ x), wCalib m ≤
        ∑ j ∈ Finset.univ.filter (fun j ↦ r j ≤ x), fullWeight wCalib wTest j := by
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Equiv.sum_comp σ (fun j ↦ if r j ≤ x then fullWeight wCalib wTest j else 0),
        Fin.sum_univ_castSucc, show (if r (σ (Fin.last n)) ≤ x then
          fullWeight wCalib wTest (σ (Fin.last n)) else 0) = 0 by simp [σ, not_le_of_gt hxr],
        add_zero]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      change (if r' m ≤ x then wCalib m else 0) ≤
        if r' m ≤ x then fullWeight wCalib wTest (σ m.castSucc) else 0
      split_ifs <;> [exact hw_dom m; exact le_rfl]
    linarith
  | top => exact le_top

/-- **Nonexchangeable weighted conformal marginal coverage bound** (Barber, Candès, Ramdas, and
Tibshirani, 2023): for measurable scores $S_0, \dots, S_n$ and weights satisfying
$0 \le w_i \le w_{\mathrm{test}}$ and $(\sum_i w_i) + w_{\mathrm{test}} = 1$, marginal coverage is
at least $1 - \alpha - \sum_{i=0}^{n-1} w_i\, d_{\mathrm{TV}}(P^{(i)}, P)$. -/
theorem weighted_conformal_coverage_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hS : ∀ j, Measurable (S j)) :
    1 - α - ∑ i : Fin n, wCalib i *
        ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) (jointScoreLaw P S) ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have hlevel0 : 0 < 1 - α := sub_pos.mpr hα.2; have hlevel1 : 1 - α < 1 := sub_lt_self 1 hα.1
  have hwFull := fullWeight_nonneg hw hw_le hsum
  let E : Set (Fin (n + 1) → ℝ) := {r | (r (Fin.last n) : EReal) ≤
    weightedConformalQuantile wCalib wTest (fun m ↦ r m.castSucc) (1 - α)}
  have hE : MeasurableSet E := measurableSet_le_weightedConformalQuantile hw hlevel0
    (fun m ↦ measurable_pi_apply m.castSucc) (measurable_pi_apply (Fin.last n))
  let φ : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun k r j ↦ r (Equiv.swap k (Fin.last n) j)
  have hφ_meas : ∀ k, Measurable (φ k) := fun k ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hpoint : ∀ r : Fin (n + 1) → ℝ, 1 - α ≤ ∑ k : Fin (n + 1),
      ((φ k) ⁻¹' E).indicator (fun _ ↦ fullWeight wCalib wTest k) r := fun r ↦ by
    have hq_cdf := (weightedConformalQuantileReal_le_iff hwFull 0 r hlevel0
      (hlevel1.le.trans_eq (sum_fullWeight hsum).symm)).mp le_rfl
    rw [Finset.sum_filter] at hq_cdf; refine hq_cdf.trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs with hrk
    · rw [Set.indicator_of_mem (show r ∈ (φ k) ⁻¹' E by
        simpa [E, φ] using deterministic_swap_quantile_le hw hw_le hsum hlevel0 hlevel1 r k hrk)]
    · exact Set.indicator_apply_nonneg fun _ ↦ hwFull k
  let μ := jointScoreLaw P S
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_jointScoreLaw P hS
  have hint : ∀ k : Fin (n + 1),
      Integrable (((φ k) ⁻¹' E).indicator (fun _ ↦ fullWeight wCalib wTest k)) μ :=
    fun k ↦ (integrable_const _).indicator (hE.preimage (hφ_meas k))
  have hint_le : 1 - α ≤ ∑ k : Fin (n + 1), fullWeight wCalib wTest k * (μ.map (φ k)).real E := by
    calc 1 - α = ∫ _, (1 - α) ∂μ := by simp
      _ ≤ ∫ r, (∑ k : Fin (n + 1),
            ((φ k) ⁻¹' E).indicator (fun _ ↦ fullWeight wCalib wTest k) r) ∂μ :=
          integral_mono (integrable_const _) (integrable_finsetSum _ fun k _ ↦ hint k) hpoint
      _ = ∑ k : Fin (n + 1), ∫ r,
            ((φ k) ⁻¹' E).indicator (fun _ ↦ fullWeight wCalib wTest k) r ∂μ :=
          integral_finsetSum _ fun k _ ↦ hint k
      _ = _ := Finset.sum_congr rfl fun k _ ↦ by
          rw [integral_indicator_const _ (hE.preimage (hφ_meas k)), smul_eq_mul, mul_comm,
            map_measureReal_apply (hφ_meas k) hE]
  rw [Fin.sum_univ_castSucc, show φ (Fin.last n) = id by ext r j; simp [φ], Measure.map_id,
    show fullWeight wCalib wTest (Fin.last n) = wTest by simp [fullWeight]] at hint_le
  simp_rw [show ∀ i : Fin n, μ.map (φ i.castSucc) = swappedJointScoreLaw P S i from
      fun i ↦ (swappedJointScoreLaw_eq_map_jointScoreLaw P hS i).symm,
    show ∀ i : Fin n, fullWeight wCalib wTest i.castSucc = wCalib i from
      fun i ↦ by simp [fullWeight]] at hint_le
  have hi_le : ∀ i : Fin n, wCalib i * (swappedJointScoreLaw P S i).real E ≤
      wCalib i * μ.real E +
        wCalib i * ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) μ := fun i ↦ by
    have := isProbabilityMeasure_swappedJointScoreLaw P hS i
    nlinarith [hw i, (le_abs_self _).trans
      (ProbabilityTheory.abs_measureReal_sub_le_probTvDist (swappedJointScoreLaw P S i) μ hE)]
  have htv_step : (∑ i : Fin n, wCalib i * (swappedJointScoreLaw P S i).real E) + wTest * μ.real E ≤
      μ.real E + ∑ i : Fin n, wCalib i *
        ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) μ := by
    refine (add_le_add_left (Finset.sum_le_sum fun i _ ↦ hi_le i) _).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      show (∑ i : Fin n, wCalib i) * μ.real E +
          (∑ i : Fin n, wCalib i * ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) μ) +
            wTest * μ.real E = ((∑ i : Fin n, wCalib i) + wTest) * μ.real E +
          ∑ i : Fin n, wCalib i * ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) μ
        by ring, hsum, one_mul]
  have hμE : μ.real E = P.real {ω | (S (Fin.last n) ω : EReal) ≤
      weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
    dsimp only [μ]; rw [jointScoreLaw_def, map_measureReal_apply (Measurable.of_eval hS) hE]; rfl
  linarith [hint_le.trans htv_step]

/-- Real-threshold form of nonexchangeable weighted conformal coverage when
$1 - \alpha \le \sum_i w_i$. -/
theorem weighted_conformal_coverage_real_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hcalib : 1 - α ≤ ∑ i, wCalib i)
    (hS : ∀ j, Measurable (S j)) :
    1 - α - ∑ i : Fin n, wCalib i *
        ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) (jointScoreLaw P S) ≤
      P.real {ω | S (Fin.last n) ω ≤
        weightedConformalQuantileReal wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have hcov := weighted_conformal_coverage_ge P hα hw hw_le hsum hS
  have hev : {ω | (S (Fin.last n) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} =
      {ω | S (Fin.last n) ω ≤
        weightedConformalQuantileReal wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
    ext ω; simp only [mem_ofPred_eq,
      ← coe_weightedConformalQuantileReal hw wTest _ (sub_pos.mpr hα.2) hcalib,
      EReal.coe_le_coe_iff]
  rwa [hev] at hcov

/-- Prediction-set form of nonexchangeable weighted conformal marginal coverage for general
feature-label pairs $(X_j, Y_j)$ whose test label $Y_n$ lies $P$-almost surely in `Yset`. -/
theorem weighted_conformal_predictionSet_coverage_ge {X Y : Type*}
    (P : Measure Ω) [IsProbabilityMeasure P] (Yset : Set Y) (score : X → Y → ℝ)
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    {wCalib : Fin n → ℝ} {wTest α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1)
    (hS : ∀ j, Measurable (fun ω ↦ score (XObs j ω) (YObs j ω)))
    (hY : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ Yset) :
    1 - α - ∑ i : Fin n, wCalib i * ProbabilityTheory.probTvDist
        (swappedJointScoreLaw P (fun j ω ↦ score (XObs j ω) (YObs j ω)) i)
        (jointScoreLaw P (fun j ω ↦ score (XObs j ω) (YObs j ω))) ≤
      P.real {ω | YObs (Fin.last n) ω ∈ conformalPredictionSet Yset score
        (weightedConformalQuantile wCalib wTest
          (fun i ↦ score (XObs i.castSucc ω) (YObs i.castSucc ω)) (1 - α))
        (XObs (Fin.last n) ω)} := by
  let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ score (XObs j ω) (YObs j ω)
  have hcov := weighted_conformal_coverage_ge P hα hw hw_le hsum hS
  let A : Set Ω := {ω | (S (Fin.last n) ω : EReal) ≤
    weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)}
  let B : Set Ω := {ω | YObs (Fin.last n) ω ∈ conformalPredictionSet Yset score
    (weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α))
    (XObs (Fin.last n) ω)}
  have hsub : A ⊆ B ∪ {ω | YObs (Fin.last n) ω ∉ Yset} := fun ω hω ↦ by
    by_cases hy : YObs (Fin.last n) ω ∈ Yset <;> [exact Or.inl ⟨hy, hω⟩; exact Or.inr hy]
  have hle : P A ≤ P B :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp hY, add_zero]))
  exact hcov.trans (ENNReal.toReal_mono (measure_ne_top P B) hle)

/-- Under calibration-test swap invariance, weighted conformal coverage is at least $1 - \alpha$. -/
theorem exchangeable_conformal_coverage_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    1 - α ≤ P.real {ω | (S (Fin.last n) ω : EReal) ≤
      weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have hcov := weighted_conformal_coverage_ge P hα hw hw_le hsum hS
  have hzero : ∑ i : Fin n, wCalib i *
      ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) (jointScoreLaw P S) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hexch i, ProbabilityTheory.probTvDist_self, mul_zero]
  rwa [hzero, sub_zero] at hcov

/-- **Split conformal marginal coverage** (Vovk, Gammerman, and Shafer, 2005): under uniform
weights $1 / (n + 1)$ and calibration-test swap invariance, coverage is at least $1 - \alpha$. -/
theorem split_conformal_coverage_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    1 - α ≤ P.real {ω | (S (Fin.last n) ω : EReal) ≤
      weightedConformalQuantile (conformalNormWeight fun _ : Fin n ↦ 1)
        (conformalTestWeight fun _ : Fin n ↦ 1) (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have hw0 : ∀ _ : Fin n, 0 ≤ (1 : ℝ) := fun _ ↦ zero_le_one
  exact exchangeable_conformal_coverage_ge P hα (conformalNormWeight_nonneg hw0)
    (conformalNormWeight_le_conformalTestWeight hw0 fun _ ↦ le_rfl)
    (sum_conformalNormWeight_add_test_eq_one hw0) hS hexch

/-- For mutually independent scores $S_0, \dots, S_n$, the total-variation distance between
`swappedJointScoreLaw P S i` and `jointScoreLaw P S` is at most $2\, d_{\mathrm{TV}}(P_{S_i},
P_{S_n})$. -/
theorem probTvDist_swappedJointScoreLaw_le_two_mul_marginal (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Fin (n + 1) → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun S P) (hS : ∀ j, Measurable (S j)) (i : Fin n) :
    ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) (jointScoreLaw P S) ≤
      2 * ProbabilityTheory.probTvDist (P.map (S i.castSucc)) (P.map (S (Fin.last n))) := by
  let σ := Equiv.swap i.castSucc (Fin.last n)
  have hj : jointScoreLaw P S = Measure.pi (fun j : Fin (n + 1) ↦ P.map (S j)) :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS j).aemeasurable).mp hindep
  have hsw : swappedJointScoreLaw P S i = Measure.pi (fun j : Fin (n + 1) ↦ P.map (S (σ j))) :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS (σ j)).aemeasurable).mp
      ((ProbabilityTheory.iIndepFun_precomp_of_bijective σ.bijective).mpr hindep)
  have : ∀ j : Fin (n + 1), IsProbabilityMeasure (P.map (S j)) :=
    fun j ↦ (Measure.isProbabilityMeasure_map_iff (hS j).aemeasurable).mpr inferInstance
  have : ∀ j : Fin (n + 1), IsProbabilityMeasure (P.map (S (σ j))) :=
    fun j ↦ (Measure.isProbabilityMeasure_map_iff (hS (σ j)).aemeasurable).mpr inferInstance
  have hpi := MeasureTheory.tvDist_pi_div_two_le
    (fun j : Fin (n + 1) ↦ P.map (S (σ j))) (fun j : Fin (n + 1) ↦ P.map (S j))
  have hpi' : ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) (jointScoreLaw P S) ≤
      ∑ j : Fin (n + 1), ProbabilityTheory.probTvDist (P.map (S (σ j))) (P.map (S j)) := by
    rw [hsw, hj, ProbabilityTheory.probTvDist_def]
    refine (le_trans (by linarith) hpi).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [ProbabilityTheory.probTvDist_def]; ring
  refine hpi'.trans_eq ?_
  have hsub : ∑ j : Fin (n + 1), ProbabilityTheory.probTvDist (P.map (S (σ j))) (P.map (S j)) =
      ∑ j ∈ ({i.castSucc, Fin.last n} : Finset (Fin (n + 1))),
        ProbabilityTheory.probTvDist (P.map (S (σ j))) (P.map (S j)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjmem ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjmem
    rw [Equiv.swap_apply_of_ne_of_ne hjmem.1 hjmem.2, ProbabilityTheory.probTvDist_self]
  rw [hsub, Finset.sum_pair (Fin.castSucc_ne_last i)]
  simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [ProbabilityTheory.probTvDist_comm (P.map (S (Fin.last n))) (P.map (S i.castSucc))]; ring

/-- Independent nonexchangeable weighted conformal coverage bound: under independent scores,
marginal coverage is at least $1 - \alpha - 2 \sum_i w_i\, d_{\mathrm{TV}}(P_{S_i}, P_{S_n})$. -/
theorem weighted_conformal_coverage_indep_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hindep : ProbabilityTheory.iIndepFun S P)
    (hS : ∀ j, Measurable (S j)) :
    1 - α - 2 * ∑ i : Fin n, wCalib i *
        ProbabilityTheory.probTvDist (P.map (S i.castSucc)) (P.map (S (Fin.last n))) ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have hcov := weighted_conformal_coverage_ge P hα hw hw_le hsum hS
  have hpen : ∑ i : Fin n, wCalib i *
        ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) (jointScoreLaw P S) ≤
      2 * ∑ i : Fin n, wCalib i *
        ProbabilityTheory.probTvDist (P.map (S i.castSucc)) (P.map (S (Fin.last n))) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
      nlinarith [hw i, probTvDist_swappedJointScoreLaw_le_two_mul_marginal P hindep hS i]
  linarith

end CoverageBounds

/-- Sharpness of the weight-cap hypothesis $\forall i,\; w_i \le w_{\mathrm{test}}$: on the
$9$-point space $\mathrm{Fin}\, 2 \to \mathrm{Fin}\, 3$ with uniform product measure, i.i.d.
exchangeable scores with $w_0 = 9 / 10 > w_{\mathrm{test}} = 1 / 10$ and $\alpha = 1 / 5$ yield
coverage $2 / 3 < 4 / 5 = 1 - \alpha$ despite zero total-variation gap. -/
theorem exists_weight_cap_violation_undercoverage :
    ∃ (P : Measure (Fin 2 → Fin 3)) (_ : IsProbabilityMeasure P)
      (S : Fin 2 → (Fin 2 → Fin 3) → ℝ) (wCalib : Fin 1 → ℝ) (wTest α : ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ i, 0 ≤ wCalib i) ∧ 0 < wTest ∧
      (∑ i, wCalib i) + wTest = 1 ∧ ProbabilityTheory.iIndepFun S P ∧
      (∀ j, Measurable (S j)) ∧
      (∀ i : Fin 1, swappedJointScoreLaw P S i = jointScoreLaw P S) ∧
      P.real {ω | (S (Fin.last 1) ω : EReal) ≤
          weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} <
        1 - α - ∑ i : Fin 1, wCalib i *
          ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) (jointScoreLaw P S) := by
  let μ : Measure (Fin 3) := ∑ a : Fin 3, ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac a
  have hμ_sing : ∀ a : Fin 3, μ {a} = ENNReal.ofReal (1 / 3 : ℝ) := fun a ↦ by
    rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton a),
      Set.indicator_singleton, Pi.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a] <;> [simp; (intro b _ hba; simp [Ne.symm hba]);
      (intro ha; exact (ha (Finset.mem_univ a)).elim)]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_nsmul, show (3 : ℕ) • (1 / 3 : ℝ) = 1 by norm_num, ENNReal.ofReal_one]
  let P : Measure (Fin 2 → Fin 3) := Measure.pi fun _ : Fin 2 ↦ μ
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let S : Fin 2 → (Fin 2 → Fin 3) → ℝ := fun j ω ↦ ((ω j : ℕ) : ℝ)
  have hS_meas : ∀ j : Fin 2, Measurable (S j) := fun j ↦ measurable_of_finite (S j)
  have hindep : ProbabilityTheory.iIndepFun S P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ (a : Fin 3) ↦ ((a : ℕ) : ℝ)) fun _ ↦
      (measurable_of_finite _).aemeasurable
  have hmarg : ∀ j : Fin 2, P.map (S j) = μ.map (fun a : Fin 3 ↦ ((a : ℕ) : ℝ)) := fun j ↦ by
    rw [← (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ) j).map_eq,
      Measure.map_map (measurable_of_finite _) (measurable_of_finite (fun ω : Fin 2 → Fin 3 ↦ ω j))]
    rfl
  have hexch : ∀ i : Fin 1, swappedJointScoreLaw P S i = jointScoreLaw P S := fun i ↦ by
    let σ := Equiv.swap i.castSucc (Fin.last 1)
    rw [swappedJointScoreLaw_def, (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        (hS_meas (σ j)).aemeasurable).mp
        ((ProbabilityTheory.iIndepFun_precomp_of_bijective σ.bijective).mpr hindep),
      jointScoreLaw_def, (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        (hS_meas j).aemeasurable).mp hindep]
    congr 1; ext j : 1; rw [hmarg (σ j), hmarg j]
  let wCalib : Fin 1 → ℝ := fun _ ↦ 9 / 10; let wTest : ℝ := 1 / 10; let α : ℝ := 1 / 5
  refine ⟨P, hP_prob, S, wCalib, wTest, α, ⟨by norm_num, by norm_num⟩,
    fun _ ↦ by norm_num, by norm_num, by simp [wCalib, wTest]; norm_num,
    hindep, hS_meas, hexch, ?_⟩
  rw [show ∑ i : Fin 1, wCalib i *
      ProbabilityTheory.probTvDist (swappedJointScoreLaw P S i) (jointScoreLaw P S) = 0 by
    simp [hexch 0], sub_zero]
  let F : Finset (Fin 2 → Fin 3) := Finset.univ.filter fun ω : Fin 2 → Fin 3 ↦ ω 1 ≤ ω 0
  have hev : {ω : Fin 2 → Fin 3 | (S (Fin.last 1) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} = ↑F := by
    ext ω
    have hq : weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α) =
        (S 0 ω : EReal) :=
      weightedConformalQuantile_fin_one (by norm_num [α]) (by norm_num [α, wCalib])
    change (S 1 ω : EReal) ≤ _ ↔ _; simp only [hq, EReal.coe_le_coe_iff, Finset.mem_coe, F,
      Finset.mem_filter, Finset.mem_univ, true_and, S, Nat.cast_le, Fin.le_iff_val_le_val]
  have hP_sing : ∀ ω : Fin 2 → Fin 3, P {ω} = ENNReal.ofReal (1 / 9 : ℝ) := fun ω ↦ by
    rw [Measure.pi_singleton, Fin.prod_univ_two, hμ_sing (ω 0), hμ_sing (ω 1),
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hcard : F.card = 6 := by decide
  rw [hev, measureReal_def, ← sum_measure_singleton]
  simp only [hP_sing, Finset.sum_const, hcard, ← ENNReal.ofReal_nsmul]
  rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num [α]

end Statistics
