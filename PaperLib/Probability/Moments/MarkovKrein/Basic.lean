module

public import PaperLib.Probability.RandomMeasure.StickBreaking
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Independence.InfinitePi

/-!
# Finite Logarithmic Moments, Dirichlet Uniqueness, and Markov--Krein Transforms

Probability measures on `ℝ` with finite logarithmic moment, uniqueness in law of Ferguson's
Dirichlet process, Lijoi--Regazzini almost-sure integrability of Dirichlet processes, and the
canonical Markov--Krein transform (affine equivariance, support preservation, symmetric clipping),
formalized under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.HasFiniteLogMoment`: Borel probability measures on `ℝ` with
  `x ↦ Real.log (1 + |x|)` integrable.
- `PaperLib.ProbabilityTheory.clipSymm`: symmetric interval clipping `x ↦ max (min x R) (-R)`.
- `PaperLib.ProbabilityTheory.expTwoPowMeasure`: heavy-tailed discrete probability measure
  `∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) • Measure.dirac (Real.exp ((2 : ℝ) ^ n))` lacking finite
  logarithmic moment.
- `PaperLib.ProbabilityTheory.dirichletMean`: the Giry-measurable mean functional
  `ν ↦ ∫ x, x ∂ν` on Borel measures on `ℝ`.
- `PaperLib.ProbabilityTheory.markovKreinTransform`: the canonical Markov--Krein transform
  `𝓜_c μ` of order `c > 0` for `μ` with finite logarithmic moment.

## Main results

- `PaperLib.ProbabilityTheory.hasFiniteLogMoment_iff_integrable_log_one_add_sq`,
  `PaperLib.ProbabilityTheory.HasFiniteLogMoment.map_clipSymm`,
  `PaperLib.ProbabilityTheory.HasFiniteLogMoment.map_affine`,
  `PaperLib.ProbabilityTheory.HasFiniteLogMoment.conv`,
  `PaperLib.ProbabilityTheory.HasFiniteLogMoment.mconv`,
  `PaperLib.ProbabilityTheory.not_hasFiniteLogMoment_expTwoPowMeasure`,
  `PaperLib.ProbabilityTheory.hasFiniteLogMoment_restrict_Icc_volume`
- `PaperLib.ProbabilityTheory.tsum_measure_exp_le_one_add_abs_lt_top`,
  `PaperLib.ProbabilityTheory.ae_eventually_one_add_abs_lt_exp_of_hasLaw`
- `PaperLib.ProbabilityTheory.IsDirichletProcess.map_eq`,
  `PaperLib.ProbabilityTheory.measurableSet_integrable_real`,
  `PaperLib.ProbabilityTheory.measurable_integral_real`,
  `PaperLib.ProbabilityTheory.measurableSet_integrable_id`,
  `PaperLib.ProbabilityTheory.measurable_dirichletMean`,
  `PaperLib.ProbabilityTheory.ae_summable_sethuramanWeight_mul_abs`,
  `PaperLib.ProbabilityTheory.ae_integrable_id_sethuramanMeasure`,
  `PaperLib.ProbabilityTheory.ae_integral_id_sethuramanMeasure`,
  `PaperLib.ProbabilityTheory.IsDirichletProcess.ae_integrable_id`,
  `PaperLib.ProbabilityTheory.IsDirichletProcess.map_dirichletMean_eq`
- `PaperLib.ProbabilityTheory.isProbabilityMeasure_markovKreinTransform`,
  `PaperLib.ProbabilityTheory.IsDirichletProcess.hasLaw_dirichletMean`,
  `PaperLib.ProbabilityTheory.markovKreinTransform_dirac`,
  `PaperLib.ProbabilityTheory.markovKreinTransform_map_affine`
- `PaperLib.ProbabilityTheory.markovKreinTransform_Ioi_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.markovKreinTransform_Iio_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.markovKreinTransform_compl_Ici_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.markovKreinTransform_compl_Icc_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.sInf_support_markovKreinTransform`,
  `PaperLib.ProbabilityTheory.sSup_support_markovKreinTransform`
- `PaperLib.ProbabilityTheory.IsDirichletProcess.hasLaw_integral_clipSymm`,
  `PaperLib.ProbabilityTheory.IsDirichletProcess.ae_tendsto_integral_clipSymm`,
  `PaperLib.ProbabilityTheory.tendsto_markovKreinTransform_map_clipSymm`

## Implementation notes

tex` for a companion exposition with
Two-Anchor `\lean{...}` cross-references. Outside its domain `0 < c ∧ HasFiniteLogMoment μ`,
`PaperLib.ProbabilityTheory.markovKreinTransform c μ` evaluates to `0`.

## References

* T. S. Ferguson, *A Bayesian Analysis of Some Nonparametric Problems*, Ann. Statist. **1** (1973),
  209--230, doi:10.1214/aos/1176342360.
* M. G. Krein and A. A. Nudelman, *The Markov Moment Problem and Extremal Problems*, Transl. Math.
  Monogr. **50**, Amer. Math. Soc., 1977, doi:10.1090/mmono/050.
* D. M. Cifarelli and E. Regazzini, *Distribution Functions of Means of a Dirichlet Process*,
  Ann. Statist. **18** (1990), 429--442, doi:10.1214/aos/1176347509.
* A. Lijoi and E. Regazzini, *Means of a Dirichlet process and multiple hypergeometric functions*,
  Ann. Probab. **32** (2004), 1469--1495, doi:10.1214/009117904000000270.
* S. Ghosal and A. van der Vaart, *Fundamentals of Nonparametric Bayesian Inference*, Cambridge
  Univ. Press, 2017, doi:10.1017/9781139029834.
* Emanuele Dolera, Stefano Favaro, *The variance of the Pitman--Yor process:
  Cifarelli--Regazzini-type identities and inversion formulas*, arXiv:2608.10215 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory _root_.ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Finite logarithmic moment class and symmetric clipping -/

section LogMoment

/-- A Borel measure `μ` on `ℝ` has *finite logarithmic moment* if `μ` is a probability measure and
`x ↦ Real.log (1 + |x|)` is `μ`-integrable. -/
def HasFiniteLogMoment (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ

theorem hasFiniteLogMoment_def (μ : Measure ℝ) : HasFiniteLogMoment μ =
    (IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ) := by rfl

@[grind =] theorem hasFiniteLogMoment_iff {μ : Measure ℝ} : HasFiniteLogMoment μ ↔
    IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ := Iff.rfl

theorem HasFiniteLogMoment.isProbabilityMeasure {μ : Measure ℝ} (h : HasFiniteLogMoment μ) :
    IsProbabilityMeasure μ := h.1

theorem HasFiniteLogMoment.integrable_log_one_add_abs {μ : Measure ℝ}
    (h : HasFiniteLogMoment μ) : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ := h.2

private lemma measurable_log_one_add_abs : Measurable fun x : ℝ ↦ Real.log (1 + |x|) :=
  Real.measurable_log.comp (measurable_const.add continuous_abs.measurable)

private lemma log_one_add_abs_nonneg (x : ℝ) : 0 ≤ Real.log (1 + |x|) :=
  Real.log_nonneg (by linarith [abs_nonneg x])

/-- Characterization of `HasFiniteLogMoment` via integrability of `x ↦ Real.log (1 + x ^ 2)`. -/
theorem hasFiniteLogMoment_iff_integrable_log_one_add_sq {μ : Measure ℝ} : HasFiniteLogMoment μ ↔
    IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ := by
  have hm_sq : Measurable fun x : ℝ ↦ Real.log (1 + x ^ 2) :=
    Real.measurable_log.comp (measurable_const.add (continuous_pow 2).measurable)
  refine and_congr_right fun hprob ↦ ⟨fun hint ↦ ?_, fun hint ↦ ?_⟩ <;> let _ := hprob
  · refine (hint.const_mul 2).mono' hm_sq.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg x])),
      ← Real.log_rpow (by positivity : 0 < 1 + |x|), Real.rpow_two]
    exact Real.log_le_log (by positivity) (by nlinarith [sq_abs x, abs_nonneg x])
  · refine ((integrable_const (Real.log 2)).add hint).mono'
      measurable_log_one_add_abs.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    change ‖Real.log (1 + |x|)‖ ≤ Real.log 2 + Real.log (1 + x ^ 2)
    rw [Real.norm_of_nonneg (log_one_add_abs_nonneg x),
      ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity)
      (by nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x])

/-- Every probability measure on `ℝ` with finite first moment has finite logarithmic moment. -/
theorem HasFiniteLogMoment.of_integrable_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Integrable id μ) : HasFiniteLogMoment μ :=
  ⟨inferInstance, h.abs.mono' measurable_log_one_add_abs.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (log_one_add_abs_nonneg x)]
      simpa [add_comm] using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |x|))⟩

/-- Every probability measure concentrated on `[a, b]` has finite logarithmic moment. -/
theorem HasFiniteLogMoment.of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Icc a b) : HasFiniteLogMoment μ :=
  .of_integrable_id <| Integrable.of_bound aestronglyMeasurable_id (max |a| |b|) <|
    h.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using abs_le_max_abs_abs hx.1 hx.2

/-- Every Dirac probability measure `Measure.dirac x` on `ℝ` has finite logarithmic moment. -/
theorem hasFiniteLogMoment_dirac (x : ℝ) : HasFiniteLogMoment (Measure.dirac x) :=
  .of_ae_mem_Icc (a := x) (b := x) (by rw [ae_iff]; simp)

/-- Symmetric interval clipping map `clipSymm R x = max (min x R) (-R)`. -/
def clipSymm (R x : ℝ) : ℝ := max (min x R) (-R)

theorem clipSymm_def (R x : ℝ) : clipSymm R x = max (min x R) (-R) := by rfl

@[fun_prop] theorem continuous_clipSymm (R : ℝ) : Continuous (clipSymm R) :=
  (continuous_id.min continuous_const).max continuous_const

@[fun_prop] theorem measurable_clipSymm (R : ℝ) : Measurable (clipSymm R) :=
  (continuous_clipSymm R).measurable

@[fun_prop] theorem measurable_uncurry_clipSymm : Measurable fun p : ℝ × ℝ ↦ clipSymm p.1 p.2 :=
  (measurable_snd.min measurable_fst).max measurable_fst.neg

/-- For `0 ≤ R`, `clipSymm R x` lies in `[-R, R]`. -/
theorem clipSymm_mem_Icc {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clipSymm R x ∈ Icc (-R) R :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

@[simp, grind =] theorem clipSymm_of_mem_Icc {R x : ℝ} (hx : x ∈ Icc (-R) R) :
    clipSymm R x = x := by rw [clipSymm_def, min_eq_left hx.2, max_eq_left hx.1]

theorem clipSymm_of_abs_le {R x : ℝ} (hx : |x| ≤ R) : clipSymm R x = x :=
  clipSymm_of_mem_Icc (abs_le.mp hx)

@[simp, grind =] theorem clipSymm_zero (x : ℝ) : clipSymm 0 x = 0 := by
  simpa using clipSymm_mem_Icc (le_rfl : (0 : ℝ) ≤ 0) x

/-- For `0 ≤ R`, symmetric clipping never increases absolute value: `|clipSymm R x| ≤ |x|`. -/
theorem abs_clipSymm_le_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clipSymm R x| ≤ |x| :=
  abs_le.mpr ⟨(le_min (neg_abs_le x) (by linarith [abs_nonneg x])).trans (le_max_left _ _),
    max_le (min_le_of_left_le (le_abs_self x)) (by linarith [abs_nonneg x])⟩

theorem abs_clipSymm_le_abs_bound (R x : ℝ) : |clipSymm R x| ≤ |R| := by
  rcases le_or_gt 0 R with hR | hR
  · rw [abs_of_nonneg hR]; exact abs_le.mpr (clipSymm_mem_Icc hR x)
  · rw [clipSymm_def, max_eq_right ((min_le_right x R).trans (by linarith)), abs_neg]

/-- Symmetric clipping preserves `[0, ∞)` whenever `0 ≤ R`. -/
theorem clipSymm_nonneg {R x : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) : 0 ≤ clipSymm R x :=
  (le_min hx hR).trans (le_max_left _ _)

/-- Pointwise convergence of symmetric clipping: `clipSymm R x → x` as `R → ∞`. -/
theorem tendsto_clipSymm_atTop (x : ℝ) : Tendsto (fun R : ℝ ↦ clipSymm R x) atTop (𝓝 x) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [Ici_mem_atTop |x|] with R hR; exact (clipSymm_of_abs_le hR).symm

/-- For every probability measure `μ` on `ℝ` and `R : ℝ`, `μ.map (clipSymm R)` has finite
logarithmic moment. -/
theorem HasFiniteLogMoment.map_clipSymm {μ : Measure ℝ} [IsProbabilityMeasure μ] (R : ℝ) :
    HasFiniteLogMoment (μ.map (clipSymm R)) := by
  let _ := (Measure.isProbabilityMeasure_map_iff (measurable_clipSymm R).aemeasurable).mpr ‹_›
  exact .of_ae_mem_Icc (a := -|R|) (b := |R|) <|
    (ae_map_iff (measurable_clipSymm R).aemeasurable measurableSet_Icc).mpr
      (ae_of_all _ fun x ↦ abs_le.mp (abs_clipSymm_le_abs_bound R x))

/-- Closure of `HasFiniteLogMoment` under affine maps `x ↦ a * x + b`. -/
theorem HasFiniteLogMoment.map_affine {μ : Measure ℝ} (hμ : HasFiniteLogMoment μ) (a b : ℝ) :
    HasFiniteLogMoment (μ.map (fun x ↦ a * x + b)) := by
  let _ := hμ.isProbabilityMeasure; have haff : Measurable fun x : ℝ ↦ a * x + b := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff haff.aemeasurable).mpr inferInstance, ?_⟩
  rw [integrable_map_measure measurable_log_one_add_abs.aestronglyMeasurable haff.aemeasurable]
  let C : ℝ := max |a| 1 + |b|
  refine ((integrable_const (Real.log C)).add hμ.integrable_log_one_add_abs).mono'
    (measurable_log_one_add_abs.comp haff).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖Real.log (1 + |a * x + b|)‖ ≤ Real.log C + Real.log (1 + |x|)
  rw [Real.norm_of_nonneg (log_one_add_abs_nonneg _),
    ← Real.log_mul (by positivity) (by positivity)]
  have hab : |a * x + b| ≤ |a| * |x| + |b| := (abs_add_le _ _).trans (by rw [abs_mul])
  exact Real.log_le_log (by positivity) <| by
    dsimp [C]; nlinarith [le_max_right |a| 1, le_max_left |a| 1, abs_nonneg x, abs_nonneg b]

private lemma hasFiniteLogMoment_map_prod_of_bound {μ ν : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) (hν : HasFiniteLogMoment ν) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) (hbound : ∀ p : ℝ × ℝ, 1 + |f p| ≤ (1 + |p.1|) * (1 + |p.2|)) :
    HasFiniteLogMoment ((μ.prod ν).map f) := by
  let _ := hμ.isProbabilityMeasure; let _ := hν.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance, ?_⟩
  rw [integrable_map_measure measurable_log_one_add_abs.aestronglyMeasurable hf.aemeasurable]
  refine ((hμ.integrable_log_one_add_abs.comp_fst ν).add
    (hν.integrable_log_one_add_abs.comp_snd μ)).mono'
    (measurable_log_one_add_abs.comp hf).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  change ‖Real.log (1 + |f p|)‖ ≤ Real.log (1 + |p.1|) + Real.log (1 + |p.2|)
  rw [Real.norm_of_nonneg (log_one_add_abs_nonneg _),
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (hbound p)

/-- Closure of `HasFiniteLogMoment` under classical additive convolution `μ ∗ ν`. -/
theorem HasFiniteLogMoment.conv {μ ν : Measure ℝ} (hμ : HasFiniteLogMoment μ)
    (hν : HasFiniteLogMoment ν) : HasFiniteLogMoment (μ ∗ ν) :=
  hasFiniteLogMoment_map_prod_of_bound hμ hν measurable_add fun p ↦ by
    nlinarith [abs_add_le p.1 p.2, abs_nonneg p.1, abs_nonneg p.2]

/-- Closure of `HasFiniteLogMoment` under multiplicative (Mellin) convolution `μ ∗ₘ ν`. -/
theorem HasFiniteLogMoment.mconv {μ ν : Measure ℝ} (hμ : HasFiniteLogMoment μ)
    (hν : HasFiniteLogMoment ν) : HasFiniteLogMoment (μ ∗ₘ ν) :=
  hasFiniteLogMoment_map_prod_of_bound hμ hν measurable_mul fun p ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg p.1, abs_nonneg p.2]

/-- Heavy-tailed discrete probability measure `∑_{n=0}^∞ 2^{-(n+1)} δ_{exp(2^n)}` on `ℝ`. -/
def expTwoPowMeasure : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (Real.exp ((2 : ℝ) ^ n))

theorem expTwoPowMeasure_def : expTwoPowMeasure = Measure.sum fun n : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (Real.exp ((2 : ℝ) ^ n)) := by rfl

/-- `expTwoPowMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_expTwoPowMeasure : IsProbabilityMeasure expTwoPowMeasure := by
  refine ⟨?_⟩; rw [expTwoPowMeasure_def, Measure.sum_apply_of_countable]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
    (by simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm)]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.inv_ne_top.mpr two_ne_zero)

/-- **Explicit `[Nontrivial]` negative witness for `HasFiniteLogMoment`.** -/
theorem not_hasFiniteLogMoment_expTwoPowMeasure : ¬ HasFiniteLogMoment expTwoPowMeasure := by
  rintro ⟨_, hint⟩
  have hfin : ∫⁻ x, ENNReal.ofReal (Real.log (1 + |x|)) ∂expTwoPowMeasure < ∞ := by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (log_one_add_abs_nonneg _)] using hint.2
  rw [expTwoPowMeasure_def, lintegral_sum_measure] at hfin
  have hpow (n : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ n * (2 : ℝ≥0∞) ^ n = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have hle : (fun _ : ℕ ↦ (2 : ℝ≥0∞)⁻¹) ≤ fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (Real.log (1 + |x|))
      ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (Real.exp ((2 : ℝ) ^ n))) := fun n ↦ by
    dsimp only; rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), smul_eq_mul]
    have hlog : (2 : ℝ) ^ n ≤ Real.log (1 + |Real.exp ((2 : ℝ) ^ n)|) :=
      (Real.log_exp _).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) (by rw [abs_of_pos (Real.exp_pos _)]; linarith))
    calc (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ n) := by
            rw [pow_succ, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ n), mul_assoc,
              ← show ((2 : ℝ≥0∞) ^ n) = ENNReal.ofReal ((2 : ℝ) ^ n) by simp, hpow n, mul_one]
      _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal hlog) _
  have htop : (∑' _ : ℕ, (2 : ℝ≥0∞)⁻¹) = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero (by simp)
  exact hfin.ne (top_unique (htop ▸ tsum_le_tsum hle))

/-- **Concrete `[Nontrivial]` positive witness for `HasFiniteLogMoment`.** -/
theorem hasFiniteLogMoment_restrict_Icc_volume :
    HasFiniteLogMoment ((volume : Measure ℝ).restrict (Icc 0 1)) := by
  let _ : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  exact .of_ae_mem_Icc (ae_restrict_mem measurableSet_Icc)

end LogMoment

/-! ### Exponential tail summability under finite logarithmic moment -/

section TailSummability

/-- **Exponential tail series bound.** For any finite measure `μ` on `ℝ` with `log (1 + |x|)`
integrable and `δ > 0`, `∑' n : ℕ, μ {x | exp (δ * n) ≤ 1 + |x|} < ∞`. -/
theorem tsum_measure_exp_le_one_add_abs_lt_top {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ) {δ : ℝ} (hδ : 0 < δ) :
    (∑' n : ℕ, μ {x : ℝ | Real.exp (δ * n) ≤ 1 + |x|}) < ∞ := by
  let S (n : ℕ) : Set ℝ := {x : ℝ | Real.exp (δ * n) ≤ 1 + |x|}
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const (measurable_const.add continuous_abs.measurable)
  let L (x : ℝ) : ℝ := δ⁻¹ * Real.log (1 + |x|)
  have hbound (K : ℕ) :
      ∑ n ∈ Finset.range K, μ (S n) ≤ μ univ + ENNReal.ofReal (∫ x, L x ∂μ) := by
    rcases K with _ | N; · simp
    rw [Finset.sum_range_succ', add_comm]; refine add_le_add (measure_mono (subset_univ _)) ?_
    have hpt (x : ℝ) :
        (∑ m ∈ Finset.range N, (S (m + 1)).indicator (fun _ ↦ (1 : ℝ)) x) ≤ L x := by
      have hmem (m : ℕ) : x ∈ S (m + 1) ↔ (m : ℝ) + 1 ≤ L x := by
        dsimp [S, L]; rw [← div_eq_inv_mul, le_div_iff₀ hδ, mul_comm _ δ]
        simpa only [Nat.cast_add, Nat.cast_one] using
          ⟨fun h ↦ by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h, fun h ↦ by
            simpa [Real.exp_log (by positivity : 0 < 1 + |x|)] using Real.exp_le_exp.mpr h⟩
      let F := (Finset.range N).filter fun m : ℕ ↦ (m : ℝ) + 1 ≤ L x
      have hsub : F ⊆ Finset.range ⌊L x⌋₊ := fun m hm ↦ by
        simp only [F, Finset.mem_filter, Finset.mem_range] at hm ⊢
        exact Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast hm.2))
      have hsum : (∑ m ∈ Finset.range N, (S (m + 1)).indicator (fun _ ↦ (1 : ℝ)) x) = F.card := by
        rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hx : x ∈ S (m + 1)
        · rw [indicator_of_mem hx, ite_eq_left ((hmem m).mp hx)]
        · rw [indicator_of_notMem hx, ite_eq_right (mt (hmem m).mpr hx)]
      exact hsum ▸ (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans
        (Nat.floor_le (mul_nonneg (inv_nonneg.mpr hδ.le) (log_one_add_abs_nonneg x)))
    have hint_ind (m : ℕ) := (integrable_const (1 : ℝ)).indicator (hSm (m + 1)) (μ := μ)
    have hreal : ∑ m ∈ Finset.range N, μ.real (S (m + 1)) ≤ ∫ x, L x ∂μ := by
      simp_rw [show ∀ m, μ.real (S (m + 1)) = ∫ x, (S (m + 1)).indicator (fun _ ↦ (1 : ℝ)) x ∂μ
        from fun m ↦ by rw [integral_indicator_const _ (hSm (m + 1)), smul_eq_mul, mul_one],
        ← integral_finsetSum _ fun m _ ↦ hint_ind m]
      exact integral_mono (integrable_finsetSum _ fun m _ ↦ hint_ind m) (hint.const_mul δ⁻¹) hpt
    rw [← Finset.sum_congr rfl fun m _ ↦ ofReal_measureReal (s := S (m + 1)) (μ := μ),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hreal
  exact (le_of_tendsto_of_tendsto (ENNReal.tendsto_nat_tsum _) tendsto_const_nhds
    (Eventually.of_forall hbound)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ, ENNReal.ofReal_lt_top⟩)

/-- **Almost-sure subexponential atom growth.** Under `HasFiniteLogMoment μ` and `θ n ~ μ`,
for any `δ > 0`, almost surely `1 + |θ n ω| < exp (δ * n)` eventually. -/
theorem ae_eventually_one_add_abs_lt_exp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} (hμ : HasFiniteLogMoment μ) {θ : ℕ → Ω → ℝ}
    (hθl : ∀ n, HasLaw (θ n) μ P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, 1 + |θ n ω| < Real.exp (δ * n) := by
  let _ := hμ.isProbabilityMeasure
  let S (n : ℕ) : Set ℝ := {x : ℝ | Real.exp (δ * n) ≤ 1 + |x|}
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const (measurable_const.add continuous_abs.measurable)
  have htsum : (∑' n : ℕ, P (θ n ⁻¹' S n)) ≠ ∞ := by
    simp_rw [show ∀ n, P (θ n ⁻¹' S n) = μ (S n) from fun n ↦ by
      rw [← Measure.map_apply_of_aemeasurable (hθl n).aemeasurable (hSm n), (hθl n).map_eq]]
    exact (tsum_measure_exp_le_one_add_abs_lt_top hμ.integrable_log_one_add_abs hδ).ne
  exact (ae_eventually_notMem htsum).mono fun _ hω ↦ hω.mono fun _ hn ↦ lt_of_not_ge hn

end TailSummability

/-! ### Uniqueness in law of Dirichlet processes and Giry measurability of the mean -/

section UniquenessAndGiry

private def giryCylinder (X : Type*) [MeasurableSpace X] : Set (Set (Measure X)) :=
  {E | ∃ (m : ℕ) (B : Fin m → Set X) (S : Fin m → Set ℝ≥0∞),
    (∀ r, MeasurableSet (B r)) ∧ (∀ r, MeasurableSet (S r)) ∧
    E = ⋂ r : Fin m, (fun ν : Measure X ↦ ν (B r)) ⁻¹' S r}

private lemma generateFrom_giryCylinder (X : Type*) [MeasurableSpace X] :
    (Measure.instMeasurableSpace (α := X)) = MeasurableSpace.generateFrom (giryCylinder X) := by
  refine le_antisymm (iSup₂_le fun B hB ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [MeasurableSpace.comap_eq_generateFrom]
    exact MeasurableSpace.generateFrom_mono fun _ ⟨S, hS, hEq⟩ ↦
      ⟨1, fun _ ↦ B, fun _ ↦ S, fun _ ↦ hB, fun _ ↦ hS, hEq.symm.trans (by ext; simp)⟩
  · rintro _ ⟨m, B, S, hB, hS, rfl⟩
    exact MeasurableSet.iInter fun r ↦ (Measure.measurable_coe (hB r)) (hS r)

private lemma isPiSystem_giryCylinder (X : Type*) [MeasurableSpace X] :
    IsPiSystem (giryCylinder X) := by
  rintro _ ⟨m₁, B₁, S₁, hB₁, hS₁, rfl⟩ _ ⟨m₂, B₂, S₂, hB₂, hS₂, rfl⟩ _
  let e : Fin (m₁ + m₂) ≃ Fin m₁ ⊕ Fin m₂ := finSumFinEquiv.symm
  refine ⟨m₁ + m₂, Sum.elim B₁ B₂ ∘ e, Sum.elim S₁ S₂ ∘ e,
    fun r ↦ by cases h : e r <;> simp [h, hB₁, hB₂],
    fun r ↦ by cases h : e r <;> simp [h, hS₁, hS₂], ?_⟩
  ext ν; simp only [mem_inter_iff, mem_iInter, mem_preimage, Function.comp_apply]
  refine ⟨fun ⟨h1, h2⟩ r ↦ ?_, fun h ↦
    ⟨fun i ↦ by simpa [e.apply_symm_apply] using h (e.symm (Sum.inl i)),
      fun j ↦ by simpa [e.apply_symm_apply] using h (e.symm (Sum.inr j))⟩⟩
  rcases h : e r with i | j; exacts [by simpa [h] using h1 i, by simpa [h] using h2 j]

private lemma map_dirichletProcess_giryCylinder {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {D : Ω → Measure X} {α : Measure X}
    (hDP : IsDirichletProcess P D α) {m : ℕ} {B : Fin m → Set X} {S : Fin m → Set ℝ≥0∞}
    (hB : ∀ r, MeasurableSet (B r)) (hS : ∀ r, MeasurableSet (S r))
    {Ipos : Type} [Fintype Ipos] [Nonempty Ipos] {A : Ipos → Set X}
    (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ i, A i) = univ)
    (hA_pos : ∀ i, 0 < α.real (A i)) {pred : Ipos → Fin m → Bool}
    (hDB_ae : ∀ᵐ ω ∂P, ∀ r : Fin m,
      D ω (B r) = ∑ i : Ipos with pred i r = true, ENNReal.ofReal ((D ω).real (A i))) :
    (P.map D) (⋂ r : Fin m, (fun ν : Measure X ↦ ν (B r)) ⁻¹' S r) =
      dirichletMeasure (fun i : Ipos ↦ α.real (A i))
        (⋂ r : Fin m, (fun z : EuclideanSpace ℝ Ipos ↦
          ∑ i : Ipos with pred i r = true, ENNReal.ofReal (z i)) ⁻¹' S r) := by
  have hGood_m : MeasurableSet (⋂ r : Fin m, (fun z : EuclideanSpace ℝ Ipos ↦
      ∑ i : Ipos with pred i r = true, ENNReal.ofReal (z i)) ⁻¹' S r) :=
    MeasurableSet.iInter fun r ↦ (Finset.measurable_sum _ fun i _ ↦
      ENNReal.measurable_ofReal.comp (EuclideanSpace.proj i).continuous.measurable) (hS r)
  have hlaw := hDP.hasLaw_partition hAm hAd hAu hA_pos
  rw [Measure.map_apply hDP.measurable (MeasurableSet.iInter fun r ↦
    (Measure.measurable_coe (hB r)) (hS r)), ← hlaw.map_eq,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable hGood_m]
  exact measure_congr (hDB_ae.mono fun _ hDB ↦ by
    simp only [mem_preimage, mem_iInter]; exact forall_congr' fun r ↦ by rw [hDB r]; rfl)

private lemma mk_giryCylinder_ae {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {D : Ω → Measure X} {α : Measure X} (hDP : IsDirichletProcess P D α)
    {m : ℕ} {B : Fin m → Set X} {C : (Fin m → Bool) → Set X}
    (hCm : ∀ ε, MeasurableSet (C ε)) (hCd : Pairwise (Disjoint on C))
    (hB_eq : ∀ r, B r = ⋃ (ε : Fin m → Bool) (_ : ε r = true), C ε)
    {Nset : Set X} (hNm : MeasurableSet Nset) (hN_null : α Nset = 0)
    (hα_zero : ∀ ε, ¬ 0 < α.real (C ε) → α (C ε) = 0)
    (ε₀ : {ε : Fin m → Bool // 0 < α.real (C ε)})
    (hC_disj_N : ∀ i : {ε : Fin m → Bool // 0 < α.real (C ε)}, Disjoint (C i.val) Nset) :
    let A : {ε : Fin m → Bool // 0 < α.real (C ε)} → Set X :=
      fun i ↦ if i = ε₀ then C i.val ∪ Nset else C i.val
    ∀ᵐ ω ∂P, ∀ r : Fin m, D ω (B r) =
      ∑ i : {ε : Fin m → Bool // 0 < α.real (C ε)} with i.val r = true,
        ENNReal.ofReal ((D ω).real (A i)) := by
  classical
  intro A
  have hae0 : ∀ᵐ ω ∂P, ∀ ε : Fin m → Bool, ¬ 0 < α.real (C ε) → D ω (C ε) = 0 :=
    ae_all_iff.mpr fun ε ↦ if hpos : 0 < α.real (C ε) then ae_of_all _ fun _ h ↦ absurd hpos h
      else (hDP.ae_apply_eq_zero (hCm ε) (hα_zero ε hpos)).mono fun _ h _ ↦ h
  filter_upwards [hDP.ae_isProbabilityMeasure, hDP.ae_apply_eq_zero hNm hN_null, hae0]
    with ω hprob hN0 hC0 r
  let _ := hprob
  have hDA (i : {ε : Fin m → Bool // 0 < α.real (C ε)}) :
      D ω (C i.val) = ENNReal.ofReal ((D ω).real (A i)) := by
    have hCA : D ω (A i) = D ω (C i.val) := by
      dsimp [A]; split_ifs; exacts [by rw [measure_union (hC_disj_N i) hNm, hN0, add_zero], rfl]
    rw [← hCA, ofReal_measureReal]
  let Er := Finset.univ.filter fun ε : Fin m → Bool ↦ ε r = true
  rw [show B r = ⋃ ε ∈ Er, C ε by simpa [Er] using hB_eq r,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ hCd hne) (fun ε _ ↦ hCm ε),
    ← Finset.sum_filter_add_sum_filter_not Er (fun ε ↦ 0 < α.real (C ε)),
    Finset.sum_eq_zero (fun ε hε ↦ hC0 ε (Finset.mem_filter.mp hε).2), add_zero]
  exact (Finset.sum_nbij Subtype.val
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, i.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun ε hε ↦ ⟨⟨ε, (Finset.mem_filter.mp hε).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hε).1).2⟩, rfl⟩)
    (fun i _ ↦ (hDA i).symm)).symm

/-- **Uniqueness in law of Ferguson's Dirichlet process.** On any measurable space `(X, 𝒳)`,
two Dirichlet processes `D₁` and `D₂` with base measure `α` have the same Giry law on
`Measure X`. -/
theorem IsDirichletProcess.map_eq {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace X] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {D₁ : Ω₁ → Measure X} {D₂ : Ω₂ → Measure X} {α : Measure X}
    (h₁ : IsDirichletProcess P₁ D₁ α) (h₂ : IsDirichletProcess P₂ D₂ α) :
    P₁.map D₁ = P₂.map D₂ := by
  classical
  let _ := h₁.isProbabilityMeasure; let _ := h₂.isProbabilityMeasure
  let _ := h₁.isFiniteMeasure_base
  let _ := (Measure.isProbabilityMeasure_map_iff h₁.measurable.aemeasurable).mpr ‹_›
  let _ := (Measure.isProbabilityMeasure_map_iff h₂.measurable.aemeasurable).mpr ‹_›
  refine ext_of_generate_finite (giryCylinder X) (generateFrom_giryCylinder X)
    (isPiSystem_giryCylinder X) ?_ (by simp)
  rintro _ ⟨m, B, S, hB, hS, rfl⟩
  let C (ε : Fin m → Bool) : Set X := ⋂ r : Fin m, if ε r then B r else (B r)ᶜ
  have hCm (ε : Fin m → Bool) : MeasurableSet (C ε) :=
    MeasurableSet.iInter fun r ↦ by split_ifs <;> [exact hB r; exact (hB r).compl]
  have hCd : Pairwise (Disjoint on C) := fun ε₁ ε₂ hne ↦ by
    obtain ⟨r, hr⟩ := not_forall.mp fun h ↦ hne (funext h)
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h1 := mem_iInter.mp hx₁ r; have h2 := mem_iInter.mp hx₂ r
    cases hε₁ : ε₁ r <;> cases hε₂ : ε₂ r <;> simp_all
  have hCu : (⋃ ε, C ε) = univ := eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr
    ⟨fun r ↦ decide (x ∈ B r), mem_iInter.mpr fun r ↦ by by_cases hx : x ∈ B r <;> simp [hx]⟩
  have hB_eq (r : Fin m) : B r = ⋃ (ε : Fin m → Bool) (_ : ε r = true), C ε := by
    ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun hx ↦ ⟨fun s ↦ decide (x ∈ B s), decide_eq_true hx,
      mem_iInter.mpr fun s ↦ by by_cases hxs : x ∈ B s <;> simp [hxs]⟩,
      fun ⟨ε, hεr, hx⟩ ↦ by simpa [hεr] using mem_iInter.mp hx r⟩
  let Ipos := {ε : Fin m → Bool // 0 < α.real (C ε)}
  have hIpos_ne : Nonempty Ipos := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hsum : ∑ ε : Fin m → Bool, α.real (C ε) = α.real univ := by
      rw [← hCu, measureReal_iUnion_fintype hCd hCm fun ε ↦ measure_ne_top α (C ε)]
    have h0 : ∑ ε : Fin m → Bool, α.real (C ε) = 0 := Finset.sum_eq_zero fun ε _ ↦
      le_antisymm (not_lt.mp fun hpos ↦ isEmptyElim (⟨ε, hpos⟩ : Ipos)) measureReal_nonneg
    linarith [hsum, h0, h₁.real_univ_pos]
  let ε₀ : Ipos := Classical.arbitrary Ipos
  let Nset : Set X := ⋃ (ε : Fin m → Bool) (_ : α (C ε) = 0), C ε
  have hNm : MeasurableSet Nset := MeasurableSet.iUnion fun ε ↦ MeasurableSet.iUnion fun _ ↦ hCm ε
  have hα_zero (ε : Fin m → Bool) (hnot : ¬ 0 < α.real (C ε)) : α (C ε) = 0 :=
    by_contra fun hne ↦ hnot (ENNReal.toReal_pos hne (measure_ne_top α (C ε)))
  have hN_null : α Nset = 0 := measure_iUnion_null fun _ ↦ measure_iUnion_null fun h0 ↦ h0
  let A (i : Ipos) : Set X := if i = ε₀ then C i.val ∪ Nset else C i.val
  have hAm (i : Ipos) : MeasurableSet (A i) := by
    dsimp [A]; split_ifs; exacts [(hCm i.val).union hNm, hCm i.val]
  have hC_disj_N (i : Ipos) : Disjoint (C i.val) Nset :=
    Set.disjoint_iUnion₂_right.mpr fun ε h0 ↦ hCd fun heq ↦
      i.property.ne' (by rw [heq, measureReal_def, h0, ENNReal.toReal_zero])
  have hAd : Pairwise (Disjoint on A) := fun i j hij ↦ by
    dsimp [A, Function.onFun]; split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · exact Disjoint.union_left (hCd (Subtype.val_injective.ne hij)) (hC_disj_N j).symm
    · exact Disjoint.union_right (hCd (Subtype.val_injective.ne hij)) (hC_disj_N i)
    · exact hCd (Subtype.val_injective.ne hij)
  have hAu : (⋃ i : Ipos, A i) = univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨ε, hxε⟩ := mem_iUnion.mp (hCu.symm ▸ mem_univ x)
    by_cases hpos : 0 < α.real (C ε)
    · refine mem_iUnion.mpr ⟨⟨ε, hpos⟩, ?_⟩; dsimp [A]; split_ifs; exacts [Or.inl hxε, hxε]
    · exact mem_iUnion.mpr ⟨ε₀, by
        dsimp [A]; rw [ite_eq_left rfl]; exact Or.inr (mem_iUnion₂.mpr ⟨ε, hα_zero ε hpos, hxε⟩)⟩
  have hA_pos (i : Ipos) : 0 < α.real (A i) := by
    have hmass : α.real (A i) = α.real (C i.val) := by
      dsimp [A]; split_ifs
      · rw [measureReal_union (hC_disj_N i) hNm,
          show α.real Nset = 0 by simp [measureReal_def, hN_null], add_zero]
      · rfl
    exact hmass.symm ▸ i.property
  exact (map_dirichletProcess_giryCylinder h₁ hB hS hAm hAd hAu hA_pos
    (mk_giryCylinder_ae h₁ hCm hCd hB_eq hNm hN_null hα_zero ε₀ hC_disj_N)).trans
    (map_dirichletProcess_giryCylinder h₂ hB hS hAm hAd hAu hA_pos
      (mk_giryCylinder_ae h₂ hCm hCd hB_eq hNm hN_null hα_zero ε₀ hC_disj_N)).symm

/-- For any Borel measurable `f : X → ℝ`, `{ν : Measure X | Integrable f ν}` is measurable. -/
theorem measurableSet_integrable_real {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : MeasurableSet {ν : Measure X | Integrable f ν} := by
  have heq : {ν : Measure X | Integrable f ν} = {ν : Measure X | ∫⁻ x, ‖f x‖ₑ ∂ν < ∞} := by
    ext ν; simp [Integrable, hf.stronglyMeasurable.aestronglyMeasurable, HasFiniteIntegral]
  exact heq ▸ measurableSet_lt (Measure.measurable_lintegral hf.eNorm) measurable_const

/-- For any Borel measurable `f : X → ℝ`, `ν ↦ ∫ x, f x ∂ν` is Giry-measurable. -/
@[fun_prop] theorem measurable_integral_real {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : Measurable fun ν : Measure X ↦ ∫ x, f x ∂ν := by
  have hm_pos := ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf))
  have hm_neg := ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg))
  have hrw : (fun ν : Measure X ↦ ∫ x, f x ∂ν) =
      {ν : Measure X | Integrable f ν}.indicator fun ν ↦
        ENNReal.toReal (∫⁻ x, ENNReal.ofReal (f x) ∂ν) -
          ENNReal.toReal (∫⁻ x, ENNReal.ofReal (-f x) ∂ν) := by
    ext ν; by_cases hν : Integrable f ν
    · rw [indicator_of_mem hν, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hν]
    · rw [indicator_of_notMem hν, integral_undef hν]
  exact hrw ▸ (hm_pos.sub hm_neg).indicator (measurableSet_integrable_real hf)

/-- The mean functional `ν ↦ ∫ x, x ∂ν` on Borel measures on `ℝ`. -/
def dirichletMean (ν : Measure ℝ) : ℝ := ∫ x, x ∂ν

theorem dirichletMean_def (ν : Measure ℝ) : dirichletMean ν = ∫ x, x ∂ν := by rfl

@[simp, grind =] theorem dirichletMean_dirac (x : ℝ) : dirichletMean (Measure.dirac x) = x := by
  simp [dirichletMean]

@[simp, grind =] theorem dirichletMean_zero : dirichletMean 0 = 0 := by simp [dirichletMean]

/-- The Giry event `{ν : Measure ℝ | Integrable id ν}` is measurable. -/
theorem measurableSet_integrable_id : MeasurableSet {ν : Measure ℝ | Integrable id ν} :=
  measurableSet_integrable_real measurable_id

/-- The Dirichlet mean functional `dirichletMean : Measure ℝ → ℝ` is Giry-measurable. -/
@[fun_prop] theorem measurable_dirichletMean : Measurable dirichletMean :=
  measurable_integral_real measurable_id

end UniquenessAndGiry

/-! ### Almost-sure integrability and canonical Markov--Krein transform -/

section AlmostSureIntegrability

private lemma ae_forall_mem_Ioo_of_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ}
    {V : ℕ → Ω → ℝ} (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) :
    ∀ᵐ ω ∂P, ∀ n, V n ω ∈ Ioo (0 : ℝ) 1 :=
  ae_all_iff.mpr fun n ↦ (ae_map_iff (hVl n).aemeasurable measurableSet_Ioo).mp
    ((hVl n).map_eq ▸ ae_mem_Ioo_betaMeasure 1 c)

/-- **Almost-sure absolute summability of Sethuraman stick-breaking moments.** -/
theorem ae_summable_sethuramanWeight_mul_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {μ : Measure ℝ} (hμ : HasFiniteLogMoment μ)
    {V θ : ℕ → Ω → ℝ} (hVi : iIndepFun V P)
    (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) (hθl : ∀ n, HasLaw (θ n) μ P) :
    ∀ᵐ ω ∂P, Summable fun n ↦ sethuramanWeight (fun k ↦ V k ω) n * |θ n ω| := by
  have hmem := ae_forall_mem_Ioo_of_beta hVl; let U (j : ℕ) (ω : Ω) : ℝ := 1 - V j ω
  have hU_ind : iIndepFun U P := hVi.comp (fun _ x ↦ 1 - x) (fun _ ↦ by fun_prop)
  have hU_law (j : ℕ) : HasLaw (U j) (betaMeasure c 1) P := (hVl j).one_sub_betaMeasure
  have hU_meas (j : ℕ) := (hU_law j).aemeasurable.aestronglyMeasurable
  have hU_int (j : ℕ) : ∫ ω, U j ω ∂P = c / (c + 1) := by
    simpa [Function.comp_def] using
      ((hU_law j).integral_comp (aestronglyMeasurable_id (μ := betaMeasure c 1))).trans
        (integral_id_betaMeasure hc one_pos)
  let Rseq (n : ℕ) (ω : Ω) : ℝ := ∏ j ∈ Finset.range n, U j ω
  have hR_int (n : ℕ) : ∫ ω, Rseq n ω ∂P = (c / (c + 1)) ^ n := by
    rw [show (fun ω ↦ Rseq n ω) = fun ω ↦ ∏ j : Finset.range n, U j ω from
        funext fun ω ↦ (Finset.prod_coe_sort (Finset.range n) fun j ↦ U j ω).symm,
      (hU_ind.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral fun j ↦ hU_meas j]
    simp [hU_int, div_pow]
  have hR_intb (n : ℕ) : Integrable (Rseq n) P :=
    Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod (Finset.range n) fun j _ ↦ hU_meas j) 1 <|
      hmem.mono fun _ hω ↦ (Real.norm_of_nonneg
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hω j).2.le)).trans_le
        (Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hω j).2.le)
          fun j _ ↦ sub_le_self 1 (hω j).1.le)
  let q : ℝ := Real.sqrt (c / (c + 1)); have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq_sq : q ^ 2 = c / (c + 1) := Real.sq_sqrt (by positivity)
  have hq_lt : q < 1 := by
    nlinarith [hq_sq, (div_lt_one (by linarith : 0 < c + 1)).mpr (by linarith : c < c + 1), hq_pos]
  have hR_tail : (∑' n : ℕ, P {ω | q ^ n ≤ Rseq n ω}) ≠ ∞ := by
    have hmarkov (n : ℕ) : P {ω | q ^ n ≤ Rseq n ω} ≤ ENNReal.ofReal (q ^ n) := by
      have hm := mul_meas_ge_le_integral_of_nonneg
        (hmem.mono fun _ hω ↦ Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hω j).2.le)
        (hR_intb n) (q ^ n)
      rw [hR_int n, ← hq_sq, ← pow_mul, mul_comm 2 n, pow_mul, sq] at hm
      rw [← ofReal_measureReal (μ := P)]
      exact ENNReal.ofReal_le_ofReal <|
        le_of_mul_le_mul_left (by simpa [mul_comm] using hm) (pow_pos hq_pos n)
    exact ne_top_of_le_ne_top
      (summable_geometric_of_lt_one hq_pos.le hq_lt).tsum_ofReal_lt_top.ne (tsum_le_tsum hmarkov)
  let δ : ℝ := -(Real.log q / 2)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [Real.log_neg hq_pos hq_lt]
  let r : ℝ := q * Real.exp δ; have hr_pos : 0 < r := mul_pos hq_pos (Real.exp_pos _)
  have hr_lt : r < 1 := (Real.log_neg_iff hr_pos).mp <| by
    rw [Real.log_mul hq_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [δ]; linarith [Real.log_neg hq_pos hq_lt]
  filter_upwards [hmem, ae_eventually_notMem hR_tail,
    ae_eventually_one_add_abs_lt_exp_of_hasLaw hμ hθl hδ_pos] with ω hω hR_ev hθ_ev
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hr_pos.le hr_lt) ?_
  filter_upwards [hR_ev, hθ_ev] with n hnR hnθ
  have hw_nn := sethuramanWeight_nonneg (fun k ↦ ⟨(hω k).1.le, (hω k).2.le⟩) n
  have hR_nn_pt : 0 ≤ Rseq n ω := Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hω j).2.le
  have hw_le := mul_le_of_le_one_left hR_nn_pt (hω n).2.le
  rw [Real.norm_of_nonneg (mul_nonneg hw_nn (abs_nonneg _))]
  calc sethuramanWeight (fun k ↦ V k ω) n * |θ n ω|
      ≤ Rseq n ω * (1 + |θ n ω|) := mul_le_mul hw_le (by linarith) (abs_nonneg _) hR_nn_pt
    _ ≤ q ^ n * Real.exp (δ * n) :=
        mul_le_mul (lt_of_not_ge hnR).le hnθ.le (by positivity) (pow_nonneg hq_pos.le n)
    _ = r ^ n := by dsimp [r]; rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (n : ℝ) δ]

/-- **Almost-sure integrability of the Sethuraman stick-breaking measure.** -/
theorem ae_integrable_id_sethuramanMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {μ : Measure ℝ} (hμ : HasFiniteLogMoment μ)
    {V θ : ℕ → Ω → ℝ} (hVi : iIndepFun V P)
    (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) (hθl : ∀ n, HasLaw (θ n) μ P) :
    ∀ᵐ ω ∂P, Integrable id (sethuramanMeasure (fun k ↦ V k ω) (fun k ↦ θ k ω)) := by
  filter_upwards [ae_forall_mem_Ioo_of_beta hVl,
    ae_summable_sethuramanWeight_mul_abs hc hμ hVi hVl hθl] with ω hω hsum
  rw [sethuramanMeasure_def]
  refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) (hsum.congr fun n ↦ ?_)
  rw [ENNReal.toReal_ofReal (sethuramanWeight_nonneg (fun k ↦ ⟨(hω k).1.le, (hω k).2.le⟩) n),
    id_eq, Real.norm_eq_abs]

/-- **Almost-sure series representation of the Sethuraman Dirichlet mean.** -/
theorem ae_integral_id_sethuramanMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {μ : Measure ℝ} (hμ : HasFiniteLogMoment μ)
    {V θ : ℕ → Ω → ℝ} (hVi : iIndepFun V P)
    (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) (hθl : ∀ n, HasLaw (θ n) μ P) :
    ∀ᵐ ω ∂P, ∫ x, x ∂sethuramanMeasure (fun k ↦ V k ω) (fun k ↦ θ k ω) =
      ∑' n, sethuramanWeight (fun k ↦ V k ω) n * θ n ω := by
  filter_upwards [ae_forall_mem_Ioo_of_beta hVl,
    ae_summable_sethuramanWeight_mul_abs hc hμ hVi hVl hθl] with ω hω hsum
  have hw (n : ℕ) := sethuramanWeight_nonneg (fun k ↦ ⟨(hω k).1.le, (hω k).2.le⟩) n
  have hsum' : Summable fun n ↦
      (ENNReal.ofReal (sethuramanWeight (fun k ↦ V k ω) n)).toReal * ‖(id : ℝ → ℝ) (θ n ω)‖ :=
    hsum.congr fun n ↦ by rw [ENNReal.toReal_ofReal (hw n), id_eq, Real.norm_eq_abs]
  change ∫ x, (id : ℝ → ℝ) x ∂sethuramanMeasure (fun k ↦ V k ω) (fun k ↦ θ k ω) = _
  rw [sethuramanMeasure_def, integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top) hsum']
  exact tsum_congr fun n ↦ by rw [ENNReal.toReal_ofReal (hw n), id_eq, smul_eq_mul]

private lemma base_smul_props {c : ℝ} (hc : 0 < c) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    let α := ENNReal.ofReal c • μ
    α univ ≠ 0 ∧ α univ < ∞ ∧ α.real univ = c ∧ (α univ)⁻¹ • α = μ := by
  intro α; have huniv : α univ = ENNReal.ofReal c := by simp [α]
  exact ⟨by simp [huniv, hc], by simp [huniv], by simp [measureReal_def, huniv, hc.le], by
    rw [huniv, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
      ENNReal.ofReal_ne_top, one_smul]⟩

private lemma canonical_sethuraman_props {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] :
    let P := sethuramanSampleLaw (ENNReal.ofReal c • μ)
    IsProbabilityMeasure P ∧
      iIndepFun (fun n (p : (ℕ → ℝ) × (ℕ → ℝ)) ↦ p.1 n) P ∧
      (∀ n, HasLaw (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 n) (betaMeasure 1 c) P) ∧
      (∀ n, HasLaw (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.2 n) μ P) := by
  intro P; let α : Measure ℝ := ENNReal.ofReal c • μ
  obtain ⟨hα0, hαfin, hreal, hnorm⟩ := base_smul_props hc (μ := μ)
  let _ := isProbabilityMeasureBeta one_pos (hreal ▸ hc)
  let _ : IsProbabilityMeasure ((α univ)⁻¹ • α) := hnorm.symm ▸ inferInstance
  let _ := isProbabilityMeasure_sethuramanSampleLaw hα0 hαfin
  have hP_def : P = (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 (α.real univ)).prod
      (Measure.infinitePi fun _ : ℕ ↦ (α univ)⁻¹ • α) := sethuramanSampleLaw_def α
  have hfst : MeasurePreserving Prod.fst P
      (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 (α.real univ)) :=
    ⟨measurable_fst, by rw [hP_def, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hsnd : MeasurePreserving Prod.snd P (Measure.infinitePi fun _ : ℕ ↦ (α univ)⁻¹ • α) :=
    ⟨measurable_snd, by rw [hP_def, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hVl' (n : ℕ) := (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ betaMeasure 1 (α.real univ)) n).comp_hasLaw hfst.hasLaw
  have hθl' (n : ℕ) := (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ (α univ)⁻¹ • α) n).comp_hasLaw hsnd.hasLaw
  exact ⟨inferInstance,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hVl' measurable_fst.aemeasurable).mpr hfst.hasLaw,
    fun n ↦ hreal ▸ hVl' n, fun n ↦ hnorm ▸ hθl' n⟩

/-- **Lijoi--Regazzini almost-sure integrability of a Dirichlet process.** -/
theorem IsDirichletProcess.ae_integrable_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Measure ℝ} {c : ℝ} {μ : Measure ℝ}
    (hDP : IsDirichletProcess P D (ENNReal.ofReal c • μ)) (hc : 0 < c)
    (hμ : HasFiniteLogMoment μ) : ∀ᵐ ω ∂P, Integrable id (D ω) := by
  let _ := hμ.isProbabilityMeasure; obtain ⟨hα0, hαfin, _, _⟩ := base_smul_props hc (μ := μ)
  have hcan := isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
  obtain ⟨hPcan, hVi, hVl, hθl⟩ := canonical_sethuraman_props hc (μ := μ); let _ := hPcan
  have hae_map := (ae_map_iff hcan.measurable.aemeasurable measurableSet_integrable_id).mpr
    (ae_integrable_id_sethuramanMeasure hc hμ hVi hVl hθl)
  rw [← IsDirichletProcess.map_eq hDP hcan] at hae_map
  exact (ae_map_iff hDP.measurable.aemeasurable measurableSet_integrable_id).mp hae_map

/-- Any two Dirichlet processes `D₁, D₂ ~ DP(α)` on `ℝ` induce the same law of `dirichletMean`. -/
theorem IsDirichletProcess.map_dirichletMean_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {D₁ : Ω₁ → Measure ℝ} {D₂ : Ω₂ → Measure ℝ} {α : Measure ℝ}
    (h₁ : IsDirichletProcess P₁ D₁ α) (h₂ : IsDirichletProcess P₂ D₂ α) :
    P₁.map (fun ω ↦ dirichletMean (D₁ ω)) = P₂.map (fun ω ↦ dirichletMean (D₂ ω)) := by
  change P₁.map (dirichletMean ∘ D₁) = P₂.map (dirichletMean ∘ D₂)
  rw [← Measure.map_map measurable_dirichletMean h₁.measurable,
    ← Measure.map_map measurable_dirichletMean h₂.measurable, IsDirichletProcess.map_eq h₁ h₂]

end AlmostSureIntegrability

/-! ### Canonical Markov--Krein transform, affine equivariance, support, and clipping -/

section MarkovKreinTransform

/-- **Canonical Markov--Krein transform** `𝓜_c μ` of order `c` of a Borel measure `μ` on `ℝ`:
for `0 < c` and `HasFiniteLogMoment μ`, the law of `∫ x, x ∂D` under `D ~ DP(c • μ)`, and `0`
outside that domain. -/
def markovKreinTransform (c : ℝ) (μ : Measure ℝ) : Measure ℝ := by
  classical
  exact if 0 < c ∧ HasFiniteLogMoment μ then
    (sethuramanSampleLaw (ENNReal.ofReal c • μ)).map
      (fun p ↦ dirichletMean (sethuramanMeasure p.1 p.2)) else 0

theorem markovKreinTransform_def (c : ℝ) (μ : Measure ℝ)
    [Decidable (0 < c ∧ HasFiniteLogMoment μ)] : markovKreinTransform c μ =
    if 0 < c ∧ HasFiniteLogMoment μ then
      (sethuramanSampleLaw (ENNReal.ofReal c • μ)).map
        (fun p ↦ dirichletMean (sethuramanMeasure p.1 p.2)) else 0 := by
  rw [markovKreinTransform]; split_ifs <;> rfl

theorem markovKreinTransform_of_pos {c : ℝ} {μ : Measure ℝ} (hc : 0 < c)
    (hμ : HasFiniteLogMoment μ) : markovKreinTransform c μ =
    (sethuramanSampleLaw (ENNReal.ofReal c • μ)).map
      (fun p ↦ dirichletMean (sethuramanMeasure p.1 p.2)) := by
  rw [markovKreinTransform, ite_eq_left ⟨hc, hμ⟩]

@[grind =] theorem markovKreinTransform_eq_zero_of_not {c : ℝ} {μ : Measure ℝ}
    (h : ¬ (0 < c ∧ HasFiniteLogMoment μ)) : markovKreinTransform c μ = 0 := by
  rw [markovKreinTransform, ite_eq_right h]

@[simp, grind =] theorem markovKreinTransform_of_nonpos {c : ℝ} (hc : c ≤ 0) (μ : Measure ℝ) :
    markovKreinTransform c μ = 0 :=
  markovKreinTransform_eq_zero_of_not fun h ↦ h.1.not_ge hc

theorem markovKreinTransform_of_not_hasFiniteLogMoment (c : ℝ) {μ : Measure ℝ}
    (hμ : ¬ HasFiniteLogMoment μ) : markovKreinTransform c μ = 0 :=
  markovKreinTransform_eq_zero_of_not fun h ↦ hμ h.2

/-- For `0 < c` and `HasFiniteLogMoment μ`, `markovKreinTransform c μ` is a probability measure. -/
theorem isProbabilityMeasure_markovKreinTransform {c : ℝ} {μ : Measure ℝ} (hc : 0 < c)
    (hμ : HasFiniteLogMoment μ) : IsProbabilityMeasure (markovKreinTransform c μ) := by
  let _ := hμ.isProbabilityMeasure; obtain ⟨hα0, hαfin, _, _⟩ := base_smul_props hc (μ := μ)
  let _ := isProbabilityMeasure_sethuramanSampleLaw hα0 hαfin
  rw [markovKreinTransform_of_pos hc hμ]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_dirichletMean.comp measurable_sethuramanMeasure).aemeasurable).mpr inferInstance

/-- **Universal law characterization of the Markov--Krein transform.** -/
theorem IsDirichletProcess.hasLaw_dirichletMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Measure ℝ} {c : ℝ} {μ : Measure ℝ}
    (hDP : IsDirichletProcess P D (ENNReal.ofReal c • μ)) (hc : 0 < c)
    (hμ : HasFiniteLogMoment μ) : HasLaw (fun ω ↦ ∫ x, x ∂(D ω)) (markovKreinTransform c μ) P := by
  let _ := hμ.isProbabilityMeasure; obtain ⟨hα0, hαfin, _, _⟩ := base_smul_props hc (μ := μ)
  refine ⟨(measurable_dirichletMean.comp hDP.measurable).aemeasurable, ?_⟩
  rw [markovKreinTransform_of_pos hc hμ]
  exact IsDirichletProcess.map_dirichletMean_eq hDP
    (isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin)

/-- **Affine equivariance of the Markov--Krein transform.** -/
theorem markovKreinTransform_map_affine {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) (a b : ℝ) :
    markovKreinTransform c (μ.map (fun x ↦ a * x + b)) =
      (markovKreinTransform c μ).map (fun x ↦ a * x + b) := by
  let _ := hμ.isProbabilityMeasure; let T (x : ℝ) : ℝ := a * x + b
  have hTm : Measurable T := by fun_prop
  obtain ⟨hα0, hαfin, _, _⟩ := base_smul_props hc (μ := μ)
  have hcan := isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
  have hDP_T : IsDirichletProcess (sethuramanSampleLaw (ENNReal.ofReal c • μ))
      (fun p ↦ (sethuramanMeasure p.1 p.2).map T) (ENNReal.ofReal c • μ.map T) :=
    (Measure.map_smul (ENNReal.ofReal c) hTm.aemeasurable) ▸ hcan.map hTm
  have hlaw_src := IsDirichletProcess.hasLaw_dirichletMean hcan hc hμ
  have hlaw_dst := IsDirichletProcess.hasLaw_dirichletMean hDP_T hc (hμ.map_affine a b)
  have hm_mean : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∫ x, x ∂sethuramanMeasure p.1 p.2 :=
    measurable_dirichletMean.comp hcan.measurable
  have hae : (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∫ y, y ∂(sethuramanMeasure p.1 p.2).map T)
      =ᵐ[sethuramanSampleLaw (ENNReal.ofReal c • μ)]
        fun p ↦ T (∫ x, x ∂sethuramanMeasure p.1 p.2) := by
    filter_upwards [hcan.ae_isProbabilityMeasure, IsDirichletProcess.ae_integrable_id hcan hc hμ]
      with p hprob hint
    let _ := hprob; have hint' : Integrable (fun x : ℝ ↦ x) (sethuramanMeasure p.1 p.2) := hint
    change ∫ y, (id : ℝ → ℝ) y ∂(sethuramanMeasure p.1 p.2).map T = _
    rw [integral_map hTm.aemeasurable aestronglyMeasurable_id]
    dsimp [T]; rw [integral_add (hint'.const_mul a) (integrable_const b), integral_const_mul]; simp
  change markovKreinTransform c (μ.map T) = (markovKreinTransform c μ).map T
  rw [← hlaw_dst.map_eq, Measure.map_congr hae, ← hlaw_src.map_eq, Measure.map_map hTm hm_mean]
  rfl

/-- For `0 < c`, the Markov--Krein transform of a Dirac point mass `δ_x` is `δ_x`. -/
@[simp, grind =] theorem markovKreinTransform_dirac {c : ℝ} (hc : 0 < c) (x : ℝ) :
    markovKreinTransform c (Measure.dirac x) = Measure.dirac x := by
  have h0 := hasFiniteLogMoment_dirac (0 : ℝ)
  let _ := isProbabilityMeasure_markovKreinTransform hc h0
  have hmap : (Measure.dirac (0 : ℝ)).map (fun y : ℝ ↦ 0 * y + x) = Measure.dirac x := by
    rw [Measure.map_dirac' (by fun_prop)]; simp
  calc markovKreinTransform c (Measure.dirac x)
      = (markovKreinTransform c (Measure.dirac 0)).map (fun y ↦ 0 * y + x) := by
        rw [← hmap, markovKreinTransform_map_affine hc h0 0 x]
    _ = Measure.dirac x := by simp [Measure.map_const]

private lemma markovKreinTransform_Ioi_eq_zero_of_Ioi_eq_zero {c : ℝ} (hc : 0 < c)
    {μ : Measure ℝ} (hμ : HasFiniteLogMoment μ) {b : ℝ} (hb : μ (Ioi b) = 0) :
    markovKreinTransform c μ (Ioi b) = 0 := by
  let _ := hμ.isProbabilityMeasure; obtain ⟨hα0, hαfin, _, _⟩ := base_smul_props hc (μ := μ)
  have hcan := isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
  have hm : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∫ x, x ∂sethuramanMeasure p.1 p.2 :=
    measurable_dirichletMean.comp hcan.measurable
  rw [← (IsDirichletProcess.hasLaw_dirichletMean hcan hc hμ).map_eq,
    Measure.map_apply hm measurableSet_Ioi]
  have hαb : (ENNReal.ofReal c • μ) (Ioi b) = 0 := by simp [hb]
  have hae : ∀ᵐ p ∂sethuramanSampleLaw (ENNReal.ofReal c • μ),
      ∫ x, x ∂sethuramanMeasure p.1 p.2 ≤ b := by
    filter_upwards [hcan.ae_isProbabilityMeasure, IsDirichletProcess.ae_integrable_id hcan hc hμ,
      hcan.ae_apply_eq_zero measurableSet_Ioi hαb] with p hprob hint h0
    let _ := hprob
    have hle_ae : ∀ᵐ x ∂sethuramanMeasure p.1 p.2, x ≤ b := by
      rwa [ae_iff, show {x : ℝ | ¬ x ≤ b} = Ioi b by ext; simp]
    exact (integral_mono_ae hint (integrable_const b) hle_ae).trans_eq (by simp)
  exact measure_mono_null (fun _ hp ↦ not_le.mpr hp) (ae_iff.mp hae)

private lemma infinitePi_split_zero_tail {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ)
    [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : ℕ → γ ↦ (x 0, fun m ↦ x (m + 1)))
      (Measure.infinitePi fun _ : ℕ ↦ ρ) (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ρ)) := by
  have hdisj : Disjoint (Set.range fun _ : Unit ↦ (0 : ℕ)) (Set.range Nat.succ) :=
    Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨m, hm⟩ ↦ Nat.succ_ne_zero m (hm.trans ha.symm)
  have hm0 : Measurable fun (x : ℕ → γ) (_ : Unit) ↦ x 0 :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply 0
  have h1 : MeasurePreserving (fun x : ℕ → γ ↦ (fun _ : Unit ↦ x 0, fun m : ℕ ↦ x (m + 1)))
      (Measure.infinitePi fun _ : ℕ ↦ ρ)
      (((Measure.infinitePi fun _ : ℕ ↦ ρ).map fun x (_ : Unit) ↦ x 0).prod
        (Measure.infinitePi fun _ : ℕ ↦ ρ)) :=
    ⟨hm0.prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1)),
      infinitePi_map_pair_comp (fun _ : ℕ ↦ ρ) (fun _ _ h ↦ Nat.succ.inj h) hdisj⟩
  refine (MeasurePreserving.prod ⟨measurable_pi_apply (), ?_⟩ (MeasurePreserving.id _)).comp h1
  rw [Measure.map_map (measurable_pi_apply ()) hm0]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) 0

private lemma measurePreserving_four_rearr {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MeasurePreserving (fun q : (α₁ × α₂) × (β₁ × β₂) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) :=
  ((measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)).symm MeasurableEquiv.prodAssoc).comp <|
    ((MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc ν₁ μ₂ ν₂)).comp <|
      ((MeasurePreserving.id μ₁).prod ((Measure.measurePreserving_swap (μ := μ₂) (ν := ν₁)).prod
        (MeasurePreserving.id ν₂))).comp <|
        ((MeasurePreserving.id μ₁).prod
          ((measurePreserving_prodAssoc μ₂ ν₁ ν₂).symm MeasurableEquiv.prodAssoc)).comp
          (measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂))

private lemma markovKreinTransform_Ioi_pos_of_Ioi_pos {c : ℝ} (hc : 0 < c)
    {μ : Measure ℝ} (hμ : HasFiniteLogMoment μ) {b : ℝ} (hb : 0 < μ (Ioi b)) :
    0 < markovKreinTransform c μ (Ioi b) := by
  let _ := hμ.isProbabilityMeasure
  obtain ⟨k, hk_pos⟩ : ∃ k : ℕ, 0 < μ (Ici (b + 1 / ((k : ℝ) + 1))) := by
    by_contra hall; push Not at hall
    have hunion : Ioi b = ⋃ k : ℕ, Ici (b + 1 / ((k : ℝ) + 1)) := by
      ext x; simp only [mem_Ioi, mem_iUnion, mem_Ici]; refine ⟨fun hbx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hbx); exact ⟨k, by linarith⟩
      · linarith [show 0 < 1 / ((k : ℝ) + 1) by positivity]
    exact hb.ne' (hunion ▸ measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hall k))
  let ε : ℝ := 1 / (2 * ((k : ℝ) + 1)); have hε : 0 < ε := by positivity
  have hμ_ge : 0 < μ (Ici (b + 2 * ε)) :=
    (show b + 2 * ε = b + 1 / ((k : ℝ) + 1) by dsimp [ε]; field_simp).symm ▸ hk_pos
  obtain ⟨hα0, hαfin, hreal, hnorm⟩ := base_smul_props hc (μ := μ)
  let βLaw := betaMeasure 1 c; let _ := isProbabilityMeasureBeta one_pos hc
  let P := sethuramanSampleLaw (ENNReal.ofReal c • μ)
  let _ := isProbabilityMeasure_sethuramanSampleLaw hα0 hαfin
  have hcan := isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
  have hP_eq : P = (Measure.infinitePi fun _ : ℕ ↦ βLaw).prod
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    dsimp [P, βLaw]; rw [sethuramanSampleLaw_def, hreal, hnorm]
  let splitMap (p : (ℕ → ℝ) × (ℕ → ℝ)) : (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) :=
    ((p.1 0, p.2 0), (fun m ↦ p.1 (m + 1), fun m ↦ p.2 (m + 1)))
  have hsplit_mp : MeasurePreserving splitMap P ((βLaw.prod μ).prod P) := by
    have hmp := (measurePreserving_four_rearr βLaw (Measure.infinitePi fun _ : ℕ ↦ βLaw)
      μ (Measure.infinitePi fun _ : ℕ ↦ μ)).comp
      ((infinitePi_split_zero_tail βLaw).prod (infinitePi_split_zero_tail μ))
    rw [← hP_eq] at hmp; exact hmp
  let Yfn (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ := ∫ x, x ∂sethuramanMeasure p.1 p.2
  have hYfn_m : Measurable Yfn := measurable_dirichletMean.comp measurable_sethuramanMeasure
  obtain ⟨Mnat, hM_pos⟩ : ∃ Mnat : ℕ, 0 < P {p | |Yfn p| ≤ (Mnat : ℝ) + 1} := by
    by_contra hall; push Not at hall
    have hcov : (⋃ n : ℕ, {p | |Yfn p| ≤ (n : ℝ) + 1}) = univ := eq_univ_iff_forall.mpr fun p ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge |Yfn p|
      exact mem_iUnion.mpr ⟨n, by change |Yfn p| ≤ (n : ℝ) + 1; linarith⟩
    exact one_ne_zero (measure_univ (μ := P) ▸ hcov ▸
      measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n))
  let M : ℝ := (Mnat : ℝ) + 1
  let η : ℝ := min (1 / 2) (ε / (2 * (|b + 2 * ε| + M + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_small : η * (|b + 2 * ε| + M) < ε := by
    have hden : 0 < 2 * (|b + 2 * ε| + M + 1) := by positivity
    calc η * (|b + 2 * ε| + M)
        ≤ (ε / (2 * (|b + 2 * ε| + M + 1))) * (|b + 2 * ε| + M) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < (ε / (2 * (|b + 2 * ε| + M + 1))) * (2 * (|b + 2 * ε| + M + 1)) := by
          gcongr; linarith [abs_nonneg (b + 2 * ε)]
      _ = ε := div_mul_cancel₀ ε hden.ne'
  have hβ_pos : 0 < βLaw (Ioo (1 - η) 1) :=
    (Measure.mem_support_iff_forall _).mp
      (by rw [support_betaMeasure one_pos hc]; exact ⟨by linarith, by linarith⟩ :
        1 - η / 2 ∈ βLaw.support)
      (Ioo (1 - η) 1) (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  let Gset := (Ioo (1 - η) 1 ×ˢ Ici (b + 2 * ε)) ×ˢ (Yfn ⁻¹' Icc (-M) M)
  have hG_m : MeasurableSet Gset := (measurableSet_Ioo.prod measurableSet_Ici).prod
    (hYfn_m measurableSet_Icc)
  have hPG : 0 < P (splitMap ⁻¹' Gset) := by
    rw [hsplit_mp.measure_preimage hG_m.nullMeasurableSet, Measure.prod_prod, Measure.prod_prod,
      show P (Yfn ⁻¹' Icc (-M) M) = P {p | |Yfn p| ≤ M} by congr 1; ext; simp [abs_le]]
    exact ENNReal.mul_pos (ENNReal.mul_pos hβ_pos.ne' hμ_ge.ne').ne' hM_pos.ne'
  obtain ⟨_, _, hVl, _⟩ := canonical_sethuraman_props hc (μ := μ)
  have hint_tail : ∀ᵐ p ∂P,
      Integrable id (sethuramanMeasure (fun m ↦ p.1 (m + 1)) (fun m ↦ p.2 (m + 1))) :=
    ((measurePreserving_snd (μ := βLaw.prod μ) (ν := P)).comp hsplit_mp).quasiMeasurePreserving.ae
      (IsDirichletProcess.ae_integrable_id hcan hc hμ)
  rw [← (IsDirichletProcess.hasLaw_dirichletMean hcan hc hμ).map_eq,
    Measure.map_apply hYfn_m measurableSet_Ioi]
  refine hPG.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_forall_mem_Ioo_of_beta hVl, hint_tail] with p hp01 htail ⟨⟨hv0, hθ0⟩, hY'⟩
  change b < ∫ x, (id : ℝ → ℝ) x ∂sethuramanMeasure p.1 p.2
  rw [sethuramanMeasure_eq_add_shift (fun n ↦ ⟨(hp01 n).1.le, (hp01 n).2.le⟩),
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      (htail.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (hp01 0).1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp01 0).2.le)]
  simp only [id_eq, smul_eq_mul]
  have hY'_ge : -M ≤ Yfn (fun m ↦ p.1 (m + 1), fun m ↦ p.2 (m + 1)) := hY'.1
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hθ0 (hp01 0).1.le)
    (mul_le_mul_of_nonneg_left hY'_ge (sub_nonneg.mpr (hp01 0).2.le))
  have hmul : (1 - p.1 0) * ((b + 2 * ε) + M) ≤ η * (|b + 2 * ε| + M) :=
    (mul_le_mul_of_nonneg_left (add_le_add_left (le_abs_self _) M)
      (sub_nonneg.mpr (hp01 0).2.le)).trans
      (mul_le_mul_of_nonneg_right (by linarith [hv0.1]) (by positivity))
  dsimp [Yfn] at h1
  linarith [show p.1 0 * (b + 2 * ε) + (1 - p.1 0) * (-M) =
    (b + 2 * ε) - (1 - p.1 0) * ((b + 2 * ε) + M) by ring]

/-- **Sharp upper-tail support equivalence.** -/
theorem markovKreinTransform_Ioi_eq_zero_iff {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) (b : ℝ) :
    markovKreinTransform c μ (Ioi b) = 0 ↔ μ (Ioi b) = 0 :=
  ⟨fun h ↦ by_contra fun hne ↦
      (markovKreinTransform_Ioi_pos_of_Ioi_pos hc hμ (pos_iff_ne_zero.mpr hne)).ne' h,
    markovKreinTransform_Ioi_eq_zero_of_Ioi_eq_zero hc hμ⟩

/-- **Sharp lower-tail support equivalence.** -/
theorem markovKreinTransform_Iio_eq_zero_iff {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) (a : ℝ) :
    markovKreinTransform c μ (Iio a) = 0 ↔ μ (Iio a) = 0 := by
  have hneg_eq : (fun x : ℝ ↦ (-1 : ℝ) * x + 0) = Neg.neg := by funext x; ring
  have haff : markovKreinTransform c (μ.map Neg.neg) = (markovKreinTransform c μ).map Neg.neg :=
    hneg_eq ▸ markovKreinTransform_map_affine hc hμ (-1) 0
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (-a) = Iio a := by ext x; simp
  rw [← show markovKreinTransform c (μ.map Neg.neg) (Ioi (-a)) =
      markovKreinTransform c μ (Iio a) by
        rw [haff, Measure.map_apply measurable_neg measurableSet_Ioi, hpre],
    ← show (μ.map Neg.neg) (Ioi (-a)) = μ (Iio a) by
        rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]]
  exact markovKreinTransform_Ioi_eq_zero_iff hc (hneg_eq ▸ hμ.map_affine (-1) 0) (-a)

/-- **Half-line support preservation** (including `ℝ_+ = Ici 0` at `a = 0`). -/
theorem markovKreinTransform_compl_Ici_eq_zero_iff {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) (a : ℝ) :
    markovKreinTransform c μ (Ici a)ᶜ = 0 ↔ μ (Ici a)ᶜ = 0 := by
  simpa only [compl_Ici] using markovKreinTransform_Iio_eq_zero_iff hc hμ a

/-- **Sharp closed-interval support preservation.** -/
theorem markovKreinTransform_compl_Icc_eq_zero_iff {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) (a b : ℝ) :
    markovKreinTransform c μ (Icc a b)ᶜ = 0 ↔ μ (Icc a b)ᶜ = 0 := by
  have hcompl : (Icc a b)ᶜ = Iio a ∪ Ioi b := by
    ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]; grind
  rw [hcompl, measure_union_null_iff, measure_union_null_iff,
    markovKreinTransform_Iio_eq_zero_iff hc hμ a, markovKreinTransform_Ioi_eq_zero_iff hc hμ b]

private lemma support_subset_Iic_iff {ν : Measure ℝ} (b : ℝ) :
    ν.support ⊆ Iic b ↔ ν (Ioi b) = 0 :=
  ⟨fun hsub ↦ measure_mono_null
      (Set.disjoint_left.mpr fun _ hxb hxs ↦ not_le.mpr hxb (hsub hxs)).subset_compl_right
      Measure.measure_compl_support,
    fun h0 ↦ Measure.support_subset_of_isClosed isClosed_Iic (by rwa [mem_ae_iff, compl_Iic])⟩

private lemma support_subset_Ici_iff {ν : Measure ℝ} (a : ℝ) :
    ν.support ⊆ Ici a ↔ ν (Iio a) = 0 :=
  ⟨fun hsub ↦ measure_mono_null
      (Set.disjoint_left.mpr fun _ hxa hxs ↦ not_le.mpr hxa (hsub hxs)).subset_compl_right
      Measure.measure_compl_support,
    fun h0 ↦ Measure.support_subset_of_isClosed isClosed_Ici (by rwa [mem_ae_iff, compl_Ici])⟩

private lemma hasFiniteLogMoment_of_bdd_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_below : BddBelow μ.support) (h_above : BddAbove μ.support) : HasFiniteLogMoment μ := by
  obtain ⟨a, ha⟩ := h_below; obtain ⟨b, hb⟩ := h_above
  refine .of_ae_mem_Icc (a := a) (b := b) ?_
  rw [ae_iff, show {x : ℝ | x ∉ Icc a b} = Iio a ∪ Ioi b by
    ext x; simp only [mem_ofPred_eq, mem_Icc, mem_union, mem_Iio, mem_Ioi]; grind,
    measure_union_null_iff]
  exact ⟨(support_subset_Ici_iff a).mp ha, (support_subset_Iic_iff b).mp hb⟩

/-- **Equality of upper support endpoints** for compactly supported probability measures. -/
theorem sSup_support_markovKreinTransform {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h_below : BddBelow μ.support) (h_above : BddAbove μ.support) :
    sSup (markovKreinTransform c μ).support = sSup μ.support := by
  have hμ_log := hasFiniteLogMoment_of_bdd_support h_below h_above
  let _ := isProbabilityMeasure_markovKreinTransform hc hμ_log
  have hiff (t : ℝ) : (markovKreinTransform c μ).support ⊆ Iic t ↔ μ.support ⊆ Iic t :=
    (support_subset_Iic_iff t).trans <|
      (markovKreinTransform_Ioi_eq_zero_iff hc hμ_log t).trans (support_subset_Iic_iff t).symm
  obtain ⟨b, hb⟩ := h_above
  refine le_antisymm (csSup_le (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
      ((hiff _).mpr fun _ hx ↦ le_csSup ⟨b, hb⟩ hx))
    (csSup_le (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ))
      ((hiff _).mp fun _ hx ↦ le_csSup ⟨b, (hiff b).mpr hb⟩ hx))

/-- **Equality of lower support endpoints** for compactly supported probability measures. -/
theorem sInf_support_markovKreinTransform {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h_below : BddBelow μ.support) (h_above : BddAbove μ.support) :
    sInf (markovKreinTransform c μ).support = sInf μ.support := by
  have hμ_log := hasFiniteLogMoment_of_bdd_support h_below h_above
  let _ := isProbabilityMeasure_markovKreinTransform hc hμ_log
  have hiff (t : ℝ) : (markovKreinTransform c μ).support ⊆ Ici t ↔ μ.support ⊆ Ici t :=
    (support_subset_Ici_iff t).trans <|
      (markovKreinTransform_Iio_eq_zero_iff hc hμ_log t).trans (support_subset_Ici_iff t).symm
  obtain ⟨a, ha⟩ := h_below
  refine le_antisymm (le_csInf (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ))
      ((hiff _).mp fun _ hx ↦ csInf_le ⟨a, (hiff a).mpr ha⟩ hx))
    (le_csInf (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
      ((hiff _).mpr fun _ hx ↦ csInf_le ⟨a, ha⟩ hx))

/-- **Law of symmetrically clipped Dirichlet means.** -/
theorem IsDirichletProcess.hasLaw_integral_clipSymm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Measure ℝ} {c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hDP : IsDirichletProcess P D (ENNReal.ofReal c • μ)) (hc : 0 < c) (R : ℝ) :
    HasLaw (fun ω ↦ ∫ x, clipSymm R x ∂(D ω))
      (markovKreinTransform c (μ.map (clipSymm R))) P := by
  have hDP_clip : IsDirichletProcess P (fun ω ↦ (D ω).map (clipSymm R))
      (ENNReal.ofReal c • μ.map (clipSymm R)) :=
    (Measure.map_smul (ENNReal.ofReal c) (measurable_clipSymm R).aemeasurable) ▸
      hDP.map (measurable_clipSymm R)
  refine (IsDirichletProcess.hasLaw_dirichletMean hDP_clip hc
      (HasFiniteLogMoment.map_clipSymm R)).congr
    (hDP.ae_isProbabilityMeasure.mono fun ω hprob ↦ ?_)
  let _ := hprob
  simpa only [id_eq] using
    (integral_map (μ := D ω) (measurable_clipSymm R).aemeasurable aestronglyMeasurable_id).symm

/-- **Pathwise almost-sure convergence of symmetrically clipped Dirichlet means.** -/
theorem IsDirichletProcess.ae_tendsto_integral_clipSymm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Measure ℝ} {c : ℝ} {μ : Measure ℝ}
    (hDP : IsDirichletProcess P D (ENNReal.ofReal c • μ)) (hc : 0 < c)
    (hμ : HasFiniteLogMoment μ) :
    ∀ᵐ ω ∂P, Tendsto (fun R : ℝ ↦ ∫ x, clipSymm R x ∂(D ω)) atTop (𝓝 (∫ x, x ∂(D ω))) := by
  filter_upwards [IsDirichletProcess.ae_integrable_id hDP hc hμ] with ω hint
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ |x|)
    (Eventually.of_forall fun R ↦ (measurable_clipSymm R).aestronglyMeasurable)
    ?_ hint.abs (ae_of_all _ fun x ↦ tendsto_clipSymm_atTop x)
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
  exact ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_clipSymm_le_abs hR x

/-- **Weak convergence of Markov--Krein transforms under symmetric clipping.** -/
theorem tendsto_markovKreinTransform_map_clipSymm {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun R : ℝ ↦
        ⟨markovKreinTransform c (μ.map (clipSymm R)),
          @isProbabilityMeasure_markovKreinTransform c (μ.map (clipSymm R)) hc
            (@HasFiniteLogMoment.map_clipSymm μ hμ.isProbabilityMeasure R)⟩)
      atTop
      (𝓝 (⟨markovKreinTransform c μ, isProbabilityMeasure_markovKreinTransform hc hμ⟩ :
        ProbabilityMeasure ℝ)) := by
  let _ := hμ.isProbabilityMeasure; obtain ⟨hα0, hαfin, _, _⟩ := base_smul_props hc (μ := μ)
  have hcan := isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
  let _ := hcan.isProbabilityMeasure
  have hlaw_lim := IsDirichletProcess.hasLaw_dirichletMean hcan hc hμ
  have hlaw_R (R : ℝ) := IsDirichletProcess.hasLaw_integral_clipSymm hcan hc R
  have htd := tendstoInDistribution_of_ae_tendsto (fun R ↦ (hlaw_R R).aemeasurable)
    hlaw_lim.aemeasurable (IsDirichletProcess.ae_tendsto_integral_clipSymm hcan hc hμ)
  have hseq_eq : (fun R : ℝ ↦
      (⟨markovKreinTransform c (μ.map (clipSymm R)),
        isProbabilityMeasure_markovKreinTransform hc (HasFiniteLogMoment.map_clipSymm R)⟩ :
        ProbabilityMeasure ℝ)) =
      fun R ↦ ⟨(sethuramanSampleLaw (ENNReal.ofReal c • μ)).map
        (fun p ↦ ∫ x, clipSymm R x ∂sethuramanMeasure p.1 p.2), inferInstance⟩ :=
    funext fun R ↦ Subtype.ext (hlaw_R R).map_eq.symm
  have hlim_eq : (⟨markovKreinTransform c μ,
      isProbabilityMeasure_markovKreinTransform hc hμ⟩ : ProbabilityMeasure ℝ) =
      ⟨(sethuramanSampleLaw (ENNReal.ofReal c • μ)).map
        (fun p ↦ ∫ x, x ∂sethuramanMeasure p.1 p.2), inferInstance⟩ :=
    Subtype.ext hlaw_lim.map_eq.symm
  rw [hseq_eq, hlim_eq]; exact htd.tendsto

end MarkovKreinTransform

end PaperLib.ProbabilityTheory
