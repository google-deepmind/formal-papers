module

public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.SubWeibullBernstein
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments

/-!
# Sub-Gaussian Exponential-Square, Product, and Partition-Sum Concentration

Domain-agnostic concentration inequalities for sub-Gaussian random variables
(`ProbabilityTheory.HasSubgaussianMGF`) over general probability spaces:

1. **Basic API and two-sided tails**: negation characterization, `‖r‖₊`-scaled multiplication,
   and the strict two-sided sub-Gaussian tail bound `HasSubgaussianMGF.measureReal_abs_gt_le`
   (building on upstream `HasSubgaussianMGF.measureReal_abs_ge_le` from `TauCeti`).
2. **Squared exponential moments**: `√2`, `3`, and `Real.log 3` bounds under `4 * γ * c ≤ 1`
   (building on upstream `HasSubgaussianMGF.integrable_exp_mul_sq` and
   `HasSubgaussianMGF.integral_exp_mul_sq_le` from `TauCeti`).
3. **Dependent sub-Gaussian products**: integrability, sharp Gaussian-factor, `3`, and `Real.log 3`
   exponential-moment bounds `HasSubgaussianMGF.integrable_exp_mul_mul` and
   `HasSubgaussianMGF.integral_exp_mul_mul_le_three` for `exp (γ * (X * Y))` without any
   independence assumption between `X` and `Y`.
4. **Dependent and partition-independent weighted sums**: general dependent finite-sum bounds
   `HasSubgaussianMGF.sum_sq_sqrt` and `HasSubgaussianMGF.sum_le_card_mul`, chromatic
   internally-independent partition bounds `HasSubgaussianMGF.sum_mul_of_chromatic_iIndepFun`, and
   independent bounded-size block bounds `HasSubgaussianMGF.sum_mul_of_iIndepFun_blockSum` and
   `HasSubgaussianMGF.sum_mul_of_iIndepFun_blockTuple` with two-sided tail corollaries.
5. **Tail-to-MGF converse and witnesses**: squared exponential moments from sub-Gaussian tails,
   the mean-zero converse `hasSubgaussianMGF_of_tail_bound_of_mean_zero` with explicit variance
   proxy `32 * c`, a nontrivial symmetric Rademacher witness on `Bool`, and a nonzero-constant
   sharpness counterexample refuting the converse without mean zero.

## Main declarations

* `ProbabilityTheory.hasSubgaussianMGF_neg_iff`,
  `ProbabilityTheory.HasSubgaussianMGF.const_mul_nnnorm`,
  `ProbabilityTheory.HasSubgaussianMGF.measureReal_abs_gt_le`.
* `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_le_sqrt_two`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_le_three`,
  `ProbabilityTheory.HasSubgaussianMGF.log_integral_exp_mul_sq_le`.
* `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_mul`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_mul_le_rpow`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_mul_le_three`,
  `ProbabilityTheory.HasSubgaussianMGF.log_integral_exp_mul_mul_le`.
* `ProbabilityTheory.HasSubgaussianMGF.sum_sq_sqrt`,
  `ProbabilityTheory.HasSubgaussianMGF.sum_le_card_mul`,
  `ProbabilityTheory.HasSubgaussianMGF.sum_mul_of_chromatic_iIndepFun`,
  `ProbabilityTheory.HasSubgaussianMGF.measureReal_abs_sum_mul_ge_le_of_chromatic_iIndepFun`,
  `ProbabilityTheory.HasSubgaussianMGF.sum_mul_of_iIndepFun_blockSum`,
  `ProbabilityTheory.HasSubgaussianMGF.sum_mul_of_iIndepFun_blockTuple`,
  `ProbabilityTheory.HasSubgaussianMGF.measureReal_abs_sum_mul_ge_le_of_iIndepFun_blockSum`.
* `ProbabilityTheory.integrable_exp_mul_sq_of_tail_bound`,
  `ProbabilityTheory.integral_exp_mul_sq_le_of_tail_bound`,
  `ProbabilityTheory.hasSubgaussianMGF_of_tail_bound_of_mean_zero`,
  `ProbabilityTheory.exists_nontrivial_subgaussian_product_witness`,
  `ProbabilityTheory.exists_nontrivial_tail_not_hasSubgaussianMGF`.

## References

* Florent Barret, Niccolo Torri, *Hydrodynamic limit of the Schelling model with spontaneous
  Glauber and Kawasaki dynamics*, arXiv:2302.09866 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Basic API and Two-Sided Sub-Gaussian Tail Bounds -/

section TwoSidedTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- Negating a random variable preserves `HasSubgaussianMGF` with the same variance proxy. -/
theorem hasSubgaussianMGF_neg_iff :
    HasSubgaussianMGF (-X) c μ ↔ HasSubgaussianMGF X c μ :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Scalar multiplication scales the sub-Gaussian variance proxy by `‖r‖₊ ^ 2`. -/
theorem HasSubgaussianMGF.const_mul_nnnorm (hX : HasSubgaussianMGF X c μ) (r : ℝ) :
    HasSubgaussianMGF (fun ω ↦ r * X ω) (‖r‖₊ ^ 2 * c) μ := by
  have hmul := hX.const_mul r
  have hpar : (⟨r ^ 2, sq_nonneg r⟩ : ℝ≥0) = ‖r‖₊ ^ 2 := by
    ext
    exact (sq_abs r).symm
  rwa [hpar] at hmul

/-- **Two-sided strict sub-Gaussian tail bound**: for any `c`-sub-Gaussian random variable `X` and
every `t ≥ 0`, `μ.real {ω | t < |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c))`. -/
theorem HasSubgaussianMGF.measureReal_abs_gt_le (hX : HasSubgaussianMGF X c μ) {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | t < |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have : IsFiniteMeasure μ := hX.isFiniteMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (hX.measureReal_abs_ge_le ht)

end TwoSidedTail

/-! ### 2. Squared Exponential Moment Bounds -/

section SquaredExponentialMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma ofReal_integral_exp_eq {f : Ω → ℝ} (hf : Integrable (fun ω ↦ Real.exp (f ω)) μ) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_of_lintegral_le {f : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : AEMeasurable (fun ω ↦ Real.exp (f ω)) μ)
    (hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ ≤ ENNReal.ofReal B) :
    Integrable (fun ω ↦ Real.exp (f ω)) μ ∧ ∫ ω, Real.exp (f ω) ∂μ ≤ B := by
  have hint : Integrable (fun ω ↦ Real.exp (f ω)) μ := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hB).mp (ofReal_integral_exp_eq hint ▸ hle)⟩

private lemma integral_exp_pos [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) μ) :
    0 < ∫ ω, Real.exp (f ω) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hf]
  have hsupp : Function.support (fun ω ↦ Real.exp (f ω)) = Set.univ := by
    ext ω
    simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma inv_sqrt_one_sub_le_sqrt_two {x : ℝ} (hx : 2 * x ≤ 1) :
    (1 - x) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 := by
  have hu : 0 < 1 - x := by linarith
  have h12 : (1 / 2 : ℝ) ≤ 1 - x := by linarith
  rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  have hsqrt_le : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt h12
  have hsqrt_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  calc (Real.sqrt (1 - x))⁻¹
    _ ≤ (Real.sqrt (1 / 2))⁻¹ := inv_anti₀ hsqrt_pos hsqrt_le
    _ = Real.sqrt 2 := by rw [one_div, Real.sqrt_inv, inv_inv]

private lemma sqrt_two_le_three : Real.sqrt 2 ≤ 3 :=
  (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩

/-- **Squared exponential moment `√2` bound**: if `X` is `c`-sub-Gaussian on a probability space and
`4 * γ * c ≤ 1`, then `∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ Real.sqrt 2`. -/
theorem HasSubgaussianMGF.integral_exp_mul_sq_le_sqrt_two [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) {γ : ℝ} (hγc : 4 * γ * (c : ℝ) ≤ 1) :
    ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ Real.sqrt 2 := by
  by_cases hγ : 0 ≤ γ
  · have hle := hX.integral_exp_mul_sq_le hγ (by linarith)
    rw [neg_div] at hle
    exact hle.trans (inv_sqrt_one_sub_le_sqrt_two (by linarith))
  · push Not at hγ
    have hle1 : ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ 1 := by
      have hmono := integral_mono (hX.integrable_exp_mul_sq (by linarith))
        (integrable_const (1 : ℝ)) fun ω ↦
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hγ.le (sq_nonneg _))
      simpa [integral_const, probReal_univ] using hmono
    exact hle1.trans (Real.le_sqrt_of_sq_le (by norm_num))

/-- **Squared exponential moment bound by `3`**: if `X` is `c`-sub-Gaussian on a probability space
and `4 * γ * c ≤ 1`, then `∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ 3`. -/
theorem HasSubgaussianMGF.integral_exp_mul_sq_le_three [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) {γ : ℝ} (hγc : 4 * γ * (c : ℝ) ≤ 1) :
    ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ 3 :=
  (hX.integral_exp_mul_sq_le_sqrt_two hγc).trans sqrt_two_le_three

/-- **Logarithmic squared exponential moment bound**: if `X` is `c`-sub-Gaussian on a probability
space and `4 * γ * c ≤ 1`, then `Real.log (∫ ω, Real.exp (γ * X ω ^ 2) ∂μ) ≤ Real.log 3`. -/
theorem HasSubgaussianMGF.log_integral_exp_mul_sq_le [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) {γ : ℝ} (hγc : 4 * γ * (c : ℝ) ≤ 1) :
    Real.log (∫ ω, Real.exp (γ * X ω ^ 2) ∂μ) ≤ Real.log 3 :=
  Real.log_le_log (integral_exp_pos (hX.integrable_exp_mul_sq (by linarith)))
    (hX.integral_exp_mul_sq_le_three hγc)

end SquaredExponentialMoment

/-! ### 3. Exponential Moments of Dependent Sub-Gaussian Products -/

section ProductExponentialMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma mul_le_young_sqrt {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (γ x y : ℝ) :
    γ * (x * y) ≤
      (|γ| / 2) * Real.sqrt (c₂ / c₁) * x ^ 2 + (|γ| / 2) * Real.sqrt (c₁ / c₂) * y ^ 2 := by
  have hs₁ : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  have hs₂ : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have h1 : γ * (x * y) ≤ |γ| * (|x| * |y|) :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul])
  have h2 : 2 * (|x| * |y|) ≤ Real.sqrt (c₂ / c₁) * x ^ 2 + Real.sqrt (c₁ / c₂) * y ^ 2 := by
    rw [Real.sqrt_div hc₂.le, Real.sqrt_div hc₁.le]
    have hsq : 0 ≤ (Real.sqrt c₂ * |x| - Real.sqrt c₁ * |y|) ^ 2 := sq_nonneg _
    have hden : 0 < Real.sqrt c₁ * Real.sqrt c₂ := mul_pos hs₁ hs₂
    have hnum : 2 * (|x| * |y|) * (Real.sqrt c₁ * Real.sqrt c₂) ≤
        Real.sqrt c₂ ^ 2 * x ^ 2 + Real.sqrt c₁ ^ 2 * y ^ 2 := by
      have hx : |x| ^ 2 = x ^ 2 := sq_abs x
      have hy : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith
    have hrhs : (Real.sqrt c₂ / Real.sqrt c₁ * x ^ 2 + Real.sqrt c₁ / Real.sqrt c₂ * y ^ 2) *
        (Real.sqrt c₁ * Real.sqrt c₂) = Real.sqrt c₂ ^ 2 * x ^ 2 + Real.sqrt c₁ ^ 2 * y ^ 2 := by
      field_simp [hs₁.ne', hs₂.ne']
    exact (mul_le_mul_iff_left₀ hden).mp (by linarith)
  nlinarith [abs_nonneg γ]

private lemma sqrt_div_mul_self {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (b / a) * a = Real.sqrt (a * b) := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [Real.sqrt_div hb.le, Real.sqrt_mul ha.le]
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  field_simp [hs.ne']
  linarith

private lemma integrable_and_integral_exp_mul_mul [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hX : HasSubgaussianMGF X c₁ μ) (hY : HasSubgaussianMGF Y c₂ μ)
    {γ : ℝ} (hγ : 2 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂) < 1) :
    Integrable (fun ω ↦ Real.exp (γ * (X ω * Y ω))) μ ∧
      ∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ ≤
        (1 - 2 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂)) ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_ne c₁ 0 with rfl | hc₁0
  · have hae : (fun ω ↦ Real.exp (γ * (X ω * Y ω))) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      hX.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun _ hω ↦ by simp [hω]
    exact ⟨(integrable_const (1 : ℝ)).congr hae.symm, by
      simp [integral_congr_ae hae, integral_const, probReal_univ]⟩
  rcases eq_or_ne c₂ 0 with rfl | hc₂0
  · have hae : (fun ω ↦ Real.exp (γ * (X ω * Y ω))) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      hY.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun _ hω ↦ by simp [hω]
    exact ⟨(integrable_const (1 : ℝ)).congr hae.symm, by
      simp [integral_congr_ae hae, integral_const, probReal_univ]⟩
  have hc₁ : (0 : ℝ) < c₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc₁0)
  have hc₂ : (0 : ℝ) < c₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc₂0)
  set a₁ : ℝ := (|γ| / 2) * Real.sqrt ((c₂ : ℝ) / c₁)
  set a₂ : ℝ := (|γ| / 2) * Real.sqrt ((c₁ : ℝ) / c₂)
  have h2a₁c₁ : 2 * (c₁ : ℝ) * (2 * a₁) = 2 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂) := by
    dsimp [a₁]
    rw [show 2 * (c₁ : ℝ) * (2 * (|γ| / 2 * Real.sqrt ((c₂ : ℝ) / c₁))) =
        2 * |γ| * (Real.sqrt ((c₂ : ℝ) / c₁) * (c₁ : ℝ)) by ring, sqrt_div_mul_self hc₁ hc₂]
  have h2a₂c₂ : 2 * (c₂ : ℝ) * (2 * a₂) = 2 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂) := by
    dsimp [a₂]
    rw [show 2 * (c₂ : ℝ) * (2 * (|γ| / 2 * Real.sqrt ((c₁ : ℝ) / c₂))) =
        2 * |γ| * (Real.sqrt ((c₁ : ℝ) / c₂) * (c₂ : ℝ)) by ring,
      sqrt_div_mul_self hc₂ hc₁, mul_comm (c₂ : ℝ)]
  let f : Ω → ℝ := fun ω ↦ Real.exp (a₁ * X ω ^ 2)
  let g : Ω → ℝ := fun ω ↦ Real.exp (a₂ * Y ω ^ 2)
  have hf_sq : (fun ω ↦ f ω ^ 2) = fun ω ↦ Real.exp ((2 * a₁) * X ω ^ 2) :=
    funext fun ω ↦ by dsimp [f]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hg_sq : (fun ω ↦ g ω ^ 2) = fun ω ↦ Real.exp ((2 * a₂) * Y ω ^ 2) :=
    funext fun ω ↦ by dsimp [g]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hf_mem : MemLp f 2 μ := by
    rw [memLp_two_iff_integrable_sq
      (((hX.aemeasurable.pow_const 2).const_mul a₁).exp.aestronglyMeasurable), hf_sq]
    exact hX.integrable_exp_mul_sq (by linarith)
  have hg_mem : MemLp g 2 μ := by
    rw [memLp_two_iff_integrable_sq
      (((hY.aemeasurable.pow_const 2).const_mul a₂).exp.aestronglyMeasurable), hg_sq]
    exact hY.integrable_exp_mul_sq (by linarith)
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) μ := hf_mem.integrable_mul hg_mem
  have hpt (ω : Ω) : Real.exp (γ * (X ω * Y ω)) ≤ f ω * g ω := by
    dsimp [f, g]; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (mul_le_young_sqrt hc₁ hc₂ γ (X ω) (Y ω))
  have hint : Integrable (fun ω ↦ Real.exp (γ * (X ω * Y ω))) μ :=
    hfg_int.mono' (((hX.aemeasurable.mul hY.aemeasurable).const_mul γ).exp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  set B : ℝ := (1 - 2 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂)) ^ (-(1 / 2 : ℝ))
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  have hf_bound : ∫ ω, f ω ^ 2 ∂μ ≤ B := by
    rw [hf_sq]; simpa only [h2a₁c₁, neg_div] using
      hX.integral_exp_mul_sq_le (by positivity : 0 ≤ 2 * a₁) (by linarith)
  have hg_bound : ∫ ω, g ω ^ 2 ∂μ ≤ B := by
    rw [hg_sq]; simpa only [h2a₂c₂, neg_div] using
      hY.integral_exp_mul_sq_le (by positivity : 0 ≤ 2 * a₂) (by linarith)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two (.of_forall fun _ ↦ Real.exp_nonneg _)
    (.of_forall fun _ ↦ Real.exp_nonneg _) (by simpa using hf_mem) (by simpa using hg_mem)
  simp only [Real.rpow_two] at hcs
  calc ∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ
    _ ≤ ∫ ω, f ω * g ω ∂μ := integral_mono hint hfg_int hpt
    _ ≤ (∫ ω, f ω ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫ ω, g ω ^ 2 ∂μ) ^ (1 / 2 : ℝ) := hcs
    _ ≤ B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by gcongr
    _ = B := by rw [← Real.rpow_add' hB_nn (by norm_num)]; norm_num

/-- **Integrability of exponential moments of dependent sub-Gaussian products**: if `X` and `Y`
are `c₁`- and `c₂`-sub-Gaussian on a probability space (with no independence assumption) and
`2 * |γ| * √(c₁ * c₂) < 1`, then `ω ↦ Real.exp (γ * (X ω * Y ω))` is integrable. -/
theorem HasSubgaussianMGF.integrable_exp_mul_mul [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hX : HasSubgaussianMGF X c₁ μ) (hY : HasSubgaussianMGF Y c₂ μ)
    {γ : ℝ} (hγ : 2 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂) < 1) :
    Integrable (fun ω ↦ Real.exp (γ * (X ω * Y ω))) μ :=
  (integrable_and_integral_exp_mul_mul hX hY hγ).1

/-- **Sharp Gaussian-factor bound for exponential moments of dependent sub-Gaussian products**:
if `X` and `Y` are `c₁`- and `c₂`-sub-Gaussian on a probability space (no independence required)
and `2 * |γ| * √(c₁ * c₂) < 1`, then
`∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ ≤ (1 - 2 * |γ| * √(c₁ * c₂)) ^ (-(1 / 2))`. -/
theorem HasSubgaussianMGF.integral_exp_mul_mul_le_rpow [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hX : HasSubgaussianMGF X c₁ μ) (hY : HasSubgaussianMGF Y c₂ μ)
    {γ : ℝ} (hγ : 2 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂) < 1) :
    ∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ ≤
      (1 - 2 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂)) ^ (-(1 / 2 : ℝ)) :=
  (integrable_and_integral_exp_mul_mul hX hY hγ).2

/-- **Sub-Gaussian product exponential moment bound by `3`**: if `X` and `Y` are `c₁`- and
`c₂`-sub-Gaussian on a probability space (no independence required) and `4 * |γ| * √(c₁ * c₂) ≤ 1`,
then `∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ ≤ 3`. -/
theorem HasSubgaussianMGF.integral_exp_mul_mul_le_three [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hX : HasSubgaussianMGF X c₁ μ) (hY : HasSubgaussianMGF Y c₂ μ)
    {γ : ℝ} (hγ : 4 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂) ≤ 1) :
    ∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ ≤ 3 :=
  ((hX.integral_exp_mul_mul_le_rpow hY (by linarith)).trans
    (inv_sqrt_one_sub_le_sqrt_two (by linarith))).trans sqrt_two_le_three

/-- **Logarithmic sub-Gaussian product exponential moment bound**: if `X` and `Y` are `c₁`- and
`c₂`-sub-Gaussian on a probability space (no independence required) and `4 * |γ| * √(c₁ * c₂) ≤ 1`,
then `Real.log (∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ) ≤ Real.log 3`. -/
theorem HasSubgaussianMGF.log_integral_exp_mul_mul_le [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hX : HasSubgaussianMGF X c₁ μ) (hY : HasSubgaussianMGF Y c₂ μ)
    {γ : ℝ} (hγ : 4 * |γ| * Real.sqrt ((c₁ : ℝ) * c₂) ≤ 1) :
    Real.log (∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ) ≤ Real.log 3 :=
  Real.log_le_log (integral_exp_pos (hX.integrable_exp_mul_mul hY (by linarith)))
    (hX.integral_exp_mul_mul_le_three hY hγ)

end ProductExponentialMoment

/-! ### 4. Dependent Sums and Partition-Independent Weighted Sub-Gaussian Sums -/

section PartitionSums

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Sharp dependent finite-sum sub-Gaussian bound**: without any independence assumption, a
finite sum of `v i`-sub-Gaussian random variables is `((∑ i ∈ s, √(v i)) ^ 2)`-sub-Gaussian. -/
theorem HasSubgaussianMGF.sum_sq_sqrt {ι : Type*} [IsZeroOrProbabilityMeasure μ]
    {s : Finset ι} {Z : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hZ : ∀ i ∈ s, HasSubgaussianMGF (Z i) (v i) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, Z i ω) ((∑ i ∈ s, (v i).sqrt) ^ 2) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob_le_one]
  | @insert a t ha ih =>
    have hsub := ih fun i hi ↦ hZ i (Finset.mem_insert_of_mem hi)
    have hadd := (hZ a (Finset.mem_insert_self a t)).add hsub
    rw [NNReal.sqrt_sq, ← Finset.sum_insert (f := fun i ↦ (v i).sqrt) ha] at hadd
    exact hadd.congr (.of_forall fun ω ↦ by simp [Finset.sum_insert ha])

/-- **Dependent finite-sum Hölder sub-Gaussian bound**: without any independence assumption, a
finite sum of `v i`-sub-Gaussian random variables is `(s.card * ∑ i ∈ s, v i)`-sub-Gaussian. -/
theorem HasSubgaussianMGF.sum_le_card_mul {ι : Type*} [IsZeroOrProbabilityMeasure μ]
    {s : Finset ι} {Z : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hZ : ∀ i ∈ s, HasSubgaussianMGF (Z i) (v i) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, Z i ω) ((s.card : ℝ≥0) * ∑ i ∈ s, v i) μ := by
  refine (HasSubgaussianMGF.sum_sq_sqrt hZ).mono ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  have hcs : (∑ i ∈ s, Real.sqrt (v i : ℝ)) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, Real.sqrt (v i : ℝ) ^ 2 := by
    simpa [Finset.sum_const] using Finset.sum_mul_sq_le_sq_mul_sq
      (s := s) (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ Real.sqrt (v i : ℝ))
  refine hcs.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (NNReal.coe_nonneg _)

/-- **Chromatic (internally-independent) partition sub-Gaussian bound**: if `s` is colored by
`color : ι → κ` taking values in `C`, each `X i` (`i ∈ s`) is `c i`-sub-Gaussian, and coordinates
within each color class `k ∈ C` are mutually independent, then `∑ i ∈ s, α i * X i` is
sub-Gaussian with variance proxy `C.card * ∑ i ∈ s, ‖α i‖₊ ^ 2 * c i`. -/
theorem HasSubgaussianMGF.sum_mul_of_chromatic_iIndepFun {ι κ : Type*}
    [IsZeroOrProbabilityMeasure μ] {s : Finset ι} {color : ι → κ} {C : Finset κ}
    (hcol : ∀ i ∈ s, color i ∈ C) (α : ι → ℝ) {X : ι → Ω → ℝ} {c : ι → ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    (hindep : ∀ k ∈ C, iIndepFun (fun i : {i : ι // i ∈ s ∧ color i = k} ↦ X i.val) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, α i * X i ω)
      ((C.card : ℝ≥0) * ∑ i ∈ s, ‖α i‖₊ ^ 2 * c i) μ := by
  classical
  let cls (k : κ) : Finset ι := s.filter fun i ↦ color i = k
  let Z (k : κ) (ω : Ω) : ℝ := ∑ i ∈ cls k, α i * X i ω
  let v (k : κ) : ℝ≥0 := ∑ i ∈ cls k, ‖α i‖₊ ^ 2 * c i
  have hZ : ∀ k ∈ C, HasSubgaussianMGF (Z k) (v k) μ := fun k hk ↦ by
    have hinj : Function.Injective
        (fun i : cls k ↦ (⟨i.val, Finset.mem_filter.mp i.property⟩ : {i : ι // i ∈ s ∧
            color i = k})) :=
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hind_cls : iIndepFun (fun i : cls k ↦ fun ω ↦ α i.val * X i.val ω) μ :=
      ((hindep k hk).precomp hinj).comp (fun i x ↦ α i.val * x)
        (fun i ↦ measurable_const.mul measurable_id)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind_cls (s := Finset.univ)
      (c := fun i : cls k ↦ ‖α i.val‖₊ ^ 2 * c i.val) fun i _ ↦
        (hX i.val (Finset.mem_filter.mp i.property).1).const_mul_nnnorm (α i.val)
    rw [Finset.sum_coe_sort (cls k) (fun i ↦ ‖α i‖₊ ^ 2 * c i)] at hsum
    exact hsum.congr (.of_forall fun ω ↦
      Finset.sum_coe_sort (cls k) (fun i ↦ α i * X i ω))
  have hcard := HasSubgaussianMGF.sum_le_card_mul hZ
  have hv : ∑ k ∈ C, v k = ∑ i ∈ s, ‖α i‖₊ ^ 2 * c i :=
    Finset.sum_fiberwise_of_maps_to hcol (fun i ↦ ‖α i‖₊ ^ 2 * c i)
  rw [hv] at hcard
  exact hcard.congr (.of_forall fun ω ↦
    Finset.sum_fiberwise_of_maps_to hcol (fun i ↦ α i * X i ω))

/-- **Two-sided tail bound for chromatically partitioned sub-Gaussian sums**: under the hypotheses
of `HasSubgaussianMGF.sum_mul_of_chromatic_iIndepFun`, for every `t ≥ 0`,
`μ.real {ω | t ≤ |∑ i ∈ s, α i * X i ω|} ≤ 2 * exp (-t ^ 2 / (2 * C.card * ∑ i ∈ s, α i ^ 2 * c i))`
holds. -/
theorem HasSubgaussianMGF.measureReal_abs_sum_mul_ge_le_of_chromatic_iIndepFun {ι κ : Type*}
    [IsZeroOrProbabilityMeasure μ] {s : Finset ι} {color : ι → κ} {C : Finset κ}
    (hcol : ∀ i ∈ s, color i ∈ C) (α : ι → ℝ) {X : ι → Ω → ℝ} {c : ι → ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    (hindep : ∀ k ∈ C, iIndepFun (fun i : {i : ι // i ∈ s ∧ color i = k} ↦ X i.val) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, α i * X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (C.card : ℝ) * ∑ i ∈ s, α i ^ 2 * (c i : ℝ))) := by
  refine ((HasSubgaussianMGF.sum_mul_of_chromatic_iIndepFun hcol α hX hindep).measureReal_abs_ge_le
    ht).trans_eq ?_
  congr 2
  have hsum : ((∑ i ∈ s, ‖α i‖₊ ^ 2 * c i : ℝ≥0) : ℝ) = ∑ i ∈ s, α i ^ 2 * (c i : ℝ) := by
    simp [Real.norm_eq_abs]
  rw [NNReal.coe_mul, NNReal.coe_natCast, hsum]
  ring

/-- **Independent bounded-size block sub-Gaussian bound (block sums)**: if `P : κ → Finset ι` on
`K` partitions `s` into pairwise disjoint blocks of cardinality at most `L`, each `X i` (`i ∈ s`)
is `c i`-sub-Gaussian, and the block sums `∑ i ∈ P k, α i * X i` (`k ∈ K`) are mutually
independent, then `∑ i ∈ s, α i * X i` is sub-Gaussian with variance proxy
`L * ∑ i ∈ s, ‖α i‖₊ ^ 2 * c i`. -/
theorem HasSubgaussianMGF.sum_mul_of_iIndepFun_blockSum {ι κ : Type*} [DecidableEq ι]
    {s : Finset ι} {K : Finset κ} {P : κ → Finset ι}
    (hdisj : (K : Set κ).PairwiseDisjoint P) (hcover : K.biUnion P = s)
    {L : ℕ} (hcard : ∀ k ∈ K, (P k).card ≤ L) (α : ι → ℝ) {X : ι → Ω → ℝ} {c : ι → ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    (hindep : iIndepFun (fun k : K ↦ fun ω ↦ ∑ i ∈ P k.val, α i * X i ω) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, α i * X i ω)
      ((L : ℝ≥0) * ∑ i ∈ s, ‖α i‖₊ ^ 2 * c i) μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let v (k : K) : ℝ≥0 := (L : ℝ≥0) * ∑ i ∈ P k.val, ‖α i‖₊ ^ 2 * c i
  have hblk : ∀ k : K, HasSubgaussianMGF (fun ω ↦ ∑ i ∈ P k.val, α i * X i ω) (v k) μ := fun k ↦ by
    have hmem : ∀ i ∈ P k.val, HasSubgaussianMGF (fun ω ↦ α i * X i ω) (‖α i‖₊ ^ 2 * c i) μ :=
      fun i hi ↦ (hX i (hcover ▸ Finset.mem_biUnion.mpr ⟨k.val, k.property, hi⟩)).const_mul_nnnorm
          (α i)
    refine (HasSubgaussianMGF.sum_le_card_mul hmem).mono ?_
    exact mul_le_mul_left ((Nat.cast_le (α := ℝ≥0)).mpr (hcard k.val k.property)) _
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
    (c := v) fun k _ ↦ hblk k
  have hv : ∑ k : K, v k = (L : ℝ≥0) * ∑ i ∈ s, ‖α i‖₊ ^ 2 * c i := by
    dsimp [v]
    rw [Finset.sum_attach K (fun k ↦ (L : ℝ≥0) * ∑ i ∈ P k, ‖α i‖₊ ^ 2 * c i),
      ← Finset.mul_sum, ← Finset.sum_biUnion hdisj, hcover]
  rw [hv] at hsum
  refine hsum.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.sum_coe_sort K (fun k ↦ ∑ i ∈ P k, α i * X i ω),
    ← Finset.sum_biUnion hdisj, hcover]

/-- **Independent bounded-size block sub-Gaussian bound (block tuples)**: corollary of
`HasSubgaussianMGF.sum_mul_of_iIndepFun_blockSum` when the coordinate tuples
`(X i)_{i ∈ P k}` (`k ∈ K`) are mutually independent. -/
theorem HasSubgaussianMGF.sum_mul_of_iIndepFun_blockTuple {ι κ : Type*} [DecidableEq ι]
    {s : Finset ι} {K : Finset κ} {P : κ → Finset ι}
    (hdisj : (K : Set κ).PairwiseDisjoint P) (hcover : K.biUnion P = s)
    {L : ℕ} (hcard : ∀ k ∈ K, (P k).card ≤ L) (α : ι → ℝ) {X : ι → Ω → ℝ} {c : ι → ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    (hindep : iIndepFun (fun k : K ↦ fun ω (i : P k.val) ↦ X i.val ω) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, α i * X i ω)
      ((L : ℝ≥0) * ∑ i ∈ s, ‖α i‖₊ ^ 2 * c i) μ := by
  have hind_sum : iIndepFun (fun k : K ↦ fun ω ↦ ∑ i ∈ P k.val, α i * X i ω) μ := by
    have hcomp := hindep.comp (fun (k : K) (z : P k.val → ℝ) ↦ ∑ i : P k.val, α i.val * z i)
      fun k ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_pi_apply i)
    convert hcomp using 2 with k
    funext ω
    exact (Finset.sum_coe_sort (P k.val) (fun i ↦ α i * X i ω)).symm
  exact HasSubgaussianMGF.sum_mul_of_iIndepFun_blockSum hdisj hcover hcard α hX hind_sum

/-- **Two-sided tail bound for independent bounded-size block sub-Gaussian sums**: under the
hypotheses of `HasSubgaussianMGF.sum_mul_of_iIndepFun_blockSum`, for every `t ≥ 0`,
`μ.real {ω | t ≤ |∑ i ∈ s, α i * X i ω|} ≤ 2 * exp (-t ^ 2 / (2 * L * ∑ i ∈ s, α i ^ 2 * c i))`. -/
theorem HasSubgaussianMGF.measureReal_abs_sum_mul_ge_le_of_iIndepFun_blockSum {ι κ : Type*}
    [DecidableEq ι] {s : Finset ι} {K : Finset κ} {P : κ → Finset ι}
    (hdisj : (K : Set κ).PairwiseDisjoint P) (hcover : K.biUnion P = s)
    {L : ℕ} (hcard : ∀ k ∈ K, (P k).card ≤ L) (α : ι → ℝ) {X : ι → Ω → ℝ} {c : ι → ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    (hindep : iIndepFun (fun k : K ↦ fun ω ↦ ∑ i ∈ P k.val, α i * X i ω) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, α i * X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (L : ℝ) * ∑ i ∈ s, α i ^ 2 * (c i : ℝ))) := by
  refine ((HasSubgaussianMGF.sum_mul_of_iIndepFun_blockSum hdisj hcover hcard α hX
    hindep).measureReal_abs_ge_le ht).trans_eq ?_
  congr 2
  have hsum : ((∑ i ∈ s, ‖α i‖₊ ^ 2 * c i : ℝ≥0) : ℝ) = ∑ i ∈ s, α i ^ 2 * (c i : ℝ) := by
    simp [Real.norm_eq_abs]
  rw [NNReal.coe_mul, NNReal.coe_natCast, hsum]
  ring

end PartitionSums

/-! ### 5. Sub-Gaussian Tail-to-MGF Converse and Nontrivial Witnesses -/

section TailToMGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma hasSubWeibullTail_of_subgaussian_tail [IsFiniteMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hc : 0 < (c : ℝ))
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ)))) :
    HasSubWeibullTail X μ 2 (Real.sqrt (2 * (c : ℝ))) 2 := by
  have h2c : 0 < 2 * (c : ℝ) := by positivity
  rw [hasSubWeibullTail_iff_measureReal]
  refine ⟨zero_lt_two, Real.sqrt_pos.mpr h2c, zero_lt_two, fun t ht ↦ ?_⟩
  refine (htail t ht).trans_eq ?_
  congr 2
  rw [Real.rpow_two, div_pow, Real.sq_sqrt h2c.le, neg_div]

private lemma lintegral_exp_mul_sq_term_le {X : Ω → ℝ} {c : ℝ≥0} (hX : AEMeasurable X μ)
    (hc : 0 < (c : ℝ)) (hSW : HasSubWeibullTail X μ 2 (Real.sqrt (2 * (c : ℝ))) 2)
    {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((γ * X ω ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) ∂μ ≤
      ENNReal.ofReal (2 * (2 * γ * (c : ℝ)) ^ (m + 1)) := by
  have hterm (ω : Ω) :
      ENNReal.ofReal ((γ * X ω ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        ENNReal.ofReal (γ ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          ENNReal.ofReal (|X ω| ^ ((2 * (m + 1) : ℕ) : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, Real.rpow_natCast, pow_mul, sq_abs]
    ring
  have habs_meas :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (|X ω| ^ ((2 * (m + 1) : ℕ) : ℝ))) μ := by
    simpa only [Real.norm_eq_abs] using (hX.norm.pow_const _).ennreal_ofReal
  have hp : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by positivity
  have hmom := hSW.lintegral_abs_rpow_le hX hp
  rw [lintegral_congr hterm, lintegral_const_mul'' _ habs_meas]
  refine (mul_le_mul_right hmom (ENNReal.ofReal (γ ^ (m + 1) / ((m + 1).factorial : ℝ)))).trans_eq
    ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpow : Real.sqrt (2 * (c : ℝ)) ^ ((2 * (m + 1) : ℕ) : ℝ) = (2 * (c : ℝ)) ^ (m + 1) := by
    rw [Real.rpow_natCast, pow_mul, Real.sq_sqrt (by positivity)]
  have hgam : Real.Gamma (((2 * (m + 1) : ℕ) : ℝ) / 2 + 1) = ((m + 1).factorial : ℝ) := by
    rw [show ((2 * (m + 1) : ℕ) : ℝ) / 2 + 1 = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  rw [hpow, hgam]
  have hfac : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]
  ring

private lemma lintegral_exp_mul_sq_le_of_tail_bound [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : AEMeasurable X μ) (hc : 0 < (c : ℝ))
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))))
    {γ : ℝ} (hγ : 0 ≤ γ) (hγc : 2 * γ * (c : ℝ) < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * X ω ^ 2)) ∂μ ≤
      ENNReal.ofReal (1 + 4 * γ * (c : ℝ) / (1 - 2 * γ * (c : ℝ))) := by
  have hSW := hasSubWeibullTail_of_subgaussian_tail hc htail
  have hexp (ω : Ω) : ENNReal.ofReal (Real.exp (γ * X ω ^ 2)) =
      ∑' k : ℕ, ENNReal.ofReal ((γ * X ω ^ 2) ^ k / (k.factorial : ℝ)) := by
    have hsum : HasSum (fun k : ℕ ↦ (γ * X ω ^ 2) ^ k / (k.factorial : ℝ))
        (Real.exp (γ * X ω ^ 2)) := by
      simpa [Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (γ * X ω ^ 2)
    rw [← hsum.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable]
  have hmeas (k : ℕ) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal ((γ * X ω ^ 2) ^ k / (k.factorial : ℝ))) μ :=
    ((((hX.pow_const 2).const_mul γ).pow_const k).div_const _).ennreal_ofReal
  set r : ℝ := 2 * γ * (c : ℝ)
  have hgeom : HasSum (fun m : ℕ ↦ 2 * r ^ (m + 1)) (2 * r * (1 - r)⁻¹) :=
    ((hasSum_geometric_of_lt_one (by positivity : 0 ≤ r) hγc).mul_left (2 * r)).congr_fun
      fun m ↦ by rw [pow_succ']; ring
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * X ω ^ 2)) ∂μ
      = ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((γ * X ω ^ 2) ^ k / (k.factorial : ℝ)) ∂μ :=
        lintegral_congr hexp
    _ = ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal ((γ * X ω ^ 2) ^ k / (k.factorial : ℝ)) ∂μ :=
        lintegral_tsum hmeas
    _ = (∫⁻ ω, ENNReal.ofReal ((γ * X ω ^ 2) ^ 0 / ((0 : ℕ).factorial : ℝ)) ∂μ) +
        ∑' m : ℕ, ∫⁻ ω,
          ENNReal.ofReal ((γ * X ω ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) ∂μ :=
        tsum_eq_zero_add' CompleteLattice.summable
    _ ≤ ENNReal.ofReal 1 + ∑' m : ℕ, ENNReal.ofReal (2 * r ^ (m + 1)) :=
        add_le_add (by simp) (tsum_le_tsum fun m ↦ lintegral_exp_mul_sq_term_le hX hc hSW hγ m)
    _ = ENNReal.ofReal (1 + 4 * γ * (c : ℝ) / (1 - 2 * γ * (c : ℝ))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hgeom.summable,
          hgeom.tsum_eq, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 1
        dsimp [r]
        ring

/-- **Squared exponential-moment integrability from sub-Gaussian tails**: if `X` is a.e. measurable
on a probability space and satisfies `μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-t ^ 2 / (2 * c))` for
all `t ≥ 0` (`c > 0`), then `ω ↦ Real.exp (γ * X ω ^ 2)` is integrable whenever `2 * γ * c < 1`. -/
theorem integrable_exp_mul_sq_of_tail_bound [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : AEMeasurable X μ) (hc : 0 < (c : ℝ))
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))))
    {γ : ℝ} (hγc : 2 * γ * (c : ℝ) < 1) :
    Integrable (fun ω ↦ Real.exp (γ * X ω ^ 2)) μ := by
  by_cases hγ : 0 ≤ γ
  · exact (integrable_and_integral_exp_of_lintegral_le (by positivity [sub_pos.mpr hγc])
      ((hX.pow_const 2).const_mul γ).exp
      (lintegral_exp_mul_sq_le_of_tail_bound hX hc htail hγ hγc)).1
  · push Not at hγ
    refine (integrable_const (1 : ℝ)).mono'
      (((hX.pow_const 2).const_mul γ).exp.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hγ.le (sq_nonneg _))

/-- **Squared exponential moment bound from sub-Gaussian tails**: if `X` is a.e. measurable on a
probability space and satisfies `μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-t ^ 2 / (2 * c))` for all
`t ≥ 0` (`c > 0`), then for `0 ≤ γ` with `2 * γ * c < 1`,
`∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ 1 + 4 * γ * c / (1 - 2 * γ * c)`. -/
theorem integral_exp_mul_sq_le_of_tail_bound [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : AEMeasurable X μ) (hc : 0 < (c : ℝ))
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))))
    {γ : ℝ} (hγ : 0 ≤ γ) (hγc : 2 * γ * (c : ℝ) < 1) :
    ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ 1 + 4 * γ * (c : ℝ) / (1 - 2 * γ * (c : ℝ)) :=
  (integrable_and_integral_exp_of_lintegral_le (by positivity [sub_pos.mpr hγc])
    ((hX.pow_const 2).const_mul γ).exp
    (lintegral_exp_mul_sq_le_of_tail_bound hX hc htail hγ hγc)).2

private lemma exp_quarter_le_four_thirds : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  rw [Real.exp_neg] at hneg
  have hpos : (0 : ℝ) < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  have hmul : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hneg hpos.le
    rwa [inv_mul_cancel₀ hpos.ne'] at this
  linarith

private lemma exp_le_one_add_add_two_thirds_sq_mul_exp_sq (u : ℝ) :
    Real.exp u ≤ 1 + u + (2 / 3 : ℝ) * u ^ 2 * Real.exp (u ^ 2) := by
  have hs (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have ht : HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp u - (1 + u)) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using (hasSum_nat_add_iff' 2).mpr (hs u)
  have h1 : Real.exp u - (1 + u) ≤ u ^ 2 / 2 * Real.exp |u| := by
    rw [← ht.tsum_eq, ← ((hs |u|).mul_left (u ^ 2 / 2)).tsum_eq]
    refine ht.summable.tsum_le_tsum (fun k ↦ (le_abs_self _).trans ?_)
      ((hs |u|).mul_left _).summable
    have hfac : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast (by simpa [Nat.factorial_succ, mul_assoc] using
        Nat.mul_le_mul_right k.factorial (show 2 ≤ (k + 2) * (k + 1) by nlinarith))
    rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k + 2).factorial), pow_add,
      sq_abs, mul_comm, show u ^ 2 / 2 * (|u| ^ k / (k.factorial : ℝ)) =
        u ^ 2 * |u| ^ k / (2 * (k.factorial : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have habs_le : |u| ≤ u ^ 2 + 1 / 4 := by
    have hsq : 0 ≤ (|u| - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith [sq_abs u]
  have hexp_abs : Real.exp |u| ≤ (4 / 3 : ℝ) * Real.exp (u ^ 2) :=
    (Real.exp_le_exp.mpr habs_le).trans <| by
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_right exp_quarter_le_four_thirds (Real.exp_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hexp_abs (show 0 ≤ u ^ 2 / 2 by positivity)]

private lemma two_mul_le_exp {x : ℝ} (hx : 0 ≤ x) : 2 * x ≤ Real.exp x := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  rw [Real.exp_sub] at he2
  have he3 := mul_le_mul_of_nonneg_left he2 (Real.exp_pos 1).le
  rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne'] at he3
  exact (mul_le_mul_of_nonneg_right he1 hx).trans he3

/-- **Sub-Gaussian tail-to-MGF converse under mean zero**: if `X` is a.e. measurable on a
probability space with `∫ ω, X ω ∂μ = 0` and satisfies
`μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c))` for every `t ≥ 0` (with `c > 0`), then
`X` has a sub-Gaussian MGF with variance proxy `32 * c`. -/
theorem hasSubgaussianMGF_of_tail_bound_of_mean_zero [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (hX : AEMeasurable X μ) (hmean : ∫ ω, X ω ∂μ = 0) (hc : 0 < (c : ℝ))
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ)))) :
    HasSubgaussianMGF X (32 * c) μ := by
  have hSW := hasSubWeibullTail_of_subgaussian_tail hc htail
  have hX_int : Integrable X μ := hSW.integrable hX
  have hγ6_cond : 2 * (6 * (c : ℝ))⁻¹ * (c : ℝ) < 1 := by
    have : 2 * (6 * (c : ℝ))⁻¹ * (c : ℝ) = 1 / 3 := by field_simp [hc.ne']; ring
    linarith
  have h_exp6_int : Integrable (fun ω ↦ Real.exp ((6 * (c : ℝ))⁻¹ * X ω ^ 2)) μ :=
    integrable_exp_mul_sq_of_tail_bound hX hc htail hγ6_cond
  have h_exp6_le : ∫ ω, Real.exp ((6 * (c : ℝ))⁻¹ * X ω ^ 2) ∂μ ≤ 2 :=
    (integral_exp_mul_sq_le_of_tail_bound hX hc htail (by positivity) hγ6_cond).trans_eq
      (by field_simp [hc.ne']; ring)
  have hyoung (t : ℝ) (ω : Ω) :
      Real.exp (t * X ω) ≤
        Real.exp ((3 / 2 : ℝ) * (c : ℝ) * t ^ 2) * Real.exp ((6 * (c : ℝ))⁻¹ * X ω ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (6 * (c : ℝ))⁻¹ * (X ω - 3 * (c : ℝ) * t) ^ 2 := by positivity
    have hident : (6 * (c : ℝ))⁻¹ * (X ω - 3 * (c : ℝ) * t) ^ 2 =
        (3 / 2 : ℝ) * (c : ℝ) * t ^ 2 + (6 * (c : ℝ))⁻¹ * X ω ^ 2 - t * X ω := by
      field_simp [hc.ne']; ring
    linarith
  have hint (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
    (h_exp6_int.const_mul (Real.exp ((3 / 2 : ℝ) * (c : ℝ) * t ^ 2))).mono'
      ((hX.const_mul t).exp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hyoung t ω)
  refine ⟨hint, fun t ↦ ?_⟩
  by_cases hsmall : (c : ℝ) * t ^ 2 ≤ 1 / 12
  · have ht2 : t ^ 2 ≤ (12 * (c : ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]; linarith
    have hpt (ω : Ω) :
        Real.exp (t * X ω) ≤
          1 + t * X ω + 4 * (c : ℝ) * t ^ 2 * Real.exp ((6 * (c : ℝ))⁻¹ * X ω ^ 2) := by
      have h1 := exp_le_one_add_add_two_thirds_sq_mul_exp_sq (t * X ω)
      have hX2 : X ω ^ 2 ≤ 6 * (c : ℝ) * Real.exp ((12 * (c : ℝ))⁻¹ * X ω ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left
          (two_mul_le_exp (by positivity : 0 ≤ (12 * (c : ℝ))⁻¹ * X ω ^ 2))
          (show 0 ≤ 6 * (c : ℝ) by positivity)
        have hlhs : 6 * (c : ℝ) * (2 * ((12 * (c : ℝ))⁻¹ * X ω ^ 2)) = X ω ^ 2 := by
          field_simp [hc.ne']; ring
        linarith
      have hprod : (2 / 3 : ℝ) * (t * X ω) ^ 2 * Real.exp ((t * X ω) ^ 2) ≤
          4 * (c : ℝ) * t ^ 2 * Real.exp ((6 * (c : ℝ))⁻¹ * X ω ^ 2) := by
        have hcoef : 0 ≤ (2 / 3 : ℝ) * t ^ 2 * Real.exp (t ^ 2 * X ω ^ 2) := by positivity
        calc (2 / 3 : ℝ) * (t * X ω) ^ 2 * Real.exp ((t * X ω) ^ 2)
          _ = (2 / 3 : ℝ) * t ^ 2 * Real.exp (t ^ 2 * X ω ^ 2) * X ω ^ 2 := by rw [mul_pow]; ring
          _ ≤ (2 / 3 : ℝ) * t ^ 2 * Real.exp (t ^ 2 * X ω ^ 2) *
              (6 * (c : ℝ) * Real.exp ((12 * (c : ℝ))⁻¹ * X ω ^ 2)) :=
            mul_le_mul_of_nonneg_left hX2 hcoef
          _ = 4 * (c : ℝ) * t ^ 2 * Real.exp ((t ^ 2 + (12 * (c : ℝ))⁻¹) * X ω ^ 2) := by
            rw [add_mul, Real.exp_add]; ring
          _ ≤ 4 * (c : ℝ) * t ^ 2 * Real.exp ((6 * (c : ℝ))⁻¹ * X ω ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))) (by positivity)
            have hhalf : (12 * (c : ℝ))⁻¹ + (12 * (c : ℝ))⁻¹ = (6 * (c : ℝ))⁻¹ := by
              field_simp [hc.ne']; ring
            linarith
      linarith
    have h12 : Integrable (fun ω ↦ 1 + t * X ω) μ :=
      (integrable_const (1 : ℝ)).add (hX_int.const_mul t)
    have hmono := integral_mono (hint t) (h12.add (h_exp6_int.const_mul (4 * (c : ℝ) * t ^ 2))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add h12 (h_exp6_int.const_mul _), integral_add (integrable_const (1 : ℝ))
      (hX_int.const_mul t), integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, hmean, mul_zero, add_zero] at hmono
    have h8 : mgf X μ t ≤ 1 + 8 * (c : ℝ) * t ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h_exp6_le (show 0 ≤ 4 * (c : ℝ) * t ^ 2 by positivity)
      change ∫ ω, Real.exp (t * X ω) ∂μ ≤ _
      linarith
    calc mgf X μ t
      _ ≤ 1 + 8 * (c : ℝ) * t ^ 2 := h8
      _ ≤ Real.exp (8 * (c : ℝ) * t ^ 2) := by linarith [Real.add_one_le_exp (8 * (c : ℝ) * t ^ 2)]
      _ ≤ Real.exp (((32 * c : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith [sq_nonneg t])
  · push Not at hsmall
    have hmono := integral_mono (hint t)
      (h_exp6_int.const_mul (Real.exp ((3 / 2 : ℝ) * (c : ℝ) * t ^ 2))) (hyoung t)
    rw [integral_const_mul] at hmono
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc mgf X μ t
      _ ≤ Real.exp ((3 / 2 : ℝ) * (c : ℝ) * t ^ 2) * 2 :=
        hmono.trans (mul_le_mul_of_nonneg_left h_exp6_le (Real.exp_nonneg _))
      _ ≤ Real.exp ((3 / 2 : ℝ) * (c : ℝ) * t ^ 2) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h2e (Real.exp_nonneg _)
      _ = Real.exp ((3 / 2 : ℝ) * (c : ℝ) * t ^ 2 + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (((32 * c : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by push_cast; linarith)

/-! ### 6. Nontrivial Positive Witness and Mean-Zero Sharpness Counterexample -/

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    rw [uniformBoolMeasure, smul_apply, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (f false + f true) / 2 := by
  have : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  rw [uniformBoolMeasure, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- **Positive `[Nontrivial]` sub-Gaussian witness**: on the nontrivial probability space `Bool`
with uniform measure, the symmetric `±1` Rademacher variable is nonconstant, `1`-sub-Gaussian, and
satisfies both the squared and product exponential-moment bounds at `γ = 1 / 4`. -/
theorem exists_nontrivial_subgaussian_product_witness :
    ∃ (μ : Measure Bool) (X : Bool → ℝ), IsProbabilityMeasure μ ∧
      X true ≠ X false ∧ HasSubgaussianMGF X 1 μ ∧
      Integrable (fun ω ↦ Real.exp ((1 / 4 : ℝ) * X ω ^ 2)) μ ∧
      ∫ ω, Real.exp ((1 / 4 : ℝ) * X ω ^ 2) ∂μ ≤ 3 ∧
      ∫ ω, Real.exp ((1 / 4 : ℝ) * (X ω * X ω)) ∂μ ≤ 3 := by
  have hprob : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmean : ∫ b, X b ∂uniformBoolMeasure = 0 := by rw [integral_uniformBoolMeasure]; norm_num [X]
  have hbdd : ∀ᵐ b ∂uniformBoolMeasure, X b ∈ Set.Icc (-1 : ℝ) 1 :=
    .of_forall fun b ↦ by cases b <;> norm_num [X]
  have hsub : HasSubgaussianMGF X 1 uniformBoolMeasure := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (Measurable.of_discrete.aemeasurable) hbdd hmean
    rwa [show ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 by ext; push_cast; norm_num] at h
  exact ⟨uniformBoolMeasure, X, hprob, by norm_num [X], hsub,
    hsub.integrable_exp_mul_sq (by norm_num),
    hsub.integral_exp_mul_sq_le_three (by norm_num),
    hsub.integral_exp_mul_mul_le_three hsub (by norm_num)⟩

/-- **Mean-zero sharpness counterexample on a `[Nontrivial]` probability space**: on `Bool` with
uniform measure, the nonzero constant `X ≡ 1 / 10` satisfies both the two-sided sub-Gaussian tail
bound `μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-t ^ 2 / 2)` for all `t ≥ 0` and the squared exponential
moment bound `∫ exp (γ * X ^ 2) ≤ 3` for all `γ ∈ [0, 1 / 4)`, yet fails `HasSubgaussianMGF X c μ`
for every variance proxy `c : ℝ≥0` (in particular for `c = 1`). -/
theorem exists_nontrivial_tail_not_hasSubgaussianMGF :
    ∃ (μ : Measure Bool) (X : Bool → ℝ), IsProbabilityMeasure μ ∧ AEMeasurable X μ ∧
      (∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / 2)) ∧
      (∀ γ ∈ Set.Ico (0 : ℝ) (1 / 4), ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ 3) ∧
      (∀ c : ℝ≥0, ¬ HasSubgaussianMGF X c μ) := by
  have hprob : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let X : Bool → ℝ := fun _ ↦ 1 / 10
  refine ⟨uniformBoolMeasure, X, hprob, aemeasurable_const, ?_, ?_, ?_⟩
  · intro t ht
    by_cases ht10 : t ≤ 1 / 10
    · have hexp : (1 / 2 : ℝ) ≤ Real.exp (-t ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (-t ^ 2 / 2), sq_nonneg t,
          show t ^ 2 ≤ (1 / 10 : ℝ) ^ 2 by nlinarith]
      have hmeas : uniformBoolMeasure.real {ω | t ≤ |X ω|} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ])
      exact hmeas.trans (by linarith)
    · push Not at ht10
      have hemp : {ω : Bool | t ≤ |X ω|} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, X]
        norm_num
        linarith
      rw [hemp, measureReal_empty]
      positivity
  · intro γ hγ
    rw [integral_uniformBoolMeasure]
    have hexp_le : Real.exp (γ * (1 / 10 : ℝ) ^ 2) ≤ 4 / 3 :=
      (Real.exp_le_exp.mpr (by nlinarith [hγ.1, hγ.2])).trans exp_quarter_le_four_thirds
    dsimp [X]
    linarith
  · intro c hsub
    have h0 := hsub.integral_eq_zero
    rw [integral_uniformBoolMeasure] at h0
    norm_num [X] at h0

end TailToMGF

end ProbabilityTheory
